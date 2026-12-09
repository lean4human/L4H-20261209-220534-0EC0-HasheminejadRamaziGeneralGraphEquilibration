import Mathlib

open scoped BigOperators

/-- The accumulated payoff against the neighbours, with `false` denoting A. -/
noncomputable def HasheminejadRamaziCoordination.utility {n : ℕ} (adj : Fin n → Fin n → Prop)
    (pay : Fin n → Bool → Bool → ℝ) (x : Fin n → Bool) (i : Fin n) : ℝ := by
  classical
  exact ∑ j ∈ Finset.univ.filter (adj i), pay i (x i) (x j)

/-- Some highest-earning neighbour uses strategy `s`. -/
def HasheminejadRamaziCoordination.hasMaximizer {n : ℕ} (adj : Fin n → Fin n → Prop)
    (pay : Fin n → Bool → Bool → ℝ) (x : Fin n → Bool) (i : Fin n) (s : Bool) : Prop :=
  ∃ j, adj i j ∧ x j = s ∧ ∀ k, adj i k → HasheminejadRamaziCoordination.utility adj pay x k ≤ HasheminejadRamaziCoordination.utility adj pay x j

/-- Imitation copies a uniquely maximizing strategy; best response maximizes own
payoff. Both rules keep the current strategy when both strategies maximize.
An imitator with no neighbours also keeps its strategy. -/
noncomputable def HasheminejadRamaziCoordination.update {n : ℕ} (adj : Fin n → Fin n → Prop)
    (imitator : Fin n → Bool) (pay : Fin n → Bool → Bool → ℝ)
    (x : Fin n → Bool) (i : Fin n) : Bool := by
  classical
  exact if imitator i then
    if HasheminejadRamaziCoordination.hasMaximizer adj pay x i false then
      if HasheminejadRamaziCoordination.hasMaximizer adj pay x i true then x i else false
    else if HasheminejadRamaziCoordination.hasMaximizer adj pay x i true then true else x i
  else
    if HasheminejadRamaziCoordination.utility adj pay (Function.update x i false) i <
        HasheminejadRamaziCoordination.utility adj pay (Function.update x i true) i then true
    else if HasheminejadRamaziCoordination.utility adj pay (Function.update x i true) i <
        HasheminejadRamaziCoordination.utility adj pay (Function.update x i false) i then false
    else x i

/-- One asynchronous update changes only the active coordinate. -/
noncomputable def HasheminejadRamaziCoordination.step {n : ℕ} (adj : Fin n → Fin n → Prop)
    (imitator : Fin n → Bool) (pay : Fin n → Bool → Bool → ℝ)
    (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (HasheminejadRamaziCoordination.update adj imitator pay x i)

/-- The trajectory driven by an arbitrary activation sequence. -/
noncomputable def HasheminejadRamaziCoordination.traj {n : ℕ} (adj : Fin n → Fin n → Prop)
    (imitator : Fin n → Bool) (pay : Fin n → Bool → Bool → ℝ)
    (x : Fin n → Bool) (a : ℕ → Fin n) : ℕ → (Fin n → Bool)
  | 0 => x
  | t + 1 => HasheminejadRamaziCoordination.step adj imitator pay (HasheminejadRamaziCoordination.traj adj imitator pay x a t) (a t)

/-- The source notion of equilibrium quantifies over every activation sequence. -/
def HasheminejadRamaziCoordination.IsEquilibrium {n : ℕ} (adj : Fin n → Fin n → Prop)
    (imitator : Fin n → Bool) (pay : Fin n → Bool → Bool → ℝ) (x : Fin n → Bool) : Prop :=
  ∀ a : ℕ → Fin n, ∀ t, HasheminejadRamaziCoordination.traj adj imitator pay x a t = x

/-- Each agent is activated at arbitrarily late times. -/
def HasheminejadRamaziCoordination.IsPersistent {n : ℕ} (a : ℕ → Fin n) : Prop :=
  ∀ i t, ∃ u ≥ t, a u = i

/-- Every coordinating mixed network equilibrates along every persistent schedule. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop),
    Symmetric adj → Std.Irrefl adj →
    ∀ (imitator : Fin n → Bool) (pay : Fin n → Bool → Bool → ℝ),
      (∀ i, max (pay i true false) (pay i false true) <
        min (pay i false false) (pay i true true)) →
      ∀ (x : Fin n → Bool) (a : ℕ → Fin n), HasheminejadRamaziCoordination.IsPersistent a →
        ∃ t, HasheminejadRamaziCoordination.IsEquilibrium adj imitator pay (HasheminejadRamaziCoordination.traj adj imitator pay x a t)
