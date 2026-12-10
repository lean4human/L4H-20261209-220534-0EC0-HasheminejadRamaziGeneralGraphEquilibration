-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.ConceptDynamics.DecisionValue.MixedImitationBestResponseCycle

open D5.S3.ConceptDynamics.DecisionValue

private theorem traj_eq_upstream {n : ℕ} (adj : Fin n → Fin n → Prop)
    (imitator : Fin n → Bool) (pay : Fin n → Bool → Bool → ℝ)
    (x : Fin n → Bool) (a : ℕ → Fin n) (t : ℕ) :
    HasheminejadRamaziCoordination.traj adj imitator pay x a t =
      MixedImitationBestResponseCycle.traj adj imitator pay x a t := by
  induction t with
  | zero =>
    simp only [HasheminejadRamaziCoordination.traj, MixedImitationBestResponseCycle.traj]
  | succ t ih =>
    simp only [HasheminejadRamaziCoordination.traj, MixedImitationBestResponseCycle.traj, ih] <;>
      rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  refine MixedImitationBestResponseCycle.result ?_
  unfold MixedImitationBestResponseCycle.claim
  intro n adj hsymm hirrefl imitator pay hcoord x a hp
  have hpTarget : HasheminejadRamaziCoordination.IsPersistent a := hp
  obtain ⟨t, ht⟩ := h n adj hsymm hirrefl imitator pay hcoord x a hpTarget
  refine ⟨t, ?_⟩
  rw [← traj_eq_upstream adj imitator pay x a t]
  intro b u
  exact (traj_eq_upstream adj imitator pay _ b u).symm.trans (ht b u)
