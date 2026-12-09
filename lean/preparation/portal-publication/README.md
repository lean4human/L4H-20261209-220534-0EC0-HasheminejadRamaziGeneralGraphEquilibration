# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hasheminejad–Ramazi’s general-graph equilibration question for imitation and best response

## Original statement

    Consider a finite simple undirected graph whose vertices are agents. Each agent has strategies $A$ and $B$ and a fixed update rule, either imitation or best response. Agent $i$ has its own real payoff matrix, with the row giving its own strategy and the column giving a neighbor's strategy:
    
    $$
    \pi_i=\begin{pmatrix}R_i&S_i\\ T_i&P_i\end{pmatrix},
    \qquad \max\{T_i,S_i\}<\min\{R_i,P_i\}.
    $$
    
    At a state $x$, agent $i$'s utility is $u_i(x)=\sum_{j\in N_i}\pi_i(x_i,x_j)$, where $N_i$ is its neighbor set. At each time $t\ge 0$ only the active agent $a_t$ updates. An imitator uses the strategy of a highest-utility neighbor in the current state. A best responder chooses the strategy that maximizes its own utility with all other agents' strategies fixed. If both strategies maximize under the applicable rule, the agent keeps its current strategy. An imitator with no neighbors keeps its current strategy.
    
    Call an activation sequence persistent if every agent is active infinitely often. An equilibrium is a state that remains unchanged at all times under every activation sequence starting at that state.
    
    For every such graph, assignment of update rules, choice of payoff matrices, and initial state, does every persistent activation sequence reach an equilibrium at some finite time?

## Source or original work

    Nazanin Hasheminejad and Pouria Ramazi, “Equilibration of Coordinating Imitation and Best-Response Dynamics,” arXiv:2306.03243v3 (2023). Section 2, pp. 2–3, and Section 4, p. 8.

## Definitions and assumptions

    The adjacency relation is symmetric and irreflexive. Updates are asynchronous, with one agent active per step. All payoff matrices satisfy the strict inequality $\max\{T_i,S_i\}<\min\{R_i,P_i\}$. Persistence means that for each $i$ and each $t\ge 0$ there is a $u\ge t$ with $a_u=i$.
