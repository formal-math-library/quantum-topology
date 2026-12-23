/-
Loop groups, connections on the circle and Hamiltonian loop group spaces.
-/
import Canon.Geometry.Manifold.LoopGroup.SobolevLoop
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicHolonomy
import Canon.Lemmas.Analysis.SobolevCircle.Mean

/-!
# Hamiltonian loop group spaces

Let `G` be a compact Lie group with an invariant inner product on its Lie algebra and `s > 1/2`.
The loop group of class `H^s` acts on the connections of class `H^(s-1)` on the circle by gauge
transformations, the holonomy intertwines this action with conjugation, and the connections carry
a two-form `ϖ` with `dϖ = -Hol^* χ`.  A Hamiltonian loop group space has an invariant symplectic
form whose moment map takes values in the connections; its holonomy manifold is its quotient by
the based loops, a quasi-Hamiltonian space.

## Main definitions

* `LieGroup.SobolevLoop.rightLogDeriv`, `LieGroup.SobolevLoop.gaugeAction`: the gauge action.
* `LieGroup.SobolevLoop.velocity`: the Lie algebra of the loop group as functions.
* `LieGroup.loopPairing`: the pairing of connections with the loop algebra.
* `LieGroup.loopHolonomy`, `LieGroup.loopConnectionForm`: the holonomy and the two-form.
* `LieGroup.IsHamiltonianLoopSpace`: Hamiltonian loop group spaces.
* `LieGroup.IsHolonomyManifold`: their holonomy manifolds.
-/

open Function SobolevCircle
open scoped Manifold ContDiff

universe v w

noncomputable section

namespace LieGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

namespace SobolevLoop

/-- The **right logarithmic derivative** `γ' γ⁻¹` of a loop, that is the pullback `γ^* θ̄` of the
right Maurer–Cartan form: the only connection of class `H^(s-1)` that satisfies the chain rule with
all smooth functions on the group.

See more: amm-lie-group-valued p.16 -/
def rightLogDeriv (γ : SobolevLoop E G s) : LoopConnection E s :=
  (existsUnique_isRightLogDeriv γ).choose

/-- The **gauge action** `γ • A = Ad γ A - γ^* θ̄` of loops on connections.

See more: amm-lie-group-valued p.16
Convention: a function of a loop and a connection; the product of `Ad γ`, of class `H^s`, with a connection of class `H^(s-1)` is the product of Sobolev functions. -/
def gaugeAction (γ : SobolevLoop E G s) (A : LoopConnection E s) : LoopConnection E s :=
  Vec.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hs.out (LoopGauge.abs_sub_one_le hs.out)
      (γ.comp (adjointMap E) contMDiff_adjointMap) A -
    γ.rightLogDeriv

/-- The **velocity** of a tangent vector at the unit of the loop group, as a function of class
`H^s` with values in the Lie algebra: at each point the differential of the evaluation there. This
identifies the Lie algebra of the loop group with the loop algebra.

See more: amm-lie-group-valued p.16 -/
def velocity :
    TangentSpace 𝓘(ℝ, LoopAlgebra E s) (1 : SobolevLoop E G s) →L[ℝ] LoopAlgebra E s :=
  existsUnique_velocity.choose

end SobolevLoop

/-- The **pairing** `⟨A, ξ⟩ = ∫ (A, ξ)` over the circle of a connection with a function of class
`H^s`: the mean of their product.

See more: amm-lie-group-valued p.16
Convention: for a connection that is a distribution the integral is the coefficient of degree zero of the product. -/
def loopPairing (m : OrthogonalStructure 𝓘(ℝ, E) G) (A : LoopConnection E s)
    (ξ : LoopAlgebra E s) : ℝ :=
  Vec.mean (Vec.bilin m.formCLM hs.out (LoopGauge.abs_sub_one_le hs.out) ξ A)

/-- The **holonomy** `Hol_t A` of a connection at the time `t`: the solution `h` of
`h⁻¹ dh/dt = A` with `h 0 = 1`, extended from connections with continuous values by continuity.

See more: amm-lie-group-valued p.16
Convention: parallel transport of `h⁻¹ dh = A`, starting at `1`; the holonomy proper is the value at `1`. -/
def loopHolonomy (A : LoopConnection E s) (t : ℝ) : G :=
  existsUnique_isHolonomy.choose A t

/-- The **two-form** `ϖ = (1/2) ∫₀¹ (Hol_t^* θ̄, ∂_t Hol_t^* θ̄) dt` on connections, extended from
connections and directions of class `H^s` by continuity.

See more: amm-lie-group-valued p.17
Convention: for one-forms `(α, β) (u, v) = (α u, β v) - (α v, β u)`; the integral is formed on data of class `H^s` and is extended to class `H^(s-1)` as the unique continuous extension. -/
def loopConnectionForm (m : OrthogonalStructure 𝓘(ℝ, E) G) (A : LoopConnection E s) :
    TangentSpace 𝓘(ℝ, LoopConnection E s) A [⋀^Fin 2]→L[ℝ] ℝ :=
  show LoopConnection E s [⋀^Fin 2]→L[ℝ] ℝ from
    (existsUnique_isLoopConnectionForm (s := s) m
      (F := loopHolonomy) existsUnique_isHolonomy.choose_spec.1).choose A

variable {F K : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  (J : ModelWithCorners ℝ F K) {N : Type v} [TopologicalSpace N] [ChartedSpace K N]

/-- A **Hamiltonian loop group space**: a Banach manifold with a smooth action of the loop group,
an invariant closed weakly nondegenerate two-form `σ` and an equivariant smooth map `Ψ` to the
connections that is a moment map, `σ (ξ_N, v) = d⟨Ψ, ξ⟩ v`. That the points are separated is asked
of the objects, `LieGroup.HamiltonianLoopSpace`.

See more: amm-lie-group-valued p.17
Convention: generating fields are velocities of `exp (t ξ) • x`, the sign of the source's `v^r - v^l` and of its contraction formula for `ϖ`, as for quasi-Hamiltonian spaces; equivariance is for the gauge action, and a tangent vector of the loop group is paired through its velocity. -/
structure IsHamiltonianLoopSpace [IsManifold J ∞ N] [MulAction (SobolevLoop E G s) N]
    (m : OrthogonalStructure 𝓘(ℝ, E) G) (σ : (x : N) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ)
    (Ψ : N → LoopConnection E s) : Prop where
  /-- The model space is a Banach space. -/
  completeSpace : CompleteSpace F
  /-- The manifold has no boundary. -/
  boundarylessManifold : BoundarylessManifold J N
  /-- The action is smooth. -/
  contMDiffSMul : ContMDiffSMul 𝓘(ℝ, LoopAlgebra E s) J ∞ (SobolevLoop E G s) N
  /-- The two-form is smooth. -/
  isSmoothForm : Manifold.IsSmoothForm J σ
  /-- The moment map is smooth. -/
  contMDiff_momentMap : ContMDiff J 𝓘(ℝ, LoopConnection E s) ∞ Ψ
  /-- The moment map is equivariant for the gauge action. -/
  momentMap_smul : ∀ (γ : SobolevLoop E G s) (x : N), Ψ (γ • x) = γ.gaugeAction (Ψ x)
  /-- The two-form is invariant. -/
  pullback_smul : ∀ γ : SobolevLoop E G s, Manifold.pullback J J (fun x : N => γ • x) σ = σ
  /-- The two-form is closed. -/
  extDeriv_eq_zero : Manifold.extDeriv J σ = 0
  /-- The moment map condition. -/
  apply_generatingVectorField : ∀ (ξ : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (SobolevLoop E G s))
    (x : N) (v : TangentSpace J x),
    σ x ![generatingVectorField 𝓘(ℝ, LoopAlgebra E s) J ξ x, v] =
      loopPairing m (mfderiv J 𝓘(ℝ, LoopConnection E s) Ψ x v) (SobolevLoop.velocity ξ)
  /-- The two-form is weakly nondegenerate. -/
  eq_zero_of_forall : ∀ (x : N) (v : TangentSpace J x), (∀ w, σ x ![v, w] = 0) → v = 0

variable {F' K' : Type w} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace K']
  (J' : ModelWithCorners ℝ F' K') {M : Type v} [TopologicalSpace M] [ChartedSpace K' M]

/-- `q : N → M` makes the finite-dimensional manifold `M`, with its action of `G` and the map
`Φ`, the **holonomy manifold** `N / ΩG` of the Hamiltonian loop group space `(N, σ, Ψ)`: a
surjective submersion whose fibres are the orbits of the based loops, on which the loops act
through their value at `0`, with `Φ (q x) = Hol (Ψ x)`.

See more: amm-lie-group-valued p.17
Convention: the holonomy manifold is characterised by these properties of the projection, so that any space isomorphic to the quotient by the based loops qualifies; loops are evaluated at `0`. The two-form of the theorem is no part of it. For a moment map that is not proper they may hold for no `M`. -/
structure IsHolonomyManifold [IsManifold J ∞ N] [IsManifold J' ∞ M] [FiniteDimensional ℝ F']
    [MulAction (SobolevLoop E G s) N] [MulAction G M]
    (m : OrthogonalStructure 𝓘(ℝ, E) G) (σ : (x : N) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ)
    (Ψ : N → LoopConnection E s) (Φ : M → G) (q : N → M) : Prop where
  /-- The space upstairs is a Hamiltonian loop group space. -/
  isHamiltonian : IsHamiltonianLoopSpace J m σ Ψ
  /-- The projection is surjective. -/
  surjective : Surjective q
  /-- The projection is smooth. -/
  contMDiff : ContMDiff J J' ∞ q
  /-- The projection is a submersion. -/
  surjective_mfderiv : ∀ x, Surjective (mfderiv J J' q x)
  /-- The fibres are the orbits of the based loops. -/
  eq_iff : ∀ x y, q x = q y ↔ ∃ γ ∈ SobolevLoop.basedSubgroup E G s, γ • x = y
  /-- Loops act on the quotient through their value at `0`. -/
  map_smul : ∀ (γ : SobolevLoop E G s) (x : N), q (γ • x) = γ (0 : AddCircle (1 : ℝ)) • q x
  /-- The moment maps correspond by the holonomy. -/
  momentMap_eq : ∀ x, Φ (q x) = loopHolonomy (Ψ x) 1

end LieGroup
