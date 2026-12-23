import Canon.AlgebraicTopology.TQFT.Equivariant.Basic
import Canon.RingTheory.GradedAlgebra.CrossedGroupAlgebra
import Mathlib.Topology.Instances.AddCircle.Defs

open scoped Manifold ContDiff TensorProduct
open Set MulOpposite

universe u v w

noncomputable section

namespace CrossedGroupAlgebra

variable {G K L : Type*} [Group G] [CommRing K] [Ring L] [Algebra K L]

/-- The orbifold algebra `C_orb` of a Turaev algebra `(C, α)`: the subalgebra of `G`-invariants,
`C^G ≅ ⊕_{[g]} (C_g)^{Z_g}` (an invariant element is determined by its components at
representatives of the conjugacy classes, each `Z_g`-invariant), with the product of `C`; its trace
is the restriction of `θ = η 1` (extended by zero off `C_1`). For `G` trivial it is `C = C_1`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (7.7), §7.2 (p. 51).
Catalogue: qt-def-orbifold-algebra-g-invariant-part-of-a-turaev-algebra. -/
def orbifoldAlgebra (φ : G →* L ≃ₐ[K] L) : Subalgebra K L :=
  ⨅ g, AlgHom.equalizer (φ g : L →ₐ[K] L) (AlgHom.id K L)

end CrossedGroupAlgebra

namespace GroupGrading

variable {G K L : Type*} [Group G] [CommRing K] [Ring L] [Algebra K L]

/-- The space `H(S, P)` of a circle with a principal bundle `P` (right action, `G` discrete), on the
positively oriented standard circle `S = ℝ/ℤ`: rules `ψ` giving, at each point `e` of `P` (a point
`x` of `S` with a trivialization of `P_x`), an element of `C_g`, `g` the holonomy at `e` (the lift
`Γ` of `s ↦ [s]` through `e = Γ s` has `Γ (s + 1) = e · g`), such that `ψ_{e'} = α_{k⁻¹} ψ_e`
whenever `e' = Γ s' · k` with `s ≤ s'` (`k⁻¹` is the holonomy along the positive path from `e`
to `e'`).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §A.3, unnumbered,
pp. 80-81, prose.
Catalogue: qt-con-the-vector-space-h-s-p-assigned-to-a-circle-s-with-a-g-bundl. -/
def ConjAction.circleStates [TopologicalSpace G] [DiscreteTopology G] {𝒜 : G → Submodule K L}
    (α : ConjAction 𝒜) (P : PrincipalBundle.{u} G (AddCircle (1 : ℝ))) :
    Submodule K (P.E → L) where
  carrier := {ψ | ∀ Γ : C(ℝ, P.E), (∀ s : ℝ, P.proj (Γ s) = s) →
    (∀ (s : ℝ) (g : G), Γ (s + 1) = op g • Γ s → ψ (Γ s) ∈ 𝒜 g) ∧
    ∀ (s s' : ℝ) (k : G), s ≤ s' → ψ (op k • Γ s') = α.toMonoidHom k⁻¹ (ψ (Γ s))}
  add_mem' {a b} ha hb Γ hΓ :=
    ⟨fun s g h => add_mem ((ha Γ hΓ).1 s g h) ((hb Γ hΓ).1 s g h), fun s s' k h => by
      simp only [Pi.add_apply, map_add, (ha Γ hΓ).2 s s' k h, (hb Γ hΓ).2 s s' k h]⟩
  zero_mem' Γ _ := ⟨fun _ _ _ => zero_mem _, fun _ _ _ _ => by simp only [Pi.zero_apply, map_zero]⟩
  smul_mem' c ψ hψ Γ hΓ :=
    ⟨fun s g h => Submodule.smul_mem _ c ((hψ Γ hΓ).1 s g h), fun s s' k h => by
      simp only [Pi.smul_apply, map_smul, (hψ Γ hΓ).2 s s' k h]⟩

/-- The equivariant pair-of-pants comultiplication `c_{g₁,g₂} : C_{g₁g₂} → C_{g₁} ⊗ C_{g₂}`,
`c(φ) = ∑ φ ξⁱ ⊗ ξᵢ` for `Δ_{g₂} = ∑ ξᵢ ⊗ ξⁱ` (`ξᵢ` a basis of `C_{g₂}`, `ξⁱ ∈ C_{g₂⁻¹}` the dual
basis for the trace pairing, `θ(ξⱼ ξⁱ) = δᵢⱼ`): the adjoint of the product `m_{g₁,g₂}` for the
trace pairings, assigned to the pair of pants 17(ii).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §A.3, unnumbered
(cobordism 17(ii)), p. 82, prose.
Catalogue: qt-con-the-equivariant-pair-of-pants-comultiplication-c-g1-g2. -/
def pairOfPantsComul {K : Type*} [Field K] [Algebra K L] {𝒜 : G → Submodule K L}
    (hmul : ∀ ⦃α β : G⦄ ⦃a b : L⦄, a ∈ 𝒜 α → b ∈ 𝒜 β → a * b ∈ 𝒜 (α * β))
    (θ : 𝒜 1 →ₗ[K] K) (g₁ g₂ : G) [(tracePairing hmul θ g₂).IsPerfPair]
    [FiniteDimensional K (𝒜 g₂)] : 𝒜 (g₁ * g₂) →ₗ[K] 𝒜 g₁ ⊗[K] 𝒜 g₂ :=
  (LinearMap.rTensorHom (𝒜 g₂) ∘ₗ LinearMap.mk₂ K
      (fun (a : 𝒜 (g₁ * g₂)) (b : 𝒜 g₂⁻¹) =>
        (⟨a * b, by simpa only [mul_inv_cancel_right] using hmul a.2 b.2⟩ : 𝒜 g₁))
      (fun a a' b => Subtype.ext (add_mul a.1 a'.1 b.1))
      (fun c a b => Subtype.ext (Algebra.smul_mul_assoc c a.1 b.1))
      (fun a b b' => Subtype.ext (mul_add a.1 b.1 b'.1))
      (fun c a b => Subtype.ext (Algebra.mul_smul_comm c a.1 b.1))).flip
    (TensorProduct.comm K _ _ (dualityElement hmul θ g₂))

end GroupGrading
