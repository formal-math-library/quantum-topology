/-
Lagrangian subgroups of a disjoint union of closed oriented surfaces and of a surface with the
opposite orientation.
-/
import Canon.Bordism.IntegralLagrangian
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.ComponentSum
import Canon.Lemmas.FiniteGauge.Amplitude

/-!
# Lagrangian subgroups of disjoint unions and of reversed surfaces

* `BordismB.ClosedOrientedManifold.IsCupLagrangian.sum`: for Lagrangian subgroups `L₁` and
  `L₂` of two closed oriented surfaces, the subgroup `L₁ ⊕ L₂` of the first integral cohomology
  of the disjoint union, the classes whose restrictions to the two surfaces lie in `L₁` and in
  `L₂`, is Lagrangian.  The surfaces need not be connected.
* `BordismB.ClosedOrientedManifold.IsCupLagrangian.reverse`: a Lagrangian subgroup of a
  closed oriented surface is a Lagrangian subgroup of the surface with the opposite orientation.
-/

open AlgebraicTopology

namespace BordismB.ClosedOrientedManifold

variable {M N : ClosedOrientedManifold 2}

/-- The direct sum of Lagrangian subgroups of two closed oriented surfaces is a Lagrangian
subgroup of their disjoint union. -/
theorem IsCupLagrangian.sum {L₁ : Submodule ℤ (singularCohomologyB ℤ M.carrier ℤ 1)}
    {L₂ : Submodule ℤ (singularCohomologyB ℤ N.carrier ℤ 1)} (h₁ : M.IsCupLagrangian L₁)
    (h₂ : N.IsCupLagrangian L₂) :
    (M.sum N).IsCupLagrangian
      (L₁.comap (singularCohomologyB.map ℤ ℤ 1
          (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum N).carrier))) ⊓
        L₂.comap (singularCohomologyB.map ℤ ℤ 1
          (⟨Sum.inr, continuous_inr⟩ : C(N.carrier, (M.sum N).carrier)))) := by
  obtain ⟨β₁, hβ₁, h1, h1'⟩ := h₁
  obtain ⟨β₂, hβ₂, h2, h2'⟩ := h₂
  exact ⟨singularCohomologyB.sumForm β₁ β₂, hβ₁.sumForm hβ₂,
    singularCohomologyB.iSup_inf_ker_and_isLagrangianB_restrict_sum h1 h1' h2 h2'⟩

/-- Reversing the orientation changes the sign of the cup product pairing. -/
theorem IsCupPairing.reverse_neg {R : Type*} [CommRing R] {p q : ℕ}
    {M : ClosedOrientedManifold (p + q)}
    {β : singularCohomologyB R M.carrier R p →ₗ[R] singularCohomologyB R M.carrier R q →ₗ[R] R}
    (h : M.IsCupPairing R β) : M.reverse.IsCupPairing R (-β) := by
  obtain ⟨z, hz, hβ⟩ := h
  exact ⟨-z, hz.neg, fun φ ψ => (congrArg Neg.neg (hβ φ ψ)).trans (map_neg _ z).symm⟩

/-- A Lagrangian subgroup of a closed oriented surface is a Lagrangian subgroup of the surface
with the opposite orientation: the cup product pairing changes its sign. -/
theorem IsCupLagrangian.reverse {L : Submodule ℤ (singularCohomologyB ℤ M.carrier ℤ 1)}
    (h : M.IsCupLagrangian L) : M.reverse.IsCupLagrangian L := by
  have key : ∀ (γ : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 1))
      (H : Submodule ℤ (singularCohomologyB ℤ M.carrier ℤ 1)),
      (γ.restrict H).IsLagrangianB (L.comap H.subtype) →
        ((-γ).restrict H).IsLagrangianB (L.comap H.subtype) := by
    intro γ H hγ
    rw [LinearMap.BilinForm.isLagrangianB_restrict_comap_iff] at hγ ⊢
    simpa only [LinearMap.neg_apply, neg_eq_zero] using hγ
  obtain ⟨β, hβ, h1, h2⟩ := h
  exact ⟨-β, hβ.reverse_neg, h1, fun p => key β _ (h2 p)⟩

end BordismB.ClosedOrientedManifold
