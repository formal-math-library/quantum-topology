/-
The states of disjoint unions.
-/
import Canon.FieldTheoryResults.BVBFV.DisjointUnion
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.StateProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.UnionExistence
import Canon.Lemmas.QuantisationTheory.BVBFV.ProductValue
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleClosedState

/-!
# The states of disjoint unions

The residual fields and the product states of a disjoint union are those of the gluing with empty
seam, so the product of two states is a state of the disjoint union.

## Main results

* `QuantisationTheory.BVBFV.Union.isUnionSpace_disjointUnion`
* `QuantisationTheory.BVBFV.Union.isProductState_productState`
* `QuantisationTheory.BVBFV.Union.isNormalisedState_productState`
-/

open Module
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV.DisjointUnion

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {P₁ P₂ : PolarisedManifold n} {W₁ : ResidualSpace P₁} {W₂ : ResidualSpace P₂}

variable (W₁ W₂) in
/-- The residual fields of a disjoint union are made along the gluing with empty seam. -/
theorem disjointUnion_eq_unionSpace :
    W₁.disjointUnion W₂ = unionSpace (unionGluing P₁ P₂) W₁ W₂ := by
  unfold ResidualSpace.disjointUnion unionSpace
  congr 1
  · exact sumChi_eq W₁ W₂
  · exact sumChiDual_eq W₁ W₂
  · exact (unionPairForm_unionGluing W₁.propagator W₂.propagator).symm

variable (W₁ W₂) in
/-- **The residual fields of a disjoint union** are the direct sum of those of the two parts. -/
theorem isUnionSpace_disjointUnion :
    IsUnionSpace (unionGluing P₁ P₂) W₁ W₂ (W₁.disjointUnion W₂)
      (Equiv.refl (W₁.Res ⊕ W₂.Res)) := by
  have key : ∀ W : ResidualSpace (P₁.disjointUnion P₂), W = unionSpace (unionGluing P₁ P₂) W₁ W₂ →
      ∀ res : W.Res ≃ W₁.Res ⊕ W₂.Res, HEq res (Equiv.refl (W₁.Res ⊕ W₂.Res)) →
        IsUnionSpace (unionGluing P₁ P₂) W₁ W₂ W res := by
    rintro _ rfl _ h
    cases h
    exact isUnionSpace_unionSpace _ W₁ W₂
  exact key _ (disjointUnion_eq_unionSpace W₁ W₂) _ HEq.rfl

variable {ι : Type}
  {ψ₁ : List (compositeSpace n P₁.N ι W₁.Res P₁.aPart W₁.deg).Point → LaurentSeries ℂ}
  {ψ₂ : List (compositeSpace n P₂.N ι W₂.Res P₂.aPart W₂.deg).Point → LaurentSeries ℂ}

/-- **The product of two formal functionals** is that along the gluing with empty seam. -/
theorem isProductState_productState (h₁ : ψ₁ ∈ formalFunctions _ (LaurentSeries ℂ))
    (h₂ : ψ₂ ∈ formalFunctions _ (LaurentSeries ℂ)) :
    IsProductState (W := W₁.disjointUnion W₂) (unionGluing P₁ P₂) (Equiv.refl (W₁.Res ⊕ W₂.Res))
      ψ₁ ψ₂ (productState ψ₁ ψ₂) :=
  ⟨Sum.inl, Sum.inr, ContMDiff.inl, ContMDiff.inr, (preimage_inl_aPart P₁ P₂).symm,
    (preimage_inr_aPart P₁ P₂).symm, _, _, outer_inl P₁ P₂, outer_inr P₁ P₂,
    tensorState_restrictionMap _ _ _ _ _ _ _ _ _ _ h₁ h₂⟩

variable [Fintype ι] [DecidableEq ι] {V : ∀ P : PolarisedManifold n, Interaction n P.M ι}
  {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {Z : Set (LaurentSeries ℂ)}

/-- A normalised state is a formal functional. -/
theorem normalisedState_mem {P : PolarisedManifold n} {V : Interaction n P.M ι}
    {W : ResidualSpace P}
    {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (h : IsNormalisedState V W ψ) : ψ ∈ formalFunctions _ (LaurentSeries ℂ) := by
  obtain ⟨κ, f, -, hf, rfl⟩ := h
  exact Submodule.smul_mem _ κ (valueAtOne_mem (state_mem_formalFunctionals V W) hf)

/-- **The product of two states is a state of the disjoint union**, if the torsion of the union
exists in all bases. -/
theorem isNormalisedState_productState (h : IsBFOrSplitChernSimons V S Z)
    (htorsion : ∀ (k : ℕ → ℕ)
      (h : ∀ p, Basis (Fin (k p)) ℝ ((P₁.disjointUnion P₂).cohomologyA p)),
        ∃ t, IsRelativeTorsion (P₁.disjointUnion P₂) h t)
    (h₁ : IsNormalisedState (V P₁) W₁ ψ₁) (h₂ : IsNormalisedState (V P₂) W₂ ψ₂) :
    IsNormalisedState (V (P₁.disjointUnion P₂)) (W₁.disjointUnion W₂) (productState ψ₁ ψ₂) := by
  obtain ⟨ψ, hψ, hstate⟩ := exists_isProductState_isNormalisedState
    (isUnionSpace_disjointUnion W₁ W₂) h htorsion h₁ h₂
  rwa [show productState ψ₁ ψ₂ = ψ from (tensorState_restrictionMap _ _ _ _ _ _ _ _ _ _
    (normalisedState_mem h₁) (normalisedState_mem h₂)).trans
      (ProductValue.isProductState_eq hψ (outer_inl P₁ P₂) (outer_inr P₁ P₂)).symm]

end QuantisationTheory.BVBFV.Union
