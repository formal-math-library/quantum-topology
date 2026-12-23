import Canon.Algebra.Homology.CochainComplex
import Mathlib.Algebra.Homology.Embedding.Extend

open CategoryTheory

universe u

namespace CochainComplex

/-- The `ℤ`-graded chain complex of abelian groups with `ℤ` in every degree, the
differential `X_1 → X_0` multiplication by `2`, and every other differential zero. -/
noncomputable def sanityTwoMul : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d i j := if i = 1 ∧ j = 0 then ModuleCat.ofHom ((2 : ℤ) • LinearMap.id) else 0
  shape i j h := by
    simp only [ComplexShape.down_Rel] at h
    rw [if_neg (by omega)]
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.down_Rel] at hij hjk
    by_cases h : i = 1 ∧ j = 0
    · rw [if_neg (show ¬(j = 1 ∧ k = 0) by omega), Limits.comp_zero]
    · rw [if_neg h, Limits.zero_comp]

/-- The dual `Hom(X, ℤ)` of `X = (ℤ →[2] ℤ)` is a cochain complex whose differential raises
degree: `d^0 : Hom(X_0, ℤ) → Hom(X_1, ℤ)` sends the identity to multiplication by `2`
(`φ ↦ φ ∘ d`, May's sign `(-1)^0 = 1`), and the component `1 → 0` vanishes. -/
theorem dual_sanityTwoMul_d :
    (show ℤ →ₗ[ℤ] ℤ from ((ChainComplex.dualCochainComplex sanityTwoMul).d 0 1).hom
        (show ℤ →ₗ[ℤ] ℤ from LinearMap.id)) 1 = 2 ∧
      (ChainComplex.dualCochainComplex sanityTwoMul).d 1 0 = 0 :=
  ⟨rfl, HomologicalComplex.shape _ 1 0 (by simp only [ComplexShape.up_Rel]; omega)⟩

/-- Degenerate case: the sources' convention `Y^i = 0` for `i < 0` is the `ℕ`-indexed notion,
extended by zero along `ComplexShape.embeddingUpNat`; the extension vanishes in degree `-1`.

See more: May, *A Concise Course*, §12.1, p. 91.
Catalogue: ht-def-cochain-complex-sanity-2. -/
theorem isZero_extend_embeddingUpNat_X_neg_one {R : Type u} [CommRing R]
    (Y : CochainComplex (ModuleCat.{u} R) ℕ) :
    Limits.IsZero ((Y.extend ComplexShape.embeddingUpNat).X (-1)) :=
  Y.isZero_extend_X _ _ (fun i h => by
    simp only [ComplexShape.embeddingUpNat_f] at h
    omega)

end CochainComplex
