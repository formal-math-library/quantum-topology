import Canon.AlgebraicGeometry.FarguesFontaine.VectorBundle
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section

open TensorProduct
open scoped Isocrystal

namespace FarguesFontaine.WideningLineBundle

/-- The residue field `𝔽₂` is not algebraically closed (it is finite), so it is not `F̄p`: the
standing assumption of the source on the residue field fails for it.
See more: caraiani-scholze-generic-part, Definition 3.2.5, pdf p. 27.
Catalogue: nt-con-fargues-fontaine-curve-line-bundle-o-1. -/
theorem zmod_two_not_isAlgClosed : ¬ IsAlgClosed (ZMod 2) :=
  fun _ => not_finite (ZMod 2)

/-- At the point `(R, σ_R) = (L, σ)`, `L = K(2, 𝔽₂)`, `σ_R` extends `σ` (the hypothesis `hσ`).
See more: caraiani-scholze-generic-part, Definition 3.2.5, pdf p. 27.
Catalogue: nt-con-fargues-fontaine-curve-line-bundle-o-1. -/
theorem frobenius_extends (a : K(2, ZMod 2)) :
    WittVector.FractionRing.frobenius 2 (ZMod 2) (algebraMap K(2, ZMod 2) K(2, ZMod 2) a) =
      algebraMap K(2, ZMod 2) K(2, ZMod 2) (φ(2, ZMod 2) a) :=
  rfl

/-- The basis vector `1 ∈ L` of the isocrystal `(L, 2⁻¹σ)` that `O(1)` is built on.
See more: caraiani-scholze-generic-part, Definition 3.2.5, pdf p. 27.
Catalogue: nt-con-fargues-fontaine-curve-line-bundle-o-1. -/
def degreeOneBasis : WittVector.StandardOneDimIsocrystal 2 (ZMod 2) (-1) := (1 : K(2, ZMod 2))

/-- `O(1)` over `k = 𝔽₂` at the point `(L, σ)`: the declaration of the module at a residue field
that the source excludes.
See more: caraiani-scholze-generic-part, Definition 3.2.5, pdf p. 27.
Catalogue: nt-con-fargues-fontaine-curve-line-bundle-o-1. -/
def lineBundleOverFTwo : PhiModule (WittVector.FractionRing.frobenius 2 (ZMod 2))
    (K(2, ZMod 2) ⊗[K(2, ZMod 2)] WittVector.StandardOneDimIsocrystal 2 (ZMod 2) (-1)) :=
  lineBundle (WittVector.FractionRing.frobenius 2 (ZMod 2)) frobenius_extends 1

/-- At `k = 𝔽₂`, the Frobenius of `O(1)` sends `1 ⊗ e` to `1 ⊗ 2⁻¹e`.
See more: caraiani-scholze-generic-part, Definition 3.2.5, pdf p. 27.
Catalogue: nt-con-fargues-fontaine-curve-line-bundle-o-1. -/
theorem lineBundleOverFTwo_frob_one_tmul :
    lineBundleOverFTwo.frob ((1 : K(2, ZMod 2)) ⊗ₜ degreeOneBasis) =
      (1 : K(2, ZMod 2)) ⊗ₜ ((2 : K(2, ZMod 2)) ^ (-1 : ℤ) • degreeOneBasis) := by
  change isocrystalFrobenius (WittVector.FractionRing.frobenius 2 (ZMod 2)) frobenius_extends _
    _ = _
  rw [isocrystalFrobenius_tmul, map_one]
  congr 1
  change (2 : K(2, ZMod 2)) ^ (-1 : ℤ) • φ(2, ZMod 2) (1 : K(2, ZMod 2)) = _
  rw [map_one]
  rfl

/-- At `k = 𝔽₂`, point `(L, σ)`, the Frobenius of `O(1)` is not the identity: it moves `1 ⊗ e` (its
value there
is `1 ⊗ 2⁻¹e`).
See more: caraiani-scholze-generic-part, Definition 3.2.5, pdf p. 27.
Catalogue: nt-con-fargues-fontaine-curve-line-bundle-o-1. -/
theorem lineBundleOverFTwo_frob_ne :
    lineBundleOverFTwo.frob ((1 : K(2, ZMod 2)) ⊗ₜ degreeOneBasis) ≠
      (1 : K(2, ZMod 2)) ⊗ₜ degreeOneBasis := by
  rw [lineBundleOverFTwo_frob_one_tmul]
  intro h
  have h' := congrArg
    (TensorProduct.lid K(2, ZMod 2) (WittVector.StandardOneDimIsocrystal 2 (ZMod 2) (-1))) h
  rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul, one_smul] at h'
  change (2 : K(2, ZMod 2)) ^ (-1 : ℤ) * 1 = 1 at h'
  rw [mul_one, zpow_neg_one, inv_eq_one] at h'
  have h2 : (1 : K(2, ZMod 2)) + 1 = 1 + 0 := by
    rw [one_add_one_eq_two, add_zero, h']
  exact one_ne_zero (add_left_cancel h2)

/-- The residue field of the print: `O(1)` over an algebraic closure of `𝔽₂`, at the point
`(L, σ)`, `L = K(2, 𝔽̄₂)`. This gives back the print's residue field `F̄p`; the print's ring
`O(Y_(0,∞))` is not in the library.
See more: caraiani-scholze-generic-part, Definition 3.2.5, pdf p. 27.
Catalogue: nt-con-fargues-fontaine-curve-line-bundle-o-1. -/
def lineBundleOverClosure :
    PhiModule (WittVector.FractionRing.frobenius 2 (AlgebraicClosure (ZMod 2)))
      (K(2, AlgebraicClosure (ZMod 2)) ⊗[K(2, AlgebraicClosure (ZMod 2))]
        WittVector.StandardOneDimIsocrystal 2 (AlgebraicClosure (ZMod 2)) (-1)) :=
  lineBundle (WittVector.FractionRing.frobenius 2 (AlgebraicClosure (ZMod 2))) (fun _ => rfl) 1

/-- The residue field of `lineBundleOverClosure` is algebraically closed, as the print's `F̄p` is.
See more: caraiani-scholze-generic-part, Definition 3.2.5, pdf p. 27.
Catalogue: nt-con-fargues-fontaine-curve-line-bundle-o-1. -/
theorem closure_isAlgClosed : IsAlgClosed (AlgebraicClosure (ZMod 2)) :=
  inferInstance

end FarguesFontaine.WideningLineBundle
