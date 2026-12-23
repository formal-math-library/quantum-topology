import Canon.AlgebraicGeometry.FarguesFontaine.VectorBundle
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section

open TensorProduct
open scoped Isocrystal

namespace FarguesFontaine.WideningIsocrystalFunctor

/-- The residue field `𝔽₂` is not algebraically closed (it is finite), so it is not `F̄p`: the
standing assumption of the source on the residue field fails for it.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 27.
Catalogue: nt-con-the-functor-v-e-v. -/
theorem zmod_two_not_isAlgClosed : ¬ IsAlgClosed (ZMod 2) :=
  fun _ => not_finite (ZMod 2)

/-- The isocrystal `(L, 2σ)` of slope `1` over `k = 𝔽₂`, `L = K(2, 𝔽₂)`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 27.
Catalogue: nt-con-the-functor-v-e-v. -/
abbrev slopeOne : Type := WittVector.StandardOneDimIsocrystal 2 (ZMod 2) 1

/-- `(L, 2σ)` is finite-dimensional over `L`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 27.
Catalogue: nt-con-the-functor-v-e-v. -/
instance slopeOne_finiteDimensional : FiniteDimensional K(2, ZMod 2) slopeOne :=
  inferInstanceAs (FiniteDimensional K(2, ZMod 2) K(2, ZMod 2))

/-- The basis vector `1 ∈ L` of `(L, 2σ)`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 27.
Catalogue: nt-con-the-functor-v-e-v. -/
def slopeOneBasis : slopeOne := (1 : K(2, ZMod 2))

/-- At the point `(R, σ_R) = (L, σ)`, `L = K(2, 𝔽₂)`, `σ_R` extends `σ` (the hypothesis `hσ`).
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 27.
Catalogue: nt-con-the-functor-v-e-v. -/
theorem frobenius_extends (a : K(2, ZMod 2)) :
    WittVector.FractionRing.frobenius 2 (ZMod 2) (algebraMap K(2, ZMod 2) K(2, ZMod 2) a) =
      algebraMap K(2, ZMod 2) K(2, ZMod 2) (φ(2, ZMod 2) a) :=
  rfl

/-- `E(V)` over `k = 𝔽₂` at the point `(L, σ)`, `V = (L, 2σ)`: the declaration of the module
at a residue field that the source excludes.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 27.
Catalogue: nt-con-the-functor-v-e-v. -/
def pointOverFTwo : PhiModule (WittVector.FractionRing.frobenius 2 (ZMod 2))
    (K(2, ZMod 2) ⊗[K(2, ZMod 2)] slopeOne) :=
  ofIsocrystal (WittVector.FractionRing.frobenius 2 (ZMod 2)) frobenius_extends slopeOne

/-- At `k = 𝔽₂`, the Frobenius `σ_R ⊗ Φ_V` of `E(L, 2σ)` sends `1 ⊗ e` to `1 ⊗ 2e`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 27.
Catalogue: nt-con-the-functor-v-e-v. -/
theorem isocrystalFrobenius_one_tmul_basis :
    isocrystalFrobenius (WittVector.FractionRing.frobenius 2 (ZMod 2)) frobenius_extends slopeOne
        ((1 : K(2, ZMod 2)) ⊗ₜ slopeOneBasis) =
      (1 : K(2, ZMod 2)) ⊗ₜ ((2 : K(2, ZMod 2)) • slopeOneBasis) := by
  rw [isocrystalFrobenius_tmul, map_one]
  congr 1
  change (2 : K(2, ZMod 2)) ^ (1 : ℤ) • φ(2, ZMod 2) (1 : K(2, ZMod 2)) = _
  rw [map_one, zpow_one]
  rfl

/-- At `k = 𝔽₂`, the Frobenius of the `φ`-module `E(L, 2σ)` is not the identity: it moves
`1 ⊗ e` (its value there is `1 ⊗ 2e`).
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 27.
Catalogue: nt-con-the-functor-v-e-v. -/
theorem pointOverFTwo_frob_ne :
    pointOverFTwo.frob ((1 : K(2, ZMod 2)) ⊗ₜ slopeOneBasis) ≠
      (1 : K(2, ZMod 2)) ⊗ₜ slopeOneBasis := by
  change isocrystalFrobenius (WittVector.FractionRing.frobenius 2 (ZMod 2)) frobenius_extends
    slopeOne _ ≠ _
  rw [isocrystalFrobenius_one_tmul_basis]
  intro h
  have h' := congrArg (TensorProduct.lid K(2, ZMod 2) slopeOne) h
  rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul, one_smul] at h'
  change (2 : K(2, ZMod 2)) * 1 = 1 at h'
  have h2 : (1 : K(2, ZMod 2)) + 1 = 1 + 0 := by
    rw [one_add_one_eq_two, add_zero, ← h', mul_one]
  exact one_ne_zero (add_left_cancel h2)

/-- The residue field of the print: `E(L, 2σ)` over an algebraic closure of `𝔽₂`, at the point
`(L, σ)`, `L = K(2, 𝔽̄₂)`. This gives back the print's residue field `F̄p`; the print's ring
`O(Y_(0,∞))` is not in the library.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 27.
Catalogue: nt-con-the-functor-v-e-v. -/
def pointOverClosure :
    PhiModule (WittVector.FractionRing.frobenius 2 (AlgebraicClosure (ZMod 2)))
      (K(2, AlgebraicClosure (ZMod 2)) ⊗[K(2, AlgebraicClosure (ZMod 2))]
        WittVector.StandardOneDimIsocrystal 2 (AlgebraicClosure (ZMod 2)) 1) :=
  letI : FiniteDimensional K(2, AlgebraicClosure (ZMod 2))
      (WittVector.StandardOneDimIsocrystal 2 (AlgebraicClosure (ZMod 2)) 1) :=
    inferInstanceAs (FiniteDimensional K(2, AlgebraicClosure (ZMod 2))
      K(2, AlgebraicClosure (ZMod 2)))
  ofIsocrystal (WittVector.FractionRing.frobenius 2 (AlgebraicClosure (ZMod 2))) (fun _ => rfl) _

/-- The residue field of `pointOverClosure` is algebraically closed, as the print's `F̄p` is.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 27.
Catalogue: nt-con-the-functor-v-e-v. -/
theorem closure_isAlgClosed : IsAlgClosed (AlgebraicClosure (ZMod 2)) :=
  inferInstance

end FarguesFontaine.WideningIsocrystalFunctor
