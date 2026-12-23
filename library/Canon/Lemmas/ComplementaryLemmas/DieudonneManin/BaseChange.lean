/-
The slope decomposition of an isocrystal over a perfect field, in its scalar extension.
-/
import Canon.Lemmas.ComplementaryLemmas.DieudonneManin.PerfectField
import Canon.NumberTheory.PAdicHodge.Isocrystal

/-!
# The slope decomposition in the scalar extension

For a finite-dimensional isocrystal `D` over a perfect field `k` the vectors `d` for which `1 ⊗ d`
lies in the part of slope `α` of the scalar extension to an algebraic closure of `k` span that part,
and `D` is the direct sum of these spaces.

## Main results

* `ComplementaryLemmas.span_slope_baseChange`: the part of slope `α` descends to `D`.
* `ComplementaryLemmas.isInternal_slope_baseChange`: the slope decomposition of `D`.
-/

set_option backward.isDefEq.respectTransparency.types false

open Module WittVector
open scoped Isocrystal TensorProduct

noncomputable section

namespace ComplementaryLemmas

attribute [local instance] FractionRing.algebraAlgebraicClosure

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  (D : Type*) [AddCommGroup D] [WittVector.Isocrystal p k D]

/-- The map `d ↦ 1 ⊗ d` of an isocrystal to its scalar extension. -/
def toBaseChange : D →ₛₗ[algebraMap K(p, k) K(p, AlgebraicClosure k)]
    WittVector.Isocrystal.BaseChange p k D where
  toFun d := show K(p, AlgebraicClosure k) ⊗[K(p, k)] D from 1 ⊗ₜ d
  map_add' x y := TensorProduct.tmul_add 1 x y
  map_smul' c x := by
    have h : (1 : K(p, AlgebraicClosure k)) ⊗ₜ[K(p, k)] (c • x) =
        algebraMap K(p, k) K(p, AlgebraicClosure k) c • (1 ⊗ₜ x) := by
      rw [TensorProduct.tmul_smul, algebraMap_smul]
    exact h

/-- The map to the scalar extension respects the Frobenius. -/
theorem toBaseChange_frobenius (d : D) :
    toBaseChange D (Isocrystal.frobenius p k (V := D) d) =
      Isocrystal.frobenius p (AlgebraicClosure k) (V := WittVector.Isocrystal.BaseChange p k D)
        (toBaseChange D d) := by
  have h : φ(p, AlgebraicClosure k) 1 ⊗ₜ[K(p, k)] Isocrystal.frobenius p k (V := D) d =
      1 ⊗ₜ Isocrystal.frobenius p k (V := D) d := by rw [map_one]
  exact h.symm

omit [PerfectRing k p] in
variable (p k) in
/-- The scalar extension on Witt vectors. -/
theorem algebraMap_algebraMap (w : WittVector p k) :
    algebraMap K(p, k) K(p, AlgebraicClosure k) (algebraMap _ _ w) =
      algebraMap (WittVector p (AlgebraicClosure k)) _
        (WittVector.map (algebraMap k (AlgebraicClosure k)) w) :=
  IsLocalization.map_eq (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (WittVector.map_injective (p := p) _ (algebraMap k (AlgebraicClosure k)).injective)) w

variable [FiniteDimensional K(p, k) D]

/-- The vectors `d` of an isocrystal over a perfect field for which `1 ⊗ d` lies in the part of
slope `α` of the scalar extension span that part. -/
theorem span_slope_baseChange (α : ℚ) {S : Submodule K(p, k) D} (hS : ∀ d, d ∈ S ↔
      toBaseChange D d ∈ Submodule.span K(p, AlgebraicClosure k)
        {x : WittVector.Isocrystal.BaseChange p k D |
          (⇑(Isocrystal.frobenius p (AlgebraicClosure k)
            (V := WittVector.Isocrystal.BaseChange p k D)))^[α.den] x =
              (p : K(p, AlgebraicClosure k)) ^ α.num • x}) :
    Submodule.span K(p, AlgebraicClosure k) (toBaseChange D '' S) =
      Submodule.span K(p, AlgebraicClosure k)
        {x : WittVector.Isocrystal.BaseChange p k D |
          (⇑(Isocrystal.frobenius p (AlgebraicClosure k)
            (V := WittVector.Isocrystal.BaseChange p k D)))^[α.den] x =
              (p : K(p, AlgebraicClosure k)) ^ α.num • x} :=
  span_image_slope_eq (algebraMap_algebraMap p k) (toBaseChange_frobenius D)
    (b := finBasis K(p, k) D)
    (b' := Algebra.TensorProduct.basis K(p, AlgebraicClosure k) (finBasis K(p, k) D))
    (fun i => (Algebra.TensorProduct.basis_apply _ i).symm) α hS

/-- A finite-dimensional isocrystal `D` over a perfect field is the direct sum, over the rational
numbers `α`, of the spaces of the vectors `d` for which `1 ⊗ d` lies in the part of slope `α` of the
scalar extension. -/
theorem isInternal_slope_baseChange {S : ℚ → Submodule K(p, k) D} (hS : ∀ α d, d ∈ S α ↔
      toBaseChange D d ∈ Submodule.span K(p, AlgebraicClosure k)
        {x : WittVector.Isocrystal.BaseChange p k D |
          (⇑(Isocrystal.frobenius p (AlgebraicClosure k)
            (V := WittVector.Isocrystal.BaseChange p k D)))^[α.den] x =
              (p : K(p, AlgebraicClosure k)) ^ α.num • x}) :
    DirectSum.IsInternal S :=
  isInternal_slope_of_perfect (algebraMap_algebraMap p k) (toBaseChange_frobenius D)
    (b := finBasis K(p, k) D)
    (b' := Algebra.TensorProduct.basis K(p, AlgebraicClosure k) (finBasis K(p, k) D))
    (fun i => (Algebra.TensorProduct.basis_apply _ i).symm) hS

end ComplementaryLemmas
