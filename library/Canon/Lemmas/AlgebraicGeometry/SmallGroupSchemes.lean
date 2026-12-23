/-
Small group schemes over a field: the square roots of unity and the multiplicative group.
-/
import Canon.Lemmas.AlgebraicGeometry.GeometricallyReducedExamples
import Canon.Lemmas.GroupScheme.MultiplicativeGroupField
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-!
# Small group schemes over a field

* `AlgebraicGeometry.SmallGroupSchemes.muTwo`: the square roots of unity `Spec k[ℤ/2]`, finite
  over `k`, and geometrically reduced where `2` is invertible.
* The multiplicative group is geometrically reduced and is not proper over `k`.
-/

universe u

open CategoryTheory TensorProduct
open scoped LaurentPolynomial

namespace AlgebraicGeometry.SmallGroupSchemes

variable (k : Type u) [Field k]

/-- The group algebra `k[ℤ/2]`, the coordinate ring of the square roots of unity. -/
abbrev muTwoRing : Type u := MonoidAlgebra k (Multiplicative (ZMod 2))

/-- The group scheme `μ₂ = Spec k[ℤ/2]` of square roots of unity. -/
noncomputable abbrev muTwo : Over (Spec (.of k)) :=
  (Spec (.of (muTwoRing k))).asOver (Spec (.of k))

/-- The square roots of unity are finite over the field. -/
theorem isFinite_muTwo : IsFinite (muTwo k).hom := by
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k (muTwoRing k))))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.2 inferInstance

/-- Where `2` is invertible the group algebra of `ℤ/2` has no nilpotents: a square zero element
`a + b g` has `a² + b² = 0` and `2 a b = 0`. -/
theorem isReduced_muTwoRing (h2 : (2 : k) ≠ 0) : _root_.IsReduced (muTwoRing k) := by
  refine (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun x hx => ?_
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hx' : x = MonoidAlgebra.single 1 (x.coeff 1) + MonoidAlgebra.single g (x.coeff g) := by
    apply MonoidAlgebra.coeff_injective
    refine Finsupp.ext fun m => ?_
    have hm : m = 1 ∨ m = g := by revert m; decide
    rcases hm with rfl | rfl <;>
      simp [show g ≠ 1 by decide, (show g ≠ 1 by decide).symm]
  have hgg : g * g = 1 := by decide
  rw [hx', sq, add_mul, mul_add, mul_add] at hx
  simp only [MonoidAlgebra.single_mul_single, mul_one, one_mul, hgg] at hx
  have h0 := congrArg (fun y : muTwoRing k => y.coeff 1) hx
  have h1 := congrArg (fun y : muTwoRing k => y.coeff g) hx
  simp [show g ≠ 1 by decide, (show g ≠ 1 by decide).symm] at h0 h1
  have hab : x.coeff 1 * x.coeff g = 0 := by
    refine (mul_eq_zero.1 (show (2 : k) * (x.coeff 1 * x.coeff g) = 0 from ?_)).resolve_left h2
    linear_combination h1
  rw [hx']
  rcases mul_eq_zero.1 hab with h | h
  · have hb : x.coeff g = 0 := by
      rw [h, mul_zero, zero_add] at h0
      exact mul_self_eq_zero.1 h0
    rw [h, hb, MonoidAlgebra.single_zero, MonoidAlgebra.single_zero, add_zero]
  · have ha : x.coeff 1 = 0 := by
      rw [h, mul_zero, add_zero] at h0
      exact mul_self_eq_zero.1 h0
    rw [h, ha, MonoidAlgebra.single_zero, MonoidAlgebra.single_zero, add_zero]

/-- Where `2` is invertible `μ₂` is geometrically reduced. -/
theorem geometricallyReduced_muTwo (h2 : (2 : k) ≠ 0) : GeometricallyReduced (muTwo k).hom := by
  change GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap k (muTwoRing k))))
  refine (FieldExamples.geometricallyReduced_Spec_map_iff _).2 fun K _ _ => ?_
  have h2' : (2 : K) ≠ 0 := by
    simpa [map_ofNat] using (map_ne_zero (algebraMap k K)).2 h2
  have := isReduced_muTwoRing K h2'
  let e := MonoidAlgebra.scalarTensorEquiv k K (M := Multiplicative (ZMod 2))
  exact isReduced_of_injective e.toRingEquiv e.injective

/-- The multiplicative group is geometrically reduced: Laurent polynomials over any extension
form a domain. -/
theorem geometricallyReduced_multiplicativeGroupOver :
    GeometricallyReduced (GroupScheme.multiplicativeGroupOver k).X.hom := by
  change GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
  refine (FieldExamples.geometricallyReduced_Spec_map_iff _).2 fun K _ _ => ?_
  exact isReduced_of_injective (AddMonoidAlgebra.scalarTensorEquiv k K (M := ℤ)).toRingEquiv
    (AddMonoidAlgebra.scalarTensorEquiv k K (M := ℤ)).injective

/-- The multiplicative group is not proper: an affine proper scheme over a field is finite. -/
theorem not_isProper_multiplicativeGroupOver :
    ¬ IsProper (GroupScheme.multiplicativeGroupOver k).X.hom := fun h =>
  GroupScheme.not_isFinite_multiplicativeGroupOver k <|
    IsFinite.iff_isProper_and_isAffineHom.2 ⟨h, inferInstanceAs
      (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))))⟩

end AlgebraicGeometry.SmallGroupSchemes
