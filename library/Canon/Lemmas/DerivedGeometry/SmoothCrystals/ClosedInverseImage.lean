import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CharacteristicPrimes
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular
import Canon.Lemmas.RingTheory.SmoothReduced

/-!
# Inverse images on the zeros of a function

The inverse image of a module over the differential operators on the zeros of a function is the
quotient of the module by the multiples of this function. Coordinates are regular.

## Main results

* `DerivedGeometry.SmoothCrystals.inverseImageUnit_eq_zero_iff`
* `DerivedGeometry.CoordinateSystem.eq_zero_of_coord_mul`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry

namespace CoordinateSystem

variable {k R ι : Type*} [Field k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  (c : CoordinateSystem k R ι) (i : ι)

/-- Coordinates are regular. -/
theorem eq_zero_of_coord_mul {r : R} (hr : c.coord i * r = 0) : r = 0 := by
  classical
  have : IsReduced R := Algebra.Smooth.isReduced_of_field k
  have h := congrArg (c.deriv i) hr
  rw [Derivation.leibniz, c.deriv_coord, if_pos rfl, smul_eq_mul, smul_eq_mul, mul_one,
    map_zero] at h
  refine eq_zero_of_pow_eq_zero (n := 2) ?_
  linear_combination r * h - c.deriv i r * hr

end CoordinateSystem

namespace SmoothCrystals

attribute [local instance] functionsModule

variable {k R S : Type u} [Field k] [CommRing R] [CommRing S] [Algebra k R]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Algebra.Smooth k R]
  (M : ModuleCat.{u} (differentialOperators k R))

/-- Along a surjection a module maps onto its inverse image. -/
theorem inverseImageUnit_surjective (h : Function.Surjective (algebraMap R S)) :
    Function.Surjective (inverseImageUnit S M) :=
  TensorProduct.mk_surjective R M S h

/-- **The inverse image on the zeros of a function** is the quotient by its multiples. -/
theorem inverseImageUnit_eq_zero_iff (h : Function.Surjective (algebraMap R S)) {t : R}
    (ht : RingHom.ker (algebraMap R S) = Ideal.span {t}) (x : M) : inverseImageUnit S M x = 0 ↔
      ∃ y : M, (mulOperator t : differentialOperators k R) • y = x := by
  refine (Algebra.one_tmul_eq_zero_iff_of_surjective h x).trans ?_
  rw [ht, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, trivial, hy⟩⟩

end SmoothCrystals

end DerivedGeometry

end
