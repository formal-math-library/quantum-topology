import Canon.Lemmas.LanglandsStatement.PerverseCrystal.LocalCohomology.Koszul
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The coordinates of affine space

The coordinates of affine space, as functions on a commutative dg algebra, form a regular sequence
that does not generate the unit ideal. So their Koszul algebra resolves the functions on the origin.

## Main results

* `ComplementaryLemmas.LocalCohomology.mem_span_coordinates`: the regular sequence.
* `ComplementaryLemmas.LocalCohomology.isHomologyQuotient_coordinates`: the resolution.
-/

universe u

open CategoryTheory CommDGAlgCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.LocalCohomology

variable (k : Type u) [Field k] (m : ℕ)

/-- The coordinates of affine space. -/
def coordinates : Fin m → zeroCycles (polynomialDGAlgebra k m).1 :=
  fun i => ⟨MvPolynomial.X i, mem_degreeZeroDeg_zero _, rfl⟩

variable {k m}

/-- The coordinates of affine space form a regular sequence. -/
theorem mem_span_coordinates (j : Fin m) (x : (polynomialDGAlgebra k m).1.zeroHomology)
    (h : (polynomialDGAlgebra k m).1.toZeroHomology (coordinates k m j) * x ∈
      Ideal.span (((polynomialDGAlgebra k m).1.toZeroHomology ∘ coordinates k m) '' Set.Iio j)) :
    x ∈ Ideal.span
      (((polynomialDGAlgebra k m).1.toZeroHomology ∘ coordinates k m) '' Set.Iio j) := by
  let e := zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin m) k)
  have he (i : Fin m) : e ((polynomialDGAlgebra k m).1.toZeroHomology (coordinates k m i)) =
    MvPolynomial.X i := rfl
  have key (y) : y ∈ Ideal.span
      (((polynomialDGAlgebra k m).1.toZeroHomology ∘ coordinates k m) '' Set.Iio j) ↔
      e y ∈ Ideal.span ((MvPolynomial.X : Fin m → MvPolynomial (Fin m) k) '' Set.Iio j) := by
    rw [← Ideal.comap_map_of_bijective e e.bijective (I := Ideal.span _), Ideal.mem_comap,
      Ideal.map_span, Set.image_image]
    rfl
  rw [key, map_mul, he, MvPolynomial.mem_ideal_span_X_image] at h
  rw [key, MvPolynomial.mem_ideal_span_X_image]
  intro a ha
  obtain ⟨i, hi, hne⟩ := h (Finsupp.single j 1 + a) (by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul]
    exact MvPolynomial.mem_support_iff.1 ha)
  refine ⟨i, hi, ?_⟩
  rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne' (ne_of_gt hi), zero_add] at hne

/-- The coordinates of affine space do not generate the unit ideal. -/
theorem span_coordinates_ne_top : Ideal.span (Set.range fun i =>
    (polynomialDGAlgebra k m).1.toZeroHomology (coordinates k m i)) ≠ ⊤ := fun h => by
  let e := (MvPolynomial.aeval (0 : Fin m → k)).comp
    (zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin m) k)).toAlgHom
  have h₁ : Ideal.span (Set.range fun i =>
      (polynomialDGAlgebra k m).1.toZeroHomology (coordinates k m i)) ≤ RingHom.ker e :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i => MvPolynomial.aeval_X _ i)
  exact one_ne_zero ((map_one e).symm.trans (h₁ (h ▸ Submodule.mem_top)))

/-- The Koszul algebra of the coordinates is a resolution of the functions on the origin. -/
theorem isHomologyQuotient_coordinates [CharZero k] :
    IsHomologyQuotient (koszulIncl (coordinates k m)) (Ideal.span (Set.range (coordinates k m))) :=
  isHomologyQuotient_koszulIncl
    (fun _ hq => subsingleton_homologyModule_ofAlgebra k _ hq) _ mem_span_coordinates

/-- The coordinates are nilpotent on the origin. -/
theorem isNilpotent_coordinates [CharZero k] (i : Fin m) :
    IsNilpotent ((koszulAlgebra (coordinates k m)).toZeroHomology
      (zeroCyclesMap (koszulIncl (coordinates k m)) (coordinates k m i))) := by
  obtain ⟨e, he, hde⟩ := exists_koszulGen (coordinates k m) i
  exact ⟨1, (pow_one _).trans (Ideal.Quotient.eq_zero_iff_mem.2 ⟨e, he, hde⟩)⟩

end ComplementaryLemmas.LocalCohomology
