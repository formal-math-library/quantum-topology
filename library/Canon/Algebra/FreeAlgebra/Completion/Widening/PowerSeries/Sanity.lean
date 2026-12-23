import Canon.Algebra.FreeAlgebra.Completion.Widening.PowerSeries

noncomputable section

namespace FreeAlgebra.PowerSeriesSanity

/-- A generator lies in the span of the generators. -/
theorem ι_mem_span (R : Type*) [CommRing R] {X : Type*} (x : X) :
    FreeAlgebra.ι R x ∈ Submodule.span R (Set.range (FreeAlgebra.ι R)) :=
  Submodule.subset_span ⟨x, rfl⟩

/-- The truncated geometric series `(∑_{d<n} x^d mod J^n)ₙ` is a compatible family. -/
theorem geom_mem_completion (R : Type*) [CommRing R] (X : Type*) (x : X) :
    (fun n => Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal R X ^ n)
      (∑ d ∈ Finset.range n, FreeAlgebra.ι R x ^ d)) ∈ FreeAlgebra.completion R X := by
  refine (FreeAlgebra.mem_completion R X).2 fun n => ?_
  have hx : FreeAlgebra.ι R x ∈ FreeAlgebra.augmentationIdeal R X := by
    rw [RingHom.mem_ker]; exact FreeAlgebra.lift_ι_apply _ _
  rw [Ideal.Quotient.factor_mk, Finset.sum_range_succ, map_add,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hx n), add_zero]

/-- The degree-`2` component of `x y + x` is `x y`. -/
theorem homogeneousComponent_two (R : Type*) [CommRing R] (X : Type*) (x y : X) :
    FreeAlgebra.homogeneousComponent R X 2 (FreeAlgebra.ι R x * FreeAlgebra.ι R y +
      FreeAlgebra.ι R x) = FreeAlgebra.ι R x * FreeAlgebra.ι R y := by
  have h2 : FreeAlgebra.ι R x * FreeAlgebra.ι R y ∈
      Submodule.span R (Set.range (FreeAlgebra.ι R)) ^ 2 := by
    rw [pow_two]
    exact Submodule.mul_mem_mul (FreeAlgebra.PowerSeriesSanity.ι_mem_span R x)
      (FreeAlgebra.PowerSeriesSanity.ι_mem_span R y)
  have h1 : FreeAlgebra.ι R x ∈ Submodule.span R (Set.range (FreeAlgebra.ι R)) ^ 1 := by
    rw [pow_one]; exact FreeAlgebra.PowerSeriesSanity.ι_mem_span R x
  rw [map_add, FreeAlgebra.homogeneousComponent_of_mem_pow h2,
    FreeAlgebra.homogeneousComponent_of_mem_pow h1, if_pos rfl, if_neg (by omega), add_zero]

/-- `x y ↦ x y t²`, a polynomial of degree `2`. -/
theorem toPolynomial_ι_mul_ι (R : Type*) [CommRing R] (X : Type*) (x y : X) :
    FreeAlgebra.toPolynomial R X (FreeAlgebra.ι R x * FreeAlgebra.ι R y) =
      Polynomial.monomial 2 (FreeAlgebra.ι R x * FreeAlgebra.ι R y) := by
  rw [map_mul, FreeAlgebra.toPolynomial, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
    Polynomial.monomial_mul_monomial]

/-- Agreement: on the family `(p mod J^n)ₙ` of a polynomial the series is `∑ₖ pₖ tᵏ`. -/
theorem completionSeries_mk (R : Type*) [CommRing R] (X : Type*) (p : FreeAlgebra R X) :
    FreeAlgebra.completionSeries R X
      ⟨fun n => Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal R X ^ n) p,
        (FreeAlgebra.mem_completion R X).2 fun _ => Ideal.Quotient.factor_mk _ _⟩ =
      (FreeAlgebra.toCompletion R X p : PowerSeries (FreeAlgebra R X)) :=
  PowerSeries.ext fun k => FreeAlgebra.coeff_completionSeries _ (Nat.lt_succ_self k) rfl

/-- Agreement: the algebra map sends `(p mod J^n)ₙ` to `toCompletion R X p`. -/
theorem completionToPowerSeriesCompletion_mk (R : Type*) [CommRing R] (X : Type*)
    (p : FreeAlgebra R X) :
    FreeAlgebra.completionToPowerSeriesCompletion R X
      ⟨fun n => Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal R X ^ n) p,
        (FreeAlgebra.mem_completion R X).2 fun _ => Ideal.Quotient.factor_mk _ _⟩ =
      FreeAlgebra.toCompletion R X p :=
  Subtype.ext (FreeAlgebra.PowerSeriesSanity.completionSeries_mk R X p)

/-- Agreement (the compatibility): the isomorphism sends the family `(p mod J^n)ₙ` of a
polynomial `p` to its image `∑ₖ pₖ tᵏ` under `toCompletion`. -/
theorem completionEquivPowerSeriesCompletion_mk (R : Type*) [CommRing R] (X : Type*)
    (p : FreeAlgebra R X) :
    FreeAlgebra.completionEquivPowerSeriesCompletion R X
      ⟨fun n => Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal R X ^ n) p,
        (FreeAlgebra.mem_completion R X).2 fun _ => Ideal.Quotient.factor_mk _ _⟩ =
      FreeAlgebra.toCompletion R X p :=
  FreeAlgebra.PowerSeriesSanity.completionToPowerSeriesCompletion_mk R X p

/-- The family `(∑_{d<n} x^d mod J^n)ₙ` (the inverse of `1 - x`, not a polynomial) goes
to the geometric series `∑_d x^d t^d`. -/
theorem completionEquivPowerSeriesCompletion_geom (R : Type*) [CommRing R] (X : Type*) (x : X) :
    (FreeAlgebra.completionEquivPowerSeriesCompletion R X
      ⟨fun n => Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal R X ^ n)
        (∑ d ∈ Finset.range n, FreeAlgebra.ι R x ^ d),
        FreeAlgebra.PowerSeriesSanity.geom_mem_completion R X x⟩ :
        PowerSeries (FreeAlgebra R X)) = PowerSeries.mk fun d => FreeAlgebra.ι R x ^ d := by
  refine PowerSeries.ext fun k => ?_
  change PowerSeries.coeff k (FreeAlgebra.completionSeries R X _) = _
  have hd : ∀ d, FreeAlgebra.ι R x ^ d ∈ Submodule.span R (Set.range (FreeAlgebra.ι R)) ^ d :=
    fun d => Submodule.pow_mem_pow _ (FreeAlgebra.PowerSeriesSanity.ι_mem_span R x) d
  rw [FreeAlgebra.coeff_completionSeries _ (Nat.lt_succ_self k) rfl,
    ← FreeAlgebra.homogeneousComponent_apply, map_sum,
    Finset.sum_congr rfl fun d _ => FreeAlgebra.homogeneousComponent_of_mem_pow (hd d) k,
    Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.lt_succ_self k)), PowerSeries.coeff_mk]

/-- Probe: over `ℤ` on one generator `x`, the family `(x mod J^n)ₙ` goes to `+ x t`: the
degree-`1` coefficient is `x`, with the sign `+`. -/
theorem completionEquivPowerSeriesCompletion_ι_unit :
    (FreeAlgebra.completionEquivPowerSeriesCompletion ℤ Unit
      ⟨fun n => Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal ℤ Unit ^ n)
        (FreeAlgebra.ι ℤ ()),
        (FreeAlgebra.mem_completion ℤ Unit).2 fun _ => Ideal.Quotient.factor_mk _ _⟩ :
        PowerSeries (FreeAlgebra ℤ Unit)) = PowerSeries.monomial 1 (FreeAlgebra.ι ℤ ()) := by
  refine PowerSeries.ext fun k => ?_
  change PowerSeries.coeff k (FreeAlgebra.completionSeries ℤ Unit _) = _
  rw [FreeAlgebra.coeff_completionSeries _ (Nat.lt_succ_self k) rfl, FreeAlgebra.toCompletion_ι]

end FreeAlgebra.PowerSeriesSanity

end
