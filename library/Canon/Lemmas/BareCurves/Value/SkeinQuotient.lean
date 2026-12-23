/-
The skein up to a power of the variable, as a rational vector space.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Completion

/-!
# The skein up to a power of `z`

## Main result

* `BareCurves.exists_addMonoidHom_orderSubgroup`: the quotient is a rational vector space.
-/

open SkeinCount

noncomputable section

namespace BareCurves

/-- The skein up to a power of `z` is a vector space over `ℚ`. -/
theorem exists_addMonoidHom_orderSubgroup (F : Set ℂ) (N : ℤ) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (π : CountSkein F →+ V),
      Function.Surjective π ∧ ∀ x, π x = 0 ↔ x ∈ orderSubgroup F N := by
  let : Module ℚ (CountSkein F) :=
    .compHom _ ((HahnSeries.C : _ →+* Scalars).comp LaurentPolynomial.C)
  let P : Submodule ℚ (CountSkein F) :=
    { orderSubgroup F N with
      smul_mem' := fun q y hy => by
        have h := smul_mem_orderSubgroup (M := 0) (r := HahnSeries.C (LaurentPolynomial.C q))
          (fun n hn => HahnSeries.coeff_single_of_ne hn.ne) hy
        rwa [zero_add] at h }
  exact ⟨CountSkein F ⧸ P, inferInstance, inferInstance, P.mkQ.toAddMonoidHom, P.mkQ_surjective,
    fun _ => Submodule.Quotient.mk_eq_zero P⟩

end BareCurves
