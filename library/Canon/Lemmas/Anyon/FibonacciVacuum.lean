import Canon.Anyon.MeasurementOnly.Charge
import Canon.Lemmas.FSymbol.Multiplicity
import Canon.Lemmas.FusionMat.PositiveDagger

/-!
# The vacuum projection on products of Fibonacci anyons

The vacuum projection is the identity on an object isomorphic to the unit and vanishes on a
simple object of another class. In the complex Fibonacci category the anyon `τ` is such an
object.

## Main results

* `Anyon.chargeProj_unit_of_iso`: the vacuum projection on a copy of the vacuum is the identity.
* `Anyon.chargeProj_eq_zero_of_iso_out`: the projection onto another charge vanishes.
* `FSymbol.Fibonacci.Fib.tau_ne_unit`: the class of `τ` is not the class of the unit.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The projection onto the charge of a simple object is the identity on that object. -/
theorem chargeProj_of_iso_out {c : SimpleClass C} {X : C} (e : X ≅ c.out) :
    chargeProj c X = 𝟙 X := by
  refine (chargeProj_unique c _ (fun f => Category.comp_id f) fun d hd f => ?_).symm
  have h := SimpleClass.hom_out_eq_zero_of_ne hd (f ≫ e.hom)
  rw [Preadditive.IsIso.comp_right_eq_zero] at h
  rw [h, Limits.zero_comp]

/-- The vacuum projection is the identity on an object isomorphic to the unit. -/
theorem chargeProj_unit_of_iso {X : C} (e : X ≅ 𝟙_ C) :
    chargeProj (SimpleClass.unit ℂ C) X = 𝟙 X := by
  have := IsFusion.simple_unit ℂ C
  obtain ⟨e'⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  exact chargeProj_of_iso_out (c := SimpleClass.unit ℂ C) (e ≪≫ e'.symm)

/-- The projection onto a charge vanishes on a simple object of another charge. -/
theorem chargeProj_eq_zero_of_iso_out {c d : SimpleClass C} (hcd : c ≠ d) {X : C}
    (e : X ≅ d.out) : chargeProj c X = 0 := by
  refine (chargeProj_unique c _ (fun f => ?_) fun d' _ f => Limits.comp_zero).symm
  have h := SimpleClass.hom_out_eq_zero_of_ne hcd (f ≫ e.hom)
  rw [Preadditive.IsIso.comp_right_eq_zero] at h
  rw [Limits.comp_zero, h]

end Anyon

namespace FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.simple_tau Fib.isCStarFusion

/-- The class of `τ` is not the class of the unit. -/
theorem Fib.tau_ne_unit :
    SimpleClass.unit ℂ (Fib complexDatum) ≠ SimpleClass.mk (Fib.obj complexDatum 1) := fun h => by
  obtain ⟨e⟩ := Quotient.exact h
  exact absurd ((Fib.realization complexDatum).eq_of_nonempty_iso
    (s := (0 : Fin 2)) (t := 1) ⟨e⟩) (by decide)

/-- The vacuum projection vanishes on `τ`. -/
theorem Fib.chargeProj_unit_tau {X : Fib complexDatum} (e : X ≅ Fib.obj complexDatum 1) :
    Anyon.chargeProj (SimpleClass.unit ℂ (Fib complexDatum)) X = 0 := by
  obtain ⟨e'⟩ := SimpleClass.nonempty_out_mk_iso (Fib.obj complexDatum 1)
  exact Anyon.chargeProj_eq_zero_of_iso_out Fib.tau_ne_unit (e ≪≫ e'.symm)

end FSymbol.Fibonacci
