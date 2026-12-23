import Canon.CobordismProgram.HalfDualizable
import Canon.CobordismProgram.Noncompact.Proofs.Assembly.Lifts
import Canon.CobordismProgram.Noncompact.Proofs.Transfer

/-!
# The noncompact hypothesis from evaluation on the upper class

Functors out of the noncompact part are coherent transformations out of the surfaces meeting
their upper cuts into the target read backwards.  So evaluation at the framed point is a weak
equivalence onto the half dualizable objects as soon as evaluation there is one onto the
components of these objects.

## Main results

* `CobordismProgram.Noncompact.exists_equivalence_of_liftsTo`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow
open CobordismGeneral.Values (revTarget)

noncomputable section

namespace CobordismProgram.Noncompact

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **From the upper class to the noncompact part.** -/
theorem exists_equivalence_of_liftsTo (hC : IsSymmetricMonoidalComplete C)
    {H : Set (SSet.π₀ (C.obj (1 : ℕ)).core)}
    (hH : ∀ x : (C.obj (1 : ℕ)).Obj, SSet.π₀.mk x ∈ H ↔ IsHalfDualizable hC x)
    (h : LiftsTo (K := (C.obj (1 : ℕ)).core) H
      (coherentNat.evalAt (G := Functor.uncurry.obj ((revTarget (1 : Fin 2)).obj C)) (objectIndex 2)
        upperPoint)) :
    ∃ φ : (symmMonoidalFun PBordFrNcGamma C).core ⟶ (halfDualizableCore hC : SSet.{0}),
      φ ≫ (halfDualizableCore hC).ι = PBordFrNcGamma.evalPoint C ∧ IsWeakEquivalence φ := by
  obtain ⟨E, hE, hEeval⟩ := exists_coreToUpper C hC
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := (hC.2 (1 : ℕ)).2.1 _
  exact h.exists_lift (halfDualizableCore hC) (fun _ _ ↦ forall_congr' fun _ ↦ (hH _).symm)
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2 hE) hEeval

end CobordismProgram.Noncompact
