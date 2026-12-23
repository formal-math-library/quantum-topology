/-
The lifts of a theory of curves and the value at the point.
-/
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.Curves

/-!
# Lifts of theories of curves

For a map `g` of symmetric monoidal complete Segal spaces and a theory of curves `w` in its
target, the lifts of `w` form a Kan complex, and evaluation at the point is a weak homotopy
equivalence of theories of curves onto a union of components.

## Main definitions

* `FusionFieldTheory.Codiagonal.lifts`: the space of lifts of a theory.

## Main results

* `FusionFieldTheory.Codiagonal.exists_componentInclusion_evalAt`
* `FusionFieldTheory.Codiagonal.kanComplex_lifts`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord CobordismLow
  CobordismLow.DualLink
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.CircleValue (curves)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable {L B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- The value of theories of curves at the point is a weak homotopy equivalence onto a union of
components: those of the dualizable objects. -/
theorem exists_componentInclusion_evalAt (hL : IsSymmetricMonoidalComplete L) :
    ∃ (A : SSet.{0}) (φ : coherentNat curves (Functor.uncurry.obj L) ⟶ A)
      (i : A ⟶ (Functor.uncurry.obj L).obj (objectIndex 1)),
      IsWeakEquivalence φ ∧ IsComponentInclusion i ∧
        φ ≫ i = coherentNat.evalAt (objectIndex 1) (framesPoint 1) := by
  obtain ⟨-, -, φ, hφ, hw⟩ := cobordism_hypothesis_framed_dimension_one_proved L hL
  exact ⟨_, TwoDim.fromFieldModel L ≫ φ, (dualizableCore hL).ι,
    (TwoDim.isWeakEquivalence_fromFieldModel L hL).comp hw,
    DimensionOne.isComponentInclusion_dualizableCore hL,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hφ).trans (TwoDim.fromFieldModel_evalPoint L))⟩

variable (g : L ⟶ B) (w : (coherentNat curves (Functor.uncurry.obj B)) _⦋0⦌)

/-- The space of lifts of a theory of curves along a map of targets. -/
abbrev lifts : SSet.{0} :=
  hoFiber (coherentNat.postcomp curves (Functor.uncurry.map g)) w

variable {g w} (hL : IsSymmetricMonoidalComplete L) (hB : IsSymmetricMonoidalComplete B)

include hL hB in
/-- The lifts of a theory are a Kan complex. -/
theorem kanComplex_lifts : SSet.KanComplex (lifts g w) := by
  have := Bridge.kanComplex_coherentNat curves (G := Functor.uncurry.obj L)
    fun d => (hL.2 d.1).2.1 d.2.unop
  have := Bridge.kanComplex_coherentNat curves (G := Functor.uncurry.obj B)
    fun d => (hB.2 d.1).2.1 d.2.unop
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  exact kanComplex_hoPullback _ _

end FusionFieldTheory.Codiagonal
