import Canon.AlgebraicTopology.Quasicategory.Monoidal.DeltaPow.Algebra
import Canon.CategoryTheory.InfinityTwo.Seq
import Canon.Lemmas.ComplementaryLemmas.DualFibration.Strictification
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Underlying
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.PresentableFibrationCriterion
import Canon.Lemmas.InfinityCat.RelativeNerveOpFibre

/-!
# Dual fibrations

A coCartesian fibration over the nerve of a category and the Cartesian fibration over the opposite
nerve with the same fibres and the same transport come from one strict diagram `F` of
infinity-categories: the first is the relative nerve of `F`, the second the opposite of the relative
nerve of the diagram of the opposites.  So every coCartesian fibration has a dual, with equivalent
fibres.

## Main results

* `ComplementaryLemmas.isCartesianFibration_dual`: the dual is a Cartesian fibration.
* `ComplementaryLemmas.dualFibreIso`: its fibres are the values of the diagram.
* `ComplementaryLemmas.exists_dualFibration`: the dual of a coCartesian fibration over `N(Δᵒᵖ)`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open InfinityCat.Monadicity (objVertex)
open Export (relativeNerve)

noncomputable section

namespace ComplementaryLemmas

variable {I : Type u} [SmallCategory I] (F : I ⥤ SSet.{u}) {S : SSet.{u}} (e : nerve I ⟶ S)
  [IsIso e]

/-- The dual of the relative nerve is a Cartesian fibration. -/
theorem isCartesianFibration_dual (hF : ∀ i, Quasicategory (F.obj i)) :
    SSet.IsCartesianFibration (opFunctor.map (relativeNerve.proj (F ⋙ opFunctor) ≫ e)) := by
  have hF' (i : I) : Quasicategory ((F ⋙ opFunctor).obj i) :=
    have := hF i
    SSet.JoyalHorn.quasicategory_op
  have hp : IsCoCartesianFibration (relativeNerve.proj (F ⋙ opFunctor) ≫ e) :=
    Monadicity.isCoCartesianFibration_proj_comp hF' e
  have := hp.1
  have := SSet.JoyalHorn.innerFibration_op (F := relativeNerve.proj (F ⋙ opFunctor) ≫ e)
  have h := isCartesianFibration_of_isCoCartesianFibration_op (hp.of_isPullback
    (.of_horiz_isIso
      ⟨(opFunctorCompOpFunctorIso.hom.naturality (relativeNerve.proj (F ⋙ opFunctor) ≫ e)).symm⟩))
  refine ⟨h.1, fun y f hf => ?_⟩
  obtain ⟨a, ha, hp, hc⟩ := h.2 y f hf
  exact ⟨a, ha, hp, (isCartesianEdge_iff_isCoCartesianEdge_op a).2 hc⟩

/-- The fibre of the dual over an object is the value of the diagram. -/
def dualFibreIso (i : I) :
    F.obj i ≅ (fibre (opFunctor.map (relativeNerve.proj (F ⋙ opFunctor) ≫ e))
      (opObjEquiv.symm (e.app _ (objVertex i))) : SSet.{u}) :=
  (opFunctorCompOpFunctorIso.app (F.obj i)).symm ≪≫
    opFunctor.mapIso (Monadicity.fibreValueIso (F ⋙ opFunctor) e i) ≪≫ fibreOpIso _ _

/-- The two notions of coCartesian fibration agree. -/
theorem isCoCartesianFibration_of_isCocartesianFibration {X B : SSet.{u}} {q : X ⟶ B}
    (hq : SSet.IsCocartesianFibration q) : IsCoCartesianFibration q := by
  refine ⟨⟨hq.1⟩, fun x f hf => ?_⟩
  obtain ⟨a, ha, hp, hc⟩ := hq.2 x f hf
  exact ⟨a, ha, hp, (FoundationalLemmas.LocalizationFibre.isCocartesianEdge_iff q a).1 hc⟩

/-- **Every coCartesian fibration over `N(Δᵒᵖ)` has a dual** with equivalent fibres: the fibration
is equivalent over the base to the relative nerve of a strict diagram `F` of infinity-categories,
and the opposite of the relative nerve of the diagram of the opposites is a Cartesian fibration over
`N(Δ)` with the same fibres. -/
theorem exists_dualFibration {V : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}
    (hq : SSet.IsCocartesianFibration q) :
    ∃ (F : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ SSet.{u}) (a : V ⟶ relativeNerve F),
      (∀ i, Quasicategory (F.obj i)) ∧
      IsEquivalenceOver q (relativeNerve.proj F ≫ deltaOpNerveOfAsSmall) a ∧
      SSet.IsCartesianFibration
        (opFunctor.map (relativeNerve.proj (F ⋙ opFunctor) ≫ deltaOpNerveOfAsSmall)) ∧
      ∀ v : deltaOpNerve.{u} _⦋0⦌, ∃ f : (fibre q v : SSet.{u}) ⟶
        (fibre (opFunctor.map (relativeNerve.proj (F ⋙ opFunctor) ≫ deltaOpNerveOfAsSmall))
          (opObjEquiv.symm v) : SSet.{u}), IsEquivalence f := by
  have hq' := isCoCartesianFibration_of_isCocartesianFibration hq
  obtain ⟨F, a, hF, ha⟩ := exists_isEquivalenceOver_relativeNerve deltaOpNerveOfAsSmall hq'
  refine ⟨F, a, hF, ha, isCartesianFibration_dual F deltaOpNerveOfAsSmall hF, fun v => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, deltaOpNerveOfAsSmall.{u}.app _ (objVertex i) = v :=
    ⟨AsSmall.up.obj (v.down.obj 0), ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩
  have := hq'.1
  have := (Monadicity.isCoCartesianFibration_proj_comp hF deltaOpNerveOfAsSmall).1
  have := hF i
  have := quasicategory_fibre (relativeNerve.proj F ≫ deltaOpNerveOfAsSmall)
    (deltaOpNerveOfAsSmall.{u}.app _ (objVertex i))
  exact ⟨_, (ha.isEquivalence_fibreMap _).comp ((isEquivalence_of_isIso
    (Monadicity.fibreValueIso F deltaOpNerveOfAsSmall i).inv).comp
      (isEquivalence_of_isIso (dualFibreIso F deltaOpNerveOfAsSmall i).hom))⟩

end ComplementaryLemmas

end
