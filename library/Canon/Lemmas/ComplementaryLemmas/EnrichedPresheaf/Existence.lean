import Canon.AlgebraicTopology.Quasicategory.Enriched.Dual
import Canon.Lemmas.ComplementaryLemmas.DualFibration.Transport
import Canon.Lemmas.ComplementaryLemmas.EnrichedMapping.FunctorSpace
import Canon.Lemmas.ComplementaryLemmas.EnrichedPresheaf.ArrowsBetween
import Canon.Lemmas.ComplementaryLemmas.EnrichedPresheaf.OperatorsFibration
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# The presheaf of an enriched infinity-category exists

A coCartesian fibration over `N(Δᵒᵖ)` with small sets of simplices has a dual with a small functor.
Then the arrows from the objects of the dual to the values of an enriched infinity-category with a
small space of objects have a presheaf on the dual.

## Main results

* `ComplementaryLemmas.exists_small_dual`
* `ComplementaryLemmas.exists_isClassifiedBySpaces_presheaf`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open ComplementaryLemmas.SmallSimplicial
open Export (relativeNerve)

noncomputable section

namespace ComplementaryLemmas

section

variable {V : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}} (D : DualCartesianFibration q)
  (C : CategoricalAlgebraOnSpace q)

/-- The values of a V-infinity-category are a left fibration over `Δᵒᵖ`. -/
theorem leftFibrations_values :
    leftFibrations ((C.toHom ≫ D.toNerve) ≫ relativeNerve.proj D.functor) := by
  have := C.kan
  refine (MorphismProperty.cancel_right_of_respectsIso leftHornInclusions.rlp _
    deltaOpNerveOfAsSmall).1 ?_
  have e : ((C.toHom ≫ D.toNerve) ≫ relativeNerve.proj D.functor) ≫ deltaOpNerveOfAsSmall =
      operatorsOnSpace C.obj := by
    rw [Category.assoc, Category.assoc, D.isEquivalenceOver_toNerve.1, toHom_comp]
  exact e ▸ leftFibrations_operatorsOnSpace C.obj

/-- The values of the functor of a dual are infinity-categories. -/
theorem quasicategory_functor (i : AsSmall.{u} SimplexCategoryᵒᵖ) :
    Quasicategory (D.functor.obj i) :=
  quasicategory_value _ (innerFibration_right D.isEquivalenceOver_toNerve) i

/-- Every small coCartesian fibration has a dual with a small functor. -/
theorem exists_small_dual (hq : IsCocartesianFibration q) (hV : ∀ n, Small.{w} (V.obj n)) :
    ∃ D : DualCartesianFibration q, ∀ i n, Small.{w} ((D.functor.obj i).obj n) := by
  obtain ⟨F, a, hF, hF', ha⟩ := exists_isEquivalenceOver_relativeNerve_of_small.{w}
    deltaOpNerveOfAsSmall (isCoCartesianFibration_of_isCocartesianFibration hq) hV
  have := (isCartesianFibration_dual F deltaOpNerveOfAsSmall hF).1
  exact ⟨{ proj := opFunctor.map (relativeNerve.proj (F ⋙ opFunctor) ≫ deltaOpNerveOfAsSmall)
           functor := F
           toNerve := a
           isEquivalenceOver_toNerve := ha
           dualToNerve := 𝟙 _
           isEquivalenceOver_dualToNerve := InfinityCat.CatTransfer.isEquivalenceOver_refl _ }, hF'⟩

end

/-- **The arrows from the objects of a dual with a small functor to the values of a
V-infinity-category with a small space of objects have a presheaf.** -/
theorem exists_isClassifiedBySpaces_presheaf {V : SSet.{w + 1}} {q : V ⟶ deltaOpNerve.{w + 1}}
    (D : DualCartesianFibration q) (hD : ∀ i n, Small.{w} ((D.functor.obj i).obj n))
    (C : CategoricalAlgebraOnSpace q) (hC : ∀ n, Small.{w} (C.obj.obj n)) :
    ∃ P : (presheaves.{w} D.total) _⦋0⦌, InfinityFoundations.IsClassifiedBySpaces (arrowsBetween.fst
      (opFunctor.map D.dualToNerve ≫ opFunctorCompOpFunctorIso.hom.app _) (C.toHom ≫ D.toNerve))
        (presheaves.toHom P) := by
  have := small_asSmall.{w, w + 1} (C := SimplexCategoryᵒᵖ)
  have := locallySmall_asSmall.{w, w + 1} (C := SimplexCategoryᵒᵖ)
  have := innerFibration_left D.isEquivalenceOver_dualToNerve
  have : Quasicategory (deltaOpNerve.{w + 1}).op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory D.total := quasicategory_of_innerFibration D.proj
  have : Quasicategory D.total.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨Φ, hΦ⟩ := exists_isClassifiedBySpaces_arrowsBetween (quasicategory_functor D) hD
    (opFunctor.map D.dualToNerve ≫ opFunctorCompOpFunctorIso.hom.app _)
    (leftFibrations_values D C) (small_operatorsOnSpace hC)
  obtain ⟨P, rfl⟩ := FibreArrows.exists_toHom_eq Φ
  exact ⟨P, hΦ⟩

end ComplementaryLemmas

end
