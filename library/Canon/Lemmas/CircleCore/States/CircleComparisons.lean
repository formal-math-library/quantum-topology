/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Comparisons
import Canon.Lemmas.CircleCore.States.ConstantModels
import Canon.Lemmas.CircleCore.States.DiscUnits
import Canon.Lemmas.CircleCore.States.LinearStates
import Canon.Lemmas.CircleCore.States.PairComparison
import Canon.Lemmas.CircleCore.States.StatesOnCircle
import Canon.Lemmas.CircleCore.Uniqueness.PlanarStates

/-!
# Double loops and states on the bounding circle

Every theory in the fully dualizable part has a strict model that is constant on sheets. There a
state on the bounding circle gives a double loop at the value at the point: the circle is put into
the well of a sheet. So comparisons exhibit the category of double loops at the value at the point
as the braided category of states on the bounding circle, linearly.

## Main result

* `AdditionalLemmas.CircleCore.exists_comparisons_of_isLoopCategory`: comparisons of the category of
  double loops with the states of a strict model.
-/

universe v w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion
open AdditionalLemmas.Discs

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} (h : IsAdapted f x) {B : Type w} [Category.{v} B] [MonoidalCategory B]
  [BraidedCategory B] (l : LoopComparisons (R.obj (1 : ℕ)) x B)

variable [Preadditive B] [Linear ℂ B] {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (E : FusEmbedding C)

section Linear

variable (j : E.part ⟶ R) (hC : IsSymmetricMonoidalComplete R)

include hC

/-- **The values of states on the bounding circle** keep multiples by numbers. -/
theorem isLinearFor_value (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
    (e : (R.obj (0 : ℕ)).Obj) (hl : IsLinearFor (fun z {_ _} η θ => IsModelMultiple E j z η θ)
      l.realize) :
    let s := Fill.toTwoHom (n := 1) (f := f) h.target.point e
      (bordLoop boundingCircle hasEmptyEnds_boundingCircle)
    IsLinearFor (fun z {_ _} η θ => IsModelMultiple E j z ((hoCat.map s).map η)
      ((hoCat.map s).map θ)) (Dent.circleSheet.value h (loopValue l)) := by
  let W : WellSheet x (objMap ((gridsHom f).app _)
    (curve (n := 1) (bordLoop boundingCircle hasEmptyEnds_boundingCircle).1)) :=
      Dent.circleSheet.wellSheet h
  have hv : hoCat.map (W.label h₀) ⋙ sheetValue h.target (loopValue l) 0 =
      Dent.circleSheet.value h (loopValue l) :=
    congrArg (fun L => hoCat.map L ⋙ sheetValue h.target (loopValue l) 0)
      (Dent.circleSheet.label_wellSheet h h₀)
  rw [← hv]
  exact W.isLinearFor_fill h.target h₀ hC e hl

omit [MonoidalCategory B] [BraidedCategory B] in
/-- Functors on 3-morphisms are linear if they are so after an equivalence. -/
theorem isLinearFor_inv_comp {y y' : (R.obj (1 : ℕ)).Obj}
    {g g' : ((R.obj (1 : ℕ)).homSpace y y').Obj} {S : Type*} [Category* S]
    (s : S ⥤ hoCat (((R.obj (1 : ℕ)).homSpace y y').homSpace g g')) [s.IsEquivalence] {V : S ⥤ B}
    (hV : IsLinearFor (fun z {_ _} η θ => IsModelMultiple E j z (s.map η) (s.map θ)) V) :
    IsLinearFor (fun z {_ _} η θ => IsModelMultiple E j z η θ) (s.inv ⋙ V) := by
  intro z p q η θ H
  obtain ⟨b, ψ, hψ, hm⟩ := isModelMultiple_iff.1 H
  refine hV z _ _ (isModelMultiple_iff.2 ⟨b, ψ, hψ, ?_⟩)
  rw [Functor.fun_inv_map, Functor.fun_inv_map]
  exact FurtherTheory.FusionLoops.HigherFusion.IsUnitMultiple.comp hC hm _ _

end Linear

/-- **The category of double loops at the value of a theory at the point** is, linearly, the braided
category of states of a strict model on the bounding circle. -/
theorem exists_comparisons_of_isLoopCategory {T : (symmMonoidalFun (PBordFrGamma 3 3) E.part).Obj}
    {y : (E.part.obj (1 : ℕ)).Obj} (hy : IsEquivalentObj (E.part.obj (1 : ℕ)) y
      ((PBordFrGamma.evalPoint 3 E.part).app (op ⦋0⦌) T)) (hB : E.IsLoopCategory B y) :
    ∃ (R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (j : E.part ⟶ R) (f : PBordFrGamma 3 3 ⟶ R)
      (c : Comparisons f B), IsStrictModel T j f ∧
        IsLinearFor (fun z {_ _} η θ => IsModelMultiple E j z η θ) c.functor := by
  obtain ⟨R, j, f, x, h, hf, hc, l, hl⟩ := exists_constant_model E (T := T) 2 hy hB
  have hC := isSymmetricMonoidalComplete_model E j h.kanComplex h.weakEquivalence
  have hA : IsAdapted f x := ⟨h.isStrictTarget E, hf, hc⟩
  obtain ⟨o⟩ := DiscFamily.nonempty_states (f := f) h.point h.fibrant hC.1
  have := isEquivalence_toLoops (x := x) (isInjectivelyFibrant_obj hA.target.fibrant (1 : ℕ))
    (hC.2 (1 : ℕ)).1
  have := l.isEquivalence
  have : (loopValue l).IsEquivalence := inferInstance
  let D := Dent.circleSheet
  have := D.isEquivalence_value hA h.point (fun m => (hC.2 m).1) (loopValue l)
  let p := bordLoop boundingCircle hasEmptyEnds_boundingCircle
  let e : (R.obj (0 : ℕ)).Obj := (h.point _ _).some.default
  let s : Fill f circle ⟶ _ := Fill.toTwoHom hA.target.point e p
  have hs := exists_isStrict_fillToTwoHom (f := f) hA.target.point e p
  have : (hoCat.map s).IsEquivalence := isEquivalence_map_of_isStrict hA.target.point e h.fibrant
    (hC.1.1 (1 : ℕ)) (objMap_gridsHom_curve f p) o s hs
  obtain ⟨u, -⟩ := exists_areGridProducts l
  exact ⟨R, j, f, .ofStates s hs (D.value hA (loopValue l))
    ((areBraided hA l).products D holdsOnPairs_isAbove holdsOnPairs_isLeftOf
      fun h h' => ⟨discValue hA u D h h'⟩), h,
        isLinearFor_inv_comp E j hC (hoCat.map s) (isLinearFor_value hA l E j hC h.point e hl)⟩

end AdditionalLemmas.CircleCore

end
