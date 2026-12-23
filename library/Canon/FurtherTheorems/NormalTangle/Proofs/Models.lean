/-
The category of framed tangles exists and is unique.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Comparison
import Canon.Lemmas.FurtherTheorems.NormalTangle.PlaneModel
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Model
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Model

/-!
# The category of framed tangles exists and is unique

Framed `1`-tangles in `k + 2` dimensions are the morphisms of a category with duals.  Any two such
categories are equivalent by a functor that keeps every tangle and respects the whole structure.

## Main result

* `FurtherTheorems.TangleModel.exists_model_and_equivalence`
-/

open CategoryTheory Supplements Supplements.TangleModel

universe v u v' u'

namespace FurtherTheorems.TangleModel

/-- The morphism that a tangle stands for has the class of this tangle. -/
private theorem tangles_map_homOf {k : ℕ} {C : CategoryWithDuals.{v, u} k} (T : TangleModel C)
    {X Y : C} (M : FramedCurves k (T.signs X) (T.signs Y)) :
    T.tangles.map (T.homOf M) ≍ TangleClass.classOf M := by
  have key : ∀ {A B A' B' : TangleCategory k} (hA : A = A') (hB : B = B') (f : A ⟶ B),
      eqToHom hA.symm ≫ f ≫ eqToHom hB ≍ f := by
    rintro A B _ _ rfl rfl f
    simp
  exact (key (T.tangles_obj X) (T.tangles_obj Y) _).symm.trans (heq_of_eq (classes_map_homOf M))

/-- **The category with duals of framed tangles** exists in every dimension, and any two are
equivalent: an equivalence of categories with duals takes every morphism of the one to the morphism
of the other that has the same tangle. -/
theorem exists_model_and_equivalence (k : ℕ) :
    (∃ C : CategoryWithDuals.{0, 0} k, Nonempty (TangleModel C)) ∧
      ∀ {C : CategoryWithDuals.{v, u} k} {D : CategoryWithDuals.{v', u'} k} (T : TangleModel C)
        (S : TangleModel D), ∃ (F : C ⥤ D) (_ : F.Monoidal),
          F.IsEquivalence ∧ C.IsFunctor D F ∧ F ⋙ S.tangles = T.tangles := by
  refine ⟨?_, fun {C D} T S => ⟨T.functor S, inferInstance, (CategoryTheory.Equivalence.mk
    (T.functor S) (S.functor T) (S.backIso T).symm (T.backIso S)).isEquivalence_functor,
      T.isFunctor_functor S, Functor.hext (fun X => ?_) fun X Y f => ?_⟩⟩
  · match k with
    | 0 => exact ⟨_, ⟨planeModel⟩⟩
    | 1 => exact ⟨_, ⟨FramedCurves.spaceModel⟩⟩
    | k + 2 => exact ⟨_, ⟨FieldTheoryResults.FramedCurves.highModel k⟩⟩
  · exact (S.tangles_obj _).trans ((signs_obj T S X).trans (T.tangles_obj X).symm)
  · obtain ⟨M, rfl⟩ := T.exists_hom rfl rfl f
    have h : (T.functor S).map (T.homOf M) = S.homOf (cast _ M) :=
      carry_homOf (signs_obj T S _) (signs_obj T S _) M
    have key : ∀ {a b a' b' : List Bool} (_ : a = a') (_ : b = b') {M : FramedCurves k a b}
        {N : FramedCurves k a' b'}, M ≍ N → TangleClass.classOf M ≍ TangleClass.classOf N := by
      rintro a b _ _ rfl rfl M _ ⟨⟩
      rfl
    exact ((heq_of_eq (congrArg S.tangles.map h)).trans (S.tangles_map_homOf _)).trans
      ((key (signs_obj T S X) (signs_obj T S Y) (cast_heq _ _)).trans (T.tangles_map_homOf M).symm)

end FurtherTheorems.TangleModel
