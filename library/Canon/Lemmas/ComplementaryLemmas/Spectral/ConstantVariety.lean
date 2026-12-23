import Canon.Lemmas.ComplementaryLemmas.Spectral.FunctorStacks
import Canon.Lemmas.InfinityCat.PresentableTensor.FunctorLocallySmall

/-!
# Constant varieties
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
open MonoidalClosed CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.Spectral

/-- The functor that an exchanged family gives for `w`, in two variables. -/
theorem uncurry_homOfVertex_curry_lift_exchange {K T L W X : SSet.{u}}
    (F : W ⟶ (ihom L).obj ((ihom K).obj X)) (t : T ⟶ K) {A : ((ihom L).obj X).Subcomplex}
    (h : Subcomplex.range (exchange F) ≤ A) (w : W _⦋0⦌) :
    uncurry (homOfVertex ((curry (t ▷ W ≫ Subcomplex.lift (exchange F) h)).app _ w) ≫ A.ι) =
      lift (snd _ _ ≫ t) (fst _ _) ≫ uncurry (homOfVertex (F.app _ w)) := by
  rw [homOfVertex_curry_app, Category.assoc, Category.assoc, Subcomplex.lift_ι, exchange,
    homOfVertex_app, ← Category.assoc, uncurry_natural_left, uncurry_natural_left, uncurry_curry]
  have e : L ◁ (lift (𝟙 T) (SSet.const w) ≫ t ▷ W) ≫ lift (snd _ _ ≫ fst _ _) (lift (fst _ _)
      (snd _ _ ≫ snd _ _)) = lift (snd _ _ ≫ t) (fst _ _) ≫ K ◁ lift (𝟙 L) (SSet.const w) := rfl
  rw [← Category.assoc, e, Category.assoc]

variable {I : Type u} [SmallCategory I] (L : AbLattice.{u}ᵒᵖ ⥤ Type u)

/-- The values of a constant functor. -/
theorem pairValues_const : lift (snd _ _) (fst _ _) ≫ nerve (Lifted I) ◁ nerveMap
    (L ⋙ Functor.const I) ≫ pairValues (functorPoints I) = fst _ _ ≫ nerveMap L := by
  ext n ⟨x, y⟩
  let x : ComposableArrows AbLattice.{u}ᵒᵖ n.unop.len := x
  refine CategoryTheory.Functor.hext (fun i ↦ rfl) fun i j f ↦ heq_of_eq ?_
  exact Category.comp_id _

variable [PreservesFiniteProducts (L ⋙ Functor.const I)]

/-- A map with a constant composite with a monomorphism is constant. -/
theorem eq_const_of_comp_eq_const {A X Y : SSet.{u}} {f : A ⟶ X} {i : X ⟶ Y} [Mono i] {y : Y _⦋0⦌}
    (h : f ≫ i = SSet.const y) (a : A _⦋0⦌) : f = SSet.const (f.app _ a) := by
  refine (cancel_mono i).1 (h.trans (Eq.trans (congrArg SSet.const ?_) (SSet.const_comp _ _).symm))
  exact (SSet.const_app_vertex y a).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) a).symm

end ComplementaryLemmas.Spectral

end
