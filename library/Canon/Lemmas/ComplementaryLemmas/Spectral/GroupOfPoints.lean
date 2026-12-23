import Canon.Lemmas.ComplementaryLemmas.Spectral.FunctorOfPoints
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Exchanging the variables of a family of functors

## Main results

* `ComplementaryLemmas.Spectral.homOfVertex_exchange`: exchanging the variables of a family of functors.
* `ComplementaryLemmas.Spectral.homOfVertex_curry_lift_exchange`: the values of the exchanged functors.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial SSet
noncomputable section

namespace ComplementaryLemmas.Spectral

/-- The functor named by a vertex of a family of functors. -/
theorem homOfVertex_app {K W X : SSet.{u}} (F : W ⟶ (ihom K).obj X) (w : W _⦋0⦌) :
    homOfVertex (F.app _ w) = lift (𝟙 _) (SSet.const w) ≫ uncurry F := by
  rw [← homOfVertex_curry_app, curry_uncurry]

/-- A functor `F w : L × K ⟶ X` for each `w`, as a functor of `L` for each `(k, w)`. -/
def exchange {K L W X : SSet.{u}} (F : W ⟶ (ihom L).obj ((ihom K).obj X)) :
    K ⊗ W ⟶ (ihom L).obj X :=
  curry (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ uncurry (uncurry F))

/-- The functor of `L` at `(k, w)` is `F w` followed by evaluation at `k`. -/
theorem homOfVertex_exchange {K L W X : SSet.{u}} (F : W ⟶ (ihom L).obj ((ihom K).obj X))
    (v : (K ⊗ W : SSet.{u}) _⦋0⦌) :
    homOfVertex ((exchange F).app _ v) = homOfVertex (F.app _ v.2) ≫ SSet.evalAt X v.1 := by
  have h₁ : SSet.const v ≫ fst K W = (SSet.const v.1 : L ⟶ K) := rfl
  have h₂ : SSet.const v ≫ snd K W = (SSet.const v.2 : L ⟶ W) := rfl
  rw [exchange, homOfVertex_curry_app, homOfVertex_app, SSet.evalAt, uncurry_eq (uncurry F)]
  simp only [comp_lift_assoc, lift_snd_assoc, lift_fst, lift_whiskerLeft_assoc, Category.assoc,
    h₁, h₂, comp_const, Category.comp_id]

/-- Evaluating an exchanged family at `l`. -/
theorem exchange_comp_evalAt {K L W X : SSet.{u}} (F : W ⟶ (ihom L).obj ((ihom K).obj X))
    (l : L _⦋0⦌) : exchange F ≫ SSet.evalAt X l = uncurry (F ≫ SSet.evalAt _ l) := by
  rw [InfinityCat.comp_evalAt, InfinityCat.comp_evalAt, exchange, uncurry_curry,
    uncurry_natural_left]
  simp only [comp_lift_assoc, comp_lift, lift_fst, lift_snd_assoc, Category.id_comp]
  exact congrArg (· ≫ uncurry (uncurry F)) (CartesianMonoidalCategory.hom_ext _ _
    ((lift_fst _ _).trans (whiskerLeft_fst _ _).symm)
    ((lift_snd _ _).trans (whiskerLeft_snd K (lift (SSet.const l) (𝟙 W))).symm))

/-- The values at `l` of the functors given by an exchanged family with values in a full
subcategory, restricted along `t`. -/
theorem curry_lift_exchange_comp {K T L W X : SSet.{u}} (F : W ⟶ (ihom L).obj ((ihom K).obj X))
    (t : T ⟶ K) {A : ((ihom L).obj X).Subcomplex} (h : Subcomplex.range (exchange F) ≤ A)
    (l : L _⦋0⦌) : curry (t ▷ W ≫ Subcomplex.lift (exchange F) h) ≫
      (ihom T).map (A.ι ≫ SSet.evalAt X l) = F ≫ SSet.evalAt _ l ≫ (pre t).app X := by
  rw [← curry_natural_right, Category.assoc, Subcomplex.lift_ι_assoc, exchange_comp_evalAt,
    ← curry_pre_app, curry_uncurry, Category.assoc]

section Values

variable {K T L W X : SSet.{u}} (F : W ⟶ (ihom L).obj ((ihom K).obj X)) (t : T ⟶ K)
  {A : ((ihom L).obj X).Subcomplex} (h : Subcomplex.range (exchange F) ≤ A) (w : W _⦋0⦌)

/-- The values at `l` of the functor that an exchanged family gives for `w`. -/
theorem homOfVertex_curry_lift_exchange (l : L _⦋0⦌) :
    homOfVertex ((curry (t ▷ W ≫ Subcomplex.lift (exchange F) h)).app _ w) ≫
      A.ι ≫ SSet.evalAt X l = t ≫ homOfVertex ((F ≫ SSet.evalAt _ l).app _ w) := by
  refine (InfinityCat.homOfVertex_map _ _).symm.trans ?_
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app (curry_lift_exchange_comp F t h l) (op ⦋0⦌)) w
  exact (congrArg homOfVertex e).trans
    (homOfVertex_pre_app_vertex t ((F ≫ SSet.evalAt _ l).app _ w))

/-- The value at `k` of the functor that an exchanged family gives for `w`. -/
theorem homOfVertex_curry_lift_exchange_app (k : T _⦋0⦌) :
    ((homOfVertex ((curry (t ▷ W ≫ Subcomplex.lift (exchange F) h)).app _ w)).app _ k).1 =
      (exchange F).app _ (t.app _ k, w) := by
  rw [homOfVertex_curry_app]
  exact congrArg (fun v ↦ (exchange F).app _ (t.app _ k, v)) (SSet.const_app_vertex w k)

end Values

end ComplementaryLemmas.Spectral
