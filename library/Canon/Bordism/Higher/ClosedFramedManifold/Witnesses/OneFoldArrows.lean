import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.Lemmas.Bordism.Higher.CircleLoop
import Canon.Lemmas.HigherCat.LoopingSlice
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Arrows of a simplicial space seen in its extension

The space of arrows of a simplicial space, extended by a constant second direction, maps at its
lowest level to the space of arrows of the simplicial space itself, naturally and compatibly with
the vertices that the arrows lie over.

## Main definitions

* `HigherBord.oneFoldArrows X x y`: this map.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherBord

/-- The multi-index `(K)` with a constant second direction, seen as a multi-index of length
one with a first entry put in front. -/
def oneFoldCons (K : SimplexCategory) : (consFunctor 0).obj (K, zeroIndex 0) ⟶ oneFoldLevel K :=
  Fin.cases (motive := fun i => (consFunctor 0).obj (K, zeroIndex 0) i ⟶ oneFoldLevel K i)
    (𝟙 K) fun i => i.elim0

/-- The map that `oneFoldCons` induces on levels. -/
def oneFoldConsMap (X : NUpleSimplicialSpace.{w} 1) (K : SimplexCategory) :
    (oneFoldExtension X).obj (op ((consFunctor 1).obj (K, zeroIndex 1))) ⟶
      X.obj (op ((consFunctor 0).obj (K, zeroIndex 0))) :=
  X.map (oneFoldCons K).op

/-- The first component of a pair of natural maps, level by level. -/
theorem lift_app_fst {J : Type} [Category.{0} J] {F A B : J ⥤ SSet.{w}} (a : F ⟶ A) (b : F ⟶ B)
    (j : J) : (lift a b).app j ≫ CartesianMonoidalCategory.fst (A.obj j) (B.obj j) = a.app j :=
  congrArg (fun t => t.app j) (lift_fst a b)

/-- The second component of a pair of natural maps, level by level. -/
theorem lift_app_snd {J : Type} [Category.{0} J] {F A B : J ⥤ SSet.{w}} (a : F ⟶ A) (b : F ⟶ B)
    (j : J) : (lift a b).app j ≫ CartesianMonoidalCategory.snd (A.obj j) (B.obj j) = b.app j :=
  congrArg (fun t => t.app j) (lift_snd a b)

/-- Two composites of maps of levels agree as the maps of multi-indices do. -/
theorem level_square {n : ℕ} (X : NUpleSimplicialSpace.{w} n) {A B C D : Fin n → SimplexCategory}
    (p : B ⟶ A) (q : C ⟶ B) (p' : D ⟶ A) (q' : C ⟶ D) (h : q ≫ p = q' ≫ p') :
    X.map p.op ≫ X.map q.op = X.map p'.op ≫ X.map q'.op := by
  rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, h]

/-- An object pulled back twice is the object pulled back once. -/
theorem level_point {n : ℕ} (X : NUpleSimplicialSpace.{w} n) {B C : Fin n → SimplexCategory}
    (p : B ⟶ zeroIndex n) (q : C ⟶ B) (r : C ⟶ zeroIndex n) (x : X.Obj) :
    (X.map q.op).app (op ⦋0⦌) ((X.map p.op).app (op ⦋0⦌) x) = (X.map r.op).app (op ⦋0⦌) x := by
  rw [hom_zeroIndex_ext r (q ≫ p), op_comp, X.map_comp]
  rfl

/-- The map from the arrows of the extended simplicial space to those of the simplicial space,
at the lowest level. -/
def oneFoldArrows (X : NUpleSimplicialSpace.{w} 1) (x y : X.Obj) :
    ((oneFoldExtension X).homSpace x y).obj (op (zeroIndex 1)) ⟶
      (X.homSpace x y).obj (op (zeroIndex 0)) :=
  hoPullback.map (oneFoldConsMap X ⦋1⦌) (𝟙 _)
    (oneFoldConsMap X ⦋0⦌ ⊗ₘ oneFoldConsMap X ⦋0⦌)
    (by
      refine CartesianMonoidalCategory.hom_ext (C := SSet.{w}) _ _ ?_ ?_
      · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorHom_fst _ _)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_app_fst _ _ _))))).trans
          (Eq.trans ?_ ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (lift_app_fst _ _ _)))).symm)
        exact level_square X _ _ _ _
          (funext (Fin.cases (SimplexCategory.Hom.ext_zero_left _ _ rfl) fun i => i.elim0))
      · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorHom_snd _ _)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_app_snd _ _ _))))).trans
          (Eq.trans ?_ ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (lift_app_snd _ _ _)))).symm)
        exact level_square X _ _ _ _
          (funext (Fin.cases (SimplexCategory.Hom.ext_zero_left _ _ rfl) fun i => i.elim0)))
    (by
      refine CartesianMonoidalCategory.hom_ext (C := SSet.{w}) _ _ ?_ ?_
      · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorHom_fst _ _)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_app_fst _ _ _))))).trans
          (Eq.trans ?_ ((congrArg (· ≫ _) (Category.id_comp _)).trans
            (lift_app_fst (X.objPoint x) (X.objPoint y) (op (zeroIndex 0)))).symm)
        refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
        exact level_point X _ (oneFoldCons ⦋0⦌) _ x
      · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorHom_snd _ _)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_app_snd _ _ _))))).trans
          (Eq.trans ?_ ((congrArg (· ≫ _) (Category.id_comp _)).trans
            (lift_app_snd (X.objPoint x) (X.objPoint y) (op (zeroIndex 0)))).symm)
        refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
        exact level_point X _ (oneFoldCons ⦋0⦌) _ y)

/-- The vertex under the image of an arrow of the extension. -/
theorem oneFoldArrows_fst (X : NUpleSimplicialSpace.{w} 1) (x y : X.Obj) :
    oneFoldArrows X x y ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ oneFoldConsMap X ⦋1⦌ :=
  hoPullback.map_fst _ _ _ _ _

/-- The extension of a map to two directions, with the directions renumbered. -/
abbrev oneFoldExtensionMap {X Y : NUpleSimplicialSpace.{w} 1} (f : X ⟶ Y) :
    oneFoldExtension X ⟶ oneFoldExtension Y :=
  (renumberFunctor 1).map ((extensionFunctor 1).map f)

/-- Passing to the arrows of the simplicial space is natural. -/
theorem oneFoldArrows_naturality {X Y : NUpleSimplicialSpace.{w} 1} (f : X ⟶ Y) {x : X.Obj}
    {y : Y.Obj} (h : objMap f x = y) :
    (homSpaceMapOfEq (oneFoldExtensionMap f) (y' := (y : (oneFoldExtension Y).Obj)) h h).app
        (op (zeroIndex 1)) ≫ oneFoldArrows Y y y =
      oneFoldArrows X x x ≫ (homSpaceMapOfEq f h h).app (op (zeroIndex 0)) := by
  dsimp only [oneFoldArrows, homSpaceMapOfEq, hoPullbackFunctor.map]
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  have hn : ∀ K : SimplexCategory,
      (oneFoldExtensionMap f).app (op ((consFunctor 1).obj (K, zeroIndex 1))) ≫
        oneFoldConsMap Y K =
      oneFoldConsMap X K ≫ f.app (op ((consFunctor 0).obj (K, zeroIndex 0))) := fun K =>
    (f.naturality (oneFoldCons K).op).symm
  congr 1
  · exact hn ⦋1⦌
  · exact (tensorHom_comp_tensorHom _ _ _ _).trans
      ((congrArg₂ (fun p q => p ⊗ₘ q) (hn ⦋0⦌) (hn ⦋0⦌)).trans (tensorHom_comp_tensorHom _ _ _ _).symm)

end HigherBord
