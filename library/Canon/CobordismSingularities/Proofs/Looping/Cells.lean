import Canon.CobordismSingularities.Proofs.Looping.Restriction
import Canon.Lemmas.HigherCat.ClosedCells
import Canon.Lemmas.HigherCat.LoopDelooping

/-!
# The looping with no base point, and its map from a delooping

At each `⟨m⟩` the looping of a `Γ`-object with no base point chosen is the space of arrows with
both ends in the value at `⟨0⟩`.  A `Γ`-object maps strictly into the looping of its delooping:
the ends of an arrow of the delooping lie in its value at `⟨0⟩`.

## Main definitions

* `CobordismSingularities.Looping.loopCells C`: the looping with no base point.
* `CobordismSingularities.Looping.loopCellsMap f`: its functoriality.
* `CobordismSingularities.Looping.toLoopCells A`: the map into the looping of the delooping.
* `CobordismSingularities.Looping.loopRanToLoopCells M`: the comparison with the right Kan
  extension of a diagram.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  CobordismLow
open HigherCat.NUpleSimplicialSpace (curryMap relHom relHomMap relHomMap_id relHomMap_comp
  relHomMap_congr objMap homSpaceMapOfEq homSpaceToRelHom)

noncomputable section

namespace CobordismSingularities.Looping

variable {d : ℕ}

/-- A value of a map of `Γ` out of `⟨0⟩` followed by another is that of the composite. -/
theorem map_unitHom_comp (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)) {m m' : SegalGamma}
    (f : m ⟶ m') :
    C.map (SegalGamma.unitHom m) ≫ C.map f =
      𝟙 (C.obj (0 : ℕ)) ≫ C.map (SegalGamma.unitHom m') := by
  rw [← C.map_comp, Category.id_comp, SegalGamma.hom_zero_ext
    (SegalGamma.unitHom m ≫ f) (SegalGamma.unitHom m')]

/-- The looping with no base point: at `⟨m⟩` the arrows with both ends in the value at `⟨0⟩`. -/
def loopCells (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)) :
    SegalGamma ⥤ NUpleSimplicialSpace.{0} d where
  obj m := relHom (C.map (SegalGamma.unitHom m))
  map f := relHomMap (𝟙 _) (C.map f) (map_unitHom_comp C f)
  map_id m := (relHomMap_congr _ rfl (C.map_id m)).trans (relHomMap_id _)
  map_comp f g :=
    (relHomMap_congr (a' := 𝟙 (C.obj (0 : ℕ)) ≫ 𝟙 _) _ (Category.id_comp _).symm
      (C.map_comp f g)).trans
      (relHomMap_comp (𝟙 _) (C.map f) (map_unitHom_comp C f) (𝟙 _) (C.map g)
        (map_unitHom_comp C g))

/-- The map of loopings induced by a map of `Γ`-objects. -/
def loopCellsMap {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)} (f : C ⟶ C') :
    loopCells C ⟶ loopCells C' where
  app m := relHomMap (f.app (0 : ℕ)) (f.app m) (f.naturality _)
  naturality m m' g :=
    (relHomMap_comp (𝟙 _) (C.map g) (map_unitHom_comp C g) (f.app (0 : ℕ)) (f.app m')
      (f.naturality (SegalGamma.unitHom m'))).symm.trans
      ((relHomMap_congr (a' := f.app (0 : ℕ) ≫ 𝟙 _) (b' := f.app m ≫ C'.map g) _
          ((Category.id_comp _).trans (Category.comp_id _).symm) (f.naturality g)).trans
        (relHomMap_comp (f.app (0 : ℕ)) (f.app m) (f.naturality (SegalGamma.unitHom m))
          (𝟙 _) (C'.map g) (map_unitHom_comp C' g)))

/-- A square of maps carries the arrows between images of objects to those between their
images. -/
theorem homSpaceMapOfEq_comp_homSpaceToRelHom {U X U' X' : NUpleSimplicialSpace.{0} (d + 1)}
    {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') (e e' : U.Obj)
    (he : objMap b (objMap u e) = objMap u' (objMap a e))
    (he' : objMap b (objMap u e') = objMap u' (objMap a e')) :
    homSpaceMapOfEq b he he' ≫ homSpaceToRelHom u' (objMap a e) (objMap a e') =
      homSpaceToRelHom u e e' ≫ relHomMap a b h := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  apply hoPullbackFunctor.map_congr
  · rw [Category.comp_id, Category.id_comp]
  · rw [Category.id_comp, lift_map, NUpleSimplicialSpace.objPoint_comp_curryMap,
      NUpleSimplicialSpace.objPoint_comp_curryMap]
  · rw [Category.comp_id, Category.id_comp]

/-- Any two morphisms of `Γ` into a copy of `⟨0⟩` are equal. -/
theorem hom_ext_of_eq_zero {m : SegalGamma} {j : ℕ} (hj : j = 0)
    (f g : m ⟶ (j : SegalGamma)) : f = g := by
  subst hj
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  exact Subsingleton.elim (α := Fin 1) _ _

/-- The morphism of `Γ` onto a copy of `⟨0⟩`. -/
def toOrigin (m : SegalGamma) (j : ℕ) : m ⟶ (j : SegalGamma) :=
  InducedCategory.homMk { toFun := fun _ ↦ (0 : Fin (j + 1)), map_point := rfl }

/-- A lift into homotopy fibre products composed before is one composed after, when both legs
agree. -/
theorem comp_lift_eq_lift_map {J : Type} [SmallCategory J]
    {W W' F G H F' G' H' : J ⥤ SSet.{0}}
    {a : W ⟶ F} {b : W ⟶ G} {f : F ⟶ H} {g : G ⟶ H} {a' : W' ⟶ F'} {b' : W' ⟶ G'}
    {f' : F' ⟶ H'} {g' : G' ⟶ H'} (k : W ⟶ W') (w : a ≫ f = b ≫ g) (w' : a' ≫ f' = b' ≫ g')
    (x : F ⟶ F') (y : G ⟶ G') (z : H ⟶ H') (hf : f ≫ z = x ≫ f') (hg : g ≫ z = y ≫ g')
    (h₁ : k ≫ a' = a ≫ x) (h₂ : k ≫ b' = b ≫ y) :
    k ≫ hoPullbackFunctor.lift w' =
      hoPullbackFunctor.lift w ≫ hoPullbackFunctor.map x y z hf hg := by
  ext j : 2
  have e₁ := hoPullback.comp_lift (a := a'.app j) (b := b'.app j) (f := f'.app j) (g := g'.app j)
    (by rw [← NatTrans.comp_app, ← NatTrans.comp_app, w']) (k.app j)
  have e₂ := hoPullback.lift_map (a := a.app j) (b := b.app j) (f := f.app j) (g := g.app j)
    (f' := f'.app j) (g' := g'.app j) (by rw [← NatTrans.comp_app, ← NatTrans.comp_app, w])
    (x.app j) (y.app j) (z.app j) (by rw [← NatTrans.comp_app, ← NatTrans.comp_app, hf])
    (by rw [← NatTrans.comp_app, ← NatTrans.comp_app, hg])
  refine (e₁.trans ?_).trans e₂.symm
  exact hoPullback.lift_congr (p := k.app j ≫ a'.app j) (q := k.app j ≫ b'.app j) _
    (congrArg (fun t ↦ t.app j) h₁) (congrArg (fun t ↦ t.app j) h₂)

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} d)

/-- The value of a `Γ`-object at `⟨m⟩` as arrows of the delooping at `⟨m⟩`. -/
def toArrows : A ⟶ delooping A ⋙ splitFirst d ⋙ (evaluation _ _).obj (op ⦋1⦌) :=
  A.leftUnitor.inv ≫ Functor.whiskerRight SegalGamma.oneSmashRightIso.inv A ≫
    (deloopingArrowsIso A).inv

/-- The base of a value of a `Γ`-object as objects of the delooping at `⟨0⟩`. -/
def toBase (m : SegalGamma) : A.obj m ⟶ ((delooping A).obj (0 : ℕ)).curry.obj (op ⦋0⦌) :=
  A.map (toOrigin m _) ≫
    (joinFirstCurryObjIso (SegalGamma.ofSimplex ⋙ SegalGamma.smashRight.obj (0 : ℕ) ⋙ A) ⦋0⦌).hom

/-- The map into the objects of the delooping at `⟨m⟩` through an arrow depends on no choice. -/
theorem toArrows_comp_const (m : SegalGamma) (i : Fin 2) :
    (toArrows A).app m ≫
        ((delooping A).obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
      toBase A m ≫
        (curryMap ((delooping A).map (SegalGamma.unitHom m))).app (op ⦋0⦌) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  let v := (SegalGamma.smashRight.obj m).map
    (SegalGamma.ofSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
  let w := (SegalGamma.smashRight.map (SegalGamma.unitHom m)).app
    (SegalGamma.ofSimplex.obj (op ⦋0⦌))
  let o := SegalGamma.oneSmashRightIso.inv.app m
  let B := (SegalGamma.smashRight.obj m).obj (SegalGamma.ofSimplex.obj (op ⦋0⦌))
  show (𝟙 _ ≫ (A.map o).app K ≫ 𝟙 _) ≫ (A.map v).app K ≫ (A.obj B).map (𝟙 K) =
    ((A.map (toOrigin m _)).app K ≫ 𝟙 _) ≫ (A.map w).app K
  rw [CategoryTheory.Functor.map_id]
  have key : A.map o ≫ A.map v = A.map (toOrigin m _) ≫ A.map w :=
    (A.map_comp o v).symm.trans ((congrArg A.map
      (hom_ext_of_eq_zero (Nat.zero_mul _) (o ≫ v) (toOrigin m _ ≫ w))).trans (A.map_comp _ _))
  exact ((congrArg₂ (· ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))
    (Category.comp_id _)).trans (congrArg (fun t ↦ t.app K) key)).trans
      (congrArg (· ≫ _) (Category.comp_id _).symm)

/-- A value of a `Γ`-object as arrows of the delooping with both ends at `⟨0⟩`. -/
def toLoopCellsApp (m : SegalGamma) : A.obj m ⟶ (loopCells (delooping A)).obj m :=
  hoPullbackFunctor.lift (a := (toArrows A).app m) (b := lift (toBase A m) (toBase A m)) (by
    rw [lift_map]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
        ((toArrows_comp_const A m 0).trans (lift_fst _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
        ((toArrows_comp_const A m 1).trans (lift_snd _ _).symm)))

/-- The base of the values is natural in `⟨m⟩`. -/
theorem map_comp_toBase {m m' : SegalGamma} (g : m ⟶ m') :
    A.map g ≫ toBase A m' = toBase A m ≫ (curryMap (𝟙 ((delooping A).obj (0 : ℕ)))).app (op ⦋0⦌) :=
  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((A.map_comp g _).symm.trans
    (congrArg A.map (hom_ext_of_eq_zero (Nat.zero_mul _) _ (toOrigin m _)))))).trans
      ((Category.comp_id (toBase A m)).symm.trans (congrArg (toBase A m ≫ ·)
        (congrArg (fun t : ((delooping A).obj (0 : ℕ)).curry ⟶ _ ↦ t.app (op ⦋0⦌))
          (HigherCat.NUpleSimplicialSpace.curryMap_id ((delooping A).obj (0 : ℕ)))).symm))

/-- A `Γ`-object maps strictly into the looping of its delooping. -/
def toLoopCells : A ⟶ loopCells (delooping A) where
  app := toLoopCellsApp A
  naturality m m' g := by
    have hb : A.map g ≫ lift (toBase A m') (toBase A m') = lift (toBase A m) (toBase A m) ≫
        ((curryMap (𝟙 ((delooping A).obj (0 : ℕ)))).app (op ⦋0⦌) ⊗ₘ
          (curryMap (𝟙 ((delooping A).obj (0 : ℕ)))).app (op ⦋0⦌)) := by
      rw [comp_lift, lift_map, map_comp_toBase]
    dsimp only [toLoopCellsApp, loopCells, relHomMap]
    apply comp_lift_eq_lift_map
    · exact (toArrows A).naturality g
    · exact hb

/-- The looping of the delooping of a right Kan extension, mapped to the diagram itself. -/
def deloopingRanCounit (M : Local.Diagram (d + 1)) :
    delooping (Functor.curry.obj (loopRan M)) ⟶ Functor.curry.obj M :=
  CategoryTheory.Functor.currying.unitIso.hom.app _ ≫
    Functor.curry.map ((uncurryDeloopingIso _).hom ≫
      Functor.whiskerLeft (deloopIndex d)
        (CategoryTheory.Functor.currying.counitIso.hom.app (loopRan M)) ≫
        (loopRanAdjunction d).counit.app M)

/-- The comparison of the right Kan extension of a diagram with its looping. -/
def loopRanToLoopCells (M : Local.Diagram (d + 1)) :
    Functor.curry.obj (loopRan M) ⟶ loopCells (Functor.curry.obj M) :=
  toLoopCells _ ≫ loopCellsMap (deloopingRanCounit M)

end CobordismSingularities.Looping
