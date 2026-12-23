/-
The first direction of a symmetric monoidal n-fold Segal space and its homotopy categories.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.Homotopy
import Canon.HigherCat.NFold
import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows

/-!
# Adjoints in a bar construction as adjunctions in homotopy categories

The bar construction of an n-uple simplicial space over Segal's category has, in its first two
directions, only the levels `(k, 0, …, 0)` of the values.  These form a diagram of 1-uple
simplicial spaces, and each has a functor to the homotopy category of the value it comes from,
natural in the pointed map.  So an adjoint pair in the bar construction gives an adjunction cell
in the homotopy categories of the values.

* `FusionFieldTheory.lineFunctor`: the levels `(k, 0, …, 0)` as a 1-uple simplicial space.
* `FusionFieldTheory.fromLine`: the functor to the homotopy category, with
  `FusionFieldTheory.fromLine_naturality`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DualLink (AdjunctionData image edge face)

namespace FusionFieldTheory

variable {n : ℕ}

/-- The levels `(k, 0, …, 0)` of an (n+1)-uple simplicial space, as a 1-uple one. -/
abbrev lineFunctor (n : ℕ) : NUpleSimplicialSpace.{u} (n + 1) ⥤ NUpleSimplicialSpace.{u} 1 where
  obj X := ofSimplicial.obj X.zeroSlice
  map f := ofSimplicial.map
    (Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op (zeroIndex n))))
  map_id X := by
    ext : 2
    rfl
  map_comp f g := by
    ext : 2
    rfl

variable {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- An object of the levels `(k, 0, …, 0)` as an object of the space. -/
def objectOf (X : NUpleSimplicialSpace.{u} (n + 1)) (y : ((lineFunctor n).obj X).Obj) : X.Obj :=
  (X.map (Quiver.Hom.op (X := zeroIndex (n + 1)) (Y := (consFunctor n).obj (⦋0⦌, zeroIndex n))
    (fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i))).app (op ⦋0⦌) y

/-- The point of an object read back is the object of the line. -/
theorem objZero_objectOf (y : ((lineFunctor n).obj X).Obj) : X.objZero (objectOf X y) = y := by
  let g : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
  let t := toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))
  have h : X.map g.op ≫ X.map t.op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, show t ≫ g = 𝟙 _ from funext (Fin.cases
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
      fun _ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _), op_id, X.map_id]
  exact congrArg (fun f => f.app (op ⦋0⦌) y) h

/-- The object read back from the point of an object is the object. -/
theorem objectOf_objZero (x : X.Obj) : objectOf X (X.objZero x) = x := by
  have h : X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op ≫
      X.map (Quiver.Hom.op (X := zeroIndex (n + 1))
        (Y := (consFunctor n).obj (⦋0⦌, zeroIndex n))
        (fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i)) = 𝟙 _ :=
    (X.map_comp _ _).symm.trans ((congrArg X.map (congrArg Quiver.Hom.op
      (hom_zeroIndex_ext _ (𝟙 _)))).trans (X.map_id _))
  exact congrArg (fun f => f.app (op ⦋0⦌) x) h

/-- The point of an object of the line, as a point of the space. -/
theorem line_objZero (y : ((lineFunctor n).obj X).Obj) :
    ((lineFunctor n).obj X).objZero y = X.objZero (objectOf X y) :=
  (ofSimplicial_objZero X.zeroSlice y).trans (objZero_objectOf y).symm

/-- Reading objects back commutes with maps. -/
theorem objectOf_objMap {Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    (y : ((lineFunctor n).obj X).Obj) :
    objectOf Y (objMap ((lineFunctor n).map f) y) = objMap f (objectOf X y) :=
  (congrArg (fun t => t.app (op ⦋0⦌) y) (f.naturality
    (Quiver.Hom.op (X := zeroIndex (n + 1)) (Y := (consFunctor n).obj (⦋0⦌, zeroIndex n))
      (fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i)))).symm

/-- The morphism of an arrow between the points of two named objects. -/
noncomputable def classOf {p q : (X.zeroSlice _⦋0⦌) _⦋0⦌} {x y : X.Obj}
    (hp : p = X.objZero x) (hq : q = X.objZero y) (a : (mapSpace X.zeroSlice p q) _⦋0⦌) :
    hoCat.mk x ⟶ hoCat.mk y :=
  match p, q, hp, hq with
  | _, _, rfl, rfl => hoCat.homMk a

/-- The morphism of an arrow depends on its component only. -/
theorem classOf_congr {p q : (X.zeroSlice _⦋0⦌) _⦋0⦌} {x y : X.Obj}
    (hp : p = X.objZero x) (hq : q = X.objZero y) {a b : (mapSpace X.zeroSlice p q) _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) : classOf hp hq a = classOf hp hq b := by
  subst hp hq
  exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq h)

/-- The morphism of an identity arrow is an identity. -/
theorem classOf_idPoint {p : (X.zeroSlice _⦋0⦌) _⦋0⦌} {x : X.Obj} (hp : p = X.objZero x) :
    classOf hp hp (mapSpace.idPoint X.zeroSlice p) = 𝟙 _ := by
  subst hp
  rw [← X.idHom_eq_idPoint]
  exact hoCat.homMk_idHom x

/-- The morphism of the composite of a witness is the composite of those of its sides. -/
theorem classOf_comp {p q r : (X.zeroSlice _⦋0⦌) _⦋0⦌} {x y z : X.Obj}
    (hp : p = X.objZero x) (hq : q = X.objZero y) (hr : r = X.objZero z)
    (t : (compSpace X.zeroSlice p q r) _⦋0⦌) :
    classOf hp hq ((compSpace.first X.zeroSlice p q r).app (op ⦋0⦌) t) ≫
        classOf hq hr ((compSpace.second X.zeroSlice p q r).app (op ⦋0⦌) t) =
      classOf hp hr ((compSpace.composite X.zeroSlice p q r).app (op ⦋0⦌) t) := by
  subst hp hq hr
  exact hoCat.homMk_comp (X := X) (x := x) (y := y) (z := z) t

/-- The composition witnesses of a 1-uple space are those of its slice: first side. -/
private theorem first_eq {Y : NUpleSimplicialSpace.{u} 1} (x y z : Y.Obj)
    (t : (Y.compSpace x y z).Obj) : objMap (Y.compFirst x y z) t =
      (compSpace.first Y.zeroSlice (Y.objZero x) (Y.objZero y) (Y.objZero z)).app (op ⦋0⦌) t :=
  rfl

/-- The composition witnesses of a 1-uple space are those of its slice: second side. -/
private theorem second_eq {Y : NUpleSimplicialSpace.{u} 1} (x y z : Y.Obj)
    (t : (Y.compSpace x y z).Obj) : objMap (Y.compSecond x y z) t =
      (compSpace.second Y.zeroSlice (Y.objZero x) (Y.objZero y) (Y.objZero z)).app (op ⦋0⦌) t :=
  rfl

/-- The composition witnesses of a 1-uple space are those of its slice: composite. -/
private theorem composite_eq {Y : NUpleSimplicialSpace.{u} 1} (x y z : Y.Obj)
    (t : (Y.compSpace x y z).Obj) : objMap (Y.compComposite x y z) t =
      (compSpace.composite Y.zeroSlice (Y.objZero x) (Y.objZero y) (Y.objZero z)).app (op ⦋0⦌) t :=
  rfl

/-- An arrow of the line as a morphism of the space. -/
noncomputable def lineClass (x y : ((lineFunctor n).obj X).Obj)
    (a : (mapSpace ((lineFunctor n).obj X).zeroSlice (((lineFunctor n).obj X).objZero x)
      (((lineFunctor n).obj X).objZero y)) _⦋0⦌) :
    hoCat.mk (objectOf X x) ⟶ hoCat.mk (objectOf X y) :=
  classOf (X := X) (line_objZero x) (line_objZero y) a

/-- These morphisms compose along witnesses. -/
theorem lineClass_comp (x y z : ((lineFunctor n).obj X).Obj)
    (t : (HigherCat.compSpace ((lineFunctor n).obj X).zeroSlice
      (((lineFunctor n).obj X).objZero x) (((lineFunctor n).obj X).objZero y)
      (((lineFunctor n).obj X).objZero z)) _⦋0⦌) :
    lineClass x y ((compSpace.first ((lineFunctor n).obj X).zeroSlice _ _ _).app (op ⦋0⦌) t) ≫
        lineClass y z
          ((compSpace.second ((lineFunctor n).obj X).zeroSlice _ _ _).app (op ⦋0⦌) t) =
      lineClass x z
        ((compSpace.composite ((lineFunctor n).obj X).zeroSlice _ _ _).app (op ⦋0⦌) t) :=
  classOf_comp (X := X) (line_objZero x) (line_objZero y) (line_objZero z) t

variable (X)

/-- The functor from the homotopy category of the levels `(k, 0, …, 0)` to that of the space. -/
noncomputable def fromLine : hoCat ((lineFunctor n).obj X) ⥤ hoCat X :=
  hoCat.lift (fun y => hoCat.mk (objectOf X y))
    (fun x y => Quot.lift (fun a => lineClass x y a) fun _ _ h => classOf_congr _ _ h)
    (fun x => by
      refine (congrArg (lineClass x x) (((lineFunctor n).obj X).idHom_eq_idPoint x)).trans ?_
      exact classOf_idPoint (line_objZero x))
    (fun x y z t => (congrArg₂ (fun a b => lineClass x y a ≫ lineClass y z b)
      (first_eq x y z t) (second_eq x y z t)).trans
        ((lineClass_comp x y z t).trans (congrArg (lineClass x z) (composite_eq x y z t).symm)))

/-- The value on an arrow. -/
theorem fromLine_map_homMk {x y : ((lineFunctor n).obj X).Obj}
    (a : (((lineFunctor n).obj X).homSpace x y).Obj) :
    (fromLine X).map (hoCat.homMk a) = lineClass x y a :=
  hoCat.lift_map_homMk _ _ _ _ a

variable {X}

/-- The point of an image is the image of the point. -/
theorem map_objZero {m : ℕ} {X Y : NUpleSimplicialSpace.{u} (m + 1)} (f : X ⟶ Y) (x : X.Obj) :
    ((Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op (zeroIndex m)))).app (op ⦋0⦌)).app
        (op ⦋0⦌) (X.objZero x) = Y.objZero (objMap f x) :=
  congrArg (fun t => t.app (op ⦋0⦌) x)
    (f.naturality (toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m))).op)

/-- At the zero index the maps on spaces of arrows are those of the slices. -/
theorem map_heq_homSpaceMap {m : ℕ} {X Y : NUpleSimplicialSpace.{u} (m + 1)} (f : X ⟶ Y)
    {x y : X.Obj} (a : (X.homSpace x y).Obj) :
    HEq ((mapSpace.map
      (Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op (zeroIndex m))))
        (X.objZero x) (X.objZero y)).app (op ⦋0⦌) a) (objMap (homSpaceMap f x y) a) := by
  let σ : X.zeroSlice ⟶ Y.zeroSlice :=
    Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op (zeroIndex m)))
  have key : ∀ (x' y' : (Y.zeroSlice _⦋0⦌) _⦋0⦌) (hg :
      CartesianMonoidalCategory.lift (SSet.const (X.objZero x)) (SSet.const (X.objZero y)) ≫
          MonoidalCategoryStruct.tensorHom (σ.app (op ⦋0⦌)) (σ.app (op ⦋0⦌)) =
        𝟙 (Δ[0] : SSet.{u}) ≫
          CartesianMonoidalCategory.lift (SSet.const x') (SSet.const y')),
      x' = Y.objZero (objMap f x) → y' = Y.objZero (objMap f y) →
      HEq ((hoPullback.map
        (f := CartesianMonoidalCategory.lift
          (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
        (f' := CartesianMonoidalCategory.lift
          (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
        (σ.app (op ⦋1⦌)) (𝟙 _) _
        (by rw [CartesianMonoidalCategory.lift_map, CartesianMonoidalCategory.comp_lift]
            exact congrArg₂ CartesianMonoidalCategory.lift (σ.naturality _) (σ.naturality _))
        hg).app (op ⦋0⦌) a) (objMap (homSpaceMap f x y) a) := by
    rintro _ _ hg rfl rfl
    rfl
  exact key _ _ _ (map_objZero f x) (map_objZero f y)

/-- The image of the morphism of an arrow is the morphism of the image. -/
theorem map_classOf {Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    {p q : (X.zeroSlice _⦋0⦌) _⦋0⦌} {x y : X.Obj} (hp : p = X.objZero x) (hq : q = X.objZero y)
    (a : (mapSpace X.zeroSlice p q) _⦋0⦌)
    {p' q' : (Y.zeroSlice _⦋0⦌) _⦋0⦌} (hp' : p' = Y.objZero (objMap f x))
    (hq' : q' = Y.objZero (objMap f y)) (b : (mapSpace Y.zeroSlice p' q') _⦋0⦌)
    (hb : HEq ((mapSpace.map (Functor.whiskerRight (curryMap f)
      ((evaluation _ _).obj (op (zeroIndex n)))) p q).app (op ⦋0⦌) a) b) :
    (hoCat.map f).map (classOf hp hq a) = classOf hp' hq' b := by
  subst hp hq hp' hq'
  exact (hoCat.map_map_homMk f a).trans
    (congrArg hoCat.homMk (eq_of_heq ((map_heq_homSpaceMap f a).symm.trans hb)))

/-- Morphisms of arrows of the line go to those of their images. -/
theorem map_lineClass {Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    (x y : ((lineFunctor n).obj X).Obj)
    (a : (mapSpace ((lineFunctor n).obj X).zeroSlice (((lineFunctor n).obj X).objZero x)
      (((lineFunctor n).obj X).objZero y)) _⦋0⦌)
    (b : (mapSpace ((lineFunctor n).obj Y).zeroSlice
      (((lineFunctor n).obj Y).objZero (objMap ((lineFunctor n).map f) x))
      (((lineFunctor n).obj Y).objZero (objMap ((lineFunctor n).map f) y))) _⦋0⦌)
    (hb : HEq ((mapSpace.map (X := ((lineFunctor n).obj X).zeroSlice)
      (X' := ((lineFunctor n).obj Y).zeroSlice) (Functor.whiskerRight (curryMap f)
        ((evaluation _ _).obj (op (zeroIndex n))))
      (((lineFunctor n).obj X).objZero x) (((lineFunctor n).obj X).objZero y)).app (op ⦋0⦌) a) b) :
    HEq ((hoCat.map f).map (lineClass x y a))
      (lineClass (objMap ((lineFunctor n).map f) x) (objMap ((lineFunctor n).map f) y) b) := by
  have key : ∀ {p q : (Y.zeroSlice _⦋0⦌) _⦋0⦌} {x y x' y' : Y.Obj} (hp : p = Y.objZero x)
      (hq : q = Y.objZero y) (hp' : p = Y.objZero x') (hq' : q = Y.objZero y')
      (c : (mapSpace Y.zeroSlice p q) _⦋0⦌), x = x' → y = y' →
        HEq (classOf hp hq c) (classOf hp' hq' c) := by
    rintro p q x y _ _ hp hq hp' hq' c rfl rfl
    rfl
  refine HEq.trans (heq_of_eq (map_classOf (X := X) (Y := Y) f
    (p := ((lineFunctor n).obj X).objZero x) (q := ((lineFunctor n).obj X).objZero y)
    (line_objZero x) (line_objZero y) a
    (p' := ((lineFunctor n).obj Y).objZero (objMap ((lineFunctor n).map f) x))
    (q' := ((lineFunctor n).obj Y).objZero (objMap ((lineFunctor n).map f) y))
    ((line_objZero _).trans (congrArg Y.objZero (objectOf_objMap f x)))
    ((line_objZero _).trans (congrArg Y.objZero (objectOf_objMap f y))) b hb)) ?_
  exact key _ _ _ _ b (objectOf_objMap f x).symm (objectOf_objMap f y).symm

/-- The functors to the homotopy categories commute with maps. -/
theorem fromLine_naturality {Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) :
    fromLine X ⋙ hoCat.map f = hoCat.map ((lineFunctor n).map f) ⋙ fromLine Y :=
  hoCat.functor_ext (fun y => congrArg hoCat.mk (objectOf_objMap f y).symm) fun x y a =>
    (heq_of_eq (congrArg (hoCat.map f).map (fromLine_map_homMk X a))).trans
      ((map_lineClass f x y a (objMap (homSpaceMap ((lineFunctor n).map f) x y) a)
        (map_heq_homSpaceMap ((lineFunctor n).map f) a)).trans
        (heq_of_eq ((congrArg (fromLine Y).map
          (hoCat.map_map_homMk ((lineFunctor n).map f) a)).trans (fromLine_map_homMk Y _)).symm))

end FusionFieldTheory
