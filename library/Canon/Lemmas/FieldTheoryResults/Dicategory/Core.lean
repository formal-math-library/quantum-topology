/-
Dicategory data of categories with the invertible 3-morphisms only.
-/
import Canon.Lemmas.StatementNotions.Dicategory.EqualEnds
import Mathlib.CategoryTheory.Core

/-!
# The invertible 3-morphisms of dicategory data

Dicategory data of categories stay such data when the category of 2-cells is replaced by its core:
0- and 1-cells have invertible morphisms already, and all structure isomorphisms are kept.

## Main definitions

* `FieldTheoryResults.Dicategory.Transformations.core`: the data with the invertible 3-morphisms only.
-/

universe u v

noncomputable section

namespace FieldTheoryResults.Dicategory

open CategoryTheory ConcreteTwoCategory StatementNotions

namespace InvertibleThreeCells

/-- Functors on both members give a functor of pairs with one image. -/
abbrev pairMap {A A' B D D' : Type*} [Category A] [Category A'] [Category B] [Category D]
    [Category D'] {F : A ⥤ B} {G : D ⥤ B} (p : A' ⥤ A) (q : D' ⥤ D) {F' : A' ⥤ B} {G' : D' ⥤ B}
    (hF : p ⋙ F = F') (hG : q ⋙ G = G') : StrictPullback F' G' ⥤ StrictPullback F G :=
  StrictPullback.lift (StrictPullback.π₁ F' G' ⋙ p) (StrictPullback.π₂ F' G' ⋙ q) (by
    subst hF hG
    exact StrictPullback.π₁_comp_eq)

/-- Pairs with one image have invertible morphisms when both members have. -/
theorem isIso_pair {A B D : Type*} [Category A] [Category B] [Category D] {F : A ⥤ B} {G : D ⥤ B}
    (hA : ∀ {x y : A} (m : x ⟶ y), IsIso m) (hD : ∀ {x y : D} (m : x ⟶ y), IsIso m)
    {x y : StrictPullback F G} (m : x ⟶ y) : IsIso m :=
  have := hA m.fst
  have := hD m.snd
  (StrictPullback.isoMk (asIso m.fst) (asIso m.snd) m.w).isIso_hom

variable (C : Transformations cat.{u, v})

/-- The 2-cells with their invertible morphisms. -/
abbrev twoCells : cat.{u, v}.Obj := ⟨Core C.C₂.carrier, PUnit.unit⟩

/-- Their inclusion. -/
abbrev inclusion : twoCells C ⟶ C.C₂ := ⟨Core.inclusion _, PUnit.unit⟩

/-- The morphisms of `twoCells` are invertible. -/
theorem isIso_twoCells {x y : (twoCells C).carrier} (m : x ⟶ y) : IsIso m :=
  inferInstanceAs (IsIso (C := Core C.C₂.carrier) m)

variable {C} in
/-- A family of 2-cells over a groupoid. -/
abbrev ofGroupoid {X : cat.{u, v}.Obj} (f : X ⟶ C.C₂)
    (h : ∀ {x y : X.carrier} (m : x ⟶ y), IsIso m) : X ⟶ twoCells C :=
  ⟨{  obj := fun x => ⟨Hom.obj f x⟩
      map := fun m => ⟨f.toFunctor.mapIso (@asIso _ _ _ _ m (h m))⟩
      map_id := fun x => Core.hom_ext (f.toFunctor.map_id x)
      map_comp := fun a b => Core.hom_ext (f.toFunctor.map_comp a b) }, PUnit.unit⟩

variable {C} in
/-- Natural isomorphisms of 2-cells form a 2-isomorphism. -/
theorem isTwoIso {X : cat.{u, v}.Obj} {f g : X ⟶ twoCells C}
    {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x} (h : ∀ {x y : X.carrier} (m : x ⟶ y),
      (Hom.map f m).iso.hom ≫ (φ y).hom.iso.hom = (φ x).hom.iso.hom ≫ (Hom.map g m).iso.hom) :
    IsTwoIso f g φ :=
  ⟨NatIso.ofComponents φ fun m => Core.hom_ext (h m), trivial, fun _ => rfl⟩

/-- The cells, with fewer morphisms of 2-cells. -/
def cells : Cells cat.{u, v} where
  C₀ := C.C₀
  C₁ := C.C₁
  C₂ := twoCells C
  s₀ := C.s₀
  t₀ := C.t₀
  s₁ := inclusion C ≫ C.s₁
  t₁ := inclusion C ≫ C.t₁
  target_source := congrArg (inclusion C ≫ ·) C.target_source
  target_target := congrArg (inclusion C ≫ ·) C.target_target
  isIso₀ := C.isIso₀
  isIso₁ := C.isIso₁
  fibration₁ := C.fibration₁
  fibration₂ h _ _ φ ψ hs ht := by
    obtain ⟨h', e, es, et, ws, wt⟩ := C.fibration₂ h.of φ ψ hs ht
    exact ⟨⟨h'⟩, Core.isoMk e, es, et, ws, wt⟩

/-- The vertically composable pairs. -/
abbrev pairs : (cells C).V ⟶ C.V :=
  ⟨pairMap (Core.inclusion _) (Core.inclusion _) rfl rfl, PUnit.unit⟩

/-- The pairs of a 2-cell and a 1-cell on its right. -/
abbrev rightPairs : (cells C).R ⟶ C.R :=
  ⟨pairMap (Core.inclusion _) (𝟭 _) rfl rfl, PUnit.unit⟩

/-- The pairs of a 1-cell and a 2-cell on its right. -/
abbrev leftPairs : (cells C).L ⟶ C.L :=
  ⟨pairMap (𝟭 _) (Core.inclusion _) rfl rfl, PUnit.unit⟩

/-- The structure functors. -/
abbrev operations : Operations cat.{u, v} where
  toCells := cells C
  id₁ := C.id₁
  id₁_source := C.id₁_source
  id₁_target := C.id₁_target
  hcomp := C.hcomp
  hcomp_source := C.hcomp_source
  hcomp_target := C.hcomp_target
  id₂ := ofGroupoid C.id₂ C.isIso₁
  id₂_source := C.id₂_source
  id₂_target := C.id₂_target
  vcomp := ofGroupoid (pairs C ≫ C.vcomp) (isIso_pair (isIso_twoCells C) (isIso_twoCells C))
  vcomp_source := congrArg (pairs C ≫ ·) C.vcomp_source
  vcomp_target := congrArg (pairs C ≫ ·) C.vcomp_target
  whiskerR := ofGroupoid (rightPairs C ≫ C.whiskerR) (isIso_pair (isIso_twoCells C) C.isIso₁)
  whiskerR_source := congrArg (rightPairs C ≫ ·) C.whiskerR_source
  whiskerR_target := congrArg (rightPairs C ≫ ·) C.whiskerR_target
  whiskerL := ofGroupoid (leftPairs C ≫ C.whiskerL) (isIso_pair C.isIso₁ (isIso_twoCells C))
  whiskerL_source := congrArg (leftPairs C ≫ ·) C.whiskerL_source
  whiskerL_target := congrArg (leftPairs C ≫ ·) C.whiskerL_target
  leftId := ofGroupoid C.leftId C.isIso₁
  leftId_source := C.leftId_source
  leftId_target := C.leftId_target
  rightId := ofGroupoid C.rightId C.isIso₁
  rightId_source := C.rightId_source
  rightId_target := C.rightId_target

end InvertibleThreeCells

open InvertibleThreeCells

/-- The data with the invertible 3-morphisms only: all structure isomorphisms are kept. -/
abbrev Transformations.core (C : Transformations cat.{u, v}) : Transformations cat.{u, v} where
  toOperations := operations C
  topId h := Core.isoMk (C.topId h.of)
  bottomId h := Core.isoMk (C.bottomId h.of)
  vassoc h k l e e' := Core.isoMk (C.vassoc h.of k.of l.of e e')
  expandR D E e := Core.isoMk (C.expandR D E e)
  expandL D E e := Core.isoMk (C.expandL D E e)
  topId_source h := C.topId_source h.of
  topId_target h := C.topId_target h.of
  bottomId_source h := C.bottomId_source h.of
  bottomId_target h := C.bottomId_target h.of
  vassoc_source h k l := C.vassoc_source h.of k.of l.of
  vassoc_target h k l := C.vassoc_target h.of k.of l.of
  expandR_source := C.expandR_source
  expandR_target := C.expandR_target
  expandL_source := C.expandL_source
  expandL_target := C.expandL_target
  topId_isTwoIso := isTwoIso fun m => naturality_of_isTwoIso C.topId_isTwoIso m.iso.hom
  bottomId_isTwoIso := isTwoIso fun m => naturality_of_isTwoIso C.bottomId_isTwoIso m.iso.hom
  vassoc_isTwoIso := isTwoIso fun m => naturality_of_isTwoIso C.vassoc_isTwoIso
    ((pairMap (pairs C).toFunctor (Core.inclusion _) rfl rfl).map m)
  expandR_isTwoIso := isTwoIso fun m => naturality_of_isTwoIso C.expandR_isTwoIso m
  expandL_isTwoIso := isTwoIso fun m => naturality_of_isTwoIso C.expandL_isTwoIso m
  dewhiskerR h k E e eE := Core.isoMk (C.dewhiskerR h.of k.of E e eE)
  dewhiskerL D h k e eD := Core.isoMk (C.dewhiskerL D h.of k.of e eD)
  switch h k e := Core.isoMk (C.switch h.of k.of e)
  dewhiskerR_source h k := C.dewhiskerR_source h.of k.of
  dewhiskerR_target h k := C.dewhiskerR_target h.of k.of
  dewhiskerL_source D h k := C.dewhiskerL_source D h.of k.of
  dewhiskerL_target D h k := C.dewhiskerL_target D h.of k.of
  switch_source h k := C.switch_source h.of k.of
  switch_target h k := C.switch_target h.of k.of
  dewhiskerR_isTwoIso := isTwoIso fun m => naturality_of_isTwoIso C.dewhiskerR_isTwoIso
    ((pairMap (pairs C).toFunctor (𝟭 _) rfl rfl).map m)
  dewhiskerL_isTwoIso := isTwoIso fun m => naturality_of_isTwoIso C.dewhiskerL_isTwoIso
    ((pairMap (leftPairs C).toFunctor (Core.inclusion _) rfl rfl).map m)
  switch_isTwoIso := isTwoIso fun m => naturality_of_isTwoIso C.switch_isTwoIso
    ((pairMap (Core.inclusion _) (Core.inclusion _) rfl rfl).map m)
  whiskerAssocR h E F e e' := Core.isoMk (C.whiskerAssocR h.of E F e e')
  whiskerAssocL D E k e e' := Core.isoMk (C.whiskerAssocL D E k.of e e')
  whiskerAssocM D h F e e' := Core.isoMk (C.whiskerAssocM D h.of F e e')
  hassoc := C.hassoc
  hassoc_source := C.hassoc_source
  hassoc_target := C.hassoc_target
  whiskerAssocR_source h := C.whiskerAssocR_source h.of
  whiskerAssocL_source D E k := C.whiskerAssocL_source D E k.of
  whiskerAssocM_source D h := C.whiskerAssocM_source D h.of
  whiskerAssocR_target h := C.whiskerAssocR_target h.of
  whiskerAssocL_target D E k := C.whiskerAssocL_target D E k.of
  whiskerAssocM_target D h := C.whiskerAssocM_target D h.of
  whiskerAssocR_isTwoIso := isTwoIso fun m => naturality_of_isTwoIso C.whiskerAssocR_isTwoIso
    ((pairMap (rightPairs C).toFunctor (𝟭 _) rfl rfl).map m)
  whiskerAssocL_isTwoIso := isTwoIso fun m => naturality_of_isTwoIso C.whiskerAssocL_isTwoIso
    ((pairMap (𝟭 _) (Core.inclusion _) rfl rfl).map m)
  whiskerAssocM_isTwoIso := isTwoIso fun m => naturality_of_isTwoIso C.whiskerAssocM_isTwoIso
    ((pairMap (leftPairs C).toFunctor (𝟭 _) rfl rfl).map m)
  hassoc_isTwoIso := C.hassoc_isTwoIso
  passL h := Core.isoMk (C.passL h.of)
  passR h := Core.isoMk (C.passR h.of)
  swap a := Core.isoMk (C.swap a)
  idExpandL D E e := Core.isoMk (C.idExpandL D E e)
  idExpandR D E e := Core.isoMk (C.idExpandR D E e)
  flip D E e := Core.isoMk (C.flip D E e)
  passL_source h := C.passL_source h.of
  passL_target h := C.passL_target h.of
  passR_source h := C.passR_source h.of
  passR_target h := C.passR_target h.of
  swap_source := C.swap_source
  swap_target := C.swap_target
  idExpandL_source := C.idExpandL_source
  idExpandL_target := C.idExpandL_target
  idExpandR_source := C.idExpandR_source
  idExpandR_target := C.idExpandR_target
  flip_source := C.flip_source
  flip_target := C.flip_target
  passL_isTwoIso := isTwoIso fun m => naturality_of_isTwoIso C.passL_isTwoIso m.iso.hom
  passR_isTwoIso := isTwoIso fun m => naturality_of_isTwoIso C.passR_isTwoIso m.iso.hom
  swap_isTwoIso := isTwoIso fun m => naturality_of_isTwoIso C.swap_isTwoIso m
  idExpandL_isTwoIso := isTwoIso fun m => naturality_of_isTwoIso C.idExpandL_isTwoIso m
  idExpandR_isTwoIso := isTwoIso fun m => naturality_of_isTwoIso C.idExpandR_isTwoIso m
  flip_isTwoIso := isTwoIso fun m => naturality_of_isTwoIso C.flip_isTwoIso m

end FieldTheoryResults.Dicategory
