/-
Dicategory data of categories with the opposite categories.
-/
import Canon.FieldTheoryResults.Dicategory
import Mathlib.CategoryTheory.Opposites

/-!
# Opposite dicategory data

Dicategory data of categories stay such data when each category of cells is replaced by its
opposite: the 3-morphisms are reversed, while 1-morphisms and 2-morphisms keep their direction.

## Main definitions

* `FieldTheoryResults.Dicategory.Transformations.opposite`: the data with the 3-morphisms in the other
  direction.
-/

universe u v

noncomputable section

namespace FieldTheoryResults

open CategoryTheory ConcreteTwoCategory Opposite

namespace ConcreteTwoCategory

/-- The opposite category. -/
@[reducible]
def oppositeObj (X : cat.{u, v}.Obj) : cat.{u, v}.Obj := ⟨X.carrierᵒᵖ, PUnit.unit⟩

/-- A functor, between the opposite categories. -/
@[reducible]
def oppositeHom {X Y : cat.{u, v}.Obj} (f : X ⟶ Y) : oppositeObj X ⟶ oppositeObj Y :=
  ⟨f.toFunctor.op, PUnit.unit⟩

/-- Morphisms of categories with one functor are equal. -/
theorem hom_eq_of_functor_eq {X Y : cat.{u, v}.Obj} {f g : X ⟶ Y}
    (h : f.toFunctor = g.toFunctor) : f = g :=
  hom_eq_of_sigma (Sigma.ext h HEq.rfl)

/-- An isomorphism, with its morphisms reversed. -/
abbrev turn {A : Type*} [Category A] {x y : A} (i : x ≅ y) : op x ≅ op y := i.op.symm

/-- Isomorphisms over identities stay so when they are reversed. -/
theorem isEqToHom_turn {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {x y : A} {i : x ≅ y}
    (h : IsEqToHom (F.map i.hom)) : IsEqToHom (F.op.map (turn i).hom) := by
  obtain ⟨e, he⟩ := IsEqToHom.isoInv (i := F.mapIso i) h
  refine ⟨congrArg op e.symm, ?_⟩
  change (F.map i.inv).op = _
  rw [show F.map i.inv = eqToHom e from he, eqToHom_op]

/-- Morphisms that agree up to equalities of objects stay so when they are reversed. -/
theorem isEqUpTo_op {A : Type*} [Category A] {x y x' y' : A} {f : x ⟶ y} {g : x' ⟶ y'}
    (h : IsEqUpTo f g) : IsEqUpTo f.op g.op := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, by simp⟩

/-- An isomorphism over another one stays so when both are reversed. -/
theorem isEqUpTo_turn {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {x y : A} {i : x ≅ y}
    {x' y' : B} {j : x' ≅ y'} (h : IsEqUpTo (F.map i.hom) j.hom) :
    IsEqUpTo (F.op.map (turn i).hom) (turn j).hom :=
  isEqUpTo_op (IsEqUpTo.isoInv (i := F.mapIso i) h)

/-- Reversed isomorphisms with one image have one image. -/
theorem isEqUpTo_unturn {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {x y x' y' : Aᵒᵖ}
    {i : x ≅ y} {j : x' ≅ y'} (h : IsEqUpTo (F.op.map i.hom) (F.op.map j.hom)) :
    IsEqUpTo (F.map i.unop.symm.hom) (F.map j.unop.symm.hom) := by
  refine IsEqUpTo.isoInv (i := F.mapIso i.unop) (j := F.mapIso j.unop) ?_
  obtain ⟨e, e', h⟩ := h
  refine ⟨op_injective e'.symm, op_injective e.symm, Quiver.Hom.op_inj ?_⟩
  simpa using h

/-- A lift of an isomorphism, reversed, is a lift of the reversed isomorphism. -/
theorem turn_lift {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {x y : A} (e : x ≅ y)
    {b : Bᵒᵖ} (φ : op (F.obj x) ≅ b) (h : F.obj y = b.unop)
    (w : F.map e.hom ≫ eqToHom h = φ.unop.symm.hom) :
    F.op.map (turn e).hom ≫ eqToHom (congrArg op h) = φ.hom := by
  have h' : φ.unop.hom = eqToHom h.symm ≫ F.map e.inv := by
    rw [← cancel_mono φ.unop.inv, Iso.hom_inv_id, show φ.unop.inv = _ from w.symm]
    simp
  change (F.map e.inv).op ≫ _ = φ.unop.hom.op
  rw [h', op_comp, eqToHom_op]

/-- An invertible 2-morphism of categories gives one between the opposite functors. -/
theorem IsTwoIso.opposite {X Y : cat.{u, v}.Obj} {f g : X ⟶ Y} {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x}
    (h : IsTwoIso f g φ) {X' : cat.{u, v}.Obj} (p : X'.carrier ⥤ X.carrierᵒᵖ)
    {f' g' : X' ⟶ oppositeObj Y} (hf : p ⋙ f.toFunctor.op = f'.toFunctor)
    (hg : p ⋙ g.toFunctor.op = g'.toFunctor) {φ' : ∀ x, Hom.obj f' x ≅ Hom.obj g' x}
    (hφ : ∀ x : X'.carrier, HEq (φ' x) (turn (φ (p.obj x).unop))) : IsTwoIso f' g' φ' := by
  obtain ⟨f', ⟨⟩⟩ := f'
  obtain ⟨g', ⟨⟩⟩ := g'
  dsimp only at hf hg
  subst hf hg
  obtain ⟨a, -, ha⟩ := h
  refine ⟨Functor.isoWhiskerLeft p (NatIso.op a).symm, trivial, fun x => ?_⟩
  rw [eq_of_heq (hφ x), ← ha]
  rfl

/-- Pairs of reversed morphisms. -/
def pairs {A B D : Type*} [Category A] [Category B] [Category D] (F : A ⥤ B) (G : D ⥤ B) :
    StrictPullback F.op G.op ⥤ (StrictPullback F G)ᵒᵖ where
  obj x := op ⟨x.fst.unop, x.snd.unop, op_injective x.eq⟩
  map {x y} m := Quiver.Hom.op
    { fst := m.fst.unop
      snd := m.snd.unop
      w := by
        have h := congrArg Quiver.Hom.unop m.w
        simp only [unop_comp, eqToHom_unop, Functor.op_map, Quiver.Hom.unop_op] at h
        rw [← cancel_epi (eqToHom (op_injective y.eq).symm), ← Category.assoc, h]
        simp }

/-- Pairs of reversed morphisms, through functors to both members. -/
abbrev pairsOf {A B D A' D' : Type*} [Category A] [Category B] [Category D] [Category A']
    [Category D'] {F : A ⥤ B} {G : D ⥤ B} (P : A' ⥤ Aᵒᵖ) (Q : D' ⥤ Dᵒᵖ) {F' : A' ⥤ Bᵒᵖ}
    {G' : D' ⥤ Bᵒᵖ} (hF : P ⋙ F.op = F') (hG : Q ⋙ G.op = G') :
    StrictPullback F' G' ⥤ (StrictPullback F G)ᵒᵖ :=
  StrictPullback.lift (StrictPullback.π₁ F' G' ⋙ P) (StrictPullback.π₂ F' G' ⋙ Q) (by
    subst hF hG
    exact StrictPullback.π₁_comp_eq) ⋙ pairs F G

end ConcreteTwoCategory

namespace Dicategory

/-- The cells, with reversed morphisms. -/
@[reducible]
def Cells.opposite (C : Cells cat.{u, v}) : Cells cat.{u, v} where
  C₀ := oppositeObj C.C₀
  C₁ := oppositeObj C.C₁
  C₂ := oppositeObj C.C₂
  s₀ := oppositeHom C.s₀
  t₀ := oppositeHom C.t₀
  s₁ := oppositeHom C.s₁
  t₁ := oppositeHom C.t₁
  target_source := congrArg oppositeHom C.target_source
  target_target := congrArg oppositeHom C.target_target
  isIso₀ f :=
    have := C.isIso₀ f.unop
    inferInstanceAs (IsIso f.unop.op)
  isIso₁ f :=
    have := C.isIso₁ f.unop
    inferInstanceAs (IsIso f.unop.op)
  fibration₁ D a b φ ψ := by
    obtain ⟨D', e, ha, hb, h, h'⟩ := C.fibration₁ D.unop φ.unop.symm ψ.unop.symm
    exact ⟨op D', turn e, congrArg op ha, congrArg op hb, turn_lift _ e φ ha h,
      turn_lift _ e ψ hb h'⟩
  fibration₂ h D E φ ψ hs ht := by
    obtain ⟨k, e, ha, hb, w, w'⟩ := C.fibration₂ h.unop φ.unop.symm ψ.unop.symm
      (isEqUpTo_unturn _ hs) (isEqUpTo_unturn _ ht)
    exact ⟨op k, turn e, congrArg op ha, congrArg op hb, turn_lift _ e φ ha w,
      turn_lift _ e ψ hb w'⟩

/-- The structure functors, between the opposite categories. -/
@[reducible]
def Operations.opposite (C : Operations cat.{u, v}) : Operations cat.{u, v} where
  toCells := C.toCells.opposite
  id₁ := oppositeHom C.id₁
  id₁_source := congrArg oppositeHom C.id₁_source
  id₁_target := congrArg oppositeHom C.id₁_target
  hcomp := ⟨pairs C.t₀.toFunctor C.s₀.toFunctor ⋙ C.hcomp.toFunctor.op, PUnit.unit⟩
  hcomp_source := hom_eq_of_functor_eq
    (congrArg (fun f => pairs _ _ ⋙ f.toFunctor.op) C.hcomp_source :)
  hcomp_target := hom_eq_of_functor_eq
    (congrArg (fun f => pairs _ _ ⋙ f.toFunctor.op) C.hcomp_target :)
  id₂ := oppositeHom C.id₂
  id₂_source := congrArg oppositeHom C.id₂_source
  id₂_target := congrArg oppositeHom C.id₂_target
  vcomp := ⟨pairs C.t₁.toFunctor C.s₁.toFunctor ⋙ C.vcomp.toFunctor.op, PUnit.unit⟩
  vcomp_source := hom_eq_of_functor_eq
    (congrArg (fun f => pairs _ _ ⋙ f.toFunctor.op) C.vcomp_source :)
  vcomp_target := hom_eq_of_functor_eq
    (congrArg (fun f => pairs _ _ ⋙ f.toFunctor.op) C.vcomp_target :)
  whiskerR := ⟨pairs (C.t₁ ≫ C.t₀).toFunctor C.s₀.toFunctor ⋙ C.whiskerR.toFunctor.op, PUnit.unit⟩
  whiskerR_source := hom_eq_of_functor_eq
    (congrArg (fun f => pairs _ _ ⋙ f.toFunctor.op) C.whiskerR_source :)
  whiskerR_target := hom_eq_of_functor_eq
    (congrArg (fun f => pairs _ _ ⋙ f.toFunctor.op) C.whiskerR_target :)
  whiskerL := ⟨pairs C.t₀.toFunctor (C.s₁ ≫ C.s₀).toFunctor ⋙ C.whiskerL.toFunctor.op, PUnit.unit⟩
  whiskerL_source := hom_eq_of_functor_eq
    (congrArg (fun f => pairs _ _ ⋙ f.toFunctor.op) C.whiskerL_source :)
  whiskerL_target := hom_eq_of_functor_eq
    (congrArg (fun f => pairs _ _ ⋙ f.toFunctor.op) C.whiskerL_target :)
  leftId := oppositeHom C.leftId
  leftId_source := congrArg oppositeHom C.leftId_source
  leftId_target := congrArg oppositeHom C.leftId_target
  rightId := oppositeHom C.rightId
  rightId_source := congrArg oppositeHom C.rightId_source
  rightId_target := congrArg oppositeHom C.rightId_target

/-- The triples of vertically composable 2-cells, with reversed morphisms. -/
abbrev Operations.pairsV₃ (O : Operations cat.{u, v}) : O.opposite.V₃.carrier ⥤ O.V₃.carrierᵒᵖ :=
  pairsOf (pairs O.t₁.toFunctor O.s₁.toFunctor) (𝟭 _) rfl rfl

/-- The 2-data on vertical composition, with reversed morphisms. -/
@[reducible]
def VerticalTransformations.opposite {O : Operations cat.{u, v}} (C : VerticalTransformations O) :
    VerticalTransformations O.opposite where
  topId h := turn (C.topId h.unop)
  bottomId h := turn (C.bottomId h.unop)
  vassoc h k l e e' :=
    turn (C.vassoc h.unop k.unop l.unop (op_injective e) (op_injective e'))
  expandR D E e := turn (C.expandR D.unop E.unop (op_injective e))
  expandL D E e := turn (C.expandL D.unop E.unop (op_injective e))
  topId_source h := isEqToHom_turn _ (C.topId_source h.unop)
  topId_target h := isEqToHom_turn _ (C.topId_target h.unop)
  bottomId_source h := isEqToHom_turn _ (C.bottomId_source h.unop)
  bottomId_target h := isEqToHom_turn _ (C.bottomId_target h.unop)
  vassoc_source h k l _ _ := isEqToHom_turn _ (C.vassoc_source h.unop k.unop l.unop _ _)
  vassoc_target h k l _ _ := isEqToHom_turn _ (C.vassoc_target h.unop k.unop l.unop _ _)
  expandR_source D E _ := isEqToHom_turn _ (C.expandR_source D.unop E.unop _)
  expandR_target D E _ := isEqToHom_turn _ (C.expandR_target D.unop E.unop _)
  expandL_source D E _ := isEqToHom_turn _ (C.expandL_source D.unop E.unop _)
  expandL_target D E _ := isEqToHom_turn _ (C.expandL_target D.unop E.unop _)
  topId_isTwoIso := C.topId_isTwoIso.opposite (𝟭 _) rfl rfl fun _ => HEq.rfl
  bottomId_isTwoIso := C.bottomId_isTwoIso.opposite (𝟭 _) rfl rfl fun _ => HEq.rfl
  vassoc_isTwoIso := C.vassoc_isTwoIso.opposite O.pairsV₃ rfl rfl fun _ => HEq.rfl
  expandR_isTwoIso := C.expandR_isTwoIso.opposite (pairs _ _) rfl rfl fun _ => HEq.rfl
  expandL_isTwoIso := C.expandL_isTwoIso.opposite (pairs _ _) rfl rfl fun _ => HEq.rfl

/-- Two 2-cells and a 1-cell on their right, with reversed morphisms. -/
abbrev Operations.pairsRV (O : Operations cat.{u, v}) : O.opposite.RV.carrier ⥤ O.RV.carrierᵒᵖ :=
  pairsOf (pairs O.t₁.toFunctor O.s₁.toFunctor) (𝟭 _) rfl rfl

/-- Two 2-cells and a 1-cell on their left, with reversed morphisms. -/
abbrev Operations.pairsLV (O : Operations cat.{u, v}) : O.opposite.LV.carrier ⥤ O.LV.carrierᵒᵖ :=
  pairsOf (pairs O.t₀.toFunctor (O.s₁ ≫ O.s₀).toFunctor) (𝟭 _) rfl rfl

/-- The first eight 2-data, with reversed morphisms. -/
@[reducible]
def CompositionTransformations.opposite {O : Operations cat.{u, v}}
    (C : CompositionTransformations O) : CompositionTransformations O.opposite where
  toVertical := C.toVertical.opposite
  dewhiskerR h k E e eE :=
    turn (C.dewhiskerR h.unop k.unop E.unop (op_injective e) (op_injective eE))
  dewhiskerL D h k e eD :=
    turn (C.dewhiskerL D.unop h.unop k.unop (op_injective e) (op_injective eD))
  switch h k e := turn (C.switch h.unop k.unop (op_injective e))
  dewhiskerR_source h k E _ _ :=
    isEqToHom_turn _ (C.dewhiskerR_source h.unop k.unop E.unop _ _)
  dewhiskerR_target h k E _ _ :=
    isEqToHom_turn _ (C.dewhiskerR_target h.unop k.unop E.unop _ _)
  dewhiskerL_source D h k _ _ :=
    isEqToHom_turn _ (C.dewhiskerL_source D.unop h.unop k.unop _ _)
  dewhiskerL_target D h k _ _ :=
    isEqToHom_turn _ (C.dewhiskerL_target D.unop h.unop k.unop _ _)
  switch_source h k _ := isEqToHom_turn _ (C.switch_source h.unop k.unop _)
  switch_target h k _ := isEqToHom_turn _ (C.switch_target h.unop k.unop _)
  dewhiskerR_isTwoIso := C.dewhiskerR_isTwoIso.opposite O.pairsRV rfl rfl fun _ => HEq.rfl
  dewhiskerL_isTwoIso := C.dewhiskerL_isTwoIso.opposite O.pairsLV rfl rfl fun _ => HEq.rfl
  switch_isTwoIso := C.switch_isTwoIso.opposite
    (pairs (O.t₁ ≫ O.t₀).toFunctor (O.s₁ ≫ O.s₀).toFunctor) rfl rfl fun _ => HEq.rfl

/-- A 2-cell and two 1-cells on its right, with reversed morphisms. -/
abbrev Operations.pairsRR (O : Operations cat.{u, v}) : O.opposite.RR.carrier ⥤ O.RR.carrierᵒᵖ :=
  pairsOf (pairs (O.t₁ ≫ O.t₀).toFunctor O.s₀.toFunctor) (𝟭 _) rfl rfl

/-- A 2-cell and two 1-cells on its left, with reversed morphisms. -/
abbrev Operations.pairsLL (O : Operations cat.{u, v}) : O.opposite.LL.carrier ⥤ O.LL.carrierᵒᵖ :=
  pairsOf (pairs O.t₀.toFunctor O.s₀.toFunctor) (𝟭 _) rfl rfl

/-- A 2-cell between two 1-cells, with reversed morphisms. -/
abbrev Operations.pairsLR (O : Operations cat.{u, v}) : O.opposite.LR.carrier ⥤ O.LR.carrierᵒᵖ :=
  pairsOf (pairs O.t₀.toFunctor (O.s₁ ≫ O.s₀).toFunctor) (𝟭 _) rfl rfl

/-- Three 1-cells, with reversed morphisms. -/
abbrev Operations.pairsH₃ (O : Operations cat.{u, v}) : O.opposite.H₃.carrier ⥤ O.H₃.carrierᵒᵖ :=
  pairsOf (pairs O.t₀.toFunctor O.s₀.toFunctor) (𝟭 _) rfl rfl

/-- The horizontal associators, with reversed morphisms. -/
@[reducible]
def AssociatorTransformations.opposite {O : Operations cat.{u, v}}
    (C : AssociatorTransformations O) : AssociatorTransformations O.opposite where
  whiskerAssocR h E F e e' :=
    turn (C.whiskerAssocR h.unop E.unop F.unop (op_injective e) (op_injective e'))
  whiskerAssocL D E k e e' :=
    turn (C.whiskerAssocL D.unop E.unop k.unop (op_injective e) (op_injective e'))
  whiskerAssocM D h F e e' :=
    turn (C.whiskerAssocM D.unop h.unop F.unop (op_injective e) (op_injective e'))
  hassoc D E F e e' := turn (C.hassoc D.unop E.unop F.unop (op_injective e) (op_injective e'))
  hassoc_source D E F _ _ := isEqToHom_turn _ (C.hassoc_source D.unop E.unop F.unop _ _)
  hassoc_target D E F _ _ := isEqToHom_turn _ (C.hassoc_target D.unop E.unop F.unop _ _)
  whiskerAssocR_source h E F _ _ :=
    isEqUpTo_turn _ (C.whiskerAssocR_source h.unop E.unop F.unop _ _)
  whiskerAssocL_source D E k _ _ :=
    isEqUpTo_turn _ (C.whiskerAssocL_source D.unop E.unop k.unop _ _)
  whiskerAssocM_source D h F _ _ :=
    isEqUpTo_turn _ (C.whiskerAssocM_source D.unop h.unop F.unop _ _)
  whiskerAssocR_target h E F _ _ :=
    isEqUpTo_turn _ (C.whiskerAssocR_target h.unop E.unop F.unop _ _)
  whiskerAssocL_target D E k _ _ :=
    isEqUpTo_turn _ (C.whiskerAssocL_target D.unop E.unop k.unop _ _)
  whiskerAssocM_target D h F _ _ :=
    isEqUpTo_turn _ (C.whiskerAssocM_target D.unop h.unop F.unop _ _)
  whiskerAssocR_isTwoIso := C.whiskerAssocR_isTwoIso.opposite O.pairsRR rfl rfl fun _ => HEq.rfl
  whiskerAssocL_isTwoIso := C.whiskerAssocL_isTwoIso.opposite O.pairsLL rfl rfl fun _ => HEq.rfl
  whiskerAssocM_isTwoIso := C.whiskerAssocM_isTwoIso.opposite O.pairsLR rfl rfl fun _ => HEq.rfl
  hassoc_isTwoIso := C.hassoc_isTwoIso.opposite O.pairsH₃ rfl rfl fun _ => HEq.rfl

/-- The opposite of dicategory data of categories: the 3-morphisms have the other direction. -/
@[reducible]
def Transformations.opposite (C : Transformations cat.{u, v}) : Transformations cat.{u, v} where
  toOperations := C.toOperations.opposite
  toComposition := C.toComposition.opposite
  toAssociator := C.toAssociator.opposite
  passL h := turn (C.passL h.unop)
  passR h := turn (C.passR h.unop)
  swap a := turn (C.swap a.unop)
  idExpandL D E e := turn (C.idExpandL D.unop E.unop (op_injective e))
  idExpandR D E e := turn (C.idExpandR D.unop E.unop (op_injective e))
  flip D E e := turn (C.flip D.unop E.unop (op_injective e))
  passL_source h := isEqToHom_turn _ (C.passL_source h.unop)
  passL_target h := isEqToHom_turn _ (C.passL_target h.unop)
  passR_source h := isEqToHom_turn _ (C.passR_source h.unop)
  passR_target h := isEqToHom_turn _ (C.passR_target h.unop)
  swap_source a := isEqToHom_turn _ (C.swap_source a.unop)
  swap_target a := isEqToHom_turn _ (C.swap_target a.unop)
  idExpandL_source D E _ := isEqUpTo_turn _ (C.idExpandL_source D.unop E.unop _)
  idExpandL_target D E _ := isEqToHom_turn _ (C.idExpandL_target D.unop E.unop _)
  idExpandR_source D E _ :=
    isEqUpTo_turn _ (j := (C.hassoc D.unop E.unop _ _ _).symm) (C.idExpandR_source D.unop E.unop _)
  idExpandR_target D E _ := isEqToHom_turn _ (C.idExpandR_target D.unop E.unop _)
  flip_source D E _ := isEqUpTo_turn _ (C.flip_source D.unop E.unop _)
  flip_target D E _ := isEqToHom_turn _ (C.flip_target D.unop E.unop _)
  passL_isTwoIso := C.passL_isTwoIso.opposite (𝟭 _) rfl rfl fun _ => HEq.rfl
  passR_isTwoIso := C.passR_isTwoIso.opposite (𝟭 _) rfl rfl fun _ => HEq.rfl
  swap_isTwoIso := C.swap_isTwoIso.opposite (𝟭 _) rfl rfl fun _ => HEq.rfl
  idExpandL_isTwoIso := C.idExpandL_isTwoIso.opposite (pairs _ _) rfl rfl fun _ => HEq.rfl
  idExpandR_isTwoIso := C.idExpandR_isTwoIso.opposite (pairs _ _) rfl rfl fun _ => HEq.rfl
  flip_isTwoIso := C.flip_isTwoIso.opposite (pairs _ _) rfl rfl fun _ => HEq.rfl

end Dicategory

end FieldTheoryResults
