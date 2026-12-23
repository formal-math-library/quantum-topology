/-
The mirror image of dicategory data of categories.
-/
import Canon.FieldTheoryResults.Dicategory

/-!
# Mirror images of dicategory data

Dicategory data of categories have a mirror image: the same cells, read from right to left. The
sources and targets of 1-cells change places, and so do the two sides on which a 1-cell is composed
with a 2-cell, while 2-cells and their morphisms keep their direction.

## Main definitions

* `FieldTheoryResults.Dicategory.Transformations.mirror`: the data with the 1-morphisms in the other
  direction.
-/

universe u v

noncomputable section

namespace FieldTheoryResults

open CategoryTheory ConcreteTwoCategory

namespace ConcreteTwoCategory

/-- An invertible 2-morphism of categories gives one along a functor. -/
theorem IsTwoIso.along {W X Y : cat.{u, v}.Obj} {f g : X ⟶ Y}
    {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x} (h : IsTwoIso f g φ) (p : W ⟶ X) {f' g' : W ⟶ Y}
    (hf : p ≫ f = f') (hg : p ≫ g = g') {φ' : ∀ x, Hom.obj f' x ≅ Hom.obj g' x}
    (hφ : ∀ x : W.carrier, HEq (φ' x) (φ (Hom.obj p x))) : IsTwoIso f' g' φ' := by
  subst hf hg
  obtain ⟨a, -, ha⟩ := h
  exact ⟨Functor.isoWhiskerLeft p.toFunctor a, trivial,
    fun x => (ha _).trans (eq_of_heq (hφ x)).symm⟩

/-- The inverse of an invertible 2-morphism of categories is one. -/
theorem IsTwoIso.inverse {X Y : cat.{u, v}.Obj} {f g : X ⟶ Y} {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x}
    (h : IsTwoIso f g φ) : IsTwoIso g f fun x => (φ x).symm := by
  obtain ⟨a, -, hφ⟩ := h
  exact ⟨a.symm, trivial, fun x => congrArg Iso.symm (hφ x)⟩

end ConcreteTwoCategory

namespace Dicategory

/-- The cells, with the ends of 1-cells exchanged. -/
@[reducible]
def Cells.mirror (C : Cells cat.{u, v}) : Cells cat.{u, v} where
  C₀ := C.C₀
  C₁ := C.C₁
  C₂ := C.C₂
  s₀ := C.t₀
  t₀ := C.s₀
  s₁ := C.s₁
  t₁ := C.t₁
  target_source := C.target_target
  target_target := C.target_source
  isIso₀ := C.isIso₀
  isIso₁ := C.isIso₁
  fibration₁ D _ _ φ ψ := by
    obtain ⟨D', e, ha, hb, h, h'⟩ := C.fibration₁ D ψ φ
    exact ⟨D', e, hb, ha, h', h⟩
  fibration₂ h _ _ φ ψ hs ht := C.fibration₂ h φ ψ ht hs

/-- The pairs of 1-cells in the other order. -/
abbrev Cells.turnH (C : Cells cat.{u, v}) : C.mirror.H ⟶ C.H :=
  ⟨StrictPullback.lift (StrictPullback.π₂ _ _) (StrictPullback.π₁ _ _)
    StrictPullback.π₁_comp_eq.symm, PUnit.unit⟩

/-- A 2-cell and a 1-cell in the other order. -/
abbrev Cells.turnR (C : Cells cat.{u, v}) : C.mirror.R ⟶ C.L :=
  ⟨StrictPullback.lift (StrictPullback.π₂ _ _) (StrictPullback.π₁ _ _)
    (StrictPullback.π₁_comp_eq.symm.trans
      (congrArg (StrictPullback.π₁ _ _ ⋙ ·) (congrArg Hom.toFunctor C.target_source))), PUnit.unit⟩

/-- A 1-cell and a 2-cell in the other order. -/
abbrev Cells.turnL (C : Cells cat.{u, v}) : C.mirror.L ⟶ C.R :=
  ⟨StrictPullback.lift (StrictPullback.π₂ _ _) (StrictPullback.π₁ _ _)
    (StrictPullback.π₁_comp_eq.trans
      (congrArg (StrictPullback.π₂ _ _ ⋙ ·) (congrArg Hom.toFunctor C.target_target).symm)).symm,
    PUnit.unit⟩

/-- The structure functors, with the sides exchanged. -/
@[reducible]
def Operations.mirror (C : Operations cat.{u, v}) : Operations cat.{u, v} where
  toCells := C.toCells.mirror
  id₁ := C.id₁
  id₁_source := C.id₁_target
  id₁_target := C.id₁_source
  hcomp := C.turnH ≫ C.hcomp
  hcomp_source := congrArg (C.turnH ≫ ·) C.hcomp_target
  hcomp_target := congrArg (C.turnH ≫ ·) C.hcomp_source
  id₂ := C.id₂
  id₂_source := C.id₂_source
  id₂_target := C.id₂_target
  vcomp := C.vcomp
  vcomp_source := C.vcomp_source
  vcomp_target := C.vcomp_target
  whiskerR := C.turnR ≫ C.whiskerL
  whiskerR_source := congrArg (C.turnR ≫ ·) C.whiskerL_source
  whiskerR_target := congrArg (C.turnR ≫ ·) C.whiskerL_target
  whiskerL := C.turnL ≫ C.whiskerR
  whiskerL_source := congrArg (C.turnL ≫ ·) C.whiskerR_source
  whiskerL_target := congrArg (C.turnL ≫ ·) C.whiskerR_target
  leftId := C.rightId
  leftId_source := C.rightId_source
  leftId_target := C.rightId_target
  rightId := C.leftId
  rightId_source := C.leftId_source
  rightId_target := C.leftId_target

/-- The 2-data on vertical composition, with the sides exchanged. -/
@[reducible]
def VerticalTransformations.mirror {O : Operations cat.{u, v}} (C : VerticalTransformations O) :
    VerticalTransformations O.mirror where
  topId := C.topId
  bottomId := C.bottomId
  vassoc := C.vassoc
  expandR D E e := C.expandL E D e.symm
  expandL D E e := C.expandR E D e.symm
  topId_source := C.topId_source
  topId_target := C.topId_target
  bottomId_source := C.bottomId_source
  bottomId_target := C.bottomId_target
  vassoc_source := C.vassoc_source
  vassoc_target := C.vassoc_target
  expandR_source D E e := C.expandL_source E D e.symm
  expandR_target D E e := C.expandL_target E D e.symm
  expandL_source D E e := C.expandR_source E D e.symm
  expandL_target D E e := C.expandR_target E D e.symm
  topId_isTwoIso := C.topId_isTwoIso
  bottomId_isTwoIso := C.bottomId_isTwoIso
  vassoc_isTwoIso := C.vassoc_isTwoIso
  expandR_isTwoIso := C.expandL_isTwoIso.along O.turnH rfl rfl fun _ => HEq.rfl
  expandL_isTwoIso := C.expandR_isTwoIso.along O.turnH rfl rfl fun _ => HEq.rfl

/-- Two 2-cells and a 1-cell in the other order. -/
abbrev Operations.turnRV (O : Operations cat.{u, v}) : O.mirror.RV ⟶ O.LV :=
  ⟨StrictPullback.lift
    (StrictPullback.lift (StrictPullback.π₂ _ _) (StrictPullback.π₁ _ _ ⋙ StrictPullback.π₁ _ _)
      ((congrArg Hom.toFunctor O.mirror.rvUpper_w).symm.trans
        (congrArg ((StrictPullback.π₁ _ _ ⋙ StrictPullback.π₁ _ _) ⋙ ·)
          (congrArg Hom.toFunctor O.target_source))))
    (StrictPullback.π₁ _ _ ⋙ StrictPullback.π₂ _ _)
    (congrArg (StrictPullback.π₁ _ _ ⋙ ·) StrictPullback.π₁_comp_eq), PUnit.unit⟩

/-- A 1-cell and two 2-cells in the other order. -/
abbrev Operations.turnLV (O : Operations cat.{u, v}) : O.mirror.LV ⟶ O.RV :=
  ⟨StrictPullback.lift
    (StrictPullback.lift (StrictPullback.π₁ _ _ ⋙ StrictPullback.π₂ _ _) (StrictPullback.π₂ _ _)
      StrictPullback.π₁_comp_eq)
    (StrictPullback.π₁ _ _ ⋙ StrictPullback.π₁ _ _)
    ((congrArg (StrictPullback.π₂ _ _ ⋙ ·) (congrArg Hom.toFunctor O.target_target)).trans
      (congrArg Hom.toFunctor O.mirror.lvLower_w).symm), PUnit.unit⟩

/-- Two 2-cells side by side in the other order. -/
abbrev Operations.turnHH (O : Operations cat.{u, v}) : O.mirror.HH ⟶ O.HH :=
  ⟨StrictPullback.lift (StrictPullback.π₂ _ _) (StrictPullback.π₁ _ _)
    ((congrArg (StrictPullback.π₂ _ _ ⋙ ·) (congrArg Hom.toFunctor O.target_target)).trans
      (StrictPullback.π₁_comp_eq.symm.trans
        (congrArg (StrictPullback.π₁ _ _ ⋙ ·) (congrArg Hom.toFunctor O.target_source)))),
    PUnit.unit⟩

/-- The first eight 2-data, with the sides exchanged. -/
@[reducible]
def CompositionTransformations.mirror {O : Operations cat.{u, v}}
    (C : CompositionTransformations O) : CompositionTransformations O.mirror where
  toVertical := C.toVertical.mirror
  dewhiskerR h k E e eE := C.dewhiskerL E h k e eE.symm
  dewhiskerL D h k e eD := C.dewhiskerR h k D e eD.symm
  switch h k e := (C.switch k h e.symm).symm
  dewhiskerR_source h k E e eE := C.dewhiskerL_source E h k e eE.symm
  dewhiskerR_target h k E e eE := C.dewhiskerL_target E h k e eE.symm
  dewhiskerL_source D h k e eD := C.dewhiskerR_source h k D e eD.symm
  dewhiskerL_target D h k e eD := C.dewhiskerR_target h k D e eD.symm
  switch_source h k e :=
    IsEqToHom.isoInv (i := O.s₁.toFunctor.mapIso (C.switch k h e.symm)) (C.switch_source k h e.symm)
  switch_target h k e :=
    IsEqToHom.isoInv (i := O.t₁.toFunctor.mapIso (C.switch k h e.symm)) (C.switch_target k h e.symm)
  dewhiskerR_isTwoIso := C.dewhiskerL_isTwoIso.along O.turnRV rfl rfl fun _ => HEq.rfl
  dewhiskerL_isTwoIso := C.dewhiskerR_isTwoIso.along O.turnLV rfl rfl fun _ => HEq.rfl
  switch_isTwoIso := C.switch_isTwoIso.inverse.along O.turnHH rfl rfl fun _ => HEq.rfl

/-- A 2-cell and two 1-cells in the other order. -/
abbrev Operations.turnRR (O : Operations cat.{u, v}) : O.mirror.RR ⟶ O.LL :=
  ⟨StrictPullback.lift
    (StrictPullback.lift (StrictPullback.π₂ _ _) (StrictPullback.π₁ _ _ ⋙ StrictPullback.π₂ _ _)
      StrictPullback.π₁_comp_eq.symm)
    (StrictPullback.π₁ _ _ ⋙ StrictPullback.π₁ _ _)
    ((congrArg (StrictPullback.π₁ _ _ ⋙ ·) StrictPullback.π₁_comp_eq.symm).trans
      (congrArg ((StrictPullback.π₁ _ _ ⋙ StrictPullback.π₁ _ _) ⋙ ·)
        (congrArg Hom.toFunctor O.target_source))), PUnit.unit⟩

/-- Two 1-cells and a 2-cell in the other order. -/
abbrev Operations.turnLL (O : Operations cat.{u, v}) : O.mirror.LL ⟶ O.RR :=
  ⟨StrictPullback.lift
    (StrictPullback.lift (StrictPullback.π₂ _ _) (StrictPullback.π₁ _ _ ⋙ StrictPullback.π₂ _ _)
      ((congrArg (StrictPullback.π₂ _ _ ⋙ ·) (congrArg Hom.toFunctor O.target_target)).trans
        StrictPullback.π₁_comp_eq.symm))
    (StrictPullback.π₁ _ _ ⋙ StrictPullback.π₁ _ _)
    (congrArg (StrictPullback.π₁ _ _ ⋙ ·) StrictPullback.π₁_comp_eq.symm), PUnit.unit⟩

/-- A 2-cell between two 1-cells in the other order. -/
abbrev Operations.turnLR (O : Operations cat.{u, v}) : O.mirror.LR ⟶ O.LR :=
  ⟨StrictPullback.lift
    (StrictPullback.lift (StrictPullback.π₂ _ _) (StrictPullback.π₁ _ _ ⋙ StrictPullback.π₂ _ _)
      (StrictPullback.π₁_comp_eq.symm.trans
        (congrArg ((StrictPullback.π₁ _ _ ⋙ StrictPullback.π₂ _ _) ⋙ ·)
          (congrArg Hom.toFunctor O.target_source))))
    (StrictPullback.π₁ _ _ ⋙ StrictPullback.π₁ _ _)
    ((congrArg ((StrictPullback.π₁ _ _ ⋙ StrictPullback.π₂ _ _) ⋙ ·)
        (congrArg Hom.toFunctor O.target_target)).trans
      (congrArg (StrictPullback.π₁ _ _ ⋙ ·) StrictPullback.π₁_comp_eq.symm)), PUnit.unit⟩

/-- Three 1-cells in the other order. -/
abbrev Operations.turnH₃ (O : Operations cat.{u, v}) : O.mirror.H₃ ⟶ O.H₃ :=
  ⟨StrictPullback.lift
    (StrictPullback.lift (StrictPullback.π₂ _ _) (StrictPullback.π₁ _ _ ⋙ StrictPullback.π₂ _ _)
      StrictPullback.π₁_comp_eq.symm)
    (StrictPullback.π₁ _ _ ⋙ StrictPullback.π₁ _ _)
    (congrArg (StrictPullback.π₁ _ _ ⋙ ·) StrictPullback.π₁_comp_eq.symm), PUnit.unit⟩

/-- The horizontal associators, with the sides exchanged. -/
@[reducible]
def AssociatorTransformations.mirror {O : Operations cat.{u, v}}
    (C : AssociatorTransformations O) : AssociatorTransformations O.mirror where
  whiskerAssocR h E F e e' := (C.whiskerAssocL F E h e'.symm e.symm).symm
  whiskerAssocL D E k e e' := (C.whiskerAssocR k E D e'.symm e.symm).symm
  whiskerAssocM D h F e e' := (C.whiskerAssocM F h D e'.symm e.symm).symm
  hassoc D E F e e' := (C.hassoc F E D e'.symm e.symm).symm
  hassoc_source D E F e e' := IsEqToHom.isoInv
    (i := O.t₀.toFunctor.mapIso (C.hassoc F E D e'.symm e.symm)) (C.hassoc_target F E D _ _)
  hassoc_target D E F e e' := IsEqToHom.isoInv
    (i := O.s₀.toFunctor.mapIso (C.hassoc F E D e'.symm e.symm)) (C.hassoc_source F E D _ _)
  whiskerAssocR_source h E F e e' := IsEqUpTo.isoInv
    (i := O.s₁.toFunctor.mapIso (C.whiskerAssocL F E h e'.symm e.symm))
    (C.whiskerAssocL_source F E h _ _)
  whiskerAssocL_source D E k e e' := IsEqUpTo.isoInv
    (i := O.s₁.toFunctor.mapIso (C.whiskerAssocR k E D e'.symm e.symm))
    (C.whiskerAssocR_source k E D _ _)
  whiskerAssocM_source D h F e e' := IsEqUpTo.isoInv
    (i := O.s₁.toFunctor.mapIso (C.whiskerAssocM F h D e'.symm e.symm))
    (C.whiskerAssocM_source F h D _ _)
  whiskerAssocR_target h E F e e' := IsEqUpTo.isoInv
    (i := O.t₁.toFunctor.mapIso (C.whiskerAssocL F E h e'.symm e.symm))
    (C.whiskerAssocL_target F E h _ _)
  whiskerAssocL_target D E k e e' := IsEqUpTo.isoInv
    (i := O.t₁.toFunctor.mapIso (C.whiskerAssocR k E D e'.symm e.symm))
    (C.whiskerAssocR_target k E D _ _)
  whiskerAssocM_target D h F e e' := IsEqUpTo.isoInv
    (i := O.t₁.toFunctor.mapIso (C.whiskerAssocM F h D e'.symm e.symm))
    (C.whiskerAssocM_target F h D _ _)
  whiskerAssocR_isTwoIso := C.whiskerAssocL_isTwoIso.inverse.along O.turnRR rfl rfl
    fun _ => HEq.rfl
  whiskerAssocL_isTwoIso := C.whiskerAssocR_isTwoIso.inverse.along O.turnLL rfl rfl
    fun _ => HEq.rfl
  whiskerAssocM_isTwoIso := C.whiskerAssocM_isTwoIso.inverse.along O.turnLR rfl rfl
    fun _ => HEq.rfl
  hassoc_isTwoIso := C.hassoc_isTwoIso.inverse.along O.turnH₃ rfl rfl fun _ => HEq.rfl

/-- A 2-cell beside an identity on its right, above a right identity. -/
theorem Operations.passRSrc_eq (C : Operations cat.{u, v}) :
    C.passRSrc = C.mirror.passLSrc := by
  simp only [Operations.passRSrc, Cells.target_target_assoc]
  rfl

/-- A 2-cell beside an identity on its left, above a left identity. -/
theorem Operations.passLSrc_eq (C : Operations cat.{u, v}) :
    C.passLSrc = C.mirror.passRSrc := by
  simp only [Operations.passLSrc, ← Cells.target_source_assoc]
  rfl

/-- An isomorphism after an equality of objects. -/
theorem heq_eqToIso_trans {A : Type*} [Category A] {x y z : A} (e : x = y) (i : y ≅ z) :
    HEq (eqToIso e ≪≫ i) i := by
  subst e
  exact heq_of_eq (Iso.refl_trans i)

/-- An isomorphism after an equality of objects stays over identities. -/
theorem isEqToHom_map_trans {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {x y z : A}
    (e : x = y) (i : y ≅ z) (h : IsEqToHom (F.map i.hom)) :
    IsEqToHom (F.map (eqToIso e ≪≫ i).hom) := by
  subst e
  simpa using h

/-- The mirror image of dicategory data of categories: the 1-morphisms have the other direction. -/
@[reducible]
def Transformations.mirror (C : Transformations cat.{u, v}) : Transformations cat.{u, v} where
  toOperations := C.toOperations.mirror
  toComposition := C.toComposition.mirror
  toAssociator := C.toAssociator.mirror
  passL h := eqToIso (by simp only [C.tgt₀_tgt₁]; rfl) ≪≫ C.passR h
  passR h := eqToIso (by simp only [C.toOperations.mirror.tgt₀_tgt₁]; rfl) ≪≫ C.passL h
  swap a := (C.swap a).symm
  idExpandL D E e := C.idExpandR E D e.symm
  idExpandR D E e := C.idExpandL E D e.symm
  flip D E e := (C.flip E D e.symm).symm
  passL_source h := isEqToHom_map_trans _ _ _ (C.passR_source h)
  passL_target h := isEqToHom_map_trans _ _ _ (C.passR_target h)
  passR_source h := isEqToHom_map_trans _ _ _ (C.passL_source h)
  passR_target h := isEqToHom_map_trans _ _ _ (C.passL_target h)
  swap_source a := IsEqToHom.isoInv (i := C.s₁.toFunctor.mapIso (C.swap a)) (C.swap_source a)
  swap_target a := IsEqToHom.isoInv (i := C.t₁.toFunctor.mapIso (C.swap a)) (C.swap_target a)
  idExpandL_source D E e := C.idExpandR_source E D e.symm
  idExpandL_target D E e := C.idExpandR_target E D e.symm
  idExpandR_source D E e := C.idExpandL_source E D e.symm
  idExpandR_target D E e := C.idExpandL_target E D e.symm
  flip_source D E e := (C.flip_source_inv E D e.symm).trans (IsEqUpTo.isoInv
    (C.hassoc_congr rfl (congrArg C.idCell₁ e.symm) rfl _ _ _ _))
  flip_target D E e :=
    IsEqToHom.isoInv (i := C.t₁.toFunctor.mapIso (C.flip E D e.symm)) (C.flip_target E D e.symm)
  passL_isTwoIso := C.passR_isTwoIso.along (𝟙 _) C.passRSrc_eq rfl fun _ => heq_eqToIso_trans _ _
  passR_isTwoIso := C.passL_isTwoIso.along (𝟙 _) C.passLSrc_eq rfl fun _ => heq_eqToIso_trans _ _
  swap_isTwoIso := C.swap_isTwoIso.inverse
  idExpandL_isTwoIso := C.idExpandR_isTwoIso.along C.turnH rfl rfl fun _ => HEq.rfl
  idExpandR_isTwoIso := C.idExpandL_isTwoIso.along C.turnH rfl rfl fun _ => HEq.rfl
  flip_isTwoIso := C.flip_isTwoIso.inverse.along C.turnH rfl rfl fun _ => HEq.rfl

end Dicategory

end FieldTheoryResults
