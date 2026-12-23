/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.ConcreteTwoCategory.FullSubobject
import Canon.Lemmas.FieldTheoryResults.Dicategory.Restructure

/-!
# The data of a full part of a dicategory object

A class of 1-cells of a dicategory object that contains the identities and is closed under
composition and isomorphism gives objects of cells: the same 0-cells, these 1-cells and all 2-cells
between them. The operations and the structure isomorphisms restrict to them.

## Main definitions

* `FieldTheoryResults.Dicategory.FullPart`: full parts.
* `FieldTheoryResults.Dicategory.FullPart.transformations`: their cells, operations and structure
  isomorphisms.
-/

universe u v

noncomputable section

namespace FieldTheoryResults.Dicategory

open CategoryTheory ConcreteTwoCategory

variable {K : ConcreteTwoCategory.{u, v}}

/-- A full part of a dicategory object: a class of 1-cells that contains the identities and is
closed under composition and isomorphism, with all 2-cells between them. -/
structure FullPart (C : Operations K) where
  /-- The 1-cells. -/
  one : FullSubobject C.C₁
  /-- The 2-cells. -/
  two : FullSubobject C.C₂
  /-- The 2-cells are those between the 1-cells. -/
  two_iff : ∀ h, two.prop h ↔ one.prop (C.src₁ h) ∧ one.prop (C.tgt₁ h)
  /-- The 1-cells are closed under isomorphism. -/
  isClosed : one.prop.IsClosedUnderIsomorphisms
  /-- Identities are among the 1-cells. -/
  id₁ : ∀ a, one.prop (C.idCell₁ a)
  /-- So are composites. -/
  hcomp : ∀ D E e, one.prop D → one.prop E → one.prop (C.compH D E e)

namespace FullPart

variable {C : Operations K} (P : FullPart C)

/-- The source of a 2-cell is one of the 1-cells. -/
theorem src_mem (h : P.two.obj.carrier) : P.one.prop (Hom.obj (P.two.incl ≫ C.s₁) h) :=
  ((P.two_iff h.obj).1 h.property).1

/-- The target of a 2-cell is one of the 1-cells. -/
theorem tgt_mem (h : P.two.obj.carrier) : P.one.prop (Hom.obj (P.two.incl ≫ C.t₁) h) :=
  ((P.two_iff h.obj).1 h.property).2

/-- The 0-cells, the 1-cells of the part and all 2-cells between them. -/
@[reducible]
def cells : Cells K where
  C₀ := C.C₀
  C₁ := P.one.obj
  C₂ := P.two.obj
  s₀ := P.one.incl ≫ C.s₀
  t₀ := P.one.incl ≫ C.t₀
  s₁ := P.one.factor (P.two.incl ≫ C.s₁) P.src_mem
  t₁ := P.one.factor (P.two.incl ≫ C.t₁) P.tgt_mem
  target_source := by simp [C.target_source]
  target_target := by simp [C.target_target]
  isIso₀ := C.isIso₀
  isIso₁ f := (ObjectProperty.isIso_hom_iff f).1 (C.isIso₁ f.hom)
  fibration₁ D a b φ ψ := by
    obtain ⟨D', e, ha, hb, h, h'⟩ := C.fibration₁ D.obj φ ψ
    have := P.isClosed
    exact ⟨⟨D', P.one.prop.prop_of_iso e D.property⟩, P.one.prop.isoMk e, ha, hb, h, h'⟩
  fibration₂ h D E φ ψ hs ht := by
    obtain ⟨h', e, es, et, ws, wt⟩ := C.fibration₂ h.obj (P.one.prop.ι.mapIso φ)
      (P.one.prop.ι.mapIso ψ) hs ht
    refine ⟨⟨h', (P.two_iff h').2 ⟨cast (congrArg P.one.prop es.symm) D.property,
      cast (congrArg P.one.prop et.symm) E.property⟩⟩, P.two.prop.isoMk e,
      ObjectProperty.FullSubcategory.ext es, ObjectProperty.FullSubcategory.ext et,
      P.one.prop.hom_ext ?_, P.one.prop.hom_ext ?_⟩
    · rw [ObjectProperty.FullSubcategory.comp_hom, FullSubobject.eqToHom_hom]
      exact ws
    · rw [ObjectProperty.FullSubcategory.comp_hom, FullSubobject.eqToHom_hom]
      exact wt

attribute [local simp] Operations.id₁_source Operations.id₁_target Operations.hcomp_source
  Operations.hcomp_target Operations.id₂_source Operations.id₂_target Operations.vcomp_source
  Operations.vcomp_target Operations.leftId_target Operations.rightId_target Cells.rSource
  Cells.rTarget Cells.lSource Cells.lTarget Cells.leftUnitPair Cells.rightUnitPair pullback_square
  Operations.whiskerR_source Operations.whiskerR_target Operations.whiskerL_source
  Operations.whiskerL_target Operations.leftId_source Operations.rightId_source comp_lift
  comp_lift_assoc

/-- The sources of cells lift isomorphisms. -/
theorem isIsofibration (A : Cells K) : IsIsofibration A.s₀.toFunctor ∧
    IsIsofibration A.s₁.toFunctor ∧ IsIsofibration (A.s₁ ≫ A.s₀).toFunctor :=
  ⟨inferInstance, inferInstance, inferInstance⟩

instance : IsIsofibration (P.one.incl ≫ C.s₀).toFunctor := (isIsofibration P.cells).1

instance : IsIsofibration (P.one.factor (P.two.incl ≫ C.s₁) P.src_mem).toFunctor :=
  (isIsofibration P.cells).2.1

instance : IsIsofibration (P.cells.s₁ ≫ P.cells.s₀).toFunctor := (isIsofibration P.cells).2.2

/-- Composable pairs of 1-cells. -/
def inclH : P.cells.H ⟶ C.H :=
  lift (P.cells.hLeft ≫ P.one.incl) (P.cells.hRight ≫ P.one.incl)
    (by simp)

/-- Vertically composable pairs of 2-cells. -/
def inclV : P.cells.V ⟶ C.V :=
  lift (P.cells.vUpper ≫ P.two.incl) (P.cells.vLower ≫ P.two.incl)
    (by simpa using pullback_square_assoc P.cells.t₁ P.cells.s₁ P.one.incl)

/-- Pairs of a 2-cell and a 1-cell on its right. -/
def inclR : P.cells.R ⟶ C.R :=
  lift (fst _ P.cells.s₀ ≫ P.two.incl) (snd _ P.cells.s₀ ≫ P.one.incl)
    (by simpa using pullback_square (P.cells.t₁ ≫ P.cells.t₀) P.cells.s₀)

/-- Pairs of a 1-cell and a 2-cell on its right. -/
def inclL : P.cells.L ⟶ C.L :=
  lift (fst _ (P.cells.s₁ ≫ P.cells.s₀) ≫ P.one.incl)
    (snd _ (P.cells.s₁ ≫ P.cells.s₀) ≫ P.two.incl)
    (by simp)

attribute [local simp] inclH inclV inclR inclL

/-- Composites are among the 1-cells. -/
theorem comp_mem (w : P.cells.H.carrier) : P.one.prop (Hom.obj (P.inclH ≫ C.hcomp) w) :=
  P.hcomp _ _ (Hom.obj P.inclH w).eq w.fst.property w.snd.property

/-- Identities are among the 2-cells. -/
theorem id₂_mem (D : P.cells.C₁.carrier) : P.two.prop (Hom.obj (P.one.incl ≫ C.id₂) D) :=
  (P.two_iff _).2 ⟨cast (congrArg P.one.prop (C.src₁_idCell₂ D.obj).symm) D.property,
    cast (congrArg P.one.prop (C.tgt₁_idCell₂ D.obj).symm) D.property⟩

/-- Vertical composites are among the 2-cells. -/
theorem vcomp_mem (w : P.cells.V.carrier) : P.two.prop (Hom.obj (P.inclV ≫ C.vcomp) w) :=
  (P.two_iff _).2 ⟨cast (congrArg P.one.prop (C.src₁_compV _ _ (Hom.obj P.inclV w).eq).symm)
      (P.src_mem w.fst),
    cast (congrArg P.one.prop (C.tgt₁_compV _ _ (Hom.obj P.inclV w).eq).symm) (P.tgt_mem w.snd)⟩

/-- Right whiskers are among the 2-cells. -/
theorem whiskerR_mem (w : P.cells.R.carrier) : P.two.prop (Hom.obj (P.inclR ≫ C.whiskerR) w) := by
  have e := (Hom.obj P.inclR w).eq
  have e' := (C.tgt₀_tgt₁ (Hom.obj P.inclR w).fst).symm.trans e
  exact (P.two_iff _).2 ⟨cast (congrArg P.one.prop (C.src₁_whR _ _ e').symm)
      (P.hcomp _ _ e' (P.src_mem w.fst) w.snd.property),
    cast (congrArg P.one.prop (C.tgt₁_whR _ _ e').symm)
      (P.hcomp _ _ e (P.tgt_mem w.fst) w.snd.property)⟩

/-- Left whiskers are among the 2-cells. -/
theorem whiskerL_mem (w : P.cells.L.carrier) : P.two.prop (Hom.obj (P.inclL ≫ C.whiskerL) w) := by
  have e := (Hom.obj P.inclL w).eq
  have e' := e.trans (C.src₀_tgt₁ (Hom.obj P.inclL w).snd).symm
  exact (P.two_iff _).2 ⟨cast (congrArg P.one.prop (C.src₁_whL _ _ e).symm)
      (P.hcomp _ _ e w.fst.property (P.src_mem w.snd)),
    cast (congrArg P.one.prop (C.tgt₁_whL _ _ e).symm)
      (P.hcomp _ _ e' w.fst.property (P.tgt_mem w.snd))⟩

/-- Upper left identities are among the 2-cells. -/
theorem leftId_mem (D : P.cells.C₁.carrier) : P.two.prop (Hom.obj (P.one.incl ≫ C.leftId) D) :=
  (P.two_iff _).2 ⟨cast (congrArg P.one.prop (C.src₁_leftIdCell D.obj).symm)
      (P.hcomp _ _ _ (P.id₁ _) D.property),
    cast (congrArg P.one.prop (C.tgt₁_leftIdCell D.obj).symm) D.property⟩

/-- Upper right identities are among the 2-cells. -/
theorem rightId_mem (D : P.cells.C₁.carrier) : P.two.prop (Hom.obj (P.one.incl ≫ C.rightId) D) :=
  (P.two_iff _).2 ⟨cast (congrArg P.one.prop (C.src₁_rightIdCell D.obj).symm)
      (P.hcomp _ _ _ D.property (P.id₁ _)),
    cast (congrArg P.one.prop (C.tgt₁_rightIdCell D.obj).symm) D.property⟩

/-- The operations, restricted to the part. -/
@[reducible]
def operations : Operations K where
  toCells := P.cells
  id₁ := P.one.factor C.id₁ P.id₁
  id₁_source := by simp
  id₁_target := by simp
  hcomp := P.one.factor (P.inclH ≫ C.hcomp) P.comp_mem
  hcomp_source := by simp
  hcomp_target := by simp
  id₂ := P.two.factor (P.one.incl ≫ C.id₂) P.id₂_mem
  id₂_source := FullSubobject.hom_ext (by simp)
  id₂_target := FullSubobject.hom_ext (by simp)
  vcomp := P.two.factor (P.inclV ≫ C.vcomp) P.vcomp_mem
  vcomp_source := FullSubobject.hom_ext (by simp)
  vcomp_target := FullSubobject.hom_ext (by simp)
  whiskerR := P.two.factor (P.inclR ≫ C.whiskerR) P.whiskerR_mem
  whiskerR_source := FullSubobject.hom_ext (by simp)
  whiskerR_target := FullSubobject.hom_ext (by simp)
  whiskerL := P.two.factor (P.inclL ≫ C.whiskerL) P.whiskerL_mem
  whiskerL_source := FullSubobject.hom_ext (by simp)
  whiskerL_target := FullSubobject.hom_ext (by simp)
  leftId := P.two.factor (P.one.incl ≫ C.leftId) P.leftId_mem
  leftId_source := FullSubobject.hom_ext (by simp)
  leftId_target := FullSubobject.hom_ext (by simp)
  rightId := P.two.factor (P.one.incl ≫ C.rightId) P.rightId_mem
  rightId_source := FullSubobject.hom_ext (by simp)
  rightId_target := FullSubobject.hom_ext (by simp)

/-- The triples of vertically composable 2-cells. -/
def inclV₃ : P.operations.V₃ ⟶ C.V₃ :=
  lift (fst _ P.operations.s₁ ≫ P.inclV) (snd _ P.operations.s₁ ≫ P.two.incl) (by
    simpa using pullback_square_assoc (snd P.operations.t₁ P.operations.s₁ ≫ P.operations.t₁)
      P.operations.s₁ P.one.incl)

/-- The vertically composable pairs with a 1-cell on their right. -/
def inclRV : P.operations.RV ⟶ C.RV :=
  lift (fst _ P.operations.s₀ ≫ P.inclV) (snd _ P.operations.s₀ ≫ P.one.incl)
    (by simpa using pullback_square (snd P.operations.t₁ P.operations.s₁ ≫
      P.operations.t₁ ≫ P.operations.t₀) P.operations.s₀)

/-- The vertically composable pairs with a 1-cell on their left. -/
def inclLV : P.operations.LV ⟶ C.LV :=
  lift (fst _ P.operations.s₁ ≫ P.inclL) (snd _ P.operations.s₁ ≫ P.two.incl) (by
    simpa using pullback_square_assoc (snd P.operations.t₀ (P.operations.s₁ ≫ P.operations.s₀) ≫
      P.operations.t₁) P.operations.s₁ P.one.incl)

/-- The horizontally composable pairs of 2-cells. -/
def inclHH : P.operations.HH ⟶ C.HH :=
  lift (fst _ (P.operations.s₁ ≫ P.operations.s₀) ≫ P.two.incl)
    (snd _ (P.operations.s₁ ≫ P.operations.s₀) ≫ P.two.incl) (by
      simpa using pullback_square (P.operations.t₁ ≫ P.operations.t₀)
        (P.operations.s₁ ≫ P.operations.s₀))

/-- The 2-cells with two 1-cells on their right. -/
def inclRR : P.operations.RR ⟶ C.RR :=
  lift (fst _ P.operations.s₀ ≫ P.inclR) (snd _ P.operations.s₀ ≫ P.one.incl) (by simp)

/-- The 2-cells with two 1-cells on their left. -/
def inclLL : P.operations.LL ⟶ C.LL :=
  lift (fst _ (P.operations.s₁ ≫ P.operations.s₀) ≫ P.inclH)
    (snd _ (P.operations.s₁ ≫ P.operations.s₀) ≫ P.two.incl) (by simp)

/-- The 2-cells between two 1-cells. -/
def inclLR : P.operations.LR ⟶ C.LR :=
  lift (fst _ P.operations.s₀ ≫ P.inclL) (snd _ P.operations.s₀ ≫ P.one.incl)
    (by simpa using pullback_square (snd P.operations.t₀ (P.operations.s₁ ≫
      P.operations.s₀) ≫ P.operations.t₁ ≫ P.operations.t₀) P.operations.s₀)

/-- The triples of composable 1-cells. -/
def inclH₃ : P.operations.H₃ ⟶ C.H₃ :=
  lift (fst _ P.operations.s₀ ≫ P.inclH) (snd _ P.operations.s₀ ≫ P.one.incl)
    (by simp)

/-- A morphism of a full subobject is an identity of equal objects when it is one in the ambient
object. -/
theorem isEqToHom_of_hom {X : K.Obj} {S : FullSubobject X} {x y : S.prop.FullSubcategory}
    {m : x ⟶ y} (h : IsEqToHom m.hom) : IsEqToHom m := by
  obtain ⟨e, h⟩ := h
  exact ⟨ObjectProperty.FullSubcategory.ext e, S.prop.hom_ext
    (h.trans (FullSubobject.eqToHom_hom _).symm)⟩

/-- Morphisms of a full subobject are equal up to equalities of their ends when they are so in the
ambient object. -/
theorem isEqUpTo_of_hom {X : K.Obj} {S : FullSubobject X} {x y x' y' : S.prop.FullSubcategory}
    {m : x ⟶ y} {m' : x' ⟶ y'} (h : IsEqUpTo m.hom m'.hom) : IsEqUpTo m m' := by
  obtain ⟨e, e', h⟩ := h
  exact ⟨ObjectProperty.FullSubcategory.ext e, ObjectProperty.FullSubcategory.ext e',
    S.prop.hom_ext (h.trans (by
      rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
        FullSubobject.eqToHom_hom, FullSubobject.eqToHom_hom]))⟩

/-- A family of isomorphisms that restricts an invertible 2-morphism is one. -/
theorem isTwoIso_of_incl {W V X : K.Obj} {S : FullSubobject X} (a : W ⟶ V) {f₀ g₀ : V ⟶ X}
    {φ₀ : ∀ v, Hom.obj f₀ v ≅ Hom.obj g₀ v} (h : IsTwoIso f₀ g₀ φ₀) {f g : W ⟶ S.obj}
    (hf : f ≫ S.incl = a ≫ f₀) (hg : g ≫ S.incl = a ≫ g₀)
    {φ : ∀ w, Hom.obj f w ≅ Hom.obj g w}
    (hφ : ∀ w, HEq (φ₀ (Hom.obj a w)) (S.prop.ι.mapIso (φ w))) : IsTwoIso f g φ :=
  FullSubobject.isTwoIso hf hg (φ' := fun w => φ₀ (Hom.obj a w))
    (h.whisker a (𝟙 X) (by simp) (by simp) fun _ => HEq.rfl) hφ

attribute [local simp] Operations.topIdSrc Operations.bottomIdSrc Operations.vassocSrc
  Operations.vassocTgt Operations.expandRSrc Operations.expandLSrc

attribute [local simp] inclV₃ inclRV inclLV inclHH inclRR inclLL inclLR inclH₃

/-- The 2-data on vertical composition. -/
@[reducible]
def vertical (T : VerticalTransformations C) : VerticalTransformations P.operations where
  topId h := P.two.prop.isoMk (T.topId h.obj)
  bottomId h := P.two.prop.isoMk (T.bottomId h.obj)
  vassoc h k l e e' := P.two.prop.isoMk (T.vassoc h.obj k.obj l.obj
    (congrArg ObjectProperty.FullSubcategory.obj e)
    (congrArg ObjectProperty.FullSubcategory.obj e'))
  expandR D E e := P.two.prop.isoMk (T.expandR D.obj E.obj e)
  expandL D E e := P.two.prop.isoMk (T.expandL D.obj E.obj e)
  topId_source h := isEqToHom_of_hom (T.topId_source h.obj)
  topId_target h := isEqToHom_of_hom (T.topId_target h.obj)
  bottomId_source h := isEqToHom_of_hom (T.bottomId_source h.obj)
  bottomId_target h := isEqToHom_of_hom (T.bottomId_target h.obj)
  vassoc_source h k l e e' := isEqToHom_of_hom (T.vassoc_source h.obj k.obj l.obj _ _)
  vassoc_target h k l e e' := isEqToHom_of_hom (T.vassoc_target h.obj k.obj l.obj _ _)
  expandR_source D E e := isEqToHom_of_hom (T.expandR_source D.obj E.obj _)
  expandR_target D E e := isEqToHom_of_hom (T.expandR_target D.obj E.obj _)
  expandL_source D E e := isEqToHom_of_hom (T.expandL_source D.obj E.obj _)
  expandL_target D E e := isEqToHom_of_hom (T.expandL_target D.obj E.obj _)
  topId_isTwoIso := isTwoIso_of_incl P.two.incl T.topId_isTwoIso (by simp) (by simp)
    fun _ => HEq.rfl
  bottomId_isTwoIso := isTwoIso_of_incl P.two.incl T.bottomId_isTwoIso (by simp) (by simp)
    fun _ => HEq.rfl
  vassoc_isTwoIso := isTwoIso_of_incl P.inclV₃ T.vassoc_isTwoIso (by simp) (by simp)
    fun _ => HEq.rfl
  expandR_isTwoIso := isTwoIso_of_incl P.inclH T.expandR_isTwoIso (by simp) (by simp)
    fun _ => HEq.rfl
  expandL_isTwoIso := isTwoIso_of_incl P.inclH T.expandL_isTwoIso (by simp) (by simp)
    fun _ => HEq.rfl

attribute [local simp] Operations.dewhiskerRSrc Operations.dewhiskerRTgt Operations.dewhiskerLSrc
  Operations.dewhiskerLTgt Operations.switchSrc Operations.switchTgt Operations.whiskerAssocRSrc
  Operations.whiskerAssocRTgt Operations.whiskerAssocLSrc Operations.whiskerAssocLTgt
  Operations.whiskerAssocMSrc Operations.whiskerAssocMTgt Operations.hassocSrc Operations.hassocTgt

/-- The 2-data on whiskers of vertical composites. -/
@[reducible]
def composition (T : CompositionTransformations C) : CompositionTransformations P.operations where
  toVertical := P.vertical T.toVertical
  dewhiskerR h k E e eE := P.two.prop.isoMk (T.dewhiskerR h.obj k.obj E.obj
    (congrArg ObjectProperty.FullSubcategory.obj e) eE)
  dewhiskerL D h k e eD := P.two.prop.isoMk (T.dewhiskerL D.obj h.obj k.obj
    (congrArg ObjectProperty.FullSubcategory.obj e) eD)
  switch h k e := P.two.prop.isoMk (T.switch h.obj k.obj e)
  dewhiskerR_source h k E e eE := isEqToHom_of_hom (T.dewhiskerR_source h.obj k.obj E.obj _ _)
  dewhiskerR_target h k E e eE := isEqToHom_of_hom (T.dewhiskerR_target h.obj k.obj E.obj _ _)
  dewhiskerL_source D h k e eD := isEqToHom_of_hom (T.dewhiskerL_source D.obj h.obj k.obj _ _)
  dewhiskerL_target D h k e eD := isEqToHom_of_hom (T.dewhiskerL_target D.obj h.obj k.obj _ _)
  switch_source h k e := isEqToHom_of_hom (T.switch_source h.obj k.obj _)
  switch_target h k e := isEqToHom_of_hom (T.switch_target h.obj k.obj _)
  dewhiskerR_isTwoIso := isTwoIso_of_incl P.inclRV T.dewhiskerR_isTwoIso (by simp) (by simp)
    fun _ => HEq.rfl
  dewhiskerL_isTwoIso := isTwoIso_of_incl P.inclLV T.dewhiskerL_isTwoIso (by simp) (by simp)
    fun _ => HEq.rfl
  switch_isTwoIso := isTwoIso_of_incl P.inclHH T.switch_isTwoIso (by simp) (by simp)
    fun _ => HEq.rfl

/-- The horizontal associators. -/
@[reducible]
def associator (T : AssociatorTransformations C) : AssociatorTransformations P.operations where
  whiskerAssocR h E F e e' := P.two.prop.isoMk (T.whiskerAssocR h.obj E.obj F.obj e e')
  whiskerAssocL D E k e e' := P.two.prop.isoMk (T.whiskerAssocL D.obj E.obj k.obj e e')
  whiskerAssocM D h F e e' := P.two.prop.isoMk (T.whiskerAssocM D.obj h.obj F.obj e e')
  hassoc D E F e e' := P.one.prop.isoMk (T.hassoc D.obj E.obj F.obj e e')
  hassoc_source D E F e e' := T.hassoc_source D.obj E.obj F.obj _ _
  hassoc_target D E F e e' := T.hassoc_target D.obj E.obj F.obj _ _
  whiskerAssocR_source h E F e e' :=
    isEqUpTo_of_hom (T.whiskerAssocR_source h.obj E.obj F.obj _ _)
  whiskerAssocL_source D E k e e' :=
    isEqUpTo_of_hom (T.whiskerAssocL_source D.obj E.obj k.obj _ _)
  whiskerAssocM_source D h F e e' :=
    isEqUpTo_of_hom (T.whiskerAssocM_source D.obj h.obj F.obj _ _)
  whiskerAssocR_target h E F e e' :=
    isEqUpTo_of_hom (T.whiskerAssocR_target h.obj E.obj F.obj _ _)
  whiskerAssocL_target D E k e e' :=
    isEqUpTo_of_hom (T.whiskerAssocL_target D.obj E.obj k.obj _ _)
  whiskerAssocM_target D h F e e' :=
    isEqUpTo_of_hom (T.whiskerAssocM_target D.obj h.obj F.obj _ _)
  whiskerAssocR_isTwoIso := isTwoIso_of_incl P.inclRR T.whiskerAssocR_isTwoIso (by simp) (by simp)
    fun _ => HEq.rfl
  whiskerAssocL_isTwoIso := isTwoIso_of_incl P.inclLL T.whiskerAssocL_isTwoIso (by simp) (by simp)
    fun _ => HEq.rfl
  whiskerAssocM_isTwoIso := isTwoIso_of_incl P.inclLR T.whiskerAssocM_isTwoIso (by simp) (by simp)
    fun _ => HEq.rfl
  hassoc_isTwoIso := isTwoIso_of_incl P.inclH₃ T.hassoc_isTwoIso (by simp) (by simp)
    fun _ => HEq.rfl

attribute [local simp] Operations.passLSrc Operations.passLTgt Operations.passRSrc
  Operations.passRTgt Operations.idExpandLSrc Operations.idExpandRSrc Operations.flipSrc
  Operations.flipTgt

/-- The data of a full part of a dicategory object: the same operations and the same structure
isomorphisms. -/
@[reducible]
def transformations {C : Transformations K} (P : FullPart C.toOperations) : Transformations K where
  toOperations := P.operations
  toComposition := P.composition C.toComposition
  toAssociator := P.associator C.toAssociator
  passL h := P.two.prop.isoMk (C.passL h.obj)
  passR h := P.two.prop.isoMk (C.passR h.obj)
  swap a := P.two.prop.isoMk (C.swap a)
  idExpandL D E e := P.two.prop.isoMk (C.idExpandL D.obj E.obj e)
  idExpandR D E e := P.two.prop.isoMk (C.idExpandR D.obj E.obj e)
  flip D E e := P.two.prop.isoMk (C.flip D.obj E.obj e)
  passL_source h := isEqToHom_of_hom (C.passL_source h.obj)
  passL_target h := isEqToHom_of_hom (C.passL_target h.obj)
  passR_source h := isEqToHom_of_hom (C.passR_source h.obj)
  passR_target h := isEqToHom_of_hom (C.passR_target h.obj)
  swap_source a := isEqToHom_of_hom (C.swap_source a)
  swap_target a := isEqToHom_of_hom (C.swap_target a)
  idExpandL_source D E e := isEqUpTo_of_hom (C.idExpandL_source D.obj E.obj _)
  idExpandL_target D E e := isEqToHom_of_hom (C.idExpandL_target D.obj E.obj _)
  idExpandR_source D E e := isEqUpTo_of_hom (C.idExpandR_source D.obj E.obj _)
  idExpandR_target D E e := isEqToHom_of_hom (C.idExpandR_target D.obj E.obj _)
  flip_source D E e := isEqUpTo_of_hom (C.flip_source D.obj E.obj _)
  flip_target D E e := isEqToHom_of_hom (C.flip_target D.obj E.obj _)
  passL_isTwoIso := isTwoIso_of_incl P.two.incl C.passL_isTwoIso (by simp) (by simp)
    fun _ => HEq.rfl
  passR_isTwoIso := isTwoIso_of_incl P.two.incl C.passR_isTwoIso (by simp) (by simp)
    fun _ => HEq.rfl
  swap_isTwoIso := isTwoIso_of_incl (𝟙 _) C.swap_isTwoIso (by simp) (by simp) fun _ => HEq.rfl
  idExpandL_isTwoIso := isTwoIso_of_incl P.inclH C.idExpandL_isTwoIso (by simp) (by simp)
    fun _ => HEq.rfl
  idExpandR_isTwoIso := isTwoIso_of_incl P.inclH C.idExpandR_isTwoIso (by simp) (by simp)
    fun _ => HEq.rfl
  flip_isTwoIso := isTwoIso_of_incl P.inclH C.flip_isTwoIso (by simp) (by simp) fun _ => HEq.rfl

end FullPart

end FieldTheoryResults.Dicategory
