/-
Another structure on the object of 2-cells of a dicategory object.
-/
import Canon.FieldTheoryResults.Dicategory

/-!
# Another structure on the 2-cells of a dicategory object

An isomorphism over the identity functor from the object of 2-cells of a dicategory object to the
same category with another structure carries all data over: the functors and the cells stay as they
are, and so do the axioms.

## Main definitions

* `FieldTheoryResults.ConcreteTwoCategory.Restructuring`: another structure on the category of an object.
* `FieldTheoryResults.Dicategory.restructure`: the dicategory object with this structure on its 2-cells.
-/

universe u v

noncomputable section

namespace FieldTheoryResults

open CategoryTheory ConcreteTwoCategory

namespace ConcreteTwoCategory

variable {K : ConcreteTwoCategory.{u, v}} {W X Y Z : K.Obj}

/-- Another structure on the category of an object, isomorphic to the given one through structures
on the identity functor. -/
structure Restructuring (X : K.Obj) where
  /-- The other structure. -/
  str : K.Str X.carrier
  /-- The identity functor from the given structure. -/
  hom : K.MapStr X.str str (𝟭 X.carrier)
  /-- The identity functor to the given structure. -/
  inv : K.MapStr str X.str (𝟭 X.carrier)
  /-- They are inverse to each other at the given structure. -/
  hom_inv : K.compStr hom inv = K.idStr X.str
  /-- They are inverse to each other at the other structure. -/
  inv_hom : K.compStr inv hom = K.idStr str

namespace Restructuring

/-- The object with the other structure. -/
@[reducible]
def obj (R : Restructuring X) : K.Obj := ⟨X.carrier, R.str⟩

/-- The isomorphism of the two objects. -/
@[simps]
def iso (R : Restructuring X) : X ≅ R.obj where
  hom := ⟨𝟭 X.carrier, R.hom⟩
  inv := ⟨𝟭 X.carrier, R.inv⟩
  hom_inv_id := congrArg (Hom.mk (𝟭 X.carrier)) R.hom_inv
  inv_hom_id := congrArg (Hom.mk (X := R.obj) (Y := R.obj) (𝟭 X.carrier)) R.inv_hom

/-- The identity functor lifts isomorphisms. -/
instance (R : Restructuring X) : IsIsofibration R.iso.inv.toFunctor where
  exists_lift _ _ φ := ⟨_, φ, rfl, Category.comp_id _⟩

end Restructuring

/-- Composites of an invertible 2-morphism with morphisms on both sides. -/
theorem IsTwoIso.whisker {f g : X ⟶ Y} {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x}
    (h : IsTwoIso f g φ) (a : W ⟶ X) (b : Y ⟶ Z) {f' g' : W ⟶ Z} (hf : f' = a ≫ f ≫ b)
    (hg : g' = a ≫ g ≫ b) {φ' : ∀ x, Hom.obj f' x ≅ Hom.obj g' x}
    (hφ : ∀ x, HEq (φ' x) (b.toFunctor.mapIso (φ (a.toFunctor.obj x)))) :
    IsTwoIso f' g' φ' := by
  subst hf hg
  obtain ⟨α, hα, e⟩ := h
  refine ⟨Functor.isoWhiskerLeft a.toFunctor (Functor.isoWhiskerRight α b.toFunctor),
    K.twoCell_whiskerLeft a.str (K.twoCell_whiskerRight hα b.str), fun x => ?_⟩
  rw [eq_of_heq (hφ x), ← e]
  rfl

/-- A morphism into a pullback after another one. -/
@[reassoc]
theorem comp_lift {A B C : K.Obj} {f : A ⟶ B} {g : C ⟶ B} [IsIsofibration g.toFunctor]
    (r : W ⟶ X) (p : X ⟶ A) (q : X ⟶ C) (w : p ≫ f = q ≫ g) :
    r ≫ lift p q w = lift (r ≫ p) (r ≫ q) (by simp only [Category.assoc, w]) :=
  pullback_hom_ext (by simp) (by simp)

end ConcreteTwoCategory

namespace Dicategory

variable {K : ConcreteTwoCategory.{u, v}}

/-- The objects of cells, with another structure on the 2-cells. -/
@[reducible]
def Cells.restructure (C : Cells K) (R : Restructuring C.C₂) : Cells K where
  C₀ := C.C₀
  C₁ := C.C₁
  C₂ := R.obj
  s₀ := C.s₀
  t₀ := C.t₀
  s₁ := R.iso.inv ≫ C.s₁
  t₁ := R.iso.inv ≫ C.t₁
  target_source := by rw [Category.assoc, C.target_source, Category.assoc]
  target_target := by rw [Category.assoc, C.target_target, Category.assoc]
  isIso₀ := C.isIso₀
  isIso₁ := C.isIso₁
  fibration₁ := C.fibration₁
  fibration₂ := C.fibration₂

attribute [local simp] Operations.id₁_source Operations.id₁_target Operations.hcomp_source
  Operations.hcomp_target Operations.id₂_source Operations.id₂_target Operations.vcomp_source
  Operations.vcomp_target Operations.leftId_target Operations.rightId_target Cells.rSource
  Cells.rTarget Cells.lSource Cells.lTarget Cells.leftUnitPair Cells.rightUnitPair pullback_square
  Operations.whiskerR_source Operations.whiskerR_target Operations.whiskerL_source
  Operations.whiskerL_target Operations.leftId_source Operations.rightId_source comp_lift
  comp_lift_assoc

namespace Cells

variable (C : Cells K) (R : Restructuring C.C₂)

/-- The vertically composable pairs with the given structure. -/
def vChange : (C.restructure R).V ⟶ C.V :=
  lift ((C.restructure R).vUpper ≫ R.iso.inv) ((C.restructure R).vLower ≫ R.iso.inv)
    ((Category.assoc _ _ _).trans
      ((pullback_square _ (C.restructure R).s₁).trans (Category.assoc _ _ _).symm))

/-- The pairs of a 2-cell and a 1-cell on its right with the given structure. -/
def rChange : (C.restructure R).R ⟶ C.R :=
  lift (fst _ (C.restructure R).s₀ ≫ R.iso.inv) (snd _ (C.restructure R).s₀) (by
    simpa using pullback_square ((C.restructure R).t₁ ≫ (C.restructure R).t₀) (C.restructure R).s₀)

/-- The pairs of a 1-cell and a 2-cell on its right with the given structure. -/
def lChange : (C.restructure R).L ⟶ C.L :=
  lift (fst _ ((C.restructure R).s₁ ≫ (C.restructure R).s₀))
    (snd _ ((C.restructure R).s₁ ≫ (C.restructure R).s₀) ≫ R.iso.inv) (by simp)

end Cells

attribute [local simp] Cells.vChange Cells.rChange Cells.lChange

/-- The structure morphisms, with another structure on the 2-cells. -/
@[reducible]
def Operations.restructure (C : Operations K) (R : Restructuring C.C₂) : Operations K where
  toCells := C.toCells.restructure R
  id₁ := C.id₁
  id₁_source := C.id₁_source
  id₁_target := C.id₁_target
  hcomp := C.hcomp
  hcomp_source := C.hcomp_source
  hcomp_target := C.hcomp_target
  id₂ := C.id₂ ≫ R.iso.hom
  id₂_source := by simp
  id₂_target := by simp
  vcomp := C.toCells.vChange R ≫ C.vcomp ≫ R.iso.hom
  vcomp_source := by simp
  vcomp_target := by simp
  whiskerR := C.toCells.rChange R ≫ C.whiskerR ≫ R.iso.hom
  whiskerR_source := by simp
  whiskerR_target := by simp
  whiskerL := C.toCells.lChange R ≫ C.whiskerL ≫ R.iso.hom
  whiskerL_source := by simp
  whiskerL_target := by simp
  leftId := C.leftId ≫ R.iso.hom
  leftId_source := by simp
  leftId_target := by simp
  rightId := C.rightId ≫ R.iso.hom
  rightId_source := by simp
  rightId_target := by simp

namespace Operations

variable (C : Operations K) (R : Restructuring C.C₂)

/-- The triples of vertically composable 2-cells with the given structure. -/
def v₃Change : (C.restructure R).V₃ ⟶ C.V₃ :=
  lift (fst _ (C.restructure R).s₁ ≫ C.toCells.vChange R)
    (snd _ (C.restructure R).s₁ ≫ R.iso.inv) (by simp)

/-- The vertically composable pairs with a 1-cell on their right with the given structure. -/
def rvChange : (C.restructure R).RV ⟶ C.RV :=
  lift (fst _ (C.restructure R).s₀ ≫ C.toCells.vChange R) (snd _ (C.restructure R).s₀)
    (by simpa using pullback_square (snd (C.restructure R).t₁ (C.restructure R).s₁ ≫
      (C.restructure R).t₁ ≫ (C.restructure R).t₀) (C.restructure R).s₀)

/-- The vertically composable pairs with a 1-cell on their left with the given structure. -/
def lvChange : (C.restructure R).LV ⟶ C.LV :=
  lift (fst _ (C.restructure R).s₁ ≫ C.toCells.lChange R)
    (snd _ (C.restructure R).s₁ ≫ R.iso.inv) (by simp)

/-- The horizontally composable pairs of 2-cells with the given structure. -/
def hhChange : (C.restructure R).HH ⟶ C.HH :=
  lift (fst _ ((C.restructure R).s₁ ≫ (C.restructure R).s₀) ≫ R.iso.inv)
    (snd _ ((C.restructure R).s₁ ≫ (C.restructure R).s₀) ≫ R.iso.inv) (by
      simpa using pullback_square ((C.restructure R).t₁ ≫ (C.restructure R).t₀)
        ((C.restructure R).s₁ ≫ (C.restructure R).s₀))

/-- The 2-cells with two 1-cells on their right with the given structure. -/
def rrChange : (C.restructure R).RR ⟶ C.RR :=
  lift (fst _ (C.restructure R).s₀ ≫ C.toCells.rChange R) (snd _ (C.restructure R).s₀) (by simp)

/-- The 2-cells with two 1-cells on their left with the given structure. -/
def llChange : (C.restructure R).LL ⟶ C.LL :=
  lift (fst _ ((C.restructure R).s₁ ≫ (C.restructure R).s₀))
    (snd _ ((C.restructure R).s₁ ≫ (C.restructure R).s₀) ≫ R.iso.inv) (by simp)

/-- The 2-cells between two 1-cells with the given structure. -/
def lrChange : (C.restructure R).LR ⟶ C.LR :=
  lift (fst _ (C.restructure R).s₀ ≫ C.toCells.lChange R) (snd _ (C.restructure R).s₀)
    (by simpa using pullback_square (snd (C.restructure R).t₀ ((C.restructure R).s₁ ≫
      (C.restructure R).s₀) ≫ (C.restructure R).t₁ ≫ (C.restructure R).t₀) (C.restructure R).s₀)

end Operations

attribute [local simp] Operations.v₃Change Operations.rvChange Operations.lvChange
  Operations.hhChange Operations.rrChange Operations.llChange Operations.lrChange

attribute [local simp] Operations.topIdSrc Operations.bottomIdSrc Operations.vassocSrc
  Operations.vassocTgt Operations.expandRSrc Operations.expandLSrc

/-- The 2-data on vertical composition. -/
@[reducible]
def VerticalTransformations.restructure {C : Operations K} (T : VerticalTransformations C)
    (R : Restructuring C.C₂) : VerticalTransformations (C.restructure R) where
  topId := T.topId
  bottomId := T.bottomId
  vassoc := T.vassoc
  expandR := T.expandR
  expandL := T.expandL
  topId_source := T.topId_source
  topId_target := T.topId_target
  bottomId_source := T.bottomId_source
  bottomId_target := T.bottomId_target
  vassoc_source := T.vassoc_source
  vassoc_target := T.vassoc_target
  expandR_source := T.expandR_source
  expandR_target := T.expandR_target
  expandL_source := T.expandL_source
  expandL_target := T.expandL_target
  topId_isTwoIso := T.topId_isTwoIso.whisker R.iso.inv R.iso.hom (by simp) (by simp)
    fun _ => HEq.rfl
  bottomId_isTwoIso := T.bottomId_isTwoIso.whisker R.iso.inv R.iso.hom (by simp) (by simp)
    fun _ => HEq.rfl
  vassoc_isTwoIso := T.vassoc_isTwoIso.whisker (C.v₃Change R) R.iso.hom (by simp) (by simp)
    fun _ => HEq.rfl
  expandR_isTwoIso := T.expandR_isTwoIso.whisker (𝟙 _) R.iso.hom (by simp) (by simp)
    fun _ => HEq.rfl
  expandL_isTwoIso := T.expandL_isTwoIso.whisker (𝟙 _) R.iso.hom (by simp) (by simp)
    fun _ => HEq.rfl

attribute [local simp] Operations.dewhiskerRSrc Operations.dewhiskerRTgt Operations.dewhiskerLSrc
  Operations.dewhiskerLTgt Operations.switchSrc Operations.switchTgt Operations.whiskerAssocRSrc
  Operations.whiskerAssocRTgt Operations.whiskerAssocLSrc Operations.whiskerAssocLTgt
  Operations.whiskerAssocMSrc Operations.whiskerAssocMTgt Operations.hassocSrc Operations.hassocTgt

/-- The 2-data on whiskers of vertical composites. -/
@[reducible]
def CompositionTransformations.restructure {C : Operations K} (T : CompositionTransformations C)
    (R : Restructuring C.C₂) : CompositionTransformations (C.restructure R) where
  toVertical := T.toVertical.restructure R
  dewhiskerR := T.dewhiskerR
  dewhiskerL := T.dewhiskerL
  switch := T.switch
  dewhiskerR_source := T.dewhiskerR_source
  dewhiskerR_target := T.dewhiskerR_target
  dewhiskerL_source := T.dewhiskerL_source
  dewhiskerL_target := T.dewhiskerL_target
  switch_source := T.switch_source
  switch_target := T.switch_target
  dewhiskerR_isTwoIso := T.dewhiskerR_isTwoIso.whisker (C.rvChange R) R.iso.hom (by simp) (by simp)
    fun _ => HEq.rfl
  dewhiskerL_isTwoIso := T.dewhiskerL_isTwoIso.whisker (C.lvChange R) R.iso.hom (by simp) (by simp)
    fun _ => HEq.rfl
  switch_isTwoIso := T.switch_isTwoIso.whisker (C.hhChange R) R.iso.hom (by simp) (by simp)
    fun _ => HEq.rfl

/-- The horizontal associators. -/
@[reducible]
def AssociatorTransformations.restructure {C : Operations K} (T : AssociatorTransformations C)
    (R : Restructuring C.C₂) : AssociatorTransformations (C.restructure R) where
  whiskerAssocR := T.whiskerAssocR
  whiskerAssocL := T.whiskerAssocL
  whiskerAssocM := T.whiskerAssocM
  hassoc := T.hassoc
  hassoc_source := T.hassoc_source
  hassoc_target := T.hassoc_target
  whiskerAssocR_source := T.whiskerAssocR_source
  whiskerAssocL_source := T.whiskerAssocL_source
  whiskerAssocM_source := T.whiskerAssocM_source
  whiskerAssocR_target := T.whiskerAssocR_target
  whiskerAssocL_target := T.whiskerAssocL_target
  whiskerAssocM_target := T.whiskerAssocM_target
  whiskerAssocR_isTwoIso := T.whiskerAssocR_isTwoIso.whisker (C.rrChange R) R.iso.hom (by simp)
    (by simp) fun _ => HEq.rfl
  whiskerAssocL_isTwoIso := T.whiskerAssocL_isTwoIso.whisker (C.llChange R) R.iso.hom (by simp)
    (by simp) fun _ => HEq.rfl
  whiskerAssocM_isTwoIso := T.whiskerAssocM_isTwoIso.whisker (C.lrChange R) R.iso.hom (by simp)
    (by simp) fun _ => HEq.rfl
  hassoc_isTwoIso := T.hassoc_isTwoIso

attribute [local simp] Operations.passLSrc Operations.passLTgt Operations.passRSrc
  Operations.passRTgt Operations.idExpandLSrc Operations.idExpandRSrc Operations.flipSrc
  Operations.flipTgt

/-- The data of a dicategory object with another structure on its 2-cells: the same functors and
the same cells. -/
@[reducible]
def Transformations.restructure (C : Transformations K) (R : Restructuring C.C₂) :
    Transformations K where
  toOperations := C.toOperations.restructure R
  toComposition := C.toComposition.restructure R
  toAssociator := C.toAssociator.restructure R
  passL := C.passL
  passR := C.passR
  swap := C.swap
  idExpandL := C.idExpandL
  idExpandR := C.idExpandR
  flip := C.flip
  passL_source := C.passL_source
  passL_target := C.passL_target
  passR_source := C.passR_source
  passR_target := C.passR_target
  swap_source := C.swap_source
  swap_target := C.swap_target
  idExpandL_source := C.idExpandL_source
  idExpandL_target := C.idExpandL_target
  idExpandR_source := C.idExpandR_source
  idExpandR_target := C.idExpandR_target
  flip_source := C.flip_source
  flip_target := C.flip_target
  passL_isTwoIso := C.passL_isTwoIso.whisker R.iso.inv R.iso.hom (by simp) (by simp)
    fun _ => HEq.rfl
  passR_isTwoIso := C.passR_isTwoIso.whisker R.iso.inv R.iso.hom (by simp) (by simp)
    fun _ => HEq.rfl
  swap_isTwoIso := C.swap_isTwoIso.whisker (𝟙 _) R.iso.hom (by simp) (by simp) fun _ => HEq.rfl
  idExpandL_isTwoIso := C.idExpandL_isTwoIso.whisker (𝟙 _) R.iso.hom (by simp) (by simp)
    fun _ => HEq.rfl
  idExpandR_isTwoIso := C.idExpandR_isTwoIso.whisker (𝟙 _) R.iso.hom (by simp) (by simp)
    fun _ => HEq.rfl
  flip_isTwoIso := C.flip_isTwoIso.whisker (𝟙 _) R.iso.hom (by simp) (by simp) fun _ => HEq.rfl

/-- An invertible family stays invertible. -/
theorem IsInvertibleFamily.restructure {C : Transformations K} {w : C.C₁ ⟶ C.C₂}
    (h : IsInvertibleFamily C w) (R : Restructuring C.C₂) :
    IsInvertibleFamily (C.restructure R) (w ≫ R.iso.hom) := by
  obtain ⟨l, hs, ht, η, θ, a, b, hη, hθ, hη', hθ', tri⟩ := h
  exact ⟨l ≫ R.iso.hom, by simpa using hs, by simpa using ht, η, θ,
    a.whisker (𝟙 _) R.iso.hom (by simp) (by simp) fun _ => HEq.rfl,
    b.whisker (𝟙 _) R.iso.hom (by simp) (by simp) fun _ => HEq.rfl, hη, hθ, hη', hθ', tri⟩

set_option maxHeartbeats 1200000 in
/-- **A dicategory object with another structure on its 2-cells** is one. -/
def restructure (C : Dicategory K) (R : Restructuring C.C₂) : Dicategory K where
  toTransformations := C.toTransformations.restructure R
  leftId_invertible := IsInvertibleFamily.restructure C.leftId_invertible R
  rightId_invertible := IsInvertibleFamily.restructure C.rightId_invertible R
  vertical :=
    { top_eq_bottom := C.vertical.top_eq_bottom
      vassoc_top := C.vertical.vassoc_top
      vassoc_bottom := C.vertical.vassoc_bottom
      vassoc_middle := C.vertical.vassoc_middle
      vassoc_pentagon := C.vertical.vassoc_pentagon
      dewhiskerR_top := C.vertical.dewhiskerR_top
      dewhiskerR_bottom := C.vertical.dewhiskerR_bottom
      dewhiskerL_top := C.vertical.dewhiskerL_top
      dewhiskerL_bottom := C.vertical.dewhiskerL_bottom
      switch_id_right := C.vertical.switch_id_right
      switch_id_left := C.vertical.switch_id_left }
  composition :=
    { dewhiskerR_vassoc := C.composition.dewhiskerR_vassoc
      dewhiskerL_vassoc := C.composition.dewhiskerL_vassoc
      switch_comp_left := C.composition.switch_comp_left
      switch_comp_right := C.composition.switch_comp_right }
  associator :=
    { expandR_assoc := C.associator.expandR_assoc
      expandL_assoc := C.associator.expandL_assoc
      expand_middle_assoc := C.associator.expand_middle_assoc
      dewhiskerR_assoc := C.associator.dewhiskerR_assoc
      dewhiskerL_assoc := C.associator.dewhiskerL_assoc
      dewhisker_middle_assoc := C.associator.dewhisker_middle_assoc
      switch_whiskerR := C.associator.switch_whiskerR
      switch_whiskerL := C.associator.switch_whiskerL }
  pentagon :=
    { switch_middle := C.pentagon.switch_middle
      whiskerAssocR_pentagon := C.pentagon.whiskerAssocR_pentagon
      whiskerAssocL_pentagon := C.pentagon.whiskerAssocL_pentagon
      whiskerAssocM_right := C.pentagon.whiskerAssocM_right
      whiskerAssocM_left := C.pentagon.whiskerAssocM_left
      hassoc_pentagon := C.pentagon.hassoc_pentagon }
  pass :=
    { passL_id := C.pass.passL_id
      passR_id := C.pass.passR_id
      passL_comp := C.pass.passL_comp
      passR_comp := C.pass.passR_comp }
  switchIdentity :=
    { switch_leftId := C.switchIdentity.switch_leftId
      switch_rightId := C.switchIdentity.switch_rightId
      switch_passR := C.switchIdentity.switch_passR
      switch_passL := C.switchIdentity.switch_passL
      passL_whiskerR := C.switchIdentity.passL_whiskerR
      passR_whiskerL := C.switchIdentity.passR_whiskerL }
  identityExpansion :=
    { passL_swap := C.identityExpansion.passL_swap
      passR_swap := C.identityExpansion.passR_swap
      passL_passR := C.identityExpansion.passL_passR
      idExpandL_assoc := C.identityExpansion.idExpandL_assoc
      idExpandR_assoc := C.identityExpansion.idExpandR_assoc
      flip_assoc_left := C.identityExpansion.flip_assoc_left
      flip_assoc_right := C.identityExpansion.flip_assoc_right }

end Dicategory

end FieldTheoryResults

end
