/-
Forgetting the structure of a dicategory object.
-/
import Canon.FieldTheoryResults.Dicategory

/-!
# Forgetting the structure of a dicategory object

The data of a dicategory object in a 2-category of categories with structure have underlying data
in the 2-category of categories: the same categories, functors and natural isomorphisms. A
dicategory object in categories has an associated tricategory; we give its cells.

## Main definitions

* `FieldTheoryResults.Dicategory.Transformations.forget`: the underlying data in categories.
* `FieldTheoryResults.Dicategory.Cells.OneCell`, `FieldTheoryResults.Dicategory.Cells.TwoCell`,
  `FieldTheoryResults.Dicategory.Cells.ThreeCell`: the morphisms of the associated tricategory, whose objects
  are the 0-cells.
-/

universe u v

noncomputable section

namespace FieldTheoryResults

open CategoryTheory ConcreteTwoCategory

namespace ConcreteTwoCategory

variable {K : ConcreteTwoCategory.{u, v}}

/-- The category under an object. -/
@[reducible]
def forgetObj (X : K.Obj) : cat.{u, v}.Obj := ⟨X.carrier, PUnit.unit⟩

/-- The functor under a morphism. -/
@[reducible]
def forgetHom {X Y : K.Obj} (f : X ⟶ Y) : forgetObj X ⟶ forgetObj Y :=
  ⟨f.toFunctor, PUnit.unit⟩

/-- A morphism of categories is its functor. -/
theorem cat_hom_ext {X Y : cat.{u, v}.Obj} {f g : X ⟶ Y} (h : f.toFunctor = g.toFunctor) :
    f = g :=
  hom_eq_of_sigma (Sigma.ext h HEq.rfl)

/-- An invertible 2-morphism is one of categories. -/
theorem IsTwoIso.forget {X Y : K.Obj} {f g : X ⟶ Y} {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x}
    (h : IsTwoIso f g φ) {f' g' : forgetObj X ⟶ forgetObj Y} (hf : f' = forgetHom f)
    (hg : g' = forgetHom g) {φ' : ∀ x, Hom.obj f' x ≅ Hom.obj g' x}
    (hφ : ∀ x, HEq (φ' x) (φ x)) : IsTwoIso f' g' φ' := by
  subst hf hg
  obtain ⟨a, -, ha⟩ := h
  exact ⟨a, trivial, fun x => (ha x).trans (eq_of_heq (hφ x)).symm⟩

end ConcreteTwoCategory

namespace Dicategory

variable {K : ConcreteTwoCategory.{u, v}}

/-- The objects of cells, as categories. -/
@[reducible]
def Cells.forget (C : Cells K) : Cells cat.{u, v} where
  C₀ := forgetObj C.C₀
  C₁ := forgetObj C.C₁
  C₂ := forgetObj C.C₂
  s₀ := forgetHom C.s₀
  t₀ := forgetHom C.t₀
  s₁ := forgetHom C.s₁
  t₁ := forgetHom C.t₁
  target_source := cat_hom_ext (congrArg Hom.toFunctor C.target_source :)
  target_target := cat_hom_ext (congrArg Hom.toFunctor C.target_target :)
  isIso₀ := C.isIso₀
  isIso₁ := C.isIso₁
  fibration₁ := C.fibration₁
  fibration₂ := C.fibration₂

/-- The structure functors. -/
@[reducible]
def Operations.forget (C : Operations K) : Operations cat.{u, v} where
  toCells := C.toCells.forget
  id₁ := forgetHom C.id₁
  id₁_source := cat_hom_ext (congrArg Hom.toFunctor C.id₁_source :)
  id₁_target := cat_hom_ext (congrArg Hom.toFunctor C.id₁_target :)
  hcomp := forgetHom C.hcomp
  hcomp_source := cat_hom_ext (congrArg Hom.toFunctor C.hcomp_source :)
  hcomp_target := cat_hom_ext (congrArg Hom.toFunctor C.hcomp_target :)
  id₂ := forgetHom C.id₂
  id₂_source := cat_hom_ext (congrArg Hom.toFunctor C.id₂_source :)
  id₂_target := cat_hom_ext (congrArg Hom.toFunctor C.id₂_target :)
  vcomp := forgetHom C.vcomp
  vcomp_source := cat_hom_ext (congrArg Hom.toFunctor C.vcomp_source :)
  vcomp_target := cat_hom_ext (congrArg Hom.toFunctor C.vcomp_target :)
  whiskerR := forgetHom C.whiskerR
  whiskerR_source := cat_hom_ext (congrArg Hom.toFunctor C.whiskerR_source :)
  whiskerR_target := cat_hom_ext (congrArg Hom.toFunctor C.whiskerR_target :)
  whiskerL := forgetHom C.whiskerL
  whiskerL_source := cat_hom_ext (congrArg Hom.toFunctor C.whiskerL_source :)
  whiskerL_target := cat_hom_ext (congrArg Hom.toFunctor C.whiskerL_target :)
  leftId := forgetHom C.leftId
  leftId_source := cat_hom_ext (congrArg Hom.toFunctor C.leftId_source :)
  leftId_target := cat_hom_ext (congrArg Hom.toFunctor C.leftId_target :)
  rightId := forgetHom C.rightId
  rightId_source := cat_hom_ext (congrArg Hom.toFunctor C.rightId_source :)
  rightId_target := cat_hom_ext (congrArg Hom.toFunctor C.rightId_target :)

/-- The 2-data on vertical composition, with the structure forgotten. -/
@[reducible]
def VerticalTransformations.forget {O : Operations K} (C : VerticalTransformations O) :
    VerticalTransformations O.forget where
  topId := C.topId
  bottomId := C.bottomId
  vassoc := C.vassoc
  expandR := C.expandR
  expandL := C.expandL
  topId_source := C.topId_source
  topId_target := C.topId_target
  bottomId_source := C.bottomId_source
  bottomId_target := C.bottomId_target
  vassoc_source := C.vassoc_source
  vassoc_target := C.vassoc_target
  expandR_source := C.expandR_source
  expandR_target := C.expandR_target
  expandL_source := C.expandL_source
  expandL_target := C.expandL_target
  topId_isTwoIso := C.topId_isTwoIso.forget (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl
  bottomId_isTwoIso := C.bottomId_isTwoIso.forget
    (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl
  vassoc_isTwoIso := C.vassoc_isTwoIso.forget (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl
  expandR_isTwoIso := C.expandR_isTwoIso.forget (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl
  expandL_isTwoIso := C.expandL_isTwoIso.forget (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl

/-- The first eight 2-data, with the structure forgotten. -/
@[reducible]
def CompositionTransformations.forget {O : Operations K} (C : CompositionTransformations O) :
    CompositionTransformations O.forget where
  toVertical := C.toVertical.forget
  dewhiskerR := C.dewhiskerR
  dewhiskerL := C.dewhiskerL
  switch := C.switch
  dewhiskerR_source := C.dewhiskerR_source
  dewhiskerR_target := C.dewhiskerR_target
  dewhiskerL_source := C.dewhiskerL_source
  dewhiskerL_target := C.dewhiskerL_target
  switch_source := C.switch_source
  switch_target := C.switch_target
  dewhiskerR_isTwoIso := C.dewhiskerR_isTwoIso.forget
    (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl
  dewhiskerL_isTwoIso := C.dewhiskerL_isTwoIso.forget
    (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl
  switch_isTwoIso := C.switch_isTwoIso.forget (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl

/-- The horizontal associators, with the structure forgotten. -/
@[reducible]
def AssociatorTransformations.forget {O : Operations K} (C : AssociatorTransformations O) :
    AssociatorTransformations O.forget where
  whiskerAssocR := C.whiskerAssocR
  whiskerAssocL := C.whiskerAssocL
  whiskerAssocM := C.whiskerAssocM
  hassoc := C.hassoc
  hassoc_source := C.hassoc_source
  hassoc_target := C.hassoc_target
  whiskerAssocR_source := C.whiskerAssocR_source
  whiskerAssocL_source := C.whiskerAssocL_source
  whiskerAssocM_source := C.whiskerAssocM_source
  whiskerAssocR_target := C.whiskerAssocR_target
  whiskerAssocL_target := C.whiskerAssocL_target
  whiskerAssocM_target := C.whiskerAssocM_target
  whiskerAssocR_isTwoIso := C.whiskerAssocR_isTwoIso.forget
    (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl
  whiskerAssocL_isTwoIso := C.whiskerAssocL_isTwoIso.forget
    (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl
  whiskerAssocM_isTwoIso := C.whiskerAssocM_isTwoIso.forget
    (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl
  hassoc_isTwoIso := C.hassoc_isTwoIso.forget (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl

/-- The data of a dicategory object with the structure forgotten: the same categories, functors and
natural isomorphisms, in the 2-category of categories.

See more: bdh-conformal-nets-iv p.5 -/
@[reducible]
def Transformations.forget (C : Transformations K) : Transformations cat.{u, v} where
  toOperations := C.toOperations.forget
  toComposition := C.toComposition.forget
  toAssociator := C.toAssociator.forget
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
  passL_isTwoIso := C.passL_isTwoIso.forget (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl
  passR_isTwoIso := C.passR_isTwoIso.forget (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl
  swap_isTwoIso := C.swap_isTwoIso.forget (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl
  idExpandL_isTwoIso := C.idExpandL_isTwoIso.forget
    (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl
  idExpandR_isTwoIso := C.idExpandR_isTwoIso.forget
    (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl
  flip_isTwoIso := C.flip_isTwoIso.forget (cat_hom_ext rfl) (cat_hom_ext rfl) fun _ => HEq.rfl

namespace Cells

variable (C : Cells K)

/-- A 1-morphism from `a` to `b` of the associated tricategory: a 1-cell with these ends.

See more: bdh-conformal-nets-iv p.5 -/
def OneCell (a b : C.C₀.carrier) : Type u :=
  { D : C.C₁.carrier // C.s₀.toFunctor.obj D = a ∧ C.t₀.toFunctor.obj D = b }

/-- A 2-morphism from `D` to `E` of the associated tricategory: a 2-cell with these ends.

See more: bdh-conformal-nets-iv p.5 -/
def TwoCell (D E : C.C₁.carrier) : Type u :=
  { h : C.C₂.carrier // C.s₁.toFunctor.obj h = D ∧ C.t₁.toFunctor.obj h = E }

/-- A 3-morphism from `h` to `k` of the associated tricategory: a morphism of 2-cells over the
identities of both ends.

See more: bdh-conformal-nets-iv p.5 -/
def ThreeCell (h k : C.C₂.carrier) : Type v :=
  { f : h ⟶ k // IsEqToHom (C.s₁.toFunctor.map f) ∧ IsEqToHom (C.t₁.toFunctor.map f) }

variable {C}

/-- The composite of two 3-morphisms. -/
def ThreeCell.comp {h k l : C.C₂.carrier} (f : C.ThreeCell h k) (g : C.ThreeCell k l) :
    C.ThreeCell h l :=
  ⟨f.1 ≫ g.1, by
    obtain ⟨⟨a, b⟩, c, d⟩ := f.2
    obtain ⟨⟨a', b'⟩, c', d'⟩ := g.2
    exact ⟨⟨a.trans a', by rw [Functor.map_comp, b, b', eqToHom_trans]⟩,
      c.trans c', by rw [Functor.map_comp, d, d', eqToHom_trans]⟩⟩

end Cells

end Dicategory

end FieldTheoryResults
