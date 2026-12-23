/-
Tests for dicategory objects.
-/
import Canon.FieldTheoryResults.Dicategory
import Canon.Lemmas.Checks.PairDicategory
import Canon.Lemmas.FurtherNotions.ArrowDicategory
import Canon.Lemmas.FurtherNotions.CocycleCategory
import Canon.Lemmas.FurtherNotions.RescaledDicategory
import Canon.Lemmas.FieldTheoryResults.BraidedDicategory
import Canon.Lemmas.FieldTheoryResults.ThinDicategory
import Canon.Lemmas.BraidLine
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.Ring
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Tests for dicategory objects

A braided monoidal category is a dicategory object of categories with one 0-cell and one 1-cell, and
the arrows of a monoidal category are the 2-cells of another. If the structure isomorphisms are
integer functions of their cells, then each axiom is an equation between these functions, such as
the cocycle condition. All of them hold after each value of each operation of a strict example is
changed by an integer, and each fails for some functions. With several 0-cells there is an equation
for each path of them. A preordered monoid is a dicategory object with thin 2-cells; a preordered
semigroup with a one-sided unit shows that invertibility of an upper identity is not automatic.
-/

noncomputable section

namespace FieldTheoryResults.Dicategory.Sanity

open CategoryTheory MonoidalCategory ConcreteTwoCategory BraidedDicategory
open CategoryTheory.EnrichedSanity (BraidLine)

/-! ### The values of the operations of the example -/

section Values

variable (M : Type) [Category.{0} M] [MonoidalCategory M]

/-- A 2-cell whiskered on the right is itself. -/
theorem whR_eq
    (h : (operations M).C₂.carrier) (E : (operations M).C₁.carrier) (e) :
    (operations M).whR h E e = h := rfl

/-- A 2-cell whiskered on the left is itself. -/
theorem whL_eq
    (E : (operations M).C₁.carrier) (h : (operations M).C₂.carrier) (e) :
    (operations M).whL E h e = h := rfl

/-- Vertical composition is the tensor product. -/
theorem compV_eq
    (h k : (operations M).C₂.carrier) (e) :
    (operations M).compV h k e = tensorObj (C := M) h k := rfl

/-- The identity 2-cell is the unit. -/
theorem idCell₂_eq
    (D : (operations M).C₁.carrier) :
    (operations M).idCell₂ D = 𝟙_ M := rfl

/-- The upper left identity is the unit. -/
theorem leftIdCell_eq
    (D : (operations M).C₁.carrier) :
    (operations M).leftIdCell D = 𝟙_ M := rfl

/-- The upper right identity is the unit. -/
theorem rightIdCell_eq
    (D : (operations M).C₁.carrier) :
    (operations M).rightIdCell D = 𝟙_ M := rfl

variable {M} {h h' k k' : (operations M).C₂.carrier} {E E' D D' : (operations M).C₁.carrier}

/-- Vertical composition of isomorphisms is their tensor product. -/
theorem mapV_hom (f : h ≅ h') (g : k ≅ k') (w) :
    ((operations M).mapV f g w).hom = tensorHom (C := M) f.hom g.hom := rfl

/-- An isomorphism composed with a 2-cell below is whiskered on the right by it. -/
theorem mapVLeft_hom (f : h ≅ h') (k : (operations M).C₂.carrier)
    [IsEqToHom ((operations M).t₁.toFunctor.map f.hom)] (e) :
    ((operations M).mapVLeft f k e).hom = whiskerRight (C := M) f.hom k :=
  tensorHom_id (C := M) _ _

/-- An isomorphism composed with a 2-cell above is whiskered on the left by it. -/
theorem mapVRight_hom (h : (operations M).C₂.carrier) (g : k ≅ k')
    [IsEqToHom ((operations M).s₁.toFunctor.map g.hom)] (e) :
    ((operations M).mapVRight h g e).hom = whiskerLeft (C := M) h g.hom :=
  id_tensorHom (C := M) _ _

/-- An isomorphism whiskered by a 1-cell on the right is itself. -/
theorem mapRLeft_hom (f : h ≅ h') (E : (operations M).C₁.carrier)
    [IsEqToHom ((operations M).t₀.toFunctor.map ((operations M).t₁.toFunctor.map f.hom))] (e) :
    ((operations M).mapRLeft f E e).hom = f.hom := rfl

/-- An isomorphism whiskered by a 1-cell on the left is itself. -/
theorem mapLRight_hom (D : (operations M).C₁.carrier) (g : k ≅ k')
    [IsEqToHom ((operations M).s₀.toFunctor.map ((operations M).s₁.toFunctor.map g.hom))] (e) :
    ((operations M).mapLRight D g e).hom = g.hom := rfl

/-- An isomorphism of 1-cells whiskers a 2-cell on its right to an identity. -/
theorem mapRRight_hom (h : (operations M).C₂.carrier) (g : E ≅ E')
    [IsEqToHom ((operations M).s₀.toFunctor.map g.hom)] (e) :
    ((operations M).mapRRight h g e).hom = 𝟙 h := rfl

/-- An isomorphism of 1-cells whiskers a 2-cell on its left to an identity. -/
theorem mapLLeft_hom (f : D ≅ D') (k : (operations M).C₂.carrier)
    [IsEqToHom ((operations M).t₀.toFunctor.map f.hom)] (e) :
    ((operations M).mapLLeft f k e).hom = 𝟙 k := rfl

end Values

/-! ### A braided monoidal category is a dicategory object -/

variable (M : Type) [Category.{0} M] [MonoidalCategory M] [BraidedCategory M]

set_option maxHeartbeats 4000000 in
/-- The axioms of `VerticalCoherence` hold in a braided monoidal category. -/
theorem braided_verticalCoherence : VerticalCoherence (transformations M) := by
  constructor
  all_goals
    dsimp only [Diagram.TopEqBottom, Diagram.VassocTop, Diagram.VassocBottom,
      Diagram.VassocMiddle, Diagram.VassocPentagon, Diagram.DewhiskerRTop,
      Diagram.DewhiskerRBottom, Diagram.DewhiskerLTop, Diagram.DewhiskerLBottom,
      Diagram.SwitchIdRight, Diagram.SwitchIdLeft]
    intros
    simp only [Agree, glue]
    repeat
      first
      | erw [eqToIso_refl] | erw [eqToHom_refl] | erw [Iso.trans_hom]
      | erw [Iso.refl_hom] | erw [mapVLeft_hom] | erw [mapVRight_hom] | erw [mapV_hom]
      | erw [mapRLeft_hom] | erw [mapLRight_hom] | erw [mapRRight_hom] | erw [mapLLeft_hom]
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [tensorHom_id]
      | erw [id_tensorHom] | erw [MonoidalCategory.id_whiskerRight]
      | erw [MonoidalCategory.whiskerLeft_id]
    try dsimp [whR_eq, whL_eq, compV_eq, idCell₂_eq, leftIdCell_eq, rightIdCell_eq]
    try simp [MonoidalCategory.unitors_equal]

set_option maxHeartbeats 4000000 in
/-- The axioms of `CompositionCoherence` hold in a braided monoidal category. -/
theorem braided_compositionCoherence : CompositionCoherence (transformations M) := by
  constructor
  all_goals
    dsimp only [Diagram.DewhiskerRVassoc, Diagram.DewhiskerLVassoc, Diagram.SwitchCompLeft,
      Diagram.SwitchCompRight]
    intros
    simp only [Agree, glue]
    repeat
      first
      | erw [eqToIso_refl] | erw [eqToHom_refl] | erw [Iso.trans_hom]
      | erw [Iso.refl_hom] | erw [mapVLeft_hom] | erw [mapVRight_hom] | erw [mapV_hom]
      | erw [mapRLeft_hom] | erw [mapLRight_hom] | erw [mapRRight_hom] | erw [mapLLeft_hom]
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [tensorHom_id]
      | erw [id_tensorHom] | erw [MonoidalCategory.id_whiskerRight]
      | erw [MonoidalCategory.whiskerLeft_id]
    try dsimp [whR_eq, whL_eq, compV_eq, idCell₂_eq, leftIdCell_eq, rightIdCell_eq]
    try simp

set_option maxHeartbeats 4000000 in
/-- The axioms of `AssociatorCoherence` hold in a braided monoidal category. -/
theorem braided_associatorCoherence : AssociatorCoherence (transformations M) := by
  constructor
  all_goals
    dsimp only [Diagram.ExpandRAssoc, Diagram.ExpandLAssoc, Diagram.ExpandMiddleAssoc,
      Diagram.DewhiskerRAssoc, Diagram.DewhiskerLAssoc, Diagram.DewhiskerMiddleAssoc,
      Diagram.SwitchWhiskerR, Diagram.SwitchWhiskerL]
    intros
    simp only [Agree, glue]
    repeat
      first
      | erw [eqToIso_refl] | erw [eqToHom_refl] | erw [Iso.trans_hom]
      | erw [Iso.refl_hom] | erw [mapVLeft_hom] | erw [mapVRight_hom] | erw [mapV_hom]
      | erw [mapRLeft_hom] | erw [mapLRight_hom] | erw [mapRRight_hom] | erw [mapLLeft_hom]
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [tensorHom_id]
      | erw [id_tensorHom] | erw [MonoidalCategory.id_whiskerRight]
      | erw [MonoidalCategory.whiskerLeft_id]
    try dsimp [whR_eq, whL_eq, compV_eq, idCell₂_eq, leftIdCell_eq, rightIdCell_eq]
    try simp [MonoidalCategory.unitors_equal]

set_option maxHeartbeats 4000000 in
/-- The axioms of `PentagonCoherence` hold in a braided monoidal category. -/
theorem braided_pentagonCoherence : PentagonCoherence (transformations M) := by
  constructor
  all_goals
    dsimp only [Diagram.SwitchMiddle, Diagram.WhiskerAssocRPentagon,
      Diagram.WhiskerAssocLPentagon, Diagram.WhiskerAssocMRight, Diagram.WhiskerAssocMLeft,
      Diagram.HassocPentagon]
    intros
    first
      | exact Subsingleton.elim _ _
      | (simp only [Agree, glue]
         repeat
           first
           | erw [eqToIso_refl] | erw [eqToHom_refl] | erw [Iso.trans_hom]
           | erw [Iso.refl_hom] | erw [mapVLeft_hom] | erw [mapVRight_hom] | erw [mapV_hom]
           | erw [mapRLeft_hom] | erw [mapLRight_hom] | erw [mapRRight_hom] | erw [mapLLeft_hom]
           | erw [Category.id_comp] | erw [Category.comp_id] | erw [tensorHom_id]
           | erw [id_tensorHom] | erw [MonoidalCategory.id_whiskerRight]
           | erw [MonoidalCategory.whiskerLeft_id]
         try dsimp [whR_eq, whL_eq, compV_eq, idCell₂_eq, leftIdCell_eq, rightIdCell_eq]
         try simp [MonoidalCategory.unitors_equal])

set_option maxHeartbeats 4000000 in
/-- The axioms of `PassCoherence` hold in a braided monoidal category. -/
theorem braided_passCoherence : PassCoherence (transformations M) := by
  constructor
  all_goals
    dsimp only [Diagram.D3_18, Diagram.D3_18_variant, Diagram.D3_19, Diagram.D3_19_variant]
    intros
    simp only [Agree, glue]
    repeat
      first
      | erw [eqToIso_refl] | erw [eqToHom_refl] | erw [Iso.trans_hom]
      | erw [Iso.refl_hom] | erw [mapVLeft_hom] | erw [mapVRight_hom] | erw [mapV_hom]
      | erw [mapRLeft_hom] | erw [mapLRight_hom] | erw [mapRRight_hom] | erw [mapLLeft_hom]
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [tensorHom_id]
      | erw [id_tensorHom] | erw [MonoidalCategory.id_whiskerRight]
      | erw [MonoidalCategory.whiskerLeft_id]
    try dsimp [whR_eq, whL_eq, compV_eq, idCell₂_eq, leftIdCell_eq, rightIdCell_eq]
    try simp
    all_goals monoidal

set_option maxHeartbeats 4000000 in
/-- The axioms of `SwitchIdentityCoherence` hold in a braided monoidal category. -/
theorem braided_switchIdentityCoherence : SwitchIdentityCoherence (transformations M) := by
  constructor
  all_goals
    dsimp only [Diagram.D3_20, Diagram.D3_20_variant, Diagram.D3_21, Diagram.D3_21_variant,
      Diagram.D3_22, Diagram.D3_22_variant]
    intros
    simp only [Agree, glue]
    repeat
      first
      | erw [eqToIso_refl] | erw [eqToHom_refl] | erw [Iso.trans_hom]
      | erw [Iso.refl_hom] | erw [mapVLeft_hom] | erw [mapVRight_hom] | erw [mapV_hom]
      | erw [mapRLeft_hom] | erw [mapLRight_hom] | erw [mapRRight_hom] | erw [mapLLeft_hom]
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [tensorHom_id]
      | erw [id_tensorHom] | erw [MonoidalCategory.id_whiskerRight]
      | erw [MonoidalCategory.whiskerLeft_id]
    try dsimp [whR_eq, whL_eq, compV_eq, idCell₂_eq, leftIdCell_eq, rightIdCell_eq]
    try simp

set_option maxHeartbeats 4000000 in
/-- The axioms of `IdentityExpansionCoherence` hold in a braided monoidal category. -/
theorem braided_identityExpansionCoherence : IdentityExpansionCoherence (transformations M) := by
  constructor
  all_goals
    dsimp only [Diagram.D3_23, Diagram.D3_23_variant, Diagram.D3_24, Diagram.D3_25,
      Diagram.D3_25_variant, Diagram.D3_26, Diagram.D3_26_variant]
    intros
    simp only [Agree, glue]
    repeat
      first
      | erw [eqToIso_refl] | erw [eqToHom_refl] | erw [Iso.trans_hom]
      | erw [Iso.refl_hom] | erw [mapVLeft_hom] | erw [mapVRight_hom] | erw [mapV_hom]
      | erw [mapRLeft_hom] | erw [mapLRight_hom] | erw [mapRRight_hom] | erw [mapLLeft_hom]
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [tensorHom_id]
      | erw [id_tensorHom] | erw [MonoidalCategory.id_whiskerRight]
      | erw [MonoidalCategory.whiskerLeft_id]
    try dsimp [whR_eq, whL_eq, compV_eq, idCell₂_eq, leftIdCell_eq, rightIdCell_eq]
    try simp
    all_goals monoidal

/-- The upper left identity of a braided monoidal category is invertible, by itself. -/
theorem braided_leftId_invertible :
    IsInvertibleFamily (transformations M) (transformations M).leftId := by
  refine ⟨(transformations M).leftId, toPoint_ext _ _, toPoint_ext _ _,
    fun _ => leftUnitor (C := M) (𝟙_ M), fun _ => leftUnitor (C := M) (𝟙_ M),
    isTwoIso_of_natural (fun _ => ?_), isTwoIso_of_natural (fun _ => ?_),
    fun _ => isEqToHom_point _, fun _ => isEqToHom_point _,
    fun _ => isEqToHom_point _, fun _ => isEqToHom_point _, fun D => ?_⟩
  · change (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (leftUnitor _).hom =
      (leftUnitor _).hom ≫ 𝟙 (𝟙_ M)
    simp
  · change (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (leftUnitor _).hom =
      (leftUnitor _).hom ≫ 𝟙 (𝟙_ M)
    simp
  · constructor
    all_goals
      simp only [Agree, glue]
      repeat
        first
        | erw [eqToIso_refl] | erw [eqToHom_refl] | erw [Iso.trans_hom]
        | erw [Iso.refl_hom] | erw [mapVLeft_hom] | erw [mapVRight_hom]
        | erw [Category.id_comp] | erw [Category.comp_id]
      monoidal

/-- The upper right identity of a braided monoidal category is invertible, by itself. -/
theorem braided_rightId_invertible :
    IsInvertibleFamily (transformations M) (transformations M).rightId := by
  refine ⟨(transformations M).rightId, toPoint_ext _ _, toPoint_ext _ _,
    fun _ => leftUnitor (C := M) (𝟙_ M), fun _ => leftUnitor (C := M) (𝟙_ M),
    isTwoIso_of_natural (fun _ => ?_), isTwoIso_of_natural (fun _ => ?_),
    fun _ => isEqToHom_point _, fun _ => isEqToHom_point _,
    fun _ => isEqToHom_point _, fun _ => isEqToHom_point _, fun D => ?_⟩
  · change (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (leftUnitor _).hom =
      (leftUnitor _).hom ≫ 𝟙 (𝟙_ M)
    simp
  · change (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (leftUnitor _).hom =
      (leftUnitor _).hom ≫ 𝟙 (𝟙_ M)
    simp
  · constructor
    all_goals
      simp only [Agree, glue]
      repeat
        first
        | erw [eqToIso_refl] | erw [eqToHom_refl] | erw [Iso.trans_hom]
        | erw [Iso.refl_hom] | erw [mapVLeft_hom] | erw [mapVRight_hom]
        | erw [Category.id_comp] | erw [Category.comp_id]
      monoidal

/-- A braided monoidal category as a dicategory object of categories. -/
def braidedDicategory : FieldTheoryResults.Dicategory ConcreteTwoCategory.cat.{0, 0} where
  toTransformations := transformations M
  leftId_invertible := braided_leftId_invertible M
  rightId_invertible := braided_rightId_invertible M
  vertical := braided_verticalCoherence M
  composition := braided_compositionCoherence M
  associator := braided_associatorCoherence M
  pentagon := braided_pentagonCoherence M
  pass := braided_passCoherence M
  switchIdentity := braided_switchIdentityCoherence M
  identityExpansion := braided_identityExpansionCoherence M

/-- The switch of this dicategory object is the braiding. -/
theorem braidedDicategory_switch (h k : M) :
    ((braidedDicategory M).switch h k rfl).hom = (β_ h k).hom :=
  rfl

/-- There is a dicategory object of categories whose switch is not an involution: the double
braiding of two copies of `1` in the braided line is labelled `2`. -/
theorem exists_dicategory_switch_ne :
    ((braidedDicategory BraidLine).switch (⟨1⟩ : BraidLine) (⟨1⟩ : BraidLine) rfl).hom ≫
      ((braidedDicategory BraidLine).switch (⟨1⟩ : BraidLine) (⟨1⟩ : BraidLine) rfl).hom ≠ 𝟙 _ :=
  fun h => absurd (congrArg BraidLine.lab h) (by decide)

/-! ### The arrows of a monoidal category -/

section Arrows

open FurtherNotions

/-- The objects and arrows of a monoidal category, with its tensor product as horizontal
composition, satisfy all axioms. -/
theorem arrows_coherence (M : Type) [Category.{0} M] [MonoidalCategory M] :
    VerticalCoherence (ArrowDicategory.transformations M) ∧
      CompositionCoherence (ArrowDicategory.transformations M) ∧
      AssociatorCoherence (ArrowDicategory.transformations M) ∧
      PentagonCoherence (ArrowDicategory.transformations M) ∧
      PassCoherence (ArrowDicategory.transformations M) ∧
      SwitchIdentityCoherence (ArrowDicategory.transformations M) ∧
      IdentityExpansionCoherence (ArrowDicategory.transformations M) :=
  ArrowDicategory.coherence M

/-- There the horizontal associator is Mac Lane's. -/
theorem arrows_hassoc {M : Type} [Category.{0} M] [MonoidalCategory M] (a b c : M) :
    ((ArrowDicategory.dicategory M).hassoc ⟨a⟩ ⟨b⟩ ⟨c⟩ rfl rfl).hom.iso = α_ a b c :=
  rfl

/-- The integers with the product of three of them as associator. -/
abbrev productIntegers : Type := CocycleCategory (isNormalizedMulCocycle₃_product ℤ)

/-- An equality of objects has the label `1`. -/
theorem label_eqToHom {a b : Core productIntegers} (h : a = b) :
    (eqToHom h).iso.hom.label = 1 := by
  subst h
  rfl

/-- The number `1` as a 1-cell. -/
abbrev oneCell : Core productIntegers := ⟨⟨Multiplicative.ofAdd 1⟩⟩

/-- The horizontal associator need not be an identity, even if the tensor product of objects is
associative: here it is the product of three integers. -/
theorem not_isEqToHom_hassoc : ¬ IsEqToHom
    ((ArrowDicategory.dicategory productIntegers).hassoc oneCell oneCell oneCell rfl rfl).hom := by
  rintro ⟨h, e⟩
  have h₁ := (congrArg (fun f => f.iso.hom.label) e).trans (label_eqToHom h)
  exact absurd h₁ (by decide)

end Arrows

/-! ### Labelled cells

When the structure isomorphisms are integer functions of their cells, each axiom is an equation. -/

section Equations

open FurtherNotions.CochainDicategory

variable {G : Type} [AddSemigroup G] [Zero G] (s : Labels G)

/-- [D3-1] to [D3-6] and their variants, as equations of labels. -/
theorem verticalCoherence_iff : VerticalCoherence (data s) ↔
    (∀ D, s.topId (.id D) = s.bottomId (.id D)) ∧
    (∀ h k : Cell G, h.target = k.source → s.vassoc (.id h.source) h k + s.topId (h.comp k) =
      s.topId h) ∧
    (∀ h k : Cell G, h.target = k.source → s.vassoc h k (.id k.target) + s.bottomId k = s.bottomId
      (h.comp k)) ∧
    (∀ h k : Cell G, h.target = k.source → s.vassoc h (.id k.source) k + s.topId k = s.bottomId h)
      ∧
    (∀ h k l m : Cell G, h.target = k.source → k.target = l.source → l.target = m.source →
      s.vassoc h k l + (s.vassoc h (k.comp l) m + s.vassoc k l m) = s.vassoc (h.comp k) l m +
      s.vassoc h k (l.comp m)) ∧
    (∀ (h : Cell G) (E : G), s.dewhiskerR (.id h.source) h E + (s.expandR h.source E + s.topId
      (h.whR E)) = s.topId h) ∧
    (∀ (h : Cell G) (E : G), s.dewhiskerR h (.id h.target) E + (s.expandR h.target E + s.bottomId
      (h.whR E)) = s.bottomId h) ∧
    (∀ (D : G) (k : Cell G), s.dewhiskerL D (.id k.source) k + (s.expandL D k.source + s.topId
      (k.whL D)) = s.topId k) ∧
    (∀ (D : G) (k : Cell G), s.dewhiskerL D k (.id k.target) + (s.expandL D k.target + s.bottomId
      (k.whL D)) = s.bottomId k) ∧
    (∀ (h : Cell G) (E : G), s.switch h (.id E) + (s.expandL h.source E + s.topId (h.whR E)) =
      s.expandL h.target E + s.bottomId (h.whR E)) ∧
    ∀ (D : G) (k : Cell G), s.switch (.id D) k + (s.expandR D k.target + s.bottomId (k.whL D)) =
      s.expandR D k.source + s.topId (k.whL D) := by
  trans Diagram.TopEqBottom (data s) ∧ Diagram.VassocTop (data s) ∧ Diagram.VassocBottom (data s)
      ∧ Diagram.VassocMiddle (data s) ∧ Diagram.VassocPentagon (data s) ∧ Diagram.DewhiskerRTop
      (data s) ∧ Diagram.DewhiskerRBottom (data s) ∧ Diagram.DewhiskerLTop (data s) ∧
      Diagram.DewhiskerLBottom (data s) ∧ Diagram.SwitchIdRight (data s) ∧ Diagram.SwitchIdLeft
      (data s)
  · exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩, fun ⟨a, b, c, d, e,
      f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩⟩
  exact and_congr (by simp [Diagram.TopEqBottom]) <|
    and_congr (by simp [Diagram.VassocTop]) <|
    and_congr (by simp [Diagram.VassocBottom]) <|
    and_congr (by simp [Diagram.VassocMiddle]) <|
    and_congr (by simp [Diagram.VassocPentagon]) <|
    and_congr (by simp [Diagram.DewhiskerRTop]) <|
    and_congr (by simp [Diagram.DewhiskerRBottom]) <|
    and_congr (by simp [Diagram.DewhiskerLTop]) <|
    and_congr (by simp [Diagram.DewhiskerLBottom]) <|
    and_congr (by simp [Diagram.SwitchIdRight]) <|
    by simp [Diagram.SwitchIdLeft]

/-- [D3-7] and [D3-8] with their variants, as equations of labels. -/
theorem compositionCoherence_iff : CompositionCoherence (data s) ↔
    (∀ (h k l : Cell G) (E : G), h.target = k.source → k.target = l.source → s.vassoc h k l +
      (s.dewhiskerR h (k.comp l) E + s.dewhiskerR k l E) = s.dewhiskerR (h.comp k) l E +
      (s.dewhiskerR h k E + s.vassoc (h.whR E) (k.whR E) (l.whR E))) ∧
    (∀ (D : G) (h k l : Cell G), h.target = k.source → k.target = l.source → s.vassoc h k l +
      (s.dewhiskerL D h (k.comp l) + s.dewhiskerL D k l) = s.dewhiskerL D (h.comp k) l +
      (s.dewhiskerL D h k + s.vassoc (h.whL D) (k.whL D) (l.whL D))) ∧
    (∀ h k l : Cell G, h.target = k.source → s.dewhiskerR h k l.source + (s.vassoc (h.whR
      l.source) (k.whR l.source) (l.whL k.target) + (s.switch k l + (-s.vassoc (h.whR l.source)
      (l.whL k.source) (k.whR l.target) + (s.switch h l + s.vassoc (l.whL h.source) (h.whR
      l.target) (k.whR l.target))))) = s.switch (h.comp k) l + s.dewhiskerR h k l.target) ∧
    ∀ h k l : Cell G, k.target = l.source → s.dewhiskerL h.target k l + (-s.vassoc (h.whR
      k.source) (k.whL h.target) (l.whL h.target) + (s.switch h k + (s.vassoc (k.whL h.source)
      (h.whR k.target) (l.whL h.target) + s.switch h l))) = s.switch h (k.comp l) + (s.dewhiskerL
      h.source k l + s.vassoc (k.whL h.source) (l.whL h.source) (h.whR l.target)) := by
  trans Diagram.DewhiskerRVassoc (data s) ∧ Diagram.DewhiskerLVassoc (data s) ∧
      Diagram.SwitchCompLeft (data s) ∧ Diagram.SwitchCompRight (data s)
  · exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
  exact and_congr (by simp [Diagram.DewhiskerRVassoc]) <|
    and_congr (by simp [Diagram.DewhiskerLVassoc]) <|
    and_congr (by simp [Diagram.SwitchCompLeft]) <|
    by simp [Diagram.SwitchCompRight]

/-- [D3-9] to [D3-13] and their variants, as equations of labels. -/
theorem associatorCoherence_iff : AssociatorCoherence (data s) ↔
    (∀ D E F, s.expandR D E + s.expandR (D + E) F = s.whiskerAssocR (.id D) E F + s.expandR D (E +
      F)) ∧
    (∀ D E F, s.expandL (D + E) F = s.whiskerAssocL D E (.id F) + (s.expandL E F + s.expandL D (E
      + F))) ∧
    (∀ D E F, s.expandL D E + s.expandR (D + E) F = s.whiskerAssocM D (.id E) F + (s.expandR E F +
      s.expandL D (E + F))) ∧
    (∀ (h k : Cell G) (E F : G), h.target = k.source → s.dewhiskerR h k E + (s.dewhiskerR (h.whR
      E) (k.whR E) F + (s.whiskerAssocR h E F + s.whiskerAssocR k E F)) = s.whiskerAssocR (h.comp
      k) E F + s.dewhiskerR h k (E + F)) ∧
    (∀ (D E : G) (h k : Cell G), h.target = k.source → s.whiskerAssocL D E (h.comp k) +
      (s.dewhiskerL E h k + s.dewhiskerL D (h.whL E) (k.whL E)) = s.dewhiskerL (D + E) h k +
      (s.whiskerAssocL D E h + s.whiskerAssocL D E k)) ∧
    (∀ (D : G) (h k : Cell G) (F : G), h.target = k.source → s.dewhiskerL D h k + (s.dewhiskerR
      (h.whL D) (k.whL D) F + (s.whiskerAssocM D h F + s.whiskerAssocM D k F)) = s.whiskerAssocM D
      (h.comp k) F + (s.dewhiskerR h k F + s.dewhiskerL D (h.whR F) (k.whR F))) ∧
    (∀ (h k : Cell G) (F : G), s.switch h k + (s.dewhiskerR (k.whL h.source) (h.whR k.target) F +
      (s.whiskerAssocM h.source k F + s.whiskerAssocR h k.target F)) = s.dewhiskerR (h.whR
      k.source) (k.whL h.target) F + (s.whiskerAssocR h k.source F + s.whiskerAssocM h.target k F
      + s.switch h (k.whR F))) ∧
    ∀ (D : G) (h k : Cell G), s.switch h k + (s.dewhiskerL D (k.whL h.source) (h.whR k.target) +
      (-s.whiskerAssocL D h.source k + -s.whiskerAssocM D h k.target)) = s.dewhiskerL D (h.whR
      k.source) (k.whL h.target) + (-s.whiskerAssocM D h k.source + -s.whiskerAssocL D h.target k
      + s.switch (h.whL D) k) := by
  trans Diagram.ExpandRAssoc (data s) ∧ Diagram.ExpandLAssoc (data s) ∧ Diagram.ExpandMiddleAssoc
      (data s) ∧ Diagram.DewhiskerRAssoc (data s) ∧ Diagram.DewhiskerLAssoc (data s) ∧
      Diagram.DewhiskerMiddleAssoc (data s) ∧ Diagram.SwitchWhiskerR (data s) ∧
      Diagram.SwitchWhiskerL (data s)
  · exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩, fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a,
      b, c, d, e, f, g, h⟩⟩
  exact and_congr (by simp [Diagram.ExpandRAssoc]) <|
    and_congr (by simp [Diagram.ExpandLAssoc]) <|
    and_congr (by simp [Diagram.ExpandMiddleAssoc]) <|
    and_congr (by simp [Diagram.DewhiskerRAssoc]) <|
    and_congr (by simp [Diagram.DewhiskerLAssoc]) <|
    and_congr (by simp [Diagram.DewhiskerMiddleAssoc]) <|
    and_congr (by simp [Diagram.SwitchWhiskerR]) <|
    by simp [Diagram.SwitchWhiskerL]

/-- [D3-14] to [D3-17]: the horizontal associator is a cocycle, and the others say how the
associators of whiskers and the switch depend on the 1-cells. -/
theorem pentagonCoherence_iff : PentagonCoherence (data s) ↔
    (∀ h D k, s.switch (h.whR D) k + (s.whiskerAssocL h.source D k + s.whiskerAssocR h D k.target) =
      s.whiskerAssocR h D k.source + s.whiskerAssocL h.target D k + s.switch h (k.whL D)) ∧
    (∀ h D E F, s.whiskerAssocR (h.whR D) E F + s.whiskerAssocR h D (E + F) =
      s.whiskerAssocR h D E + s.whiskerAssocR h (D + E) F) ∧
    (∀ D E F k, s.whiskerAssocL (D + E) F k + s.whiskerAssocL D E (k.whL F) =
      s.whiskerAssocL D (E + F) k + s.whiskerAssocL E F k) ∧
    (∀ D h E F, s.whiskerAssocR (h.whL D) E F + s.whiskerAssocM D h (E + F) =
      s.whiskerAssocM D h E + (s.whiskerAssocM D (h.whR E) F + s.whiskerAssocR h E F)) ∧
    (∀ D E h F, s.whiskerAssocL D E h + (s.whiskerAssocM D (h.whL E) F + s.whiskerAssocM E h F) =
      s.whiskerAssocM (D + E) h F + s.whiskerAssocL D E (h.whR F)) ∧
    ∀ C D E F, s.hassoc (C + D) E F + s.hassoc C D (E + F) =
      s.hassoc C D E + (s.hassoc C (D + E) F + s.hassoc D E F) := by
  trans Diagram.SwitchMiddle (data s) ∧ Diagram.WhiskerAssocRPentagon (data s) ∧
      Diagram.WhiskerAssocLPentagon (data s) ∧ Diagram.WhiskerAssocMRight (data s) ∧
      Diagram.WhiskerAssocMLeft (data s) ∧ Diagram.HassocPentagon (data s)
  · exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
  simp only [Diagram.SwitchMiddle, Diagram.WhiskerAssocRPentagon, Diagram.WhiskerAssocLPentagon,
    Diagram.WhiskerAssocMRight, Diagram.WhiskerAssocMLeft, Diagram.HassocPentagon]
  refine ⟨fun ⟨w, r, l, m, m', c⟩ => ?_, fun ⟨w, r, l, m, m', c⟩ => ?_⟩
  · simp at w r l m m' c
    exact ⟨w, fun h a b c => (r h a b c).2.2, fun a b c k => (l a b c k).2.2,
      fun a h b c => (m a h b c).2.2, fun a b h c => (m' a b h c).2.2, c⟩
  · simp [w, r, l, m, m', c]

/-- [D3-18] and [D3-19] with their variants, as equations of labels. -/
theorem passCoherence_iff : PassCoherence (data s) ↔
    (∀ D, s.passL (.id D) + s.bottomId (.leftId D) = s.expandL 0 D + s.topId (.leftId D)) ∧
    (∀ D, s.passR (.id D) + s.bottomId (.rightId D) = s.expandR D 0 + s.topId (.rightId D)) ∧
    (∀ h k : Cell G, h.target = k.source → s.dewhiskerL 0 h k + (s.vassoc (h.whL 0) (k.whL 0)
      (.leftId k.target) + (s.passL k + (-s.vassoc (h.whL 0) (.leftId k.source) k + (s.passL h +
      s.vassoc (.leftId h.source) h k)))) = s.passL (h.comp k)) ∧
    ∀ h k : Cell G, h.target = k.source → s.dewhiskerR h k 0 + (s.vassoc (h.whR 0) (k.whR 0)
      (.rightId k.target) + (s.passR k + (-s.vassoc (h.whR 0) (.rightId k.source) k + (s.passR h +
      s.vassoc (.rightId h.source) h k)))) = s.passR (h.comp k) := by
  trans Diagram.D3_18 (data s) ∧ Diagram.D3_18_variant (data s) ∧ Diagram.D3_19 (data s) ∧
      Diagram.D3_19_variant (data s)
  · exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
  exact and_congr (by simp [Diagram.D3_18]) <|
    and_congr (by simp [Diagram.D3_18_variant]) <|
    and_congr (by simp [Diagram.D3_19]) <|
    by simp [Diagram.D3_19_variant]

/-- [D3-20] to [D3-22] and their variants, as equations of labels. -/
theorem switchIdentityCoherence_iff : SwitchIdentityCoherence (data s) ↔
    (∀ (h : Cell G) (E : G), -s.whiskerAssocR h 0 E + -s.flip h.target E + (-s.dewhiskerR (h.whR
      0) (.rightId h.target) E + (s.passR h + (s.dewhiskerR (.rightId h.source) h E + s.flip
      h.source E))) = s.switch h (.leftId E)) ∧
    (∀ (D : G) (k : Cell G), s.flip D k.source + (-s.dewhiskerL D (.leftId k.source) k + (-s.passL
      k + (s.dewhiskerL D (k.whL 0) (.leftId k.target) + (-s.whiskerAssocL D 0 k + -s.flip D
      k.target)))) = s.switch (.rightId D) k) ∧
    (∀ (h : Cell G) (E : G), s.switch h (.rightId E) + s.idExpandR h.source E = -s.whiskerAssocR h
      E 0 + s.idExpandR h.target E + s.passR (h.whR E)) ∧
    (∀ (D : G) (k : Cell G), s.switch (.leftId D) k + (s.whiskerAssocL 0 D k + s.idExpandL D
      k.target + s.passL (k.whL D)) = s.idExpandL D k.source) ∧
    (∀ (h : Cell G) (F : G), s.passL h + (s.dewhiskerR (.leftId h.source) h F + s.idExpandL
      h.source F) = s.dewhiskerR (h.whL 0) (.leftId h.target) F + (s.whiskerAssocM 0 h F +
      s.idExpandL h.target F + s.passL (h.whR F))) ∧
    ∀ (D : G) (h : Cell G), s.passR h + (s.dewhiskerL D (.rightId h.source) h + s.idExpandR D
      h.source) = s.dewhiskerL D (h.whR 0) (.rightId h.target) + (-s.whiskerAssocM D h 0 +
      s.idExpandR D h.target + s.passR (h.whL D)) := by
  trans Diagram.D3_20 (data s) ∧ Diagram.D3_20_variant (data s) ∧ Diagram.D3_21 (data s) ∧
      Diagram.D3_21_variant (data s) ∧ Diagram.D3_22 (data s) ∧ Diagram.D3_22_variant (data s)
  · exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
  exact and_congr (by simp [Diagram.D3_20]) <|
    and_congr (by simp [Diagram.D3_20_variant]) <|
    and_congr (by simp [Diagram.D3_21]) <|
    and_congr (by simp [Diagram.D3_21_variant]) <|
    and_congr (by simp [Diagram.D3_22]) <|
    by simp [Diagram.D3_22_variant]

/-- [D3-23] to [D3-26] and their variants, as equations of labels. -/
theorem identityExpansionCoherence_iff : IdentityExpansionCoherence (data s) ↔
    (∀ D, -s.flip 0 D + (-s.swap + s.idExpandL 0 D) = s.passL (.leftId D)) ∧
    (∀ D, s.flip D 0 + (s.swap + s.idExpandR D 0) = s.passR (.rightId D)) ∧
    (∀ D, s.passL (.rightId D) + (-s.idExpandL D 0 + s.passR (.leftId D)) = s.idExpandR 0 D) ∧
    (∀ D E F, s.hassoc 0 D E + (s.hassoc 0 (D + E) F + s.hassoc D E F) = s.hassoc (0 + D) E F +
      s.hassoc 0 D (E + F) ∧ s.idExpandL D E + s.idExpandL (D + E) F = s.whiskerAssocR (.leftId D)
      E F + s.idExpandL D (E + F)) ∧
    (∀ D E F, s.hassoc D E (F + 0) + (-s.hassoc E F 0 + -s.hassoc D (E + F) 0) = -s.hassoc (D + E)
      F 0 + s.hassoc D E F ∧ s.whiskerAssocL D E (.rightId F) + (s.idExpandR E F + s.idExpandR D
      (E + F)) = s.idExpandR (D + E) F) ∧
    (∀ D E F, s.hassoc D 0 E + (s.hassoc D (0 + E) F + s.hassoc 0 E F) = s.hassoc (D + 0) E F +
      s.hassoc D 0 (E + F) ∧ s.flip D E + (s.whiskerAssocM D (.leftId E) F + s.idExpandL E F) =
      s.whiskerAssocR (.rightId D) E F + s.flip D (E + F)) ∧
    ∀ D E F, -s.hassoc D E 0 + (s.hassoc (D + E) 0 F + s.hassoc D E (0 + F)) = s.hassoc D (E + 0)
      F + s.hassoc E 0 F ∧ s.idExpandR D E + (s.flip (D + E) F + s.whiskerAssocL D E (.leftId F))
      = s.whiskerAssocM D (.rightId E) F + s.flip E F := by
  trans Diagram.D3_23 (data s) ∧ Diagram.D3_23_variant (data s) ∧ Diagram.D3_24 (data s) ∧
      Diagram.D3_25 (data s) ∧ Diagram.D3_25_variant (data s) ∧ Diagram.D3_26 (data s) ∧
      Diagram.D3_26_variant (data s)
  · exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d,
      e, f, g⟩⟩
  exact and_congr (by simp [Diagram.D3_23]) <|
    and_congr (by simp [Diagram.D3_23_variant]) <|
    and_congr (by simp [Diagram.D3_24]) <|
    and_congr (by simp [Diagram.D3_25]) <|
    and_congr (by simp [Diagram.D3_25_variant]) <|
    and_congr (by simp [Diagram.D3_26]) <|
    by simp [Diagram.D3_26_variant]

/-- For labelled cells [D3-18] and [D3-19] follow from the other axioms: [D3-20] and its variant
express an identity pass by the switch with an upper identity. -/
theorem passCoherence_of (v : VerticalCoherence (data s)) (c : CompositionCoherence (data s))
    (a : AssociatorCoherence (data s)) (w : SwitchIdentityCoherence (data s)) :
    PassCoherence (data s) := by
  rw [verticalCoherence_iff] at v
  rw [compositionCoherence_iff] at c
  rw [associatorCoherence_iff] at a
  rw [switchIdentityCoherence_iff] at w
  rw [passCoherence_iff]
  obtain ⟨-, -, -, -, -, r, r', l, l', i, i'⟩ := v
  obtain ⟨cr, cl, sl, sr⟩ := c
  obtain ⟨ar, al, -, br, bl, -, -, -⟩ := a
  obtain ⟨wr, wl, -⟩ := w
  refine ⟨fun D => ?_, fun D => ?_, fun h k e => ?_, fun h k e => ?_⟩
  · have h₁ := wl 0 (.id D)
    have h₂ := l 0 (.leftId D)
    have h₃ := l' 0 (.leftId D)
    have h₄ := i (.rightId 0) D
    have h₅ := al 0 0 D
    simp [Cell.id, Cell.comp, Cell.whR, Cell.whL, Cell.leftId, Cell.rightId, add_assoc] at *
    omega
  · have h₁ := wr (.id D) 0
    have h₂ := r (.rightId D) 0
    have h₃ := r' (.rightId D) 0
    have h₄ := i' D (.leftId 0)
    have h₅ := ar D 0 0
    simp [Cell.id, Cell.comp, Cell.whR, Cell.whL, Cell.leftId, Cell.rightId, add_assoc] at *
    omega
  · obtain ⟨a, b, m⟩ := h
    obtain ⟨b', c, n⟩ := k
    obtain rfl : b = b' := e
    have h₁ := wl 0 ⟨a, b, m⟩
    have h₂ := wl 0 ⟨b, c, n⟩
    have h₃ := wl 0 ⟨a, c, m + n⟩
    have h₄ := cl 0 (.leftId a) ⟨a, b, m⟩ ⟨b, c, n⟩ rfl rfl
    have h₅ := cl 0 ⟨0 + a, 0 + b, m⟩ (.leftId b) ⟨b, c, n⟩ rfl rfl
    have h₆ := cl 0 ⟨0 + a, 0 + b, m⟩ ⟨0 + b, 0 + c, n⟩ (.leftId c) rfl rfl
    have h₇ := bl 0 0 ⟨a, b, m⟩ ⟨b, c, n⟩ rfl
    have h₈ := sr (.rightId 0) ⟨a, b, m⟩ ⟨b, c, n⟩ rfl
    clear r r' l l' i i' cr cl sl sr ar al br bl wr wl
    simp [Cell.comp, Cell.whR, Cell.whL, Cell.leftId, Cell.rightId, add_assoc,
      add_comm (1 : ℤ)] at *
    omega
  · obtain ⟨a, b, m⟩ := h
    obtain ⟨b', c, n⟩ := k
    obtain rfl : b = b' := e
    have h₁ := wr ⟨a, b, m⟩ 0
    have h₂ := wr ⟨b, c, n⟩ 0
    have h₃ := wr ⟨a, c, m + n⟩ 0
    have h₄ := cr (.rightId a) ⟨a, b, m⟩ ⟨b, c, n⟩ 0 rfl rfl
    have h₅ := cr ⟨a + 0, b + 0, m⟩ (.rightId b) ⟨b, c, n⟩ 0 rfl rfl
    have h₆ := cr ⟨a + 0, b + 0, m⟩ ⟨b + 0, c + 0, n⟩ (.rightId c) 0 rfl rfl
    have h₇ := br ⟨a, b, m⟩ ⟨b, c, n⟩ 0 0 rfl
    have h₈ := sl ⟨a, b, m⟩ ⟨b, c, n⟩ (.leftId 0) rfl
    clear r r' l l' i i' cr cl sl sr ar al br bl wr wl
    simp [Cell.comp, Cell.whR, Cell.whL, Cell.leftId, Cell.rightId, add_assoc,
      add_comm (1 : ℤ)] at *
    omega

/-! ### Data that fail an axiom -/

/-- An associator that vanishes beside an identity, but is no cocycle, fails [D3-4]. -/
theorem not_verticalCoherence_pentagon : ¬ VerticalCoherence (data (G := ℕ)
    { vassoc := fun h k l => h.value ^ 2 * k.value * l.value }) := fun h =>
  absurd (((verticalCoherence_iff _).1 h).2.2.2.2.1 ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 1⟩
    rfl rfl rfl) (by decide)

/-- A right dewhisker that sees what is below an identity fails [D3-5]. -/
theorem not_verticalCoherence_dewhisker : ¬ VerticalCoherence (data (G := ℕ)
    { dewhiskerR := fun h k _ => if h.value = 0 then k.value else 0 }) := fun h =>
  absurd (((verticalCoherence_iff _).1 h).2.2.2.2.2.1 ⟨0, 0, 1⟩ 0) (by decide)

/-- A left dewhisker that sees what is above an identity fails [D3-5], even if it vanishes for the
identity 1-cell. -/
theorem not_verticalCoherence_dewhiskerL : ¬ VerticalCoherence (data (G := ℕ)
    { dewhiskerL := fun D h k => if k.value = 0 then D * h.value else 0 }) := fun h =>
  absurd (((verticalCoherence_iff _).1 h).2.2.2.2.2.2.2.2.1 1 ⟨0, 0, 1⟩) (by decide)

/-- A switch that sees what is beside an identity on its right fails [D3-6]. -/
theorem not_verticalCoherence_switch_right : ¬ VerticalCoherence (data (G := ℕ)
    { switch := fun h k => if k.value = 0 then h.value else 0 }) := fun h =>
  absurd (((verticalCoherence_iff _).1 h).2.2.2.2.2.2.2.2.2.1 ⟨0, 0, 1⟩ 0) (by decide)

/-- A switch that sees what is beside an identity on its left fails the variant of [D3-6]. -/
theorem not_verticalCoherence_switch_left : ¬ VerticalCoherence (data (G := ℕ)
    { switch := fun h k => if h.value = 0 then k.value else 0 }) := fun h =>
  absurd (((verticalCoherence_iff _).1 h).2.2.2.2.2.2.2.2.2.2 0 ⟨0, 0, 1⟩) (by decide)

/-- A right dewhisker that is quadratic in its first 2-cell fails [D3-7]. -/
theorem not_compositionCoherence_dewhiskerR : ¬ CompositionCoherence (data (G := ℕ)
    { dewhiskerR := fun h k _ => h.value ^ 2 * k.value }) := fun h =>
  absurd (((compositionCoherence_iff _).1 h).1 ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ 0 rfl rfl)
    (by decide)

/-- A switch that is additive on the right alone fails [D3-8]. -/
theorem not_compositionCoherence_switch_left : ¬ CompositionCoherence (data (G := ℕ)
    { switch := fun h k => h.value ^ 2 * k.value }) := fun h =>
  absurd (((compositionCoherence_iff _).1 h).2.2.1 ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ rfl) (by decide)

/-- A switch that is additive on the left alone fails the variant of [D3-8]. -/
theorem not_compositionCoherence_switch_right : ¬ CompositionCoherence (data (G := ℕ)
    { switch := fun h k => h.value * k.value ^ 2 }) := fun h =>
  absurd (((compositionCoherence_iff _).1 h).2.2.2 ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ rfl)
    (by decide)

/-- A left expansion that is not additive fails the variant of [D3-9]. -/
theorem not_associatorCoherence_expandL : ¬ AssociatorCoherence (data (G := ℕ)
    { expandL := fun _ _ => 1 }) := fun h =>
  absurd (((associatorCoherence_iff _).1 h).2.1 0 0 0) (by decide)

/-- A middle associator that is quadratic in its 2-cell fails [D3-12]. -/
theorem not_associatorCoherence_comp : ¬ AssociatorCoherence (data (G := ℕ)
    { whiskerAssocM := fun _ h _ => h.value ^ 2 }) := fun h =>
  absurd (((associatorCoherence_iff _).1 h).2.2.2.2.2.1 0 ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ 0 rfl)
    (by decide)

/-- The product of three numbers is a 3-cocycle, so a horizontal associator. -/
theorem pentagonCoherence_product : PentagonCoherence (data (G := ℕ)
    { hassoc := fun a b c => (a * b * c : ℕ) }) :=
  (pentagonCoherence_iff _).2 ⟨by simp, by simp, by simp, by simp, by simp,
    fun a b c d => by push_cast; ring⟩

/-- The second of three numbers is no 3-cocycle. -/
theorem not_pentagonCoherence_second : ¬ PentagonCoherence (data (G := ℕ)
    { hassoc := fun _ b _ => (b : ℕ) }) := fun h =>
  absurd (((pentagonCoherence_iff _).1 h).2.2.2.2.2 0 1 0 0) (by decide)

/-- [D3-14] fails for a switch that depends on the source of the upper 2-cell. -/
theorem not_pentagonCoherence_switch : ¬ PentagonCoherence (data (G := ℕ)
    { switch := fun h _ => (h.source : ℕ) }) := fun h =>
  absurd (((pentagonCoherence_iff _).1 h).1 ⟨0, 0, 0⟩ 1 ⟨0, 0, 0⟩) (by decide)

/-- [D3-15] fails for an associator of right whiskers that depends on the first 1-cell. -/
theorem not_pentagonCoherence_whiskerAssocR : ¬ PentagonCoherence (data (G := ℕ)
    { whiskerAssocR := fun _ a _ => (a : ℕ) }) := fun h =>
  absurd (((pentagonCoherence_iff _).1 h).2.1 ⟨0, 0, 0⟩ 1 0 0) (by decide)

/-- [D3-15] is asked of all 2-cells, not only of those from a 1-cell to itself. -/
theorem not_pentagonCoherence_loops : ¬ PentagonCoherence (data (G := ℕ)
    { whiskerAssocR := fun h a _ => if h.source = h.target then 0 else (a : ℕ) }) := fun h =>
  absurd (((pentagonCoherence_iff _).1 h).2.1 ⟨0, 1, 0⟩ 1 0 0) (by decide)

/-- The variant of [D3-15] fails for an associator of left whiskers that depends on the second
1-cell. -/
theorem not_pentagonCoherence_whiskerAssocL : ¬ PentagonCoherence (data (G := ℕ)
    { whiskerAssocL := fun _ b _ => (b : ℕ) }) := fun h =>
  absurd (((pentagonCoherence_iff _).1 h).2.2.1 0 0 1 ⟨0, 0, 0⟩) (by decide)

/-- [D3-16] fails for a middle associator that is not additive in the 1-cell on the right. -/
theorem not_pentagonCoherence_right : ¬ PentagonCoherence (data (G := ℕ)
    { whiskerAssocM := fun a _ b => (a * b ^ 2 : ℕ) }) := fun h =>
  absurd (((pentagonCoherence_iff _).1 h).2.2.2.1 1 ⟨0, 0, 0⟩ 1 1) (by decide)

/-- The variant of [D3-16] fails for a middle associator that is not additive in the 1-cell on the
left. -/
theorem not_pentagonCoherence_left : ¬ PentagonCoherence (data (G := ℕ)
    { whiskerAssocM := fun a _ b => (a ^ 2 * b : ℕ) }) := fun h =>
  absurd (((pentagonCoherence_iff _).1 h).2.2.2.2.1 1 1 ⟨0, 0, 0⟩ 1) (by decide)

/-- A top identity without a matching bottom identity fails [D3-18]. -/
theorem not_passCoherence_unit : ¬ PassCoherence (data (G := ℕ) { topId := fun _ => 1 }) := fun h =>
  absurd (((passCoherence_iff _).1 h).1 0) (by decide)

/-- The left pass is additive in vertical composites, so it is no square. -/
theorem not_passCoherence_comp : ¬ PassCoherence (data (G := ℕ)
    { passL := fun h => h.value ^ 2 }) := fun h =>
  absurd (((passCoherence_iff _).1 h).2.2.1 ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ rfl) (by decide)

/-- The right pass is additive in vertical composites, so it is no square. -/
theorem not_passCoherence_passR : ¬ PassCoherence (data (G := ℕ)
    { passR := fun h => h.value ^ 2 }) := fun h =>
  absurd (((passCoherence_iff _).1 h).2.2.2 ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ rfl) (by decide)

/-- [D3-20] fails for an associator of right whiskers that is the 1-cell on the right. -/
theorem not_switchIdentityCoherence_right : ¬ SwitchIdentityCoherence (data (G := ℕ)
    { whiskerAssocR := fun _ _ b => b }) := fun h =>
  absurd (((switchIdentityCoherence_iff _).1 h).1 ⟨0, 0, 0⟩ 1) (by decide)

/-- The variant of [D3-20] is asked of all 2-cells, not only of those from a 1-cell to itself. -/
theorem not_switchIdentityCoherence_loops : ¬ SwitchIdentityCoherence (data (G := ℕ)
    { whiskerAssocL := fun a _ k => if k.source = k.target then 0 else a }) := fun h =>
  absurd (((switchIdentityCoherence_iff _).1 h).2.1 1 ⟨0, 1, 0⟩) (by decide)

/-- [D3-21] fails for an associator of right whiskers that is the 1-cell in the middle. -/
theorem not_switchIdentityCoherence_middle : ¬ SwitchIdentityCoherence (data (G := ℕ)
    { whiskerAssocR := fun _ a _ => a }) := fun h =>
  absurd (((switchIdentityCoherence_iff _).1 h).2.2.1 ⟨0, 0, 0⟩ 1) (by decide)

/-- The variant of [D3-21] fails for an associator of left whiskers that is the 1-cell in the
middle. -/
theorem not_switchIdentityCoherence_middle_left : ¬ SwitchIdentityCoherence (data (G := ℕ)
    { whiskerAssocL := fun _ b _ => b }) := fun h =>
  absurd (((switchIdentityCoherence_iff _).1 h).2.2.2.1 1 ⟨0, 0, 0⟩) (by decide)

/-- [D3-22] fails for a middle associator that is the 1-cell on the right. -/
theorem not_switchIdentityCoherence_whisker_right : ¬ SwitchIdentityCoherence (data (G := ℕ)
    { whiskerAssocM := fun _ _ b => b }) := fun h =>
  absurd (((switchIdentityCoherence_iff _).1 h).2.2.2.2.1 ⟨0, 0, 0⟩ 1) (by decide)

/-- The variant of [D3-22] is asked of all 2-cells, not only of identities. -/
theorem not_switchIdentityCoherence_whisker_left : ¬ SwitchIdentityCoherence (data (G := ℕ)
    { whiskerAssocM := fun a h _ => if h.source = h.target then 0 else a }) := fun h =>
  absurd (((switchIdentityCoherence_iff _).1 h).2.2.2.2.2 1 ⟨0, 1, 0⟩) (by decide)

/-- A swap alone fails [D3-23]. -/
theorem not_identityExpansionCoherence_swap : ¬ IdentityExpansionCoherence (data (G := ℕ)
    { swap := 1 }) := fun h =>
  absurd (((identityExpansionCoherence_iff _).1 h).1 0) (by decide)

/-- The natural numbers with the sum that keeps its left term. -/
structure LeftSum where
  /-- The number. -/
  val : ℕ

instance : AddSemigroup LeftSum where
  add a _ := a
  add_assoc _ _ _ := rfl

instance : Zero LeftSum := ⟨⟨0⟩⟩

/-- If sums keep their left term, then the source of the upper left identity is `0`, but that of the
upper right identity is not, and the left pass labelled by the source of its 2-cell fails [D3-24]
alone. -/
theorem not_identityExpansionCoherence_source : ¬ IdentityExpansionCoherence
    (data (G := LeftSum) { passL := fun h => h.source.val }) := fun h =>
  absurd (((identityExpansionCoherence_iff _).1 h).2.2.1 ⟨1⟩) (by decide)

/-- A left identity expansion that is quadratic in its second 1-cell fails [D3-25]. -/
theorem not_identityExpansionCoherence_idExpandL : ¬ IdentityExpansionCoherence (data (G := ℕ)
    { idExpandL := fun a b => (a * b ^ 2 : ℕ)
      whiskerAssocR := fun _ a b => (a * b ^ 2 : ℕ) }) := fun h =>
  absurd (((identityExpansionCoherence_iff _).1 h).2.2.2.1 1 1 1).2 (by decide)

/-- A flip that depends on its second 1-cell fails [D3-26]. -/
theorem not_identityExpansionCoherence_flip : ¬ IdentityExpansionCoherence (data (G := ℕ)
    { flip := fun a b => (a * b : ℕ) }) := fun h =>
  absurd (((identityExpansionCoherence_iff _).1 h).2.2.2.2.2.1 1 0 1).2 (by decide)

end Equations

/-! ### Several 0-cells

Labelled data with one 1-cell from each 0-cell to each and with identity 2-cells only. Here an axiom
is an equation for each path of 0-cells, not only for the constant ones. -/

section Pairs

open PairDicategory (data)

variable {X : Type} (s : PairDicategory.Labels X)

/-- [D3-1] to [D3-6] along paths of 0-cells: the vertical unitors agree, the vertical associator and
the switch vanish, and the dewhiskers are given by the unitors and expansions. -/
theorem verticalCoherence_pairs : VerticalCoherence (data s) ↔
    (∀ a b, s.topId a b = s.bottomId a b ∧ s.vassoc a b = 0) ∧
    ∀ a b c, s.switch a b c = 0 ∧
      s.dewhiskerR a b c + s.expandR a b c + s.topId a c = s.topId a b ∧
      s.dewhiskerL a b c + s.expandL a b c + s.topId a c = s.topId b c := by
  trans Diagram.TopEqBottom (data s) ∧ Diagram.VassocTop (data s) ∧
    Diagram.VassocBottom (data s) ∧ Diagram.VassocMiddle (data s) ∧
    Diagram.VassocPentagon (data s) ∧ Diagram.DewhiskerRTop (data s) ∧
    Diagram.DewhiskerRBottom (data s) ∧ Diagram.DewhiskerLTop (data s) ∧
    Diagram.DewhiskerLBottom (data s) ∧ Diagram.SwitchIdRight (data s) ∧
    Diagram.SwitchIdLeft (data s)
  · exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩⟩
  simp only [Diagram.TopEqBottom, Diagram.VassocTop, Diagram.VassocBottom, Diagram.VassocMiddle,
    Diagram.VassocPentagon, Diagram.DewhiskerRTop, Diagram.DewhiskerRBottom,
    Diagram.DewhiskerLTop, Diagram.DewhiskerLBottom, Diagram.SwitchIdRight, Diagram.SwitchIdLeft]
  simp
  grind

/-- [D3-7] and [D3-8] along paths of 0-cells: the vertical associator and the switch vanish. -/
theorem compositionCoherence_pairs : CompositionCoherence (data s) ↔
    (∀ a b, s.vassoc a b = 0) ∧ ∀ a b c, s.switch a b c = 0 := by
  trans Diagram.DewhiskerRVassoc (data s) ∧ Diagram.DewhiskerLVassoc (data s) ∧
    Diagram.SwitchCompLeft (data s) ∧ Diagram.SwitchCompRight (data s)
  · exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
  simp only [Diagram.DewhiskerRVassoc, Diagram.DewhiskerLVassoc, Diagram.SwitchCompLeft,
    Diagram.SwitchCompRight]
  simp
  refine ⟨fun ⟨_, _, h, h'⟩ => ?_, by grind⟩
  have key (a b c : X) : s.vassoc a c = 0 ∧ s.switch a b c = 0 := by
    have h₁ := h a b a b b c rfl rfl rfl
    have h₂ := h' a b c
    omega
  exact ⟨fun a b => (key a a b).1, fun a b c => (key a b c).2⟩

/-- [D3-9] to [D3-13] along paths of 0-cells. -/
theorem associatorCoherence_pairs : AssociatorCoherence (data s) ↔
    ∀ a b c d, s.expandR a b c + s.expandR a c d = s.whiskerAssocR a b c d + s.expandR a b d ∧
      s.expandL a c d = s.whiskerAssocL a b c d + s.expandL b c d + s.expandL a b d ∧
      s.expandL a b c + s.expandR a c d =
        s.whiskerAssocM a b c d + s.expandR b c d + s.expandL a b d ∧
      s.dewhiskerR a b c + s.dewhiskerR a c d + s.whiskerAssocR a b c d = s.dewhiskerR a b d ∧
      s.dewhiskerL b c d + s.dewhiskerL a b d = s.dewhiskerL a c d + s.whiskerAssocL a b c d ∧
      s.dewhiskerL a b c + s.dewhiskerR a c d + s.whiskerAssocM a b c d =
        s.dewhiskerR b c d + s.dewhiskerL a b d ∧
      s.switch a b c = s.switch a b d ∧ s.switch a c d = s.switch b c d := by
  trans Diagram.ExpandRAssoc (data s) ∧ Diagram.ExpandLAssoc (data s) ∧
    Diagram.ExpandMiddleAssoc (data s) ∧ Diagram.DewhiskerRAssoc (data s) ∧
    Diagram.DewhiskerLAssoc (data s) ∧ Diagram.DewhiskerMiddleAssoc (data s) ∧
    Diagram.SwitchWhiskerR (data s) ∧ Diagram.SwitchWhiskerL (data s)
  · exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
      fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩
  simp only [Diagram.ExpandRAssoc, Diagram.ExpandLAssoc, Diagram.ExpandMiddleAssoc,
    Diagram.DewhiskerRAssoc, Diagram.DewhiskerLAssoc, Diagram.DewhiskerMiddleAssoc,
    Diagram.SwitchWhiskerR, Diagram.SwitchWhiskerL]
  simp
  grind

/-- [D3-14] to [D3-17] along paths of 0-cells. -/
theorem pentagonCoherence_pairs : PentagonCoherence (data s) ↔
    (∀ a b c d, s.switch a c d = s.switch a b d) ∧
    ∀ a b c d e, s.whiskerAssocR a c d e + s.whiskerAssocR a b c e =
        s.whiskerAssocR a b c d + s.whiskerAssocR a b d e ∧
      s.whiskerAssocL a c d e + s.whiskerAssocL a b c e =
        s.whiskerAssocL a b d e + s.whiskerAssocL b c d e ∧
      s.whiskerAssocR a c d e + s.whiskerAssocM a b c e =
        s.whiskerAssocM a b c d + s.whiskerAssocM a b d e + s.whiskerAssocR b c d e ∧
      s.whiskerAssocL a b c d + s.whiskerAssocM a b d e + s.whiskerAssocM b c d e =
        s.whiskerAssocM a c d e + s.whiskerAssocL a b c e := by
  trans Diagram.SwitchMiddle (data s) ∧ Diagram.WhiskerAssocRPentagon (data s) ∧
    Diagram.WhiskerAssocLPentagon (data s) ∧ Diagram.WhiskerAssocMRight (data s) ∧
    Diagram.WhiskerAssocMLeft (data s) ∧ Diagram.HassocPentagon (data s)
  · exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
  simp only [Diagram.SwitchMiddle, Diagram.WhiskerAssocRPentagon, Diagram.WhiskerAssocLPentagon,
    Diagram.WhiskerAssocMRight, Diagram.WhiskerAssocMLeft, Diagram.HassocPentagon]
  simp
  grind

/-- [D3-18] and [D3-19] along paths of 0-cells. -/
theorem passCoherence_pairs : PassCoherence (data s) ↔
    ∀ a b, s.passL a b + s.bottomId a b = s.expandL a a b + s.topId a b ∧
      s.passR a b + s.bottomId a b = s.expandR a b b + s.topId a b ∧
      s.dewhiskerL a a b + s.vassoc a b + s.passL a b = 0 ∧
      s.dewhiskerR a b b + s.vassoc a b + s.passR a b = 0 := by
  trans Diagram.D3_18 (data s) ∧ Diagram.D3_18_variant (data s) ∧ Diagram.D3_19 (data s) ∧
    Diagram.D3_19_variant (data s)
  · exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
  simp only [Diagram.D3_18, Diagram.D3_18_variant, Diagram.D3_19, Diagram.D3_19_variant]
  simp
  grind

/-- [D3-20] to [D3-22] along paths of 0-cells. -/
theorem switchIdentityCoherence_pairs : SwitchIdentityCoherence (data s) ↔
    ∀ a b c, s.switch a b c = s.passR a b - s.whiskerAssocR a b b c ∧
      s.switch a b c = -s.passL b c - s.whiskerAssocL a b b c ∧
      s.switch a b c = s.passR a c - s.whiskerAssocR a b c c ∧
      s.switch a b c = -s.passL a c - s.whiskerAssocL a a b c ∧
      s.passL a b = s.whiskerAssocM a a b c + s.passL a c ∧
      s.passR a c = s.whiskerAssocM a b c c + s.passR b c := by
  trans Diagram.D3_20 (data s) ∧ Diagram.D3_20_variant (data s) ∧ Diagram.D3_21 (data s) ∧
    Diagram.D3_21_variant (data s) ∧ Diagram.D3_22 (data s) ∧ Diagram.D3_22_variant (data s)
  · exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
  simp only [Diagram.D3_20, Diagram.D3_20_variant, Diagram.D3_21, Diagram.D3_21_variant,
    Diagram.D3_22, Diagram.D3_22_variant]
  simp
  grind

/-- [D3-23] to [D3-26] along paths of 0-cells; by [D3-24] connected 0-cells have swaps that belong
together. -/
theorem identityExpansionCoherence_pairs : IdentityExpansionCoherence (data s) ↔
    (∀ a b, s.passL a b = s.idExpandL a a b - s.swap a - s.flip a a b ∧
      s.passR a b = s.flip a b b + s.swap b + s.idExpandR a b b ∧
      s.passL a b + s.passR a b = s.idExpandL a b b + s.idExpandR a a b) ∧
    ∀ a b c d, s.idExpandL a b c + s.idExpandL a c d =
        s.whiskerAssocR a b c d + s.idExpandL a b d ∧
      s.whiskerAssocL a b c d + s.idExpandR b c d + s.idExpandR a b d = s.idExpandR a c d ∧
      s.flip a b c + s.whiskerAssocM a b c d + s.idExpandL b c d =
        s.whiskerAssocR a b c d + s.flip a b d ∧
      s.idExpandR a b c + s.flip a c d + s.whiskerAssocL a b c d =
        s.whiskerAssocM a b c d + s.flip b c d := by
  trans Diagram.D3_23 (data s) ∧ Diagram.D3_23_variant (data s) ∧ Diagram.D3_24 (data s) ∧
    Diagram.D3_25 (data s) ∧ Diagram.D3_25_variant (data s) ∧ Diagram.D3_26 (data s) ∧
    Diagram.D3_26_variant (data s)
  · exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
      fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩
  simp only [Diagram.D3_23, Diagram.D3_23_variant, Diagram.D3_24, Diagram.D3_25,
    Diagram.D3_25_variant, Diagram.D3_26, Diagram.D3_26_variant]
  simp
  grind

end Pairs

/-! ### Invertible families -/

section Inverse

/-- The monoid of natural numbers as a discrete monoidal category. -/
abbrev naturals : Type := Discrete (Multiplicative ℕ)

/-- The family constant at a generator. -/
def generatorFamily : (transformations naturals).C₁ ⟶ (transformations naturals).C₂ :=
  ⟨(Functor.const _).obj (⟨Multiplicative.ofAdd 1⟩ : naturals), ⟨⟩⟩

/-- A family at a 2-cell without an inverse is not invertible. -/
theorem not_isInvertibleFamily_generator :
    ¬ IsInvertibleFamily (transformations naturals) generatorFamily := by
  rintro ⟨l, _, _, η, -⟩
  have h := Discrete.eq_of_hom (η ⟨⟨⟩⟩).hom
  have h' : (1 : ℕ) + Multiplicative.toAdd (l.toFunctor.obj ⟨⟨⟩⟩ : naturals).as = 0 := h
  omega

open FurtherNotions.CochainDicategory

variable {G : Type} [AddSemigroup G] [Zero G] (s : Labels G)

/-- The 2-cell in the other direction. -/
abbrev opposite (h : Cell G) : Cell G := ⟨h.target, h.source, -h.value⟩

/-- The 2-cells in the other direction. -/
abbrev oppositeFamily (u : (data s).C₁ ⟶ (data s).C₂) : (data s).C₁ ⟶ (data s).C₂ :=
  ⟨{ obj := fun D => ⟨opposite (u.toFunctor.obj D).val⟩
     map := fun f => arrow ((lab (u.toFunctor.map f)).2.1, (lab (u.toFunctor.map f)).1,
       -(lab (u.toFunctor.map f)).2.2) (by rw [eq_of_hom f])
     map_id := fun D => hom_ext (by simp)
     map_comp := fun f g => hom_ext (by simp [add_comm]) }, ⟨⟩⟩

/-- A family of labelled 2-cells is invertible when each of them and its opposite satisfy one
equation. -/
theorem isInvertibleFamily_iff (u : (data s).C₁ ⟶ (data s).C₂) : IsInvertibleFamily (data s) u ↔
    ∀ (D : Labelled G ℤ) (h : Cell G), (u.toFunctor.obj D).val = h →
      s.vassoc h (opposite h) h + s.vassoc (opposite h) h (opposite h) +
        (s.bottomId h + s.bottomId (opposite h)) = s.topId h + s.topId (opposite h) := by
  constructor
  · rintro ⟨l, hs, ht, η, θ, _, _, hη, hθ, hη', hθ', h⟩ D _ rfl
    have hl : (l.toFunctor.obj D).val = opposite (u.toFunctor.obj D).val :=
      Cell.ext (congrArg Labelled.val (Hom.congr_obj hs D))
        (congrArg Labelled.val (Hom.congr_obj ht D))
        (eq_neg_of_add_eq_zero_right (congrArg (fun x => x.val.value) (eq_of_hom (η D).hom)))
    have h' := h D
    simp [Prod.ext_iff] at h'
    rw [← hl]
    omega
  · intro h
    refine ⟨oppositeFamily s u, rfl, rfl,
      fun D => label (0, 0, s.vassoc (u.toFunctor.obj D).val (opposite (u.toFunctor.obj D).val)
        (u.toFunctor.obj D).val + s.bottomId (u.toFunctor.obj D).val -
          s.topId (u.toFunctor.obj D).val) (Labelled.ext (Cell.ext rfl rfl (by simp))),
      fun D => label 0 (Labelled.ext (Cell.ext rfl rfl (by simp))),
      isTwoIso eq_of_hom fun f => Prod.ext rfl (Prod.ext rfl (add_neg_cancel _)),
      isTwoIso eq_of_hom fun f => Prod.ext rfl (Prod.ext rfl (neg_add_cancel _)),
      fun _ => isEqToHom rfl, fun _ => isEqToHom rfl, fun _ => isEqToHom rfl,
      fun _ => isEqToHom rfl, fun D => ?_⟩
    have h' := h D _ rfl
    simp
    omega

/-- The axioms on vertical units and associators make every family of labelled 2-cells
invertible. -/
theorem isInvertibleFamily_of_verticalCoherence (h : VerticalCoherence (data s))
    (u : (data s).C₁ ⟶ (data s).C₂) : IsInvertibleFamily (data s) u := by
  refine (isInvertibleFamily_iff s u).2 fun _ k _ => ?_
  have e : k.comp (opposite k) = .id k.source := Cell.ext rfl rfl (add_neg_cancel _)
  have e' : (opposite k).comp k = .id k.target := Cell.ext rfl rfl (neg_add_cancel _)
  obtain ⟨h₁, h₂, h₃, h₄, h₅, -⟩ := (verticalCoherence_iff s).1 h
  specialize h₁ k.source
  specialize h₂ k (opposite k) rfl
  specialize h₃ k (opposite k) rfl
  specialize h₄ k (opposite k) rfl
  specialize h₅ k (opposite k) k (opposite k) rfl rfl rfl
  rw [e] at h₂ h₃ h₅
  rw [e'] at h₅
  simp at h₂ h₃ h₄ h₅
  omega

/-- A constant vertical associator does not let the upper left identities have inverses. -/
theorem not_isInvertibleFamily_vassoc : ¬ IsInvertibleFamily
    (data (G := ℕ) { vassoc := fun _ _ _ => 1 })
    (data (G := ℕ) { vassoc := fun _ _ _ => 1 }).leftId := fun h =>
  absurd ((isInvertibleFamily_iff _ _).1 h ⟨0⟩ _ rfl) (by decide)

end Inverse

/-! ### Changed operations -/

section Scaling

open FurtherNotions.CochainDicategory

variable {G : Type} [AddSemigroup G] [Zero G] (x : Scaling G)

attribute [local simp] Cell.id Cell.comp Cell.whR Cell.whL Cell.leftId Cell.rightId add_assoc

/-- If each value of each operation is changed by an integer, [D3-1] to [D3-6] and their variants
still hold. -/
theorem verticalCoherence_scaling : VerticalCoherence (data x.labels) :=
  (verticalCoherence_iff _).2 ⟨fun D => by simp,
    fun h k e => by simp; ring_nf,
    fun h k e => by simp; ring_nf,
    fun ⟨a, b, m⟩ ⟨_, c, n⟩ e => by obtain rfl := e; simp; ring_nf,
    fun h k l m e e' e'' => by simp; ring_nf,
    fun h E => by simp; ring_nf,
    fun h E => by simp; ring_nf,
    fun D k => by simp; ring_nf,
    fun D k => by simp; ring_nf,
    fun h E => by simp; ring_nf,
    fun D k => by simp; ring_nf⟩

/-- Likewise for [D3-7] and [D3-8]. -/
theorem compositionCoherence_scaling : CompositionCoherence (data x.labels) :=
  (compositionCoherence_iff _).2 ⟨fun h k l E e e' => by simp; ring_nf,
    fun D h k l e e' => by simp; ring_nf,
    fun ⟨a, b, m⟩ ⟨_, c, n⟩ l e => by obtain rfl := e; simp; ring_nf,
    fun h ⟨a, b, m⟩ ⟨_, c, n⟩ e => by obtain rfl := e; simp; ring_nf⟩

/-- Likewise for [D3-9] to [D3-13]. -/
theorem associatorCoherence_scaling : AssociatorCoherence (data x.labels) :=
  (associatorCoherence_iff _).2 ⟨fun D E F => by simp; ring,
    fun D E F => by simp; ring,
    fun D E F => by simp; ring,
    fun h k E F e => by simp; ring_nf,
    fun D E h k e => by simp; ring_nf,
    fun D h k F e => by simp; ring_nf,
    fun h k F => by simp; ring_nf,
    fun D h k => by simp; ring_nf⟩

/-- Likewise for [D3-14] to [D3-17]. -/
theorem pentagonCoherence_scaling : PentagonCoherence (data x.labels) :=
  (pentagonCoherence_iff _).2 ⟨fun h D k => by simp; ring_nf, fun h D E F => by simp; ring_nf,
    fun D E F k => by simp; ring_nf, fun D h E F => by simp; ring_nf,
    fun D E h F => by simp; ring_nf, fun C D E F => by simp; ring_nf⟩

/-- Likewise for [D3-18] and [D3-19]. -/
theorem passCoherence_scaling : PassCoherence (data x.labels) :=
  (passCoherence_iff _).2 ⟨fun D => by simp; ring,
    fun D => by simp; ring,
    fun ⟨a, b, m⟩ ⟨_, c, n⟩ e => by obtain rfl := e; simp; ring_nf,
    fun ⟨a, b, m⟩ ⟨_, c, n⟩ e => by obtain rfl := e; simp; ring_nf⟩

/-- Likewise for [D3-20] to [D3-22]. -/
theorem switchIdentityCoherence_scaling : SwitchIdentityCoherence (data x.labels) :=
  (switchIdentityCoherence_iff _).2 ⟨fun h E => by simp; ring_nf,
    fun D k => by simp; ring_nf,
    fun h E => by simp; ring_nf,
    fun D k => by simp; ring_nf,
    fun h F => by simp; ring_nf,
    fun B h => by simp; ring_nf⟩

/-- Likewise for [D3-23] to [D3-26]. -/
theorem identityExpansionCoherence_scaling : IdentityExpansionCoherence (data x.labels) :=
  (identityExpansionCoherence_iff _).2 ⟨fun D => by simp; ring,
    fun D => by simp; ring,
    fun D => by simp; ring,
    fun D E F => by simp; constructor <;> ring,
    fun D E F => by simp; constructor <;> ring,
    fun D E F => by simp; constructor <;> ring,
    fun D E F => by simp; constructor <;> ring⟩

/-- Labelled cells with changed operations are a dicategory object. -/
def scaledDicategory : FieldTheoryResults.Dicategory ConcreteTwoCategory.cat.{0, 0} where
  toTransformations := data x.labels
  leftId_invertible := isInvertibleFamily_of_verticalCoherence _ (verticalCoherence_scaling x) _
  rightId_invertible := isInvertibleFamily_of_verticalCoherence _ (verticalCoherence_scaling x) _
  vertical := verticalCoherence_scaling x
  composition := compositionCoherence_scaling x
  associator := associatorCoherence_scaling x
  pentagon := pentagonCoherence_scaling x
  pass := passCoherence_scaling x
  switchIdentity := switchIdentityCoherence_scaling x
  identityExpansion := identityExpansionCoherence_scaling x

end Scaling

/-! ### Preordered semigroups -/

open ThinDicategory (SubunitalSemigroup leftZero rightZero natAdd)

/-- Thin data satisfy every diagram. -/
theorem thin_coherent (S : SubunitalSemigroup) :
    VerticalCoherence (ThinDicategory.transformations S) ∧
      CompositionCoherence (ThinDicategory.transformations S) ∧
      AssociatorCoherence (ThinDicategory.transformations S) ∧
      PentagonCoherence (ThinDicategory.transformations S) ∧
      PassCoherence (ThinDicategory.transformations S) ∧
      SwitchIdentityCoherence (ThinDicategory.transformations S) ∧
      IdentityExpansionCoherence (ThinDicategory.transformations S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    constructor <;> intro <;> intros <;> exact Subsingleton.elim _ _

/-- An upper identity whose inequalities reverse is invertible. -/
theorem thin_invertible (S : SubunitalSemigroup)
    (u : (ThinDicategory.transformations S).C₁ ⟶ (ThinDicategory.transformations S).C₂)
    (h : ∀ D, S.le (Hom.obj u D).as.1.2 (Hom.obj u D).as.1.1) :
    IsInvertibleFamily (ThinDicategory.transformations S) u := by
  refine ⟨ThinDicategory.toDiscrete (fun D =>
      (⟨((Hom.obj u D).as.1.2, (Hom.obj u D).as.1.1), h D⟩ : ThinDicategory.Cell₂ S))
      (fun m => by obtain rfl := Discrete.ext (Discrete.eq_of_hom m); rfl),
    ThinDicategory.discrete_ext _ _ fun _ => rfl, ThinDicategory.discrete_ext _ _ fun _ => rfl,
    fun _ => ThinDicategory.cellIso S rfl, fun _ => ThinDicategory.cellIso S rfl,
    ThinDicategory.isTwoIso_discrete, ThinDicategory.isTwoIso_discrete,
    fun _ => ThinDicategory.isEqToHom_discrete _, fun _ => ThinDicategory.isEqToHom_discrete _,
    fun _ => ThinDicategory.isEqToHom_discrete _, fun _ => ThinDicategory.isEqToHom_discrete _,
    fun _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- The natural numbers under addition and their order, as a dicategory object with the numbers as
1-cells and the inequalities as 2-cells. -/
def natDicategory : FieldTheoryResults.Dicategory ConcreteTwoCategory.cat.{0, 0} where
  toTransformations := ThinDicategory.transformations natAdd
  leftId_invertible := thin_invertible natAdd _ fun D => (Nat.zero_add D.as).ge
  rightId_invertible := thin_invertible natAdd _ fun D => (Nat.add_zero D.as).ge
  vertical := (thin_coherent natAdd).1
  composition := (thin_coherent natAdd).2.1
  associator := (thin_coherent natAdd).2.2.1
  pentagon := (thin_coherent natAdd).2.2.2.1
  pass := (thin_coherent natAdd).2.2.2.2.1
  switchIdentity := (thin_coherent natAdd).2.2.2.2.2.1
  identityExpansion := (thin_coherent natAdd).2.2.2.2.2.2

/-- Horizontal composition of this dicategory object is addition. -/
theorem natDicategory_hcomp (a b : ℕ) :
    (natDicategory.compH (⟨a⟩ : Discrete ℕ) (⟨b⟩ : Discrete ℕ) rfl).as = a + b :=
  rfl

/-- With the product that keeps the left bit, the upper left identity has no inverse. -/
theorem not_isInvertibleFamily_leftZero :
    ¬ IsInvertibleFamily (ThinDicategory.transformations leftZero)
      (ThinDicategory.transformations leftZero).leftId := by
  rintro ⟨l, hs, ht, -⟩
  let x := (Hom.obj l (⟨true⟩ : Discrete Bool)).as
  have h₁ : x.1.1 = true := congrArg Discrete.as (Hom.congr_obj hs (⟨true⟩ : Discrete Bool))
  have h₂ : x.1.2 = false := congrArg Discrete.as (Hom.congr_obj ht (⟨true⟩ : Discrete Bool))
  have h := x.2
  rw [h₁, h₂] at h
  exact absurd h (by decide)

/-- With the product that keeps the right bit, the upper right identity has no inverse. -/
theorem not_isInvertibleFamily_rightZero :
    ¬ IsInvertibleFamily (ThinDicategory.transformations rightZero)
      (ThinDicategory.transformations rightZero).rightId := by
  rintro ⟨l, hs, ht, -⟩
  let x := (Hom.obj l (⟨true⟩ : Discrete Bool)).as
  have h₁ : x.1.1 = true := congrArg Discrete.as (Hom.congr_obj hs (⟨true⟩ : Discrete Bool))
  have h₂ : x.1.2 = false := congrArg Discrete.as (Hom.congr_obj ht (⟨true⟩ : Discrete Bool))
  have h := x.2
  rw [h₁, h₂] at h
  exact absurd h (by decide)

/-! ### Data of no dicategory object -/

/-- Data that fail a condition on dicategory objects belong to none. -/
theorem isEmpty_dicategory_of_not {T : Transformations ConcreteTwoCategory.cat.{0, 0}}
    {P : Transformations ConcreteTwoCategory.cat.{0, 0} → Prop}
    (hP : ∀ X : FieldTheoryResults.Dicategory ConcreteTwoCategory.cat.{0, 0}, P X.toTransformations)
    (h : ¬ P T) :
    IsEmpty {X : FieldTheoryResults.Dicategory ConcreteTwoCategory.cat.{0, 0} // X.toTransformations = T} :=
  ⟨fun X => h (X.2 ▸ hP X.1)⟩

/-- No dicategory object has the data of the left-keeping product. -/
theorem isEmpty_dicategory_leftZero :
    IsEmpty {X : FieldTheoryResults.Dicategory ConcreteTwoCategory.cat.{0, 0} //
      X.toTransformations = ThinDicategory.transformations leftZero} :=
  isEmpty_dicategory_of_not (P := fun T => IsInvertibleFamily T T.leftId)
    (fun X => X.leftId_invertible) not_isInvertibleFamily_leftZero

/-- No dicategory object has the data of the right-keeping product. -/
theorem isEmpty_dicategory_rightZero :
    IsEmpty {X : FieldTheoryResults.Dicategory ConcreteTwoCategory.cat.{0, 0} //
      X.toTransformations = ThinDicategory.transformations rightZero} :=
  isEmpty_dicategory_of_not (P := fun T => IsInvertibleFamily T T.rightId)
    (fun X => X.rightId_invertible) not_isInvertibleFamily_rightZero

open FurtherNotions.CochainDicategory

/-- Vertical unitors that are the values of their 2-cells fail only [D3-2], its variant and [D3-3].
-/
theorem isEmpty_dicategory_vertical :
    IsEmpty {X : FieldTheoryResults.Dicategory ConcreteTwoCategory.cat.{0, 0} // X.toTransformations =
      data (G := ℕ) { topId := Cell.value, bottomId := Cell.value }} :=
  isEmpty_dicategory_of_not (fun X => X.vertical) fun h =>
    absurd (((verticalCoherence_iff _).1 h).2.1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩ rfl) (by decide)

/-- A right dewhisker that is a product of squares fails only [D3-7] and [D3-8]. -/
theorem isEmpty_dicategory_composition :
    IsEmpty {X : FieldTheoryResults.Dicategory ConcreteTwoCategory.cat.{0, 0} // X.toTransformations =
      data (G := ℕ) { dewhiskerR := fun h k E => E * h.value ^ 2 * k.value ^ 2 }} :=
  isEmpty_dicategory_of_not (fun X => X.composition) fun h =>
    absurd (((compositionCoherence_iff _).1 h).1 ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 2⟩ 1 rfl rfl)
      (by decide)

/-- A middle associator that vanishes at the upper identities, but not at identities, fails only
[D3-10], [D3-12] and [D3-13]. -/
theorem isEmpty_dicategory_associator :
    IsEmpty {X : FieldTheoryResults.Dicategory ConcreteTwoCategory.cat.{0, 0} // X.toTransformations =
      data (G := ℕ) { whiskerAssocM := fun D h F => D * (h.value - 1) * F }} :=
  isEmpty_dicategory_of_not (fun X => X.associator) fun h =>
    absurd (((associatorCoherence_iff _).1 h).2.2.1 1 1 1) (by decide)

/-- A horizontal associator that vanishes beside an identity, but is no cocycle, fails only
[D3-17]. -/
theorem isEmpty_dicategory_pentagon :
    IsEmpty {X : FieldTheoryResults.Dicategory ConcreteTwoCategory.cat.{0, 0} // X.toTransformations =
      data (G := ℕ) { hassoc := fun a b c => (a ^ 2 * b * c : ℕ) }} :=
  isEmpty_dicategory_of_not (fun X => X.pentagon) fun h =>
    absurd (((pentagonCoherence_iff _).1 h).2.2.2.2.2 1 1 1 1) (by decide)

/-- A switch that is the product of the values of its 2-cells fails only [D3-20] and [D3-21]. -/
theorem isEmpty_dicategory_switchIdentity :
    IsEmpty {X : FieldTheoryResults.Dicategory ConcreteTwoCategory.cat.{0, 0} // X.toTransformations =
      data (G := ℕ) { switch := fun h k => h.value * k.value }} :=
  isEmpty_dicategory_of_not (fun X => X.switchIdentity) fun h =>
    absurd (((switchIdentityCoherence_iff _).1 h).1 ⟨0, 0, 1⟩ 0) (by decide)

/-- A swap labelled `1` fails only [D3-23]. -/
theorem isEmpty_dicategory_identityExpansion :
    IsEmpty {X : FieldTheoryResults.Dicategory ConcreteTwoCategory.cat.{0, 0} // X.toTransformations =
      data (G := ℕ) { swap := 1 }} :=
  isEmpty_dicategory_of_not (fun X => X.identityExpansion) fun h =>
    absurd (((identityExpansionCoherence_iff _).1 h).1 0) (by decide)

end FieldTheoryResults.Dicategory.Sanity

end
