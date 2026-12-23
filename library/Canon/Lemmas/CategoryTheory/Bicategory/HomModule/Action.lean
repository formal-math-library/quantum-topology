/-
The category of 1-endomorphisms as a multifusion category acting on categories of 1-morphisms.
-/
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Carrier
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Endomorphisms of an object acting on 1-morphisms out of it

For an object `a` of a bicategory, `EndCat a` is the category of 1-endomorphisms of `a`, the
tensor product `X ⊗ Y` being `Y` followed by `X`, and it acts on the right on `HomCat a b` by
composing first.

* `CategoryTheory.Bicategory.EndCat.isMultifusion`: in a finite semisimple 2-category `EndCat a`
  is multifusion.
* `CategoryTheory.Bicategory.homModule k a b`: `HomCat a b` as an object of `Mod (EndCat a)`.
-/

universe w w' v u

namespace CategoryTheory.Bicategory


variable {B : Type u} [Bicategory.{w', v} B]

/-- The category of 1-endomorphisms of `a`, with the tensor product of composition of functions. -/
abbrev EndCat (a : B) : Type (max v w') := HomCat a a

namespace EndCat

variable {a : B}

/-- The object of `EndCat a` of a 1-endomorphism. -/
abbrev of (f : a ⟶ a) : EndCat a := HomCat.of f

/-- An isomorphism of 1-endomorphisms as one in `EndCat a`. -/
abbrev isoMk {X Y : EndCat a} (e : X.hom ≅ Y.hom) : X ≅ Y :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

theorem associator_naturality_aux {f₁ f₂ f₃ g₁ g₂ g₃ : a ⟶ a} (η₁ : f₁ ⟶ g₁) (η₂ : f₂ ⟶ g₂)
    (η₃ : f₃ ⟶ g₃) :
    (f₃ ◁ (f₂ ◁ η₁ ≫ η₂ ▷ g₁) ≫ η₃ ▷ (g₂ ≫ g₁)) ≫ (α_ g₃ g₂ g₁).inv =
      (α_ f₃ f₂ f₁).inv ≫ (f₃ ≫ f₂) ◁ η₁ ≫ (f₃ ◁ η₂ ≫ η₃ ▷ g₂) ▷ g₁ := by
  bicategory

instance : MonoidalCategory (EndCat a) where
  tensorObj X Y := of (Y.hom ≫ X.hom)
  whiskerLeft X _ _ f := f ▷ X.hom
  whiskerRight f Y := Y.hom ◁ f
  tensorUnit := of (𝟙 a)
  associator X Y Z := isoMk (α_ Z.hom Y.hom X.hom).symm
  leftUnitor X := isoMk (ρ_ X.hom)
  rightUnitor X := isoMk (λ_ X.hom)
  tensorHom f g := _ ◁ f ≫ g ▷ _
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := rfl
  id_tensorHom_id X₁ X₂ := by
    change X₂.hom ◁ 𝟙 X₁.hom ≫ 𝟙 X₂.hom ▷ X₁.hom = 𝟙 (X₂.hom ≫ X₁.hom)
    simp
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := by
    change (X₂.hom ◁ f₁ ≫ f₂ ▷ Y₁.hom) ≫ (Y₂.hom ◁ g₁ ≫ g₂ ▷ Z₁.hom) =
      X₂.hom ◁ (f₁ ≫ g₁) ≫ (f₂ ≫ g₂) ▷ Z₁.hom
    rw [Category.assoc, ← whisker_exchange_assoc, whiskerLeft_comp, comp_whiskerRight]
    simp only [Category.assoc]
  whiskerLeft_id X Y := id_whiskerRight Y.hom X.hom
  id_whiskerRight X Y := whiskerLeft_id Y.hom X.hom
  associator_naturality f₁ f₂ f₃ := associator_naturality_aux (a := a) f₁ f₂ f₃
  leftUnitor_naturality {X Y} f := Bicategory.rightUnitor_naturality f
  rightUnitor_naturality {X Y} f := Bicategory.leftUnitor_naturality f
  pentagon W X Y Z := by
    change Z.hom ◁ (α_ Y.hom X.hom W.hom).inv ≫ (α_ Z.hom (Y.hom ≫ X.hom) W.hom).inv ≫
        (α_ Z.hom Y.hom X.hom).inv ▷ W.hom =
      (α_ Z.hom Y.hom (X.hom ≫ W.hom)).inv ≫ (α_ (Z.hom ≫ Y.hom) X.hom W.hom).inv
    bicategory
  triangle X Y := by
    change (α_ Y.hom (𝟙 a) X.hom).inv ≫ (ρ_ Y.hom).hom ▷ X.hom = Y.hom ◁ (λ_ X.hom).hom
    bicategory

/-- An adjunction of 1-endomorphisms is a duality in `EndCat a`. -/
@[reducible]
def exactPairingOfAdjunction {f g : a ⟶ a} (adj : Bicategory.Adjunction f g) :
    ExactPairing (C := EndCat a) (of g) (of f) where
  coevaluation' := adj.unit
  evaluation' := adj.counit
  coevaluation_evaluation' := by
    change adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit = (λ_ f).hom ≫ (ρ_ f).inv
    rw [← adj.left_triangle]
    bicategory
  evaluation_coevaluation' := by
    change g ◁ adj.unit ≫ (α_ g f g).inv ≫ adj.counit ▷ g = (ρ_ g).hom ≫ (λ_ g).inv
    rw [← adj.right_triangle]
    bicategory

variable [∀ a b : B, Preadditive (a ⟶ b)] (k : Type w) [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

include k in
/-- The tensor product of `EndCat a` is additive in each variable. -/
theorem monoidalPreadditive : MonoidalPreadditive (EndCat a) where
  whiskerLeft_add {X Y Z} f g := LocallyLinear.add_whiskerRight k f g X.hom
  add_whiskerRight {X Y Z} f g := LocallyLinear.whiskerLeft_add k X.hom f g
  whiskerLeft_zero {X Y Z} := by
    have h := LocallyLinear.smul_whiskerRight (0 : k) (0 : Y.hom ⟶ Z.hom) X.hom
    rw [zero_smul, zero_smul] at h
    exact h
  zero_whiskerRight {X Y Z} := by
    have h := LocallyLinear.whiskerLeft_smul X.hom (0 : k) (0 : Y.hom ⟶ Z.hom)
    rw [zero_smul, zero_smul] at h
    exact h

/-- The tensor product of `EndCat a` is bilinear. -/
theorem monoidalLinear :
    haveI := monoidalPreadditive (a := a) k
    MonoidalLinear k (EndCat a) :=
  haveI := monoidalPreadditive (a := a) k
  { whiskerLeft_smul := fun X _ _ r f => LocallyLinear.smul_whiskerRight r f X.hom
    smul_whiskerRight := fun r {_ _} f X => LocallyLinear.whiskerLeft_smul X.hom r f }

variable {k}

omit [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] in
/-- `EndCat a` is rigid when all 1-endomorphisms of `a` have adjoints. -/
theorem nonempty_rigidCategory (h : ∀ f : a ⟶ a, HasAdjoints f) :
    Nonempty (RigidCategory (EndCat a)) := by
  have hr (X : EndCat a) : Nonempty (HasRightDual X) := by
    obtain ⟨g, ⟨adj⟩⟩ := (h X.hom).2
    exact ⟨@HasRightDual.mk _ _ _ X (of g) (exactPairingOfAdjunction adj)⟩
  have hl (X : EndCat a) : Nonempty (HasLeftDual X) := by
    obtain ⟨g, ⟨adj⟩⟩ := (h X.hom).1
    exact ⟨@HasLeftDual.mk _ _ _ X (of g) (exactPairingOfAdjunction adj)⟩
  exact ⟨{ rightDual := fun X => (hr X).some, leftDual := fun X => (hl X).some }⟩

/-- In a finite semisimple 2-category the category of 1-endomorphisms is multifusion. -/
theorem isMultifusion (hB : IsFiniteSemisimpleTwoCategory B k) :
    TensorCat.IsMultifusion k (EndCat a) := by
  have h := HomCat.isFiniteAbelian (hB.isFiniteSemisimple a a)
  have h' := HomCat.isSemisimple (hB.isFiniteSemisimple a a)
  exact
    { toIsLocallyFinite := h.toIsLocallyFinite
      rigid := nonempty_rigidCategory fun f => hB.hasAdjoints f
      monoidalPreadditiveB := monoidalPreadditive k
      monoidalLinear := monoidalLinear k
      enoughProjectives := h.enoughProjectives
      finite_simples := h.finite_simples
      isSemisimpleObject := h'.isSemisimpleObject }

end EndCat

open MonoidalCategory.MonoidalRightAction

variable {a b : B}

/-- An isomorphism of 1-morphisms as one in `HomCat a b`. -/
abbrev HomCat.isoMk {X Y : HomCat a b} (e : X.hom ≅ Y.hom) : X ≅ Y :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

theorem HomCat.actionHom_comp_aux {c c' c'' : a ⟶ a} {d d' d'' : a ⟶ b} (f₁ : d ⟶ d')
    (f₂ : d' ⟶ d'') (g₁ : c ⟶ c') (g₂ : c' ⟶ c'') :
    c ◁ (f₁ ≫ f₂) ≫ (g₁ ≫ g₂) ▷ d'' =
      (c ◁ f₁ ≫ g₁ ▷ d') ≫ (c' ◁ f₂ ≫ g₂ ▷ d'') := by
  rw [Category.assoc, ← whisker_exchange_assoc, whiskerLeft_comp, comp_whiskerRight]
  simp only [Category.assoc]

theorem HomCat.assoc_naturality_aux {c₁ c₂ c₃ c₄ : a ⟶ a} {d₁ d₂ : a ⟶ b} (f : d₁ ⟶ d₂)
    (g : c₁ ⟶ c₂) (h : c₃ ⟶ c₄) :
    ((c₃ ≫ c₁) ◁ f ≫ (c₃ ◁ g ≫ h ▷ c₂) ▷ d₂) ≫ (α_ c₄ c₂ d₂).hom =
      (α_ c₃ c₁ d₁).hom ≫ c₃ ◁ (c₁ ◁ f ≫ g ▷ d₂) ≫ h ▷ (c₂ ≫ d₂) := by
  bicategory

theorem HomCat.associator_aux (c₁ c₂ c₃ : a ⟶ a) (d : a ⟶ b) :
    (α_ c₃ c₂ c₁).inv ▷ d ≫ (α_ (c₃ ≫ c₂) c₁ d).hom ≫ (α_ c₃ c₂ (c₁ ≫ d)).hom =
      (α_ c₃ (c₂ ≫ c₁) d).hom ≫ c₃ ◁ (α_ c₂ c₁ d).hom := by
  bicategory

theorem HomCat.whiskerRight_aux {c' c'' : a ⟶ a} (f : c' ⟶ c'') (c : a ⟶ a) (d : a ⟶ b) :
    (f ▷ c) ▷ d = (α_ c' c d).hom ≫ f ▷ (c ≫ d) ≫ (α_ c'' c d).inv := by
  bicategory

theorem HomCat.leftUnitor_aux (c : a ⟶ a) (d : a ⟶ b) :
    (ρ_ c).hom ▷ d = (α_ c (𝟙 a) d).hom ≫ c ◁ (λ_ d).hom := by
  bicategory

/-- `EndCat a` acts on `HomCat a b` on the right by composing first. -/
instance HomCat.rightAction : MonoidalCategory.MonoidalRightAction (EndCat a) (HomCat a b) where
  actionObj d c := ⟨c.hom ≫ d.hom⟩
  actionHomRight d _ _ f := f ▷ d.hom
  actionHomLeft f c := c.hom ◁ f
  actionAssocIso d c c' := HomCat.isoMk (α_ c'.hom c.hom d.hom)
  actionUnitIso d := HomCat.isoMk (λ_ d.hom)
  actionHom_def _ _ := rfl
  actionHomRight_id c d := id_whiskerRight c.hom d.hom
  id_actionHomLeft c d := whiskerLeft_id c.hom d.hom
  actionHom_comp f₁ f₂ g₁ g₂ := HomCat.actionHom_comp_aux (a := a) (b := b) f₁ f₂ g₁ g₂
  actionAssocIso_hom_naturality f g h :=
    HomCat.assoc_naturality_aux (a := a) (b := b) f g h
  actionUnitIso_hom_naturality f := (Bicategory.leftUnitor_naturality f).symm
  actionHomRight_whiskerRight f c d := Bicategory.whisker_assoc c.hom f d.hom
  whiskerRight_actionHomLeft c _ _ f d := HomCat.whiskerRight_aux (a := a) f c.hom d.hom
  actionHom_associator c₁ c₂ c₃ d := HomCat.associator_aux c₁.hom c₂.hom c₃.hom d.hom
  actionHom_leftUnitor c d := HomCat.leftUnitor_aux c.hom d.hom
  actionHom_rightUnitor c d := leftUnitor_whiskerRight c.hom d.hom

variable [∀ a b : B, Preadditive (a ⟶ b)] (k : Type w) [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
  [MonoidalPreadditive (EndCat a)] [MonoidalLinear k (EndCat a)]

/-- The action on 1-morphisms is bilinear. -/
theorem HomCat.isLinearRightAction : IsLinearRightAction k (EndCat a) (HomCat a b) where
  add_actionHomLeft f g c := LocallyLinear.whiskerLeft_add k c.hom f g
  smul_actionHomLeft r _ _ f c := LocallyLinear.whiskerLeft_smul c.hom r f
  actionHomRight_add d _ _ f g := LocallyLinear.add_whiskerRight k f g d.hom
  actionHomRight_smul r d _ _ f := LocallyLinear.smul_whiskerRight r f d.hom

variable (a b) in
/-- The category of 1-morphisms `a ⟶ b` as an object of `Mod (EndCat a)`. -/
@[reducible]
def homModule (h : Linear.IsFiniteSemisimple k (a ⟶ b)) :
    SemisimpleModuleCat.{w', max v w'} k (EndCat a) where
  carrier := HomCat a b
  action := HomCat.rightAction
  isFiniteAbelian := HomCat.isFiniteAbelian h
  isSemisimple := HomCat.isSemisimple h
  isLinearRightAction := HomCat.isLinearRightAction k

end CategoryTheory.Bicategory
