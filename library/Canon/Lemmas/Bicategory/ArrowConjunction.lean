import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Algebra.Prod

/-!
# An arrow acting on one side by a map that is not additive

`ArrowConjunction` has two objects and one 1-morphism from each object to itself and from the
first to the second, and pairs of bits as 2-morphisms of each of them. Whiskering on the left
with the arrow replaces a pair by its conjunction, repeated twice, which is multiplicative and
commutes with the scalars `ZMod 2` but is not additive; the other whiskerings do nothing.
-/

namespace CategoryTheory.Bicategory

/-- The two objects of `ArrowConjunction`: the first, for `false`, and the second, for `true`. -/
structure ArrowConjunction : Type where
  /-- Whether the object is the second one. -/
  isSecond : Bool

namespace ArrowConjunction

/-- The 1-morphisms: there is none from the second object to the first, and one otherwise. -/
structure Hom (a b : ArrowConjunction) : Type where
  /-- A 1-morphism out of the second object ends at the second object. -/
  imp : a.isSecond = true → b.isSecond = true

/-- The 2-morphisms of each 1-morphism are the pairs of bits, composed by multiplication. -/
instance homCategory (a b : ArrowConjunction) : Category (Hom a b) where
  Hom _ _ := ZMod 2 × ZMod 2
  id _ := (1 : ZMod 2 × ZMod 2)
  comp x y := (x * y : ZMod 2 × ZMod 2)
  id_comp x := one_mul (x : ZMod 2 × ZMod 2)
  comp_id x := mul_one (x : ZMod 2 × ZMod 2)
  assoc x y z := mul_assoc (x : ZMod 2 × ZMod 2) y z

/-- What whiskering on the left with a 1-morphism from `a` to `b` does to a pair: the conjunction
repeated twice for the arrow, nothing for the identities. -/
def act (a b : ArrowConjunction) (x : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  bif !a.isSecond && b.isSecond then (x.1 * x.2, x.1 * x.2) else x

/-- `act` fixes the identity. -/
lemma act_one (a b : ArrowConjunction) : act a b 1 = 1 := by
  obtain ⟨⟨⟩⟩ := a <;> obtain ⟨⟨⟩⟩ := b <;> decide

/-- `act` is multiplicative. -/
lemma act_mul (a b : ArrowConjunction) (x y : ZMod 2 × ZMod 2) :
    act a b (x * y) = act a b x * act a b y := by
  obtain ⟨⟨⟩⟩ := a <;> obtain ⟨⟨⟩⟩ := b <;> revert x y <;> decide

/-- `act` does nothing for the identities. -/
lemma act_self (a : ArrowConjunction) (x : ZMod 2 × ZMod 2) : act a a x = x := by
  obtain ⟨⟨⟩⟩ := a <;> revert x <;> decide

/-- `act` of a composite is the composite of the two. -/
lemma act_act {a b c : ArrowConjunction} (f : Hom a b) (g : Hom b c) (x : ZMod 2 × ZMod 2) :
    act a b (act b c x) = act a c x := by
  obtain ⟨hf⟩ := f; obtain ⟨hg⟩ := g
  obtain ⟨⟨⟩⟩ := a <;> obtain ⟨⟨⟩⟩ := b <;> obtain ⟨⟨⟩⟩ := c <;>
    first | (revert x; decide) | exact Bool.noConfusion (hf rfl) |
      exact Bool.noConfusion (hg rfl)

/-- The conjugate of a pair by identities is the pair. -/
lemma eq_one_mul_mul_one (x : ZMod 2 × ZMod 2) : x = 1 * (x * 1) := by
  rw [mul_one, one_mul]

/-- Whiskering on the left by `act`, on the right by doing nothing; the constraints are
identities. -/
instance bicategory : Bicategory.{0, 0} ArrowConjunction where
  Hom a b := Hom a b
  id _ := ⟨fun h => h⟩
  comp f g := ⟨fun h => g.imp (f.imp h)⟩
  homCategory a b := ArrowConjunction.homCategory a b
  whiskerLeft {a b _} _ _ _ η := act a b η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := act_one _ _
  whiskerLeft_comp _ _ _ _ _ _ := act_mul _ _ _ _
  id_whiskerLeft η := (act_self _ η).trans (eq_one_mul_mul_one η)
  comp_whiskerLeft f g _ _ η := (act_act f g η).symm.trans (eq_one_mul_mul_one _)
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := eq_one_mul_mul_one η
  whiskerRight_comp η _ _ := eq_one_mul_mul_one η
  whisker_assoc _ _ _ _ _ := eq_one_mul_mul_one _
  whisker_exchange η _ := mul_comm (_ : ZMod 2 × ZMod 2) η
  pentagon _ _ _ _ := (congrArg₂ (fun x y : ZMod 2 × ZMod 2 => x * (1 * y)) rfl
    (act_one _ _)).trans (congrArg (fun x : ZMod 2 × ZMod 2 => 1 * x) (mul_one 1))
  triangle _ _ := (congrArg (fun y : ZMod 2 × ZMod 2 => 1 * y) (act_one _ _)).trans (mul_one _)

/-- The first object. -/
def src : ArrowConjunction :=
  ⟨false⟩

/-- The second object. -/
def tgt : ArrowConjunction :=
  ⟨true⟩

/-- The arrow from the first object to the second. -/
def arrow : src ⟶ tgt :=
  ⟨fun _ => rfl⟩

/-- A pair of bits as a 2-endomorphism of the identity of the second object. -/
def cell (x : ZMod 2 × ZMod 2) : 𝟙 tgt ⟶ 𝟙 tgt :=
  x

/-- The 2-morphisms between two 1-morphisms form the group of pairs of bits. -/
instance homGroup {a b : ArrowConjunction} (f g : a ⟶ b) : AddCommGroup (f ⟶ g) :=
  (inferInstance : AddCommGroup (ZMod 2 × ZMod 2))

/-- The categories of 1-morphisms are preadditive. -/
instance homPreadditive (a b : ArrowConjunction) : Preadditive (a ⟶ b) where
  homGroup f g := homGroup f g
  add_comp _ _ _ x y z := add_mul (R := ZMod 2 × ZMod 2) x y z
  comp_add _ _ _ x y z := mul_add (R := ZMod 2 × ZMod 2) x y z

/-- The categories of 1-morphisms are linear over the field with two elements. -/
instance homLinear (a b : ArrowConjunction) : Linear (ZMod 2) (a ⟶ b) where
  homModule _ _ := (inferInstance : Module (ZMod 2) (ZMod 2 × ZMod 2))
  smul_comp _ _ _ r x y := smul_mul_assoc (α := ZMod 2) (β := ZMod 2 × ZMod 2) r x y
  comp_smul _ _ _ x r y := mul_smul_comm (α := ZMod 2) (β := ZMod 2 × ZMod 2) r x y

/-- Whiskering on the right does nothing, so it preserves sums. -/
lemma add_whiskerRight_eq {a b c : ArrowConjunction} {f g : a ⟶ b} (η θ : f ⟶ g)
    (h : b ⟶ c) : (η + θ) ▷ h = η ▷ h + θ ▷ h :=
  rfl

/-- Whiskering on the left commutes with the scalars `0` and `1`. -/
lemma whiskerLeft_smul_eq {a b c : ArrowConjunction} (f : a ⟶ b) {g h : b ⟶ c} (r : ZMod 2)
    (η : g ⟶ h) : f ◁ (r • η) = r • (f ◁ η) := by
  have key : ∀ (r : ZMod 2) (x : ZMod 2 × ZMod 2), act a b (r • x) = r • act a b x := by
    obtain ⟨⟨⟩⟩ := a <;> obtain ⟨⟨⟩⟩ := b <;> decide
  exact key r η

/-- Whiskering on the right commutes with scalars. -/
lemma smul_whiskerRight_eq {a b c : ArrowConjunction} {f g : a ⟶ b} (r : ZMod 2) (η : f ⟶ g)
    (h : b ⟶ c) : (r • η) ▷ h = r • (η ▷ h) :=
  rfl

/-- Whiskering on the left with the arrow does not preserve sums. -/
lemma arrow_whiskerLeft_add_ne :
    arrow ◁ (cell (1, 0) + cell (0, 1)) ≠ arrow ◁ cell (1, 0) + arrow ◁ cell (0, 1) := by
  change ¬ act src tgt ((1, 0) + (0, 1)) = act src tgt (1, 0) + act src tgt (0, 1)
  decide

end ArrowConjunction

end CategoryTheory.Bicategory
