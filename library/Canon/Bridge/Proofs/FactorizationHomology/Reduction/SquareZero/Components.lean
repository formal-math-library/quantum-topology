/-
The parts of the associator of a square-zero extension.
-/
import Canon.TensorCat.BraidedModule
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# Moving the marked factor to the front

In a product of three pairs exactly one factor lies in the module category.  The factors of `A` to
its left are brought to its right through one braiding each; these are the isomorphisms that make
up the associator, with the identities that pentagon, triangle and hexagons reduce to.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge.SquareZero

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction A M]

/-- The middle factor marked: `(y a) c ≅ (y c) a`. -/
def assocMid (y : M) (a c : A) : (y ⊙ᵣ a) ⊙ᵣ c ≅ (y ⊙ᵣ c) ⊙ᵣ a :=
  (αᵣ y a c).symm ≪≫ (actionLeft A y).mapIso (β_ a c) ≪≫ αᵣ y c a

/-- The last factor marked: `z (a b) ≅ (z b) a`. -/
def assocLast (z : M) (a b : A) : z ⊙ᵣ (a ⊗ b) ≅ (z ⊙ᵣ b) ⊙ᵣ a :=
  (actionLeft A z).mapIso (β_ a b) ≪≫ αᵣ z b a

theorem assocMid_hom (y : M) (a c : A) :
    (assocMid y a c).hom = (αᵣ y a c).inv ≫ y ⊴ᵣ (β_ a c).hom ≫ (αᵣ y c a).hom :=
  rfl

theorem assocMid_inv (y : M) (a c : A) :
    (assocMid y a c).inv = (αᵣ y c a).inv ≫ y ⊴ᵣ (β_ a c).inv ≫ (αᵣ y a c).hom :=
  Category.assoc _ _ _

theorem assocLast_hom (z : M) (a b : A) :
    (assocLast z a b).hom = z ⊴ᵣ (β_ a b).hom ≫ (αᵣ z b a).hom :=
  rfl

theorem assocLast_inv (z : M) (a b : A) :
    (assocLast z a b).inv = (αᵣ z b a).inv ≫ z ⊴ᵣ (β_ a b).inv :=
  rfl

omit [BraidedCategory A] in
/-- A morphism acting first, then acted on, acts as one whiskered on the right. -/
@[reassoc]
theorem actionHomRight_actionHomLeft (x : M) {a b : A} (f : a ⟶ b) (c : A) :
    (x ⊴ᵣ f) ⊵ᵣ c = (αᵣ x a c).inv ≫ x ⊴ᵣ (f ▷ c) ≫ (αᵣ x b c).hom := by
  simp

omit [BraidedCategory A] in
/-- The associator of the action at an action, through that at the object. -/
@[reassoc]
theorem actionAssoc_action_hom (x : M) (a b c : A) :
    (αᵣ (x ⊙ᵣ a) b c).hom =
      (αᵣ x a (b ⊗ c)).inv ≫ x ⊴ᵣ (α_ a b c).inv ≫ (αᵣ x (a ⊗ b) c).hom ≫
        (αᵣ x a b).hom ⊵ᵣ c := by
  rw [Iso.eq_inv_comp, ← cancel_epi (x ⊴ᵣ (α_ a b c).hom), actionHom_associator,
    ← actionHomRight_comp_assoc, Iso.hom_inv_id, actionHomRight_id, Category.id_comp]

omit [BraidedCategory A] in
/-- The associator of the action at an action, inverted. -/
@[reassoc]
theorem actionAssoc_action_inv (x : M) (a b c : A) :
    (αᵣ (x ⊙ᵣ a) b c).inv =
      (αᵣ x a b).inv ⊵ᵣ c ≫ (αᵣ x (a ⊗ b) c).inv ≫ x ⊴ᵣ (α_ a b c).hom ≫
        (αᵣ x a (b ⊗ c)).hom := by
  rw [← cancel_mono (αᵣ (x ⊙ᵣ a) b c).hom, Iso.inv_hom_id, actionAssoc_action_hom]
  simp

omit [BraidedCategory A] in
theorem pentagon_first (x : M) (b c d : A) :
    (αᵣ x b c).inv ⊵ᵣ d ≫ (αᵣ x (b ⊗ c) d).inv ≫ x ⊴ᵣ (α_ b c d).hom =
      (αᵣ (x ⊙ᵣ b) c d).inv ≫ (αᵣ x b (c ⊗ d)).inv := by
  simp only [actionAssoc_action_inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem pentagon_second (x : M) (a c d : A) :
    (assocMid x a c).hom ⊵ᵣ d ≫ (assocMid (x ⊙ᵣ c) a d).hom ≫ (αᵣ x c d).inv ⊵ᵣ a =
      (αᵣ (x ⊙ᵣ a) c d).inv ≫ (assocMid x a (c ⊗ d)).hom := by
  simp only [assocMid_hom, actionHomRight_actionHomLeft, actionAssoc_action_hom,
    actionAssoc_action_inv, action_actionHomRight, comp_actionHomLeft, Category.assoc,
    Iso.hom_inv_id_assoc, hom_inv_actionHomLeft_assoc, hom_inv_actionHomLeft, Category.comp_id,
    ← actionHomRight_comp_assoc]
  refine congrArg (fun g => _ ≫ _ ≫ x ⊴ᵣ g ≫ _) ?_
  simp [BraidedCategory.braiding_tensor_right_hom]

theorem pentagon_third (y : M) (a b d : A) :
    (assocLast y a b).hom ⊵ᵣ d ≫ (assocMid (y ⊙ᵣ b) a d).hom ≫ (assocMid y b d).hom ⊵ᵣ a =
      (assocMid y (a ⊗ b) d).hom ≫ (assocLast (y ⊙ᵣ d) a b).hom := by
  simp only [assocMid_hom, assocLast_hom, actionHomRight_actionHomLeft, actionAssoc_action_hom,
    actionAssoc_action_inv, action_actionHomRight, comp_actionHomLeft, Category.assoc,
    Iso.hom_inv_id_assoc, hom_inv_actionHomLeft_assoc,
    ← actionHomRight_comp_assoc]
  refine congrArg (fun g => _ ≫ y ⊴ᵣ g ≫ _) ?_
  simp only [BraidedCategory.braiding_tensor_left_hom, Category.assoc]
  rw [← cancel_epi (α_ a b d).inv, ← cancel_mono (α_ d b a).hom]
  simp [BraidedCategory.yang_baxter]

theorem pentagon_last (z : M) (a b c : A) :
    z ⊴ᵣ (α_ a b c).hom ≫ (assocLast z a (b ⊗ c)).hom ≫ (assocLast z b c).hom ⊵ᵣ a =
      (assocLast z (a ⊗ b) c).hom ≫ (assocLast (z ⊙ᵣ c) a b).hom := by
  simp only [assocLast_hom, actionHomRight_actionHomLeft, actionAssoc_action_hom,
    action_actionHomRight, comp_actionHomLeft, Category.assoc,
    Iso.hom_inv_id_assoc, ← actionHomRight_comp_assoc]
  refine congrArg (fun g => z ⊴ᵣ g ≫ _) ?_
  simp only [BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [← cancel_epi (α_ a b c).inv, ← cancel_mono (α_ c b a).hom]
  simp [BraidedCategory.yang_baxter]

omit [BraidedCategory A] in
@[reassoc]
theorem actionHomLeft_assoc_inv {x x' : M} (f : x ⟶ x') (a b : A) :
    (f ⊵ᵣ a) ⊵ᵣ b ≫ (αᵣ x' a b).inv = (αᵣ x a b).inv ≫ f ⊵ᵣ (a ⊗ b) := by
  simp

@[reassoc]
theorem actionHomLeft_assocMid {x x' : M} (f : x ⟶ x') (a c : A) :
    (f ⊵ᵣ a) ⊵ᵣ c ≫ (assocMid x' a c).hom = (assocMid x a c).hom ≫ (f ⊵ᵣ c) ⊵ᵣ a := by
  rw [assocMid_hom, assocMid_hom, actionHomLeft_assoc_inv_assoc, ← action_exchange_assoc]
  simp

@[reassoc]
theorem actionHomLeft_assocLast {x x' : M} (f : x ⟶ x') (a b : A) :
    f ⊵ᵣ (a ⊗ b) ≫ (assocLast x' a b).hom = (assocLast x a b).hom ≫ (f ⊵ᵣ b) ⊵ᵣ a := by
  rw [assocLast_hom, assocLast_hom, ← action_exchange_assoc]
  simp

theorem triangle_last (y : M) (a : A) :
    (assocLast y a (𝟙_ A)).hom ≫ (ρᵣ y).hom ⊵ᵣ a = y ⊴ᵣ (ρ_ a).hom := by
  rw [assocLast_hom, Category.assoc, ← actionHom_leftUnitor, ← actionHomRight_comp]
  simp

variable (E : TensorCat.BraidedModuleCategory A M)

theorem hexagon_forward_first (x : M) (b c : A) :
    (αᵣ x b c).inv ≫ (E.aut x (b ⊗ c)).inv ≫ (assocLast x b c).hom =
      (E.aut x b).inv ⊵ᵣ c ≫ (assocMid x b c).hom ≫ (E.aut x c).inv ⊵ᵣ b := by
  have h := E.aut_tensor x b c
  rw [E.aut_action] at h
  rw [← cancel_epi (αᵣ x b c).hom, Iso.hom_inv_id_assoc,
    ← cancel_epi (E.aut x (b ⊗ c)).hom, Iso.hom_inv_id_assoc, h]
  simp [assocMid_hom, assocLast_hom]

theorem hexagon_forward_last (z : M) (a b : A) :
    (assocLast z a b).hom ≫ (assocMid z b a).hom = z ⊴ᵣ (β_ a b).hom ≫ (assocLast z b a).hom := by
  simp [assocMid_hom, assocLast_hom]

theorem hexagon_reverse_first (x : M) (b c : A) :
    (αᵣ x b c).hom ≫ (E.aut (x ⊙ᵣ b) c).inv ≫ (assocMid x c b).inv =
      x ⊴ᵣ (β_ b c).hom ≫ (αᵣ x c b).hom ≫ (E.aut x c).inv ⊵ᵣ b := by
  rw [← cancel_epi (αᵣ x b c).inv, Iso.inv_hom_id_assoc,
    ← cancel_epi (E.aut (x ⊙ᵣ b) c).hom, Iso.hom_inv_id_assoc, E.aut_action]
  simp [assocMid_inv]

theorem hexagon_reverse_second (y : M) (a c : A) :
    (assocMid y a c).inv ≫ (E.aut (y ⊙ᵣ a) c).inv ≫ (assocLast y c a).inv =
      (E.aut y c).inv ⊵ᵣ a ≫ (assocLast y a c).inv ≫ y ⊴ᵣ (β_ a c).hom := by
  rw [← cancel_epi (assocMid y a c).hom, Iso.hom_inv_id_assoc,
    ← cancel_epi (E.aut (y ⊙ᵣ a) c).hom, Iso.hom_inv_id_assoc, E.aut_action]
  simp [assocMid_hom, assocLast_inv]

end FactorizationHomology.Bridge.SquareZero
