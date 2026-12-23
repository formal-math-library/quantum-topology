import Canon.CategoryTheory.Localization.Hammock
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Tests for `CategoryTheory.MorphismProperty.ZigzagRel`

Every functor out of the quotient of zigzags is the same as a functor on all maps together with a
contravariant assignment on the maps in `W` that agree on objects.  In the linear order `0 < 1 < 2`
with every map in `W` the moves split a composite in both directions, while neither the zigzag of
a step followed by the same step backwards nor a single proper step is identified with the empty
zigzag, as two weights on zigzags that respect the moves show.
-/

namespace CategoryTheory.MorphismProperty.ZigzagRelSanity

open Localization.Construction

/-- Property.  A forward composite is identified with the two steps. -/
theorem comp_eq {D : Type*} [Category D] (W : MorphismProperty D) {X Y Z : D} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    (Quotient.functor (ZigzagRel W)).map (ψ₁ W (f ≫ g)) =
      (Quotient.functor (ZigzagRel W)).map (ψ₁ W f) ≫
        (Quotient.functor (ZigzagRel W)).map (ψ₁ W g) := by
  rw [Quotient.sound _ (ZigzagRel.comp f g), Functor.map_comp]

/-- Property.  A backward composite is identified with the backward factors in opposite order. -/
theorem invComp_eq {D : Type*} [Category D] (W : MorphismProperty D) {X Y Z : D} (w : X ⟶ Y)
    (w' : Y ⟶ Z) (hw : W w) (hw' : W w') (h : W (w ≫ w')) :
    (Quotient.functor (ZigzagRel W)).map (ψ₂ W (w ≫ w') h) =
      (Quotient.functor (ZigzagRel W)).map (ψ₂ W w' hw') ≫
        (Quotient.functor (ZigzagRel W)).map (ψ₂ W w hw) := by
  rw [Quotient.sound _ (ZigzagRel.invComp w w' hw hw' h), Functor.map_comp]

/-- Property.  A forward and a backward identity are identified with the empty zigzag. -/
theorem id_eq {D : Type*} [Category D] (W : MorphismProperty D) (X : D) (hX : W (𝟙 X)) :
    (Quotient.functor (ZigzagRel W)).map (ψ₁ W (𝟙 X)) = 𝟙 _ ∧
      (Quotient.functor (ZigzagRel W)).map (ψ₂ W (𝟙 X) hX) = 𝟙 _ := by
  rw [Quotient.sound _ (ZigzagRel.id X), Quotient.sound _ (ZigzagRel.invId X hX)]
  exact ⟨Functor.map_id _ _, Functor.map_id _ _⟩

/-- Weights of zigzags that add up along them, with values in `ℕ × ℕ`: the length of a step, forward
in the first coordinate and backward in the second. -/
def weight : Paths (LocQuiver (⊤ : MorphismProperty (Fin 3))) ⥤
    SingleObj (Multiplicative (ℕ × ℕ)) :=
  Paths.lift
    { obj := fun _ => SingleObj.star _
      map := fun {X Y} f => Sum.elim
        (fun _ => Multiplicative.ofAdd ((Y.obj : Fin 3).val - (X.obj : Fin 3).val, 0))
        (fun _ => Multiplicative.ofAdd (0, (X.obj : Fin 3).val - (Y.obj : Fin 3).val)) f }

theorem weight_fwd {X Y : Fin 3} (f : X ⟶ Y) :
    weight.map (ψ₁ _ f) = Multiplicative.ofAdd (Y.val - X.val, 0) := by
  simp [weight, ψ₁, Paths.lift, Quiver.Hom.toPath, SingleObj.comp_as_mul, SingleObj.id_as_one]

theorem weight_bwd {X Y : Fin 3} (f : X ⟶ Y) :
    weight.map (ψ₂ (⊤ : MorphismProperty (Fin 3)) f trivial) =
      Multiplicative.ofAdd (0, Y.val - X.val) := by
  simp [weight, ψ₂, Paths.lift, Quiver.Hom.toPath, SingleObj.comp_as_mul, SingleObj.id_as_one]

/-- The weights respect the four moves. -/
theorem weight_eq {X Y : Paths (LocQuiver (⊤ : MorphismProperty (Fin 3)))} {p q : X ⟶ Y}
    (r : ZigzagRel _ p q) : weight.map p = weight.map q := by
  induction r with
  | id X =>
    rw [weight_fwd, Functor.map_id, SingleObj.id_as_one, Nat.sub_self]
    rfl
  | @comp X Y Z f g =>
    rw [Functor.map_comp, weight_fwd, weight_fwd, weight_fwd, SingleObj.comp_as_mul, ← ofAdd_add]
    have := Fin.le_def.1 (leOfHom f)
    have := Fin.le_def.1 (leOfHom g)
    exact congrArg Multiplicative.ofAdd (Prod.ext (by simp only [Prod.fst_add]; omega) rfl)
  | invId X hX =>
    rw [weight_bwd, Functor.map_id, SingleObj.id_as_one, Nat.sub_self]
    rfl
  | @invComp X Y Z w w' =>
    rw [Functor.map_comp, weight_bwd, weight_bwd, weight_bwd, SingleObj.comp_as_mul, ← ofAdd_add]
    have := Fin.le_def.1 (leOfHom w)
    have := Fin.le_def.1 (leOfHom w')
    exact congrArg Multiplicative.ofAdd (Prod.ext rfl (by simp only [Prod.snd_add]; omega))

/-- Non-example.  No inverse law: a step followed by the same step backwards is not the empty
zigzag. -/
theorem not_eq_id :
    (Quotient.functor (ZigzagRel (⊤ : MorphismProperty (Fin 3)))).map
        (ψ₁ _ (homOfLE (show (0 : Fin 3) ≤ 2 by decide)) ≫
          ψ₂ _ (homOfLE (show (0 : Fin 3) ≤ 2 by decide)) trivial) ≠ 𝟙 _ := by
  intro h
  have h' := congrArg (Quotient.lift _ weight fun _ _ _ _ r => weight_eq r).map h
  rw [← Functor.map_id (Quotient.functor _)] at h'
  simp only [Quotient.lift_map_functor_map] at h'
  rw [Functor.map_comp, Functor.map_id, weight_fwd, weight_bwd] at h'
  rw [SingleObj.comp_as_mul, SingleObj.id_as_one, ← ofAdd_add, ofAdd_eq_one] at h'
  simp at h'

/-- Non-example.  A step backwards followed by the same step forwards is not the empty zigzag. -/
theorem not_inv_hom_eq_id :
    (Quotient.functor (ZigzagRel (⊤ : MorphismProperty (Fin 3)))).map
        (ψ₂ _ (homOfLE (show (0 : Fin 3) ≤ 2 by decide)) trivial ≫
          ψ₁ _ (homOfLE (show (0 : Fin 3) ≤ 2 by decide))) ≠ 𝟙 _ := by
  intro h
  have h' := congrArg (Quotient.lift _ weight fun _ _ _ _ r => weight_eq r).map h
  rw [← Functor.map_id (Quotient.functor _)] at h'
  simp only [Quotient.lift_map_functor_map] at h'
  rw [Functor.map_comp, Functor.map_id, weight_bwd, weight_fwd] at h'
  rw [SingleObj.comp_as_mul, SingleObj.id_as_one, ← ofAdd_add, ofAdd_eq_one] at h'
  simp at h'

/-- Property.  A functor on zigzags that preserves identities and composites in both directions
factors through the quotient, so that no further identification is made. -/
theorem exists_factor {D E : Type*} [Category D] [Category E] (W : MorphismProperty D)
    (F : Paths (LocQuiver W) ⥤ E)
    (h₁ : ∀ X : D, F.map (ψ₁ W (𝟙 X)) = 𝟙 _)
    (h₂ : ∀ (X Y Z : D) (f : X ⟶ Y) (g : Y ⟶ Z),
      F.map (ψ₁ W (f ≫ g)) = F.map (ψ₁ W f) ≫ F.map (ψ₁ W g))
    (h₃ : ∀ (X : D) (hX : W (𝟙 X)), F.map (ψ₂ W (𝟙 X) hX) = 𝟙 _)
    (h₄ : ∀ (X Y Z : D) (w : X ⟶ Y) (w' : Y ⟶ Z) (hw : W w) (hw' : W w') (h : W (w ≫ w')),
      F.map (ψ₂ W (w ≫ w') h) = F.map (ψ₂ W w' hw') ≫ F.map (ψ₂ W w hw)) :
    ∃ G : CategoryTheory.Quotient (ZigzagRel W) ⥤ E, Quotient.functor _ ⋙ G = F := by
  refine ⟨Quotient.lift _ F ?_, Quotient.lift_spec _ _ _⟩
  intro _ _ p q r
  induction r with
  | id X => exact (h₁ X).trans (F.map_id _).symm
  | comp f g => exact (h₂ _ _ _ f g).trans (F.map_comp _ _).symm
  | invId X hX => exact (h₃ X hX).trans (F.map_id _).symm
  | invComp w w' hw hw' h => exact (h₄ _ _ _ w w' hw hw' h).trans (F.map_comp _ _).symm

end CategoryTheory.MorphismProperty.ZigzagRelSanity
