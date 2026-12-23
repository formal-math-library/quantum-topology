/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Bicategory/Basic.lean
  Copyright (c) 2021 Yuma Mizuno. Authors: Yuma Mizuno
-/
/-
A second system of associators and unitors on the composition of a bicategory.
-/
import Canon.Lemmas.BraidedDualizability.TwoCells.Adjointable
import Canon.Lemmas.BraidedDualizability.ThreeCells.BinaryTransfer

/-!
# Split pairs from a second system of constraints

A second system of associators and unitors on the whiskerings of a bicategory, natural, with the
pentagon and the triangle, gives a second bicategory with the same composites. An adjunction of
the second bicategory is a split pair of the first.

* `TwoCells.Constraints`: the second system.
* `TwoCells.Constraints.bicategory`: the second bicategory.
* `TwoCells.Constraints.isSplitPair`: its adjunctions are split pairs.
-/

namespace BraidedDualizability.TwoCells

open CategoryTheory Bicategory Category ThreeCells

universe w v u

variable (B : Type u) [Bicategory.{w, v} B]

/-- Associators and unitors for the composition of `B`, which need not be those of `B`. -/
structure Constraints where
  /-- The associator. -/
  associator : ∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d), (f ≫ g) ≫ h ≅ f ≫ g ≫ h
  /-- The left unitor. -/
  leftUnitor : ∀ {a b : B} (f : a ⟶ b), 𝟙 a ≫ f ≅ f
  /-- The right unitor. -/
  rightUnitor : ∀ {a b : B} (f : a ⟶ b), f ≫ 𝟙 b ≅ f
  /-- The associator is natural in the first 1-morphism. -/
  associator_naturality_left : ∀ {a b c d : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c)
    (h : c ⟶ d), η ▷ g ▷ h ≫ (associator f' g h).hom = (associator f g h).hom ≫ η ▷ (g ≫ h)
  /-- The associator is natural in the second 1-morphism. -/
  associator_naturality_middle : ∀ {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g')
    (h : c ⟶ d), (f ◁ η) ▷ h ≫ (associator f g' h).hom = (associator f g h).hom ≫ f ◁ η ▷ h
  /-- The associator is natural in the third 1-morphism. -/
  associator_naturality_right : ∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d}
    (η : h ⟶ h'), (f ≫ g) ◁ η ≫ (associator f g h').hom = (associator f g h).hom ≫ f ◁ g ◁ η
  /-- The left unitor is natural. -/
  leftUnitor_naturality : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
    𝟙 a ◁ η ≫ (leftUnitor g).hom = (leftUnitor f).hom ≫ η
  /-- The right unitor is natural. -/
  rightUnitor_naturality : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
    η ▷ 𝟙 b ≫ (rightUnitor g).hom = (rightUnitor f).hom ≫ η
  /-- The pentagon. -/
  pentagon : ∀ {a b c d e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e),
    (associator f g h).hom ▷ i ≫ (associator f (g ≫ h) i).hom ≫ f ◁ (associator g h i).hom =
      (associator (f ≫ g) h i).hom ≫ (associator f g (h ≫ i)).hom
  /-- The triangle. -/
  triangle : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
    (associator f (𝟙 b) g).hom ≫ f ◁ (leftUnitor g).hom = (rightUnitor f).hom ▷ g

namespace Constraints

variable {B} (K : Constraints B)

/-- A conjugation by two isomorphisms, from a naturality square. -/
theorem conj {C : Type*} [Category C] {x y x' y' : C} (e : x ≅ y) (e' : x' ≅ y') {f : x ⟶ x'}
    {g : y ⟶ y'} (h : f ≫ e'.hom = e.hom ≫ g) : f = e.hom ≫ g ≫ e'.inv := by
  rw [← assoc, ← h, assoc, e'.hom_inv_id, comp_id]

/-- The bicategory with the composition of `B` and the constraints of `K`. -/
@[implicit_reducible]
def bicategory : Bicategory.{w, v} B :=
  { ‹Bicategory.{w, v} B› with
    associator := K.associator
    leftUnitor := K.leftUnitor
    rightUnitor := K.rightUnitor
    id_whiskerLeft := fun η => conj _ _ (K.leftUnitor_naturality η)
    comp_whiskerLeft := fun f g _ _ η => conj _ _ (K.associator_naturality_right f g η)
    whiskerRight_id := fun η => conj _ _ (K.rightUnitor_naturality η)
    whiskerRight_comp := fun η g h =>
      (Iso.eq_inv_comp _).2 (K.associator_naturality_left η g h).symm
    whisker_assoc := fun f _ _ η h => conj _ _ (K.associator_naturality_middle f η h)
    pentagon := fun f g h i => K.pentagon f g h i
    triangle := fun f g => K.triangle f g }

variable {a b : B} {f : a ⟶ b} {g : b ⟶ a} {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}

/-- A unit and a counit whose zigzags are identities for the constraints of `K` form a split
pair of `B`. -/
theorem isSplitPair
    (hleft : η ▷ f ≫ (K.associator f g f).hom ≫ f ◁ ε =
      (K.leftUnitor f).hom ≫ (K.rightUnitor f).inv)
    (hright : g ◁ η ≫ (K.associator g f g).inv ≫ ε ▷ g =
      (K.rightUnitor g).hom ≫ (K.leftUnitor g).inv) :
    IsSplitPair η ε := by
  let adj : @Bicategory.Adjunction B K.bicategory a b f g :=
    letI := K.bicategory
    { unit := η
      counit := ε
      left_triangle := by simp [leftZigzag, bicategoricalComp]; exact hleft
      right_triangle := by simp [rightZigzag, bicategoricalComp]; exact hright }
  refine { unit := fun g' =>
             (@Adjunction.unit_comp_whiskerLeft_bijective B K.bicategory a b f g adj g').2
           counit := fun f' => (@bijective_whiskerLeft_counit B K.bicategory a b f g adj f').2
           isIso_of_unit := fun j hj => ?_
           exists_section := ?_
           exists_retraction := ?_ }
  · have hj' : j = 𝟙 g :=
      (@Adjunction.unit_comp_whiskerLeft_bijective B K.bicategory a b f g adj g).1
      (show η ≫ f ◁ j = η ≫ f ◁ 𝟙 g by rw [hj]; simp)
    rw [hj']
    infer_instance
  · refine ⟨((ρ_ f).inv ≫ (K.rightUnitor f).hom) ≫ (K.leftUnitor f).inv ≫ η ▷ f ≫
      (K.associator f g f).hom, ?_⟩
    simp [reassoc_of% hleft]
  · refine ⟨(K.associator f g f).hom ≫ f ◁ ε ≫ (K.rightUnitor f).hom ≫
      (K.leftUnitor f).inv ≫ (λ_ f).hom, ?_⟩
    simp [reassoc_of% hleft]

end Constraints

end BraidedDualizability.TwoCells
