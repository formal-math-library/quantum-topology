/-
Slides of nested strands.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.LineStrand

/-!
# Slides of the strands of a pipe

Two objects that slide past the vertex one after the other slide as a pair, and an object that
the line passes slides past every map of two lines.

## Main results

* `FieldTheoryResults.Orbifold.slide_pair`: the pair.
* `FieldTheoryResults.Orbifold.slide_cross`, `FieldTheoryResults.Orbifold.slide_cross_braiding`: passing objects.
-/

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T X Y : C}

/-- Two objects that slide, the first past the map that the second leaves, slide as a pair. -/
theorem slide_pair {W W' W'' : T ⊗ T ⟶ T ⊗ T} {a₁ a₂ c₁ c₂ : X ⊗ T ⟶ T ⊗ X}
    {b₁ b₂ d₁ d₂ : Y ⊗ T ⟶ T ⊗ Y}
    (hx : dblCross a₁ a₂ ≫ W ▷ X = X ◁ W' ≫ dblCross c₁ c₂)
    (hy : dblCross b₁ b₂ ≫ W' ▷ Y = Y ◁ W'' ≫ dblCross d₁ d₂) :
    dblCross (crossPair a₁ b₁) (crossPair a₂ b₂) ≫ W ▷ (X ⊗ Y) =
      (X ⊗ Y) ◁ W'' ≫ dblCross (crossPair c₁ d₁) (crossPair c₂ d₂) := by
  rw [dblCross_crossPair, crossPair_whiskerRight, hx, crossPair_mid, hy, ← whiskerLeft_crossPair,
    ← dblCross_crossPair]

variable [BraidedCategory C]

/-- An object that both lines pass alike slides past every map of the lines. -/
theorem slide_cross (ov : Bool) (W : T ⊗ T ⟶ T ⊗ T) :
    dblCross (crossLeftwards ov T X).hom (crossLeftwards ov T X).hom ≫ W ▷ X =
      X ◁ W ≫ dblCross (crossLeftwards ov T X).hom (crossLeftwards ov T X).hom := by
  rw [show dblCross (crossLeftwards ov T X).hom (crossLeftwards ov T X).hom =
      (crossLeftwards ov (T ⊗ T) X).hom by rw [crossLeftwards_tensor]; rfl,
    crossLeftwards_naturality]

/-- A line passing over a crossing exchanges it with its own crossing of the object. -/
theorem slide_cross_braiding (a : X ⊗ T ⟶ T ⊗ X) :
    dblCross a (β_ T X).inv ≫ (β_ T T).inv ▷ X =
      X ◁ (β_ T T).inv ≫ dblCross (β_ T X).inv a := by
  have e := crossLeftwards_natural_snd true T a
  simp only [crossLeftwards, Iso.symm_hom, braiding_tensor_right_inv, Category.assoc] at e
  simp only [dblCross, Category.assoc]
  rw [← cancel_epi (α_ X T T).hom, ← cancel_mono (α_ T T X).hom]
  simpa using e

end FieldTheoryResults.Orbifold

end
