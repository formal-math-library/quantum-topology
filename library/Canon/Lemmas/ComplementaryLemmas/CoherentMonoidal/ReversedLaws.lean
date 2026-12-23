import Canon.CategoryTheory.Presentable.DGCategory.ActionLaws
import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.Reversed

/-!
# The laws of an action in terms of composites, and of the reversed product

The pentagon and the triangle of `ComplementaryLemmas.ActionLaws` say that certain natural transformations
are composites of others.  The reversed product of a quasicategory satisfies them.

## Main results

* `ComplementaryLemmas.CoherentMonoidal.actionLaws_iff`: the laws in terms of composites.
* `ComplementaryLemmas.CoherentMonoidal.actionLaws_reversed`: the laws of the reversed product.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat

namespace ComplementaryLemmas.CoherentMonoidal

variable {C M : SSet.{u}} {T : C ⊗ C ⟶ C} {e : C _⦋0⦌} {act : C ⊗ M ⟶ M}

/-- The laws of an action say that natural transformations are composites of others. -/
theorem actionLaws_iff
    {A : SSet.Homotopy ((α_ C C C).inv ≫ T ▷ C ≫ T) (C ◁ T ≫ T)}
    {r : SSet.Homotopy (lift (𝟙 C) (SSet.const e) ≫ T) (𝟙 C)}
    {A' : SSet.Homotopy ((α_ C C M).inv ≫ T ▷ M ≫ act) (C ◁ act ≫ act)}
    {l : SSet.Homotopy (lift (SSet.const e) (𝟙 M) ≫ act) (𝟙 M)} :
    ActionLaws A r A' l ↔
      (∀ {K : SSet.{u}} (a b c : K ⟶ C) (m : K ⟶ M), ∃ u v : K ⊗ Δ[1] ⟶ M,
        IsCompositeTransformation
          (lift ((lift a (lift b c) ▷ Δ[1]) ≫ A.h) (fst K Δ[1] ≫ m) ≫ act)
          ((lift a (lift (lift b c ≫ T) m) ▷ Δ[1]) ≫ A'.h) u ∧
        IsCompositeTransformation u
          (lift (fst K Δ[1] ≫ a) ((lift b (lift c m) ▷ Δ[1]) ≫ A'.h) ≫ act) v ∧
        IsCompositeTransformation ((lift (lift a b ≫ T) (lift c m) ▷ Δ[1]) ≫ A'.h)
          ((lift a (lift b (lift c m ≫ act)) ▷ Δ[1]) ≫ A'.h) v) ∧
      ∀ {K : SSet.{u}} (a : K ⟶ C) (m : K ⟶ M),
        IsCompositeTransformation ((lift a (lift (SSet.const e) m) ▷ Δ[1]) ≫ A'.h)
          (lift (fst K Δ[1] ≫ a) ((m ▷ Δ[1]) ≫ l.h) ≫ act)
          (lift ((a ▷ Δ[1]) ≫ r.h) (fst K Δ[1] ≫ m) ≫ act) := by
  refine ⟨fun h => ⟨fun a b c m => ?_, fun a m => h.triangle a m⟩, fun h => ⟨?_, h.2⟩⟩
  · obtain ⟨p, q, s, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h.pentagon a b c m
    exact ⟨_, _, ⟨p, h₁, h₂, rfl⟩, ⟨q, h₃, h₄, rfl⟩, ⟨s, h₅, h₆, h₇⟩⟩
  · intro K a b c m
    obtain ⟨_, _, ⟨p, h₁, h₂, rfl⟩, ⟨q, h₃, h₄, rfl⟩, ⟨s, h₅, h₆, h₇⟩⟩ := h.1 a b c m
    exact ⟨p, q, s, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

/-- **The reversed product** satisfies the laws. -/
theorem actionLaws_reversed [Quasicategory C]
    {A : SSet.Homotopy ((α_ C C C).inv ≫ T ▷ C ≫ T) (C ◁ T ≫ T)}
    {I : SSet.Homotopy (C ◁ T ≫ T) ((α_ C C C).inv ≫ T ▷ C ≫ T)}
    {l : SSet.Homotopy (lift (SSet.const e) (𝟙 C) ≫ T) (𝟙 C)}
    {r : SSet.Homotopy (lift (𝟙 C) (SSet.const e) ≫ T) (𝟙 C)} (h : ActionLaws A r A l)
    (hI : IsCompositeTransformation A.h I.h (fst _ Δ[1] ≫ (α_ C C C).inv ≫ T ▷ C ≫ T))
    (hA : IsCompositeTransformation I.h A.h (fst _ Δ[1] ≫ C ◁ T ≫ T))
    {A' : SSet.Homotopy ((α_ C C C).inv ≫ (lift (snd C C) (fst C C) ≫ T) ▷ C ≫
      lift (snd C C) (fst C C) ≫ T) (C ◁ (lift (snd C C) (fst C C) ≫ T) ≫
        lift (snd C C) (fst C C) ≫ T)}
    {l' : SSet.Homotopy (lift (SSet.const e) (𝟙 C) ≫ lift (snd C C) (fst C C) ≫ T) (𝟙 C)}
    {r' : SSet.Homotopy (lift (𝟙 C) (SSet.const e) ≫ lift (snd C C) (fst C C) ≫ T) (𝟙 C)}
    (hA' : A'.h = (reverseThree C ▷ Δ[1]) ≫ I.h) (hl : l'.h = r.h) (hr : r'.h = l.h) :
    ActionLaws A' r' A' l' := by
  rw [actionLaws_iff] at h ⊢
  rw [hA', hl, hr]
  exact ⟨fun a b c d => reversed_pentagon hI hA a b c d (h.1 d c b a),
    fun a b => reversed_triangle hA a b (h.2 b a)⟩

end ComplementaryLemmas.CoherentMonoidal
