import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowSplit
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossResolution

/-!
# Crossings with the edge from a marked point, glued

The values of the parts of a rectangle above a marked point are glued to the value of the rectangle.

## Main definitions and results

* `BordismPresentation.StringNets.foldLegs`: the legs of the rectangle.
* `BordismPresentation.StringNets.hasValue_doubleCrossing`: two crossings.
* `BordismPresentation.StringNets.hasValue_joinedCrossing`: a crossing with vertices on both sides.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The legs of a rectangle above a marked point that two strands with the letters `a` and `b` cross
from the right to the left, the first one from below. -/
noncomputable abbrev foldLegs (β : ℝ) (y : C) (a b : C × Bool) : List (Leg C) :=
  [⟨⟨1 / 2, 1 / 2 + β / 2⟩, (y, false)⟩, ⟨⟨1 / 2 + 3 * β / 2, 1 / 2 + β / 2⟩, a⟩, ⟨⟨1, 3 / 4⟩, b⟩,
    ⟨⟨1 / 2, 7 / 8⟩, (y, true)⟩, ⟨⟨0, 3 / 4⟩, opposite b⟩,
    ⟨⟨1 / 2 - 3 * β / 2, 1 / 2 + β / 2⟩, opposite a⟩]

/-- The two sides of a vertical cut through a rectangle, with the left side as the lower one. -/
theorem box_inter_sides_one {a b c d e : ℝ} (ha : a ≤ e) (he : e ≤ b) :
    Icc a e ×ℂ Icc c d = (Icc a b ×ℂ Icc c d) ∩ lowerSide 1 e ∧
      Icc e b ×ℂ Icc c d = (Icc a b ×ℂ Icc c d) ∩ upperSide 1 e := by
  constructor <;> ext z <;>
    simp only [Complex.mem_reProdIm, mem_Icc, mem_inter_iff, mem_ofPred_eq, map_one, one_mul]
  · exact ⟨fun h => ⟨⟨⟨h.1.1, h.1.2.trans he⟩, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩⟩
  · exact ⟨fun h => ⟨⟨⟨ha.trans h.1.1, h.1.2⟩, h.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩⟩

/-- The two sides of a horizontal cut through a rectangle, with the lower side as the lower one. -/
theorem box_inter_sides_I {a b c d e : ℝ} (hc : c ≤ e) (he : e ≤ d) :
    Icc a b ×ℂ Icc c e = (Icc a b ×ℂ Icc c d) ∩ lowerSide Complex.I e ∧
      Icc a b ×ℂ Icc e d = (Icc a b ×ℂ Icc c d) ∩ upperSide Complex.I e := by
  have h : ∀ z : ℂ, (conj Complex.I * z).re = z.im := fun z => by simp
  constructor <;> ext z <;>
    simp only [Complex.mem_reProdIm, mem_Icc, mem_inter_iff, mem_ofPred_eq, h]
  · exact ⟨fun k => ⟨⟨k.1, k.2.1, k.2.2.trans he⟩, k.2.2⟩, fun k => ⟨k.1.1, k.1.2.1, k.2⟩⟩
  · exact ⟨fun k => ⟨⟨k.1, hc.trans k.2.1, k.2.2⟩, k.2.1⟩, fun k => ⟨k.1.1, k.2, k.1.2.2⟩⟩

variable [PivotalCategoryB C] {S : Type s} {G : GraphData C S} {κ : ℂ → S} {β : ℝ} {y : Center C}

/-- **Two crossings one above the other.** -/
theorem hasValue_doubleCrossing (hβ : 0 < β) (hβ' : β ≤ 1 / 64) {a b : C × Bool}
    (h₁ : HasValue G κ (Icc 0 1 ×ℂ Icc (1 / 2 + β / 2) (5 / 8))
      [⟨⟨1 / 2, 1 / 2 + β / 2⟩, (y.1, false)⟩, ⟨⟨1 / 2 + 3 * β / 2, 1 / 2 + β / 2⟩, a⟩,
        ⟨⟨1 / 2, 5 / 8⟩, (y.1, true)⟩, ⟨⟨1 / 2 - 3 * β / 2, 1 / 2 + β / 2⟩, opposite a⟩]
      (letterCrossing y a))
    (h₂ : HasValue G κ (Icc 0 1 ×ℂ Icc (5 / 8) (7 / 8))
      [⟨⟨1 / 2, 5 / 8⟩, (y.1, false)⟩, ⟨⟨1, 3 / 4⟩, b⟩, ⟨⟨1 / 2, 7 / 8⟩, (y.1, true)⟩,
        ⟨⟨0, 3 / 4⟩, opposite b⟩] (letterCrossing y b)) :
    HasValue G κ (Icc 0 1 ×ℂ Icc (1 / 2 + β / 2) (7 / 8)) (foldLegs β y.1 a b)
      (doubleCrossing y a b) := by
  have c : IsCutLegs (Icc 0 1 ×ℂ Icc (1 / 2 + β / 2) (7 / 8)) Complex.I (5 / 8)
      [⟨⟨1 / 2 - 3 * β / 2, 1 / 2 + β / 2⟩, opposite a⟩, ⟨⟨1 / 2, 1 / 2 + β / 2⟩, (y.1, false)⟩,
        ⟨⟨1 / 2 + 3 * β / 2, 1 / 2 + β / 2⟩, a⟩]
      [⟨⟨1 / 2, 5 / 8⟩, (y.1, true)⟩]
      [⟨⟨1, 3 / 4⟩, b⟩, ⟨⟨1 / 2, 7 / 8⟩, (y.1, true)⟩, ⟨⟨0, 3 / 4⟩, opposite b⟩] := by
    refine isCutLegs_of_midpoint Complex.I_ne_zero (s := ⟨0, 5 / 8⟩) (t := ⟨1, 5 / 8⟩)
      (by rw [interior_box]; constructor <;> constructor <;> simp <;> linarith)
      (mem_frontier_box (by constructor <;> dsimp only <;> linarith)
        (by constructor <;> dsimp only <;> linarith) (by simp))
      (mem_frontier_box (by constructor <;> dsimp only <;> linarith)
        (by constructor <;> dsimp only <;> linarith) (by simp)) (by simp) (by simp)
      (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true, interior_box]
      exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by simp⟩
    · simp
      split_ands <;> intro <;> linarith
    · simp
    all_goals simp [cross]; split_ands <;> nlinarith
  have e := box_inter_sides_I (a := 0) (b := 1) (c := 1 / 2 + β / 2) (d := 7 / 8)
    (e := 5 / 8) (by linarith) (by linarith)
  refine Eq.mp ?_ (HasValue.cut _ _ rfl rfl c.ne_zero c.interior_line c.off_line c.ascending c.order
    (e.1 ▸ h₁.rotate.rotate.rotate) (e.2 ▸ h₂)).rotate
  congr 1
  repeat erw [Category.comp_id]
  rfl

/-- **A crossing with vertices on both sides.** -/
theorem hasValue_joinedCrossing (hβ : 0 < β) (hβ' : β ≤ 1 / 64) {i r : C} {a : C × Bool}
    {u : 𝟙_ C ⟶ lineObj [(r, false), a, (i, true)]}
    {w : 𝟙_ C ⟶ lineObj [(i, false), opposite a, (r, true)]}
    (h₀ : HasValue G κ (Icc (1 / 2 - β / 2) (1 / 2 + β / 2) ×ℂ Icc (1 / 2 + β / 2) (7 / 8))
      [⟨⟨1 / 2, 1 / 2 + β / 2⟩, (y.1, false)⟩, ⟨⟨1 / 2 + β / 2, 1 / 2 + 3 * β / 2⟩, (i, false)⟩,
        ⟨⟨1 / 2, 7 / 8⟩, (y.1, true)⟩, ⟨⟨1 / 2 - β / 2, 1 / 2 + 3 * β / 2⟩, (i, true)⟩]
      (letterCrossing y (i, false)))
    (hu : HasValue G κ (Icc (1 / 2 + β / 2) 1 ×ℂ Icc (1 / 2 + β / 2) (7 / 8))
      [⟨⟨1 / 2 + 3 * β / 2, 1 / 2 + β / 2⟩, (r, false)⟩, ⟨⟨1, 3 / 4⟩, a⟩,
        ⟨⟨1 / 2 + β / 2, 1 / 2 + 3 * β / 2⟩, (i, true)⟩] u)
    (hw : HasValue G κ (Icc 0 (1 / 2 - β / 2) ×ℂ Icc (1 / 2 + β / 2) (7 / 8))
      [⟨⟨1 / 2 - β / 2, 1 / 2 + 3 * β / 2⟩, (i, false)⟩, ⟨⟨0, 3 / 4⟩, opposite a⟩,
        ⟨⟨1 / 2 - 3 * β / 2, 1 / 2 + β / 2⟩, (r, true)⟩] w) :
    HasValue G κ (Icc 0 1 ×ℂ Icc (1 / 2 + β / 2) (7 / 8)) (foldLegs β y.1 (r, false) a)
      (joinedCrossing y i u w) := by
  have h2 : 0 < β * β := mul_pos hβ hβ
  have h3 : β * β ≤ β * (1 / 64) := mul_le_mul_of_nonneg_left hβ' hβ.le
  have c1 : IsCutLegs (Icc (1 / 2 - β / 2) 1 ×ℂ Icc (1 / 2 + β / 2) (7 / 8)) (1 : ℂ) (1 / 2 + β / 2)
      [⟨⟨1 / 2, 7 / 8⟩, (y.1, true)⟩, ⟨⟨1 / 2 - β / 2, 1 / 2 + 3 * β / 2⟩, (i, true)⟩,
        ⟨⟨1 / 2, 1 / 2 + β / 2⟩, (y.1, false)⟩]
      [⟨⟨1 / 2 + β / 2, 1 / 2 + 3 * β / 2⟩, (i, false)⟩]
      [⟨⟨1 / 2 + 3 * β / 2, 1 / 2 + β / 2⟩, (r, false)⟩, ⟨⟨1, 3 / 4⟩, a⟩] := by
    refine isCutLegs_of_midpoint one_ne_zero (s := ⟨1 / 2 + β / 2, 7 / 8⟩)
      (t := ⟨1 / 2 + β / 2, 1 / 2 + β / 2⟩)
      (by rw [interior_box]; constructor <;> constructor <;> simp <;> linarith)
      (mem_frontier_box (by constructor <;> dsimp only <;> linarith)
        (by constructor <;> dsimp only <;> linarith) (by simp))
      (mem_frontier_box (by constructor <;> dsimp only <;> linarith)
        (by constructor <;> dsimp only <;> linarith) (by simp)) (by simp) (by simp)
      (by simp; linarith) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true, interior_box]
      exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by simp⟩
    · simp
      split_ands <;> intro <;> linarith
    · simp
    all_goals simp [cross]; split_ands <;> linarith
  have e1 := box_inter_sides_one (a := 1 / 2 - β / 2) (b := 1) (c := 1 / 2 + β / 2) (d := 7 / 8)
    (e := 1 / 2 + β / 2) (by linarith) (by linarith)
  have c2 : IsCutLegs (Icc 0 1 ×ℂ Icc (1 / 2 + β / 2) (7 / 8)) (-1 : ℂ) (-(1 / 2 - β / 2))
      [⟨⟨1 / 2, 1 / 2 + β / 2⟩, (y.1, false)⟩, ⟨⟨1 / 2 + 3 * β / 2, 1 / 2 + β / 2⟩, (r, false)⟩,
        ⟨⟨1, 3 / 4⟩, a⟩, ⟨⟨1 / 2, 7 / 8⟩, (y.1, true)⟩]
      [⟨⟨1 / 2 - β / 2, 1 / 2 + 3 * β / 2⟩, (i, true)⟩]
      [⟨⟨0, 3 / 4⟩, opposite a⟩, ⟨⟨1 / 2 - 3 * β / 2, 1 / 2 + β / 2⟩, (r, true)⟩] := by
    refine isCutLegs_of_midpoint (by norm_num) (s := ⟨1 / 2 - β / 2, 1 / 2 + β / 2⟩)
      (t := ⟨1 / 2 - β / 2, 7 / 8⟩)
      (by rw [interior_box]; constructor <;> constructor <;> simp <;> linarith)
      (mem_frontier_box (by constructor <;> dsimp only <;> linarith)
        (by constructor <;> dsimp only <;> linarith) (by simp))
      (mem_frontier_box (by constructor <;> dsimp only <;> linarith)
        (by constructor <;> dsimp only <;> linarith) (by simp)) (by simp) (by simp)
      (by simp; linarith) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true, interior_box]
      exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by simp⟩
    · simp
      split_ands <;> intro <;> linarith
    · simp
    all_goals simp [cross]; split_ands <;> linarith
  have e2 := box_inter_sides_neg_one (a := 0) (b := 1) (c := 1 / 2 + β / 2) (d := 7 / 8)
    (e := 1 / 2 - β / 2) (by linarith) (by linarith)
  have h₁ := HasValue.cut _ _ rfl rfl c1.ne_zero c1.interior_line c1.off_line c1.ascending c1.order
    (e1.1 ▸ h₀.rotate.rotate) (e1.2 ▸ hu.rotate.rotate)
  refine Eq.mp ?_ (HasValue.cut _ _ rfl rfl c2.ne_zero c2.interior_line c2.off_line c2.ascending
    c2.order (e2.1 ▸ h₁.rotate.rotate) (e2.2 ▸ hw))
  congr 1
  repeat erw [Category.comp_id]
  rfl

end BordismPresentation.StringNets
