/-
The windows with one rectangle of the sketch of the sphere with two bulk insertions.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Cuts
import Canon.Lemmas.DefectTQFT.FRS.Sketch.CouponSlab

/-!
# The windows with one rectangle of the two-point sphere

Each of the eight rectangles of the sketch of the two-point sphere stands alone between two of the
levels, in the plane of the centres.

## Main results

* `DefectTQFT.FRS.SphereSketch.isCouponSlab_sketch`: the eight windows.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

universe v u

namespace DefectTQFT.FRS.SphereSketch

namespace Rect

/-- The levels between which a rectangle stands alone. -/
def window : Rect → ℝ × ℝ
  | cap false => (-6, -(22 / 5))
  | cap true => (-(22 / 5), -(16 / 5))
  | pair false => (-2, -(3 / 2))
  | .field false => (-(13 / 10), -(7 / 10))
  | pair true => (-(7 / 10), 19 / 40)
  | .field true => (7 / 10, 13 / 10)
  | .edge true => (13 / 10, 8 / 5)
  | .edge false => (8 / 5, 19 / 10)

theorem window_mem (c : Rect) :
    c.window.1 ∈ levels ∧ c.window.2 ∈ levels ∧ c.window.1 < c.window.2 := by
  rcases c with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
    norm_num [window, levels, mem_insert_iff]

open Ribbon in
/-- The ribbons which pass a rectangle on the left and on the right in its window. -/
def passing : Rect → List Ribbon × List Ribbon
  | cap false => ([], [])
  | cap true => ([], [column true false, column false false])
  | pair false => ([column true true, column true false, column false true], [column false false])
  | .field false => ([column true true, column true false], [leg false])
  | pair true => ([column true true], [column true false, out false, leg false])
  | .field true => ([], [leg true, out false, leg false])
  | .edge true => ([out true], [leg false])
  | .edge false => ([], [])

/-- The ribbons of a window are those which pass the rectangle and its legs. -/
theorem mem_window (c : Rect) (r : Ribbon) (h₁ : r.ends.1 < c.window.2)
    (h₂ : c.window.1 < r.ends.2) : r ∈ c.passing.1 ++ c.below ++ c.passing.2 ++ c.above := by
  rcases c with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
    rcases r with ⟨_ | _, _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
    simp only [window, Ribbon.ends, poleLevel, scale, Bool.false_eq_true, if_false, if_true]
      at h₁ h₂ <;>
    first
      | (exfalso; linarith)
      | decide

/-- The ribbons beside a rectangle cross its whole window. -/
theorem passing_through (c : Rect) (r : Ribbon) (hr : r ∈ c.passing.1 ++ c.passing.2) :
    r.ends.1 < c.window.1 ∧ c.window.2 < r.ends.2 := by
  rcases c with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
    simp only [passing, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr <;>
    rcases hr with rfl | rfl | rfl | rfl <;>
    norm_num [window, Ribbon.ends, poleLevel, scale]

open Ribbon in
/-- The places of the ribbons which pass a rectangle, at the height of its bottom. -/
theorem passing_places (c : Rect) :
    (c.passing.1.map fun r => r.place c.sides.2.1) = (match c with
      | .pair false => [-8, -8 + 2 * scale, -5] | .field false => [-8, -8 + 2 * scale]
      | .pair true => [-8] | .edge true => [2 * scale] | _ => []) ∧
    (c.passing.2.map fun r => r.place c.sides.2.1) = (match c with
      | .cap true => [-6, -5 + 2 * scale] | .pair false => [-5 + 2 * scale]
      | .field false => [2] | .pair true => [-8 + 2 * scale, 1, 2]
      | .field true => [1 / 2, 1, 2] | .edge true => [2] | _ => []) := by
  have hε : scale = 1 / 100 := rfl
  have hbot : ∀ b a, columnPlace b a (-4) = bottomPlace b a := fun b a =>
    columnPlace_of_le b a (by norm_num)
  have hN : ∀ a Z, -(12 / 5) ≤ Z → Z ≤ 4 / 5 →
      columnPlace true a Z = -8 + if a then 0 else 2 * scale := fun a Z h1 h2 =>
    (column_stand true a h1 (by norm_num [poleLevel]; linarith)).trans rfl
  have hS : ∀ a Z, -(12 / 5) ≤ Z → Z ≤ -(6 / 5) →
      columnPlace false a Z = -5 + if a then 0 else 2 * scale := fun a Z h1 h2 =>
    (column_stand false a h1 (by norm_num [poleLevel]; linarith)).trans rfl
  have hlF : ∀ Z, -(27 / 20) ≤ Z → legPlace false Z = 2 := fun Z h =>
    (legPlace_of_ge false (by norm_num [poleLevel]; linarith)).trans rfl
  have hlT : ∀ Z, 13 / 20 ≤ Z → legPlace true Z = 1 / 2 := fun Z h =>
    (legPlace_of_ge true (by norm_num [poleLevel]; linarith)).trans rfl
  rcases c with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
    simp only [passing, sides, List.map_cons, List.map_nil, place, poleLevel, hε, outPlace_north,
      Bool.false_eq_true, if_false, if_true, and_true, true_and, List.cons.injEq] <;>
    norm_num [hbot, hN, hS, hlF, hlT, outPlace_south_of_ge, bottomPlace, hε]

end Rect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]
  {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (a : 𝟙_ C ⟶ l true ⊗ l false)
  (c : 𝟙_ C ⟶ r true ⊗ r false)

/-- **The eight windows with one rectangle.** -/
theorem isCouponSlab_sketch (k : Rect) :
    (sketch A φ a c).IsCouponSlab k.window.1 k.window.2 k k.passing.1 k.passing.2 := by
  have hε : scale = 1 / 100 := rfl
  obtain ⟨hl, hr⟩ := k.passing_places
  refine
    { coupon_mem := ?_
      only := fun k' h₁ h₂ => ?_
      legs_ne := ?_
      mem_all := fun s h₁ h₂ => k.mem_window s h₁ h₂
      through := fun s hs => k.passing_through s hs
      planar := fun s Z hZ hs => depth_eq_half s hs ?_ fun b => ?_
      left_sorted := (List.pairwise_map (f := fun s : Ribbon => s.place k.sides.2.1)
        (R := fun X X' => screen X < screen X')).1 ?_
      right_sorted := (List.pairwise_map (f := fun s : Ribbon => s.place k.sides.2.1)
        (R := fun X X' => screen X < screen X')).1 ?_
      left_lt := fun s hs => screen_lt.2 ((?_ : ∀ X ∈ k.passing.1.map fun s =>
        s.place k.sides.2.1, X < k.sides.1.1) _ (List.mem_map_of_mem hs))
      right_lt := fun s hs => screen_lt.2 ((?_ : ∀ X ∈ k.passing.2.map fun s =>
        s.place k.sides.2.1, k.sides.1.2 < X) _ (List.mem_map_of_mem hs)) }
  · change k.window.1 < k.sides.2.1 ∧ k.sides.2.2 < k.window.2
    rcases k with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      norm_num [Rect.window, Rect.sides, poleLevel, hε]
  · change k.window.1 < k'.sides.2.1 at h₁
    change k'.sides.2.2 < k.window.2 at h₂
    rcases k with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      rcases k' with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      simp only [Rect.window, Rect.sides, poleLevel, hε, Bool.false_eq_true, if_false, if_true]
        at h₁ h₂ <;>
      first
        | rfl
        | (exfalso; linarith)
  · change k.below ≠ [] ∨ k.above ≠ []
    rcases k with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      simp [Rect.below, Rect.above]
  · rcases k with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      simp only [Rect.window, mem_Icc] at hZ <;>
      first
        | exact Or.inl (by linarith [hZ.2])
        | exact Or.inr (by linarith [hZ.1])
  · rcases k with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      simp only [Rect.window, mem_Icc] at hZ <;> cases b <;>
      simp only [poleLevel, Bool.false_eq_true, if_false, if_true] <;>
      first
        | exact Or.inl (by linarith [hZ.2])
        | exact Or.inr (by linarith [hZ.1])
  · rw [hl]
    rcases k with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;> norm_num [screen_lt, hε]
  · rw [hr]
    rcases k with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;> norm_num [screen_lt, hε]
  · rw [hl]
    rcases k with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      norm_num [Rect.sides, stand, hε]
  · rw [hr]
    rcases k with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      norm_num [Rect.sides, stand, hε]

end DefectTQFT.FRS.SphereSketch

end
