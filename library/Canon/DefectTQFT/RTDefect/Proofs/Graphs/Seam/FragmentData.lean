/-
The straight data of fragments which replace waiting squares.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.Values

/-!
# Fragments as straight data

The fragments of a multiplication and of a comultiplication are made of vertices and edges, their
ribbons end at edges or go on beyond the box over `[0, 1]` between the heights `-1` and `2`, and
their drawing in this box is connected.

## Main definitions

* `FieldTheoryResults.RTDefect.StraightData.picture`: the drawing.
* `FieldTheoryResults.RTDefect.StraightData.IsFragment`: such data.

## Main results

* `FieldTheoryResults.RTDefect.isFragment_mul`, `FieldTheoryResults.RTDefect.isFragment_comul`.

This file is a lemma library.
-/

open CategoryTheory MonoidalCategory Set DefectTQFT.FRS DefectTQFT.FrobeniusNetwork

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C}

namespace StraightData

variable (T : StraightData A)

/-- The points of the ribbons and of the rectangles. -/
def picture : Set (ℝ × ℝ) :=
  (⋃ t, {T.place t} ×ˢ Icc (T.levels t).1 (T.levels t).2) ∪
    ⋃ d, Icc (T.rect d).1.1 (T.rect d).1.2 ×ˢ Icc (T.rect d).2.1 (T.rect d).2.2

variable [FrobeniusObj A]

/-- The data of a fragment: its rectangles are vertices, marked by `fan`, and edges, between the
heights `0` and `1`; every end of a ribbon there is on one of these, an upper one on an edge; the
other ends are beyond the box, in which the drawing is connected. -/
structure IsFragment (fan : T.Coupon → Bool) : Prop where
  heights : ∀ d, 0 < (T.rect d).2.1 ∧ (T.rect d).2.2 < 1
  vertex : ∀ d, fan d = true → T.below d = [] ∧ (T.above d).length = 3 ∧
    Arrow.mk (T.morph d) = Arrow.mk (vertexMorphism A)
  edge : ∀ d, fan d = false → (T.below d).length = 2 ∧ T.above d = [] ∧
    Arrow.mk (T.morph d) = Arrow.mk (edgeMorphism A)
  lower : ∀ t, (T.levels t).1 = -2 ∨ (T.levels t).1 ∈ Ioo (0 : ℝ) 1 ∧ ∃ d, t ∈ T.above d
  upper : ∀ t, (T.levels t).2 = 3 ∨
    (T.levels t).2 ∈ Ioo (0 : ℝ) 1 ∧ ∃ d, fan d = false ∧ t ∈ T.below d
  connected : _root_.IsConnected (T.picture ∩ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2)

end StraightData

/-- A segment over a point. -/
theorem isConnected_segment (x : ℝ) {u v : ℝ} (h : u ≤ v) : _root_.IsConnected ({x} ×ˢ Icc u v) :=
  isConnected_singleton.prod (isConnected_Icc h)

/-- A rectangle. -/
theorem isConnected_rect {u v u' v' : ℝ} (h : u ≤ v) (h' : u' ≤ v') :
    _root_.IsConnected (Icc u v ×ˢ Icc u' v') :=
  (isConnected_Icc h).prod (isConnected_Icc h')

/-- Two connected sets with a common point. -/
theorem isConnected_union {s t : Set (ℝ × ℝ)} (hs : _root_.IsConnected s)
    (ht : _root_.IsConnected t) (q : ℝ × ℝ) (h : q ∈ s) (h' : q ∈ t) :
    _root_.IsConnected (s ∪ t) :=
  hs.union ⟨q, h, h'⟩ ht

variable [FrobeniusObj A] (A)

/-- **The fragment of the multiplication.** -/
theorem isFragment_mul (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (mulFragment A a b ha hab hb).IsFragment fun c => decide (c = MulCoupon.fan) where
  heights d := by cases d <;> norm_num
  vertex d hd := by cases d <;> first | exact ⟨rfl, rfl, rfl⟩ | simp at hd
  edge d hd := by cases d <;> first | exact ⟨rfl, rfl, rfl⟩ | simp at hd
  lower t := by
    cases t <;> first
      | exact Or.inl rfl
      | exact Or.inr ⟨by constructor <;> norm_num, .fan, by simp⟩
  upper t :=
    match t with
    | .out => Or.inl rfl
    | .left => Or.inr ⟨by constructor <;> norm_num, .edgeLeft, rfl, by simp⟩
    | .fanLeft => Or.inr ⟨by constructor <;> norm_num, .edgeLeft, rfl, by simp⟩
    | .right => Or.inr ⟨by constructor <;> norm_num, .edgeRight, rfl, by simp⟩
    | .fanRight => Or.inr ⟨by constructor <;> norm_num, .edgeRight, rfl, by simp⟩
  connected := by
    have c0 := isConnected_segment (a) (show (-1 : ℝ) ≤ 3 / 5 by norm_num)
    have c1 := isConnected_union c0
      (isConnected_rect (show (a / 2 : ℝ) ≤ (5 * a + 3 * b) / 8 by linarith)
      (show (3 / 5 : ℝ) ≤ 13 / 20 by norm_num))
      (a, 3 / 5)
      ⟨rfl, by norm_num, by norm_num⟩ ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
    have c2 := isConnected_union c1
      (isConnected_segment ((3 * a + b) / 4) (show (3 / 10 : ℝ) ≤ 3 / 5 by norm_num))
      ((3 * a + b) / 4, 3 / 5) (Or.inr ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩)
      ⟨rfl, by norm_num, by norm_num⟩
    have c3 := isConnected_union c2
      (isConnected_rect (show ((7 * a + b) / 8 : ℝ) ≤ (a + 7 * b) / 8 by linarith)
      (show (1 / 5 : ℝ) ≤ 3 / 10 by norm_num))
      ((3 * a + b) / 4, 3 / 10) (Or.inr ⟨rfl, by norm_num, by norm_num⟩)
      ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
    have c4 := isConnected_union c3
      (isConnected_segment ((a + b) / 2) (show (3 / 10 : ℝ) ≤ 2 by norm_num))
      ((a + b) / 2, 3 / 10) (Or.inr ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩)
      ⟨rfl, by norm_num, by norm_num⟩
    have c5 := isConnected_union c4
      (isConnected_segment ((a + 3 * b) / 4) (show (3 / 10 : ℝ) ≤ 3 / 4 by norm_num))
      ((a + 3 * b) / 4, 3 / 10)
      (Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩))
      ⟨rfl, by norm_num, by norm_num⟩
    have c6 := isConnected_union c5
      (isConnected_rect (show ((3 * a + 5 * b) / 8 : ℝ) ≤ (1 + b) / 2 by linarith)
      (show (3 / 4 : ℝ) ≤ 4 / 5 by norm_num))
      ((a + 3 * b) / 4, 3 / 4) (Or.inr ⟨rfl, by norm_num, by norm_num⟩)
      ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
    have c7 := isConnected_union c6 (isConnected_segment (b) (show (-1 : ℝ) ≤ 3 / 4 by norm_num))
      (b, 3 / 4) (Or.inr ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩)
      ⟨rfl, by norm_num, by norm_num⟩
    convert c7 using 1
    ext ⟨x, y⟩
    simp only [StraightData.picture, mem_inter_iff, mem_union, mem_iUnion, mem_prod,
      mem_singleton_iff, mem_Icc]
    constructor
    · rintro ⟨⟨t, rfl, h1, h2⟩ | ⟨d, ⟨h1, h2⟩, h3, h4⟩, ⟨g1, g2⟩, g3, g4⟩
      · cases t with
        | left => exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, g3, h2⟩)))))))
        | fanLeft => exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, h1, h2⟩))))))
        | out => exact (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, h1, g4⟩))))
        | fanRight => exact (Or.inl (Or.inl (Or.inr ⟨rfl, h1, h2⟩)))
        | right => exact (Or.inr ⟨rfl, g3, h2⟩)
      · cases d with
        | edgeLeft =>
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3, h4⟩))))))
        | fan => exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3, h4⟩)))))
        | edgeRight => exact (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3, h4⟩))
    · intro hh
      rcases hh with ((((((⟨rfl, h1, h2⟩ | ⟨⟨h1, h2⟩, h3, h4⟩) | ⟨rfl, h1, h2⟩) |
          ⟨⟨h1, h2⟩, h3, h4⟩) | ⟨rfl, h1, h2⟩) | ⟨rfl, h1, h2⟩) | ⟨⟨h1, h2⟩, h3, h4⟩) |
          ⟨rfl, h1, h2⟩
      · exact ⟨Or.inl ⟨.left, rfl, by linarith, h2⟩, ⟨by linarith, by linarith⟩, h1, by linarith⟩
      · exact ⟨Or.inr ⟨.edgeLeft, ⟨h1, h2⟩, h3, h4⟩, ⟨by linarith, by linarith⟩, by linarith,
          by linarith⟩
      · exact ⟨Or.inl ⟨.fanLeft, rfl, h1, h2⟩, ⟨by linarith, by linarith⟩, by linarith,
          by linarith⟩
      · exact ⟨Or.inr ⟨.fan, ⟨h1, h2⟩, h3, h4⟩, ⟨by linarith, by linarith⟩, by linarith,
          by linarith⟩
      · exact ⟨Or.inl ⟨.out, rfl, h1, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith,
          by linarith⟩
      · exact ⟨Or.inl ⟨.fanRight, rfl, h1, h2⟩, ⟨by linarith, by linarith⟩, by linarith,
          by linarith⟩
      · exact ⟨Or.inr ⟨.edgeRight, ⟨h1, h2⟩, h3, h4⟩, ⟨by linarith, by linarith⟩, by linarith,
          by linarith⟩
      · exact ⟨Or.inl ⟨.right, rfl, by linarith, h2⟩, ⟨by linarith, by linarith⟩, h1, by linarith⟩

/-- **The fragment of the comultiplication.** -/
theorem isFragment_comul (y z : ℝ) (hy : 0 < y) (hyz : y < z) (hz : z < 1) :
    (comulFragment A y z hy hyz hz).IsFragment fun c => decide (c = ComulCoupon.fan) where
  heights d := by cases d <;> norm_num
  vertex d hd := by cases d <;> first | exact ⟨rfl, rfl, rfl⟩ | simp at hd
  edge d hd := by cases d <;> first | exact ⟨rfl, rfl, rfl⟩ | simp at hd
  lower t := by
    cases t <;> first
      | exact Or.inl rfl
      | exact Or.inr ⟨by constructor <;> norm_num, .fan, by simp⟩
  upper t := by
    cases t <;> first
      | exact Or.inl rfl
      | exact Or.inr ⟨by constructor <;> norm_num, .edge, by simp, by simp⟩
  connected := by
    have c0 := isConnected_segment (y / 3) (show (-1 : ℝ) ≤ 7 / 10 by norm_num)
    have c1 := isConnected_union c0 (isConnected_rect (show (y / 6 : ℝ) ≤ 5 * y / 6 by linarith)
      (show (7 / 10 : ℝ) ≤ 4 / 5 by norm_num))
      (y / 3, 7 / 10)
      ⟨rfl, by norm_num, by norm_num⟩ ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
    have c2 := isConnected_union c1
      (isConnected_segment (2 * y / 3) (show (3 / 10 : ℝ) ≤ 7 / 10 by norm_num))
      (2 * y / 3, 7 / 10) (Or.inr ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩)
      ⟨rfl, by norm_num, by norm_num⟩
    have c3 := isConnected_union c2 (isConnected_rect (show (y / 2 : ℝ) ≤ (1 + z) / 2 by linarith)
      (show (1 / 5 : ℝ) ≤ 3 / 10 by norm_num))
      (2 * y / 3, 3 / 10) (Or.inr ⟨rfl, by norm_num, by norm_num⟩)
      ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
    have c4 := isConnected_union c3 (isConnected_segment (y) (show (3 / 10 : ℝ) ≤ 2 by norm_num))
      (y, 3 / 10) (Or.inr ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩)
      ⟨rfl, by norm_num, by norm_num⟩
    have c5 := isConnected_union c4 (isConnected_segment (z) (show (3 / 10 : ℝ) ≤ 2 by norm_num))
      (z, 3 / 10) (Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩))
      ⟨rfl, by norm_num, by norm_num⟩
    convert c5 using 1
    ext ⟨x, w⟩
    simp only [StraightData.picture, mem_inter_iff, mem_union, mem_iUnion, mem_prod,
      mem_singleton_iff, mem_Icc]
    constructor
    · rintro ⟨⟨t, rfl, h1, h2⟩ | ⟨d, ⟨h1, h2⟩, h3, h4⟩, ⟨g1, g2⟩, g3, g4⟩
      · cases t with
        | inp => exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, g3, h2⟩)))))
        | fanLeft => exact (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, h1, h2⟩))))
        | left => exact (Or.inl (Or.inr ⟨rfl, h1, g4⟩))
        | right => exact (Or.inr ⟨rfl, h1, g4⟩)
      · cases d with
        | edge => exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3, h4⟩)))))
        | fan => exact (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3, h4⟩)))
    · intro hh
      rcases hh with ((((⟨rfl, h1, h2⟩ | ⟨⟨h1, h2⟩, h3, h4⟩) | ⟨rfl, h1, h2⟩) |
          ⟨⟨h1, h2⟩, h3, h4⟩) | ⟨rfl, h1, h2⟩) | ⟨rfl, h1, h2⟩
      · exact ⟨Or.inl ⟨.inp, rfl, by linarith, h2⟩, ⟨by linarith, by linarith⟩, h1, by linarith⟩
      · exact ⟨Or.inr ⟨.edge, ⟨h1, h2⟩, h3, h4⟩, ⟨by linarith, by linarith⟩, by linarith,
          by linarith⟩
      · exact ⟨Or.inl ⟨.fanLeft, rfl, h1, h2⟩, ⟨by linarith, by linarith⟩, by linarith,
          by linarith⟩
      · exact ⟨Or.inr ⟨.fan, ⟨h1, h2⟩, h3, h4⟩, ⟨by linarith, by linarith⟩, by linarith,
          by linarith⟩
      · exact ⟨Or.inl ⟨.left, rfl, h1, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith,
          by linarith⟩
      · exact ⟨Or.inl ⟨.right, rfl, h1, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith,
          by linarith⟩

end FieldTheoryResults.RTDefect

end
