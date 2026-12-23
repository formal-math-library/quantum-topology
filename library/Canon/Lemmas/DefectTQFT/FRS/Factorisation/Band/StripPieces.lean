/-
The pieces and segments of the picture across an interval cut.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.LayoutSplice
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.StripPicture

/-!
# Pieces across a cut interval

Across the interval the picture has a boundary vertex at each end, a coupon in the middle of the
edge and the two segments between.  Their pieces lie in a thin strip, and in grid units their
coupons and slots stand at fixed places.

## Main definitions

* `DefectTQFT.FRS.StripPieces f c b φ₁ e G`: these pieces and segments in the set `G`.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The pieces at the two ends of the interval (`some right`) and in its middle (`none`) and the
two segments between them, for the edge of height `e` in the strip of width `b`. -/
structure StripPieces (f : ℝ × ℝ → X.carrier) (c : BoundaryCollar X.carrier) (b φ₁ : ℝ)
    (e : ℝ → ℝ) (G : Set X.carrier) where
  /-- The numbers of rays. -/
  size : Option Bool → ℕ
  /-- The points. -/
  point : Option Bool → X.carrier
  /-- The discs. -/
  disc : Option Bool → Net.Disc X.carrier
  /-- The rays. -/
  angle : ∀ i, Fin (size i) → ℝ → ℝ
  /-- The regions. -/
  region : Option Bool → Set X.carrier
  /-- The pieces. -/
  piece : ∀ i, Piece c G (region i) ∅ (point i) (disc i) (angle i)
  size_end : ∀ right, size (some right) = 3
  size_middle : size none = 2
  point_end : ∀ right, point (some right) = f (side right, 0)
  push_middle : c.push (point none) = f (stripPoint b (20, e 20))
  centre : ∀ i, (disc i).centrePt = point i
  star : ∀ i, Net.IsStar G (disc i) (angle i)
  disc_subset : ∀ i, (disc i).carrier ⊆ region i
  region_subset : ∀ i, region i ⊆ f '' {z ∈ unitDisc | |z.2| ≤ φ₁ / 8}
  isEmpty_inner : ∀ i, IsEmpty (piece i).part.Inner
  middle_interior : (disc none).carrier ⊆ (𝓡∂ 2).interior X.carrier
  apart : Pairwise fun i i' => Disjoint (region i) (region i')
  plaque_end : ∀ right d, EqOn ((piece (some right)).part.plaque d) (fun q => f (stripPoint b
    (if right then (26 + 6 * q.1, 19 + 2 * q.2) else (12 - 3 * q.1, 21 - 2 * q.2)))) unitSquare
  plaque_middle : ∀ d, EqOn ((piece none).part.plaque d)
    (fun q => f (stripPoint b (37 / 2 + 3 * q.1, 34 + 2 * q.2))) unitSquare
  /-- The slot at an end towards the upper rest of the boundary line. -/
  up : ∀ right, Fin (size (some right))
  /-- The slot at an end towards the lower rest of the boundary line. -/
  down : ∀ right, Fin (size (some right))
  /-- The slot at an end towards the middle. -/
  arm : ∀ right, Fin (size (some right))
  /-- The slot in the middle towards an end. -/
  mid : Bool → Fin (size none)
  push_up : ∀ right, c.push ((disc (some right)).rayCurve (angle _) (up right)
    ((piece (some right)).a (up right))) = f (stripPoint b (if right then 30 else 10, 21))
  push_down : ∀ right, c.push ((disc (some right)).rayCurve (angle _) (down right)
    ((piece (some right)).a (down right))) = f (stripPoint b (if right then 30 else 10, 19))
  push_arm : ∀ right, c.push ((disc (some right)).rayCurve (angle _) (arm right)
    ((piece (some right)).a (arm right))) = f (stripPoint b (if right then (28, 21) else (11, 19)))
  out_arm : ∀ right, (piece (some right)).out (arm right) = true ∧
    (piece none).out (mid right) = false
  mid_injective : Function.Injective mid
  /-- The segments from the ends to the middle. -/
  seg : Bool → ℝ → X.carrier
  seg_smooth : ∀ right, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (seg right) (Icc 0 1)
  seg_regular : ∀ right, ∀ s ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (seg right) (Icc 0 1) s 1 ≠ 0
  seg_mem : ∀ right, ∀ s ∈ Icc (0 : ℝ) 1,
    seg right s ∈ G ∧ seg right s ∈ (𝓡∂ 2).interior X.carrier
  seg_injOn : ∀ right, InjOn (seg right) (Icc 0 1)
  seg_zero : ∀ right, seg right 0 = (disc (some right)).rayCurve (angle _) (arm right)
    ((piece (some right)).a (arm right))
  seg_one : ∀ right, seg right 1 = (disc none).rayCurve (angle none) (mid right)
    ((piece none).a (mid right))
  seg_velocity : ∀ right,
    (∃ t > (0 : ℝ), (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (seg right) (Icc 0 1) 0 1 :
        EuclideanSpace ℝ (Fin 2)) = t • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
          ((disc (some right)).rayCurve (angle _) (arm right)) (Icc 0 (disc (some right)).radius)
          ((piece (some right)).a (arm right)) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) ∧
    ∃ t > (0 : ℝ), -(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (seg right) (Icc 0 1) 1 1 :
        EuclideanSpace ℝ (Fin 2)) = t • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
          ((disc none).rayCurve (angle none) (mid right)) (Icc 0 (disc none).radius)
          ((piece none).a (mid right)) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
  seg_tail_end : ∀ right right', ∀ s ∈ Icc (0 : ℝ) 1,
    seg right s ∈ (disc (some right')).carrier → right' = right ∧ ∀ s' ∈ Icc 0 s,
      ∃ ρ ∈ Icc ((piece (some right)).a (arm right)) (disc (some right)).radius,
        seg right s' = (disc (some right)).rayCurve (angle _) (arm right) ρ
  seg_tail_middle : ∀ right, ∀ s ∈ Icc (0 : ℝ) 1, seg right s ∈ (disc none).carrier →
    ∀ s' ∈ Icc s 1, ∃ ρ ∈ Icc ((piece none).a (mid right)) (disc none).radius,
      seg right s' = (disc none).rayCurve (angle none) (mid right) ρ
  push_seg : ∀ right, (fun s => c.push (seg right s)) '' Icc 0 1 =
    (fun u => f (stripPoint b (u, e u))) '' if right then Icc (41 / 2) 28 else Icc 11 (39 / 2)
  /-- What the collar moves onto the edge, or onto the two boundary lines between the slots at the
  ends, is on these rays and segments. -/
  covered : ∀ x, c.push x ∈ (fun p => f (stripPoint b p)) ''
      ((fun u => (u, e u)) '' Icc 10 30 ∪ ({10, 30} : Set ℝ) ×ˢ Ioo 19 21) →
    (∃ i, x = point i) ∨
    (∃ i j, ∃ ρ ∈ Ioo 0 ((piece i).a j), x = (disc i).rayCurve (angle i) j ρ) ∨
    ∃ right, ∃ s ∈ Icc (0 : ℝ) 1, seg right s = x

end DefectTQFT.FRS

end
