/-
The loop of the sketch with a loop, as a part of the plane.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Models
import Canon.Lemmas.DefectTQFT.FRS.Sketch.PlaneNetwork
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Basic

/-!
# The part of a loop

Of the sketch with a loop around a fragment, the two sides, the legs of the vertex above the
field, the exit from the level `5 / 2` on, and the rectangles of the loop do not meet in the
plane.  Drawn by a map of the plane they are a network in the slice of vertices and edges, with two
free ends: the exit at `5 / 2` and the leg which leaves at the top.

## Main definitions

* `DefectTQFT.FRS.loopPart`: the selection.
* `DefectTQFT.FRS.loopKind`: a vertex or an edge for each of its rectangles.

## Main results

* `DefectTQFT.FRS.loopPart_mem`: it lies in `[-1, 5] × [1 - 6ε, 19 / 4]`.
* `DefectTQFT.FRS.isFanOrEdge_loopPart`: its coupons are vertices and edges.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)
open GraphSketch (planePoint)

theorem planePoint_loopPlace (x y : ℝ) : planePoint (-1) 6 (loopPlace x) y = !₂[x, y] := by
  ext i
  fin_cases i <;> simp [planePoint, loopPlace]
  ring

theorem exists_loopPlace {p : ℝ} : ∃ x, p = loopPlace x :=
  ⟨6 * p - 1, by simp [loopPlace]⟩

namespace LoopRibbon

/-- The ribbons of the loop: the exit and those which are not in the sketch without the loop. -/
def loop : Set LoopRibbon :=
  {r | ∀ b, r = base b → b = .exit}

theorem depth_of_mem_loop {r : LoopRibbon} (hr : r ∈ loop) (y : ℝ) :
    r.depth y = sliceDepth (r.place y) y := by
  rcases r with b | _ | _ | _ | _ | _ | _
  case base => rw [hr b rfl]; rfl
  all_goals rfl

/-- The level from which the ribbon of the loop is taken. -/
def loopStart : LoopRibbon → ℝ
  | base _ => 5 / 2
  | r => r.levels.1

theorem loopStart_spec {r : LoopRibbon} (hr : r ∈ loop) :
    r.levels.1 ≤ r.loopStart ∧ r.loopStart < r.levels.2 ∧ 1 - 6 * chartEps ≤ r.loopStart ∧
      r.levels.2 ≤ 19 / 4 := by
  have := chartEps_pos
  have := chartEps_le
  rcases r with b | _ | _ | _ | _ | _ | _
  case base =>
    rw [hr b rfl]
    simp only [levels, loopStart]
    norm_num
    linarith
  all_goals
    simp only [levels, loopStart]
    refine ⟨le_rfl, ?_, ?_, ?_⟩ <;> linarith

end LoopRibbon

namespace LoopCoupon

/-- The rectangles of the loop. -/
def loop : Set LoopCoupon :=
  {c | ∀ b, c ≠ base b}

theorem rect_mem_loop {c : LoopCoupon} (hc : c ∈ loop) :
    1 - 6 * chartEps ≤ c.rect.2.1 ∧ c.rect.2.2 ≤ 19 / 4 ∧
      (c.rect.2.1 < 1 → 7 / 4 ≤ c.rect.1.1 ∧ c.rect.1.2 ≤ 9 / 4) := by
  have := chartEps_pos
  rcases c with b | _ | _ | _ | _ | _
  case base => exact absurd rfl (hc b)
  all_goals
    simp only [rect]
    refine ⟨by linarith, by linarith, fun _ => ⟨?_, ?_⟩⟩ <;> linarith

theorem legs_mem_loop {c : LoopCoupon} (hc : c ∈ loop) :
    (∀ r ∈ c.below, r ∈ LoopRibbon.loop) ∧
      ∀ r ∈ c.above, r ∈ LoopRibbon.loop ∧ r.loopStart = r.levels.1 := by
  rcases c with b | _ | _ | _ | _ | _
  case base => exact absurd rfl (hc b)
  all_goals
    simp [below, above, LoopRibbon.loop, LoopRibbon.loopStart]

end LoopCoupon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A] {U V : C}
  (f : (U ⊗ A) ⊗ V ⟶ A)

/-- **The loop of the sketch**, in the plane. -/
def loopPart : (loopSketch A f).PlaneSelection where
  ribbons := LoopRibbon.loop
  coupons := LoopCoupon.loop
  lo := LoopRibbon.loopStart
  hi r := r.levels.2
  start_le _ hr := (LoopRibbon.loopStart_spec hr).1
  lo_lt_hi _ hr := (LoopRibbon.loopStart_spec hr).2.1
  le_finish _ _ := le_rfl
  below_mem _ hc r hr := ⟨(LoopCoupon.legs_mem_loop hc).1 r hr, rfl⟩
  above_mem _ hc r hr := (LoopCoupon.legs_mem_loop hc).2 r hr
  depth_eq r hr r' hr' y _ _ h := by
    show r.depth y = r'.depth y
    rw [LoopRibbon.depth_of_mem_loop hr, LoopRibbon.depth_of_mem_loop hr', loopPlace_inj.1 h]
  depth_rect r hr c hc y _ hy h := by
    show r.depth y = 1 / 2
    rw [LoopRibbon.depth_of_mem_loop hr]
    obtain hy' | hy' := le_or_gt 1 y
    · exact sliceDepth_of_one_le _ hy'
    obtain ⟨a, b⟩ := (LoopCoupon.rect_mem_loop hc).2.2 (hy.1.trans_lt hy')
    have h1 := loopPlace_le.1 h.1
    have h2 := loopPlace_le.1 h.2
    exact sliceDepth_of_far _ (le_abs.2 (Or.inl (by linarith))) (le_abs.2 (Or.inr (by linarith)))

theorem loopPart_colour {r : LoopRibbon} (hr : r ∈ LoopRibbon.loop) :
    (loopSketch A f).colour r = A := by
  rcases r with b | _ | _ | _ | _ | _ | _
  case base => rw [hr b rfl]; rfl
  all_goals rfl

/-- Any set around `[-1, 5] × [1 - 6ε, 19 / 4]` contains the part. -/
theorem loopPart_mem {W : Set Plane}
    (hW : ∀ x ∈ Icc (-1 : ℝ) 5, ∀ y ∈ Icc (1 - 6 * chartEps) (19 / 4), !₂[x, y] ∈ W) :
    (∀ r ∈ (loopPart A f).ribbons, ∀ y ∈ Icc ((loopPart A f).lo r) ((loopPart A f).hi r),
      planePoint (-1) 6 ((loopSketch A f).path r y) y ∈ W) ∧
    ∀ c ∈ (loopPart A f).coupons,
      ∀ p ∈ Icc ((loopSketch A f).left c) ((loopSketch A f).right c),
        ∀ y ∈ Icc ((loopSketch A f).bot c) ((loopSketch A f).top c),
          planePoint (-1) 6 p y ∈ W := by
  refine ⟨fun r hr y hy => ?_, fun c hc p hp y hy => ?_⟩
  · obtain ⟨h1, -, h2, h3⟩ := LoopRibbon.loopStart_spec hr
    have hm := r.place_bounds (y := y) ⟨h1.trans hy.1, hy.2⟩
    show planePoint (-1) 6 (loopPlace (r.place y)) y ∈ W
    rw [planePoint_loopPlace]
    exact hW _ ⟨hm.1.le, hm.2.le⟩ _ ⟨h2.trans hy.1, hy.2.trans h3⟩
  · obtain ⟨x, rfl⟩ := exists_loopPlace (p := p)
    obtain ⟨h1, h2, -⟩ := LoopCoupon.rect_mem_loop hc
    obtain ⟨b1, -, b2, -⟩ := c.rect_bounds
    rw [planePoint_loopPlace]
    exact hW _ ⟨b1.le.trans (loopPlace_le.1 hp.1), (loopPlace_le.1 hp.2).trans b2.le⟩ _
      ⟨h1.trans hy.1, hy.2.trans h2⟩

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C]

/-- The kind of a rectangle of the loop; those of the sketch without the loop are not drawn. -/
def loopKind (X : WorldSheet k A) : LoopCoupon → CouponKind X
  | .edgeExit | .edgeRight | .edgeLeft => .edge
  | _ => .vertex

variable {X : WorldSheet k A} {W : Set Plane} {Φ : Plane → X.carrier} (hΦ : IsDrawingMap Φ W)
  (hpos : ∀ z ∈ W, ∀ a b : Plane, 0 < area a b →
    IsPositivePair X.orientation (Φ z) (drawDeriv Φ W z a) (drawDeriv Φ W z b))
  (hint : MapsTo Φ W ((𝓡∂ 2).interior X.carrier))
  (hW : ∀ x ∈ Icc (-1 : ℝ) 5, ∀ y ∈ Icc (1 - 6 * chartEps) (19 / 4), !₂[x, y] ∈ W)

/-- **The coupons of the drawn loop are vertices and edges.** -/
theorem isFanOrEdge_loopPart
    (c : Fin ((loopPart A f).drawnNetwork (loopKind A X) (-1) (by norm_num : (0 : ℝ) < 6) hΦ hpos
      hint (loopPart_mem A f hW).1 (loopPart_mem A f hW).2).graph.coupons) :
    ((loopPart A f).drawnNetwork (loopKind A X) (-1) (by norm_num : (0 : ℝ) < 6) hΦ hpos
      hint (loopPart_mem A f hW).1 (loopPart_mem A f hW).2).IsFanOrEdge c := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := (loopPart A f).exists_couponIndex _ _ _ _ _ _ _ _ c
  obtain ⟨-, -, hm, hl⟩ := (loopPart A f).drawnNetwork_coupon (loopKind A X) (-1)
    (by norm_num : (0 : ℝ) < 6) hΦ hpos hint (loopPart_mem A f hW).1 (loopPart_mem A f hW).2 ⟨c, hc⟩
  rcases c with b | _ | _ | _ | _ | _
  case base => exact absurd rfl (hc b)
  case loopPair =>
    refine Or.inl ⟨1, ((loopPart A f).baseLegs ⟨_, hc⟩ true).map ((loopPart A f).ribbonIndex
      (loopKind A X) (-1) (by norm_num : (0 : ℝ) < 6) hΦ hpos hint (loopPart_mem A f hW).1
      (loopPart_mem A f hW).2), ?_, ⟨(hl false).trans rfl, (hl true).trans ?_⟩, hm⟩
    · rfl
    · rw [List.map_map]
      rfl
  case fan =>
    refine Or.inl ⟨3, ((loopPart A f).baseLegs ⟨_, hc⟩ true).map ((loopPart A f).ribbonIndex
      (loopKind A X) (-1) (by norm_num : (0 : ℝ) < 6) hΦ hpos hint (loopPart_mem A f hW).1
      (loopPart_mem A f hW).2), ?_, ⟨(hl false).trans rfl, (hl true).trans ?_⟩, hm⟩
    · rfl
    · rw [List.map_map]
      rfl
  all_goals exact Or.inr ⟨_, _, ⟨hl false, hl true⟩, hm⟩

end DefectTQFT.FRS

end
