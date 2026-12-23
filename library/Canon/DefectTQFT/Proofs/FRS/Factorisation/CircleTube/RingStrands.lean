/-
The picture of the ring in the slab is the drawing.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingCore
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PullDomain
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PulledSlice
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ColumnJoining
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.FieldDomain
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingMiddle
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingPoints
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Target

/-!
# The picture of the ring in the slab

Where the picture of the sheet meets the slab of the column, the pull draws it as the eight curves
and five rectangles of the drawing of the ring, continued by straight ribbons below and above the
cube.  At the four feet, where the picture leaves the cube, it lies on the axes of the two poles or
on the core beyond the arc, and there the pulled framing differs from a multiple of the direction
of depth by a velocity.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.isColumnDrawing_ringPulled`: the drawing draws the picture.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Real Filter
open RibbonDiagramB (boundary)
open DefectTQFT.FrobeniusNetwork.Standard (up)
open DGGPR.Spanning (columnSlab shift)
open DefectTQFT.RT (drawingColumn)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS.Horseshoe

open Net (Plane)
open CapPiece (loop loopVel segTime segDir segLength apexHeight)

variable {ε R l : ℝ} {C : Type u} {A : C}

/-! ### Ribbons at one place -/

/-- A framing may be changed by a velocity. -/
theorem framedPoints_add_smul (q D n : ℝ × ℝ × ℝ) {κ μ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (e : ℝ) :
    framedPoints A q (κ • D) (μ • n + e • D) = framedPoints A q D n := by
  refine Set.ext fun y => ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    refine ⟨a * κ, mul_pos ha hκ, b * μ, mul_pos hb hμ, b * e + c * κ, ?_⟩
    simp only [smul_add, smul_smul, add_smul, add_assoc]
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    refine ⟨a / κ, div_pos ha hκ, b / μ, div_pos hb hμ, (c - b / μ * e) / κ, ?_⟩
    simp only [smul_add, smul_smul, div_mul_cancel₀ _ hκ.ne', div_mul_cancel₀ _ hμ.ne',
      sub_smul, add_assoc, add_sub_cancel]

/-- At a foot a vertical velocity and a pulled framing to the side of the depth give a straight
ribbon framed by the depth, also with a part of the depth added to the framing. -/
theorem framedPoints_foot (q : ℝ × ℝ × ℝ) {v m : ℝ × ℝ × ℝ}
    (h : ∃ k > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ e : ℝ,
      v = k • (0, 0, 1) ∧ m = κ • (1, 0, 0) + e • (0, 0, 1))
    {β μ : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hμ : 0 < μ) :
    framedPoints A q v m = framedPoints A q (0, 0, 1) (1, 0, 0) ∧
      framedPoints A q v ((1 - β) • μ • m + β • (1, 0, 0)) =
        framedPoints A q (0, 0, 1) (1, 0, 0) := by
  obtain ⟨k, hk, κ, hκ, e, rfl, rfl⟩ := h
  refine ⟨framedPoints_add_smul q _ _ hk hκ e, ?_⟩
  have h0 : (0 : ℝ) ≤ 1 - β := sub_nonneg.2 hβ.2
  have hμ' : 0 < (1 - β) * μ * κ + β := by
    rcases hβ.1.eq_or_lt with h | h
    · rw [← h, sub_zero, one_mul, add_zero]
      exact mul_pos hμ hκ
    · exact add_pos_of_nonneg_of_pos (by positivity) h
  rw [← framedPoints_add_smul (A := A) q ((0, 0, 1) : ℝ × ℝ × ℝ) (1, 0, 0) hk hμ'
    ((1 - β) * μ * e)]
  congr 1
  module

/-- A ribbon of the drawing along a curve in the tube is the pull of the ribbon along it. -/
theorem framedPoints_pulled {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {c : ℝ → ℝ × ℝ × ℝ}
    {D n : ℝ × ℝ × ℝ} {κ μ β s : ℝ} (hG : DifferentiableAt ℝ G (c s))
    (hc : HasDerivAt c (κ • D) s) (hκ : 0 < κ) (hμ : 0 < μ) (hβ : β ∈ Icc (0 : ℝ) 1)
    (hfoot : β ≠ 0 → ∃ k > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ e : ℝ,
      fderiv ℝ G (c s) D = k • (0, 0, 1) ∧
        fderiv ℝ G (c s) n = κ • (1, 0, 0) + e • (0, 0, 1)) :
    framedPoints A (G (c s)) (deriv (fun t => G (c t)) s)
        ((1 - β) • fderiv ℝ G (c s) (μ • n) + β • (1, 0, 0)) =
      framedPoints A (G (c s)) (fderiv ℝ G (c s) D) (fderiv ℝ G (c s) n) := by
  have hd : HasDerivAt (fun t => G (c t)) (fderiv ℝ G (c s) (κ • D)) s :=
    hG.hasFDerivAt.comp_hasDerivAt s hc
  rw [hd.deriv, map_smul, map_smul]
  by_cases h : β = 0
  · rw [h, sub_zero, one_smul, zero_smul, add_zero, framedPoints_smul A _ _ _ hκ hμ]
  obtain ⟨k, hk, κ', hκ', e, e1, e2⟩ := hfoot h
  rw [(framedPoints_foot _ ⟨k, hk, κ', hκ', e, e1, e2⟩ hβ hμ).1]
  exact (framedPoints_foot _ ⟨κ * k, mul_pos hκ hk, κ', hκ', e, by rw [e1, smul_smul], e2⟩
    hβ hμ).2

/-- The place of a point of a ribbon at one place. -/
theorem fst_of_mem_framedPoints {q D n : ℝ × ℝ × ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (h : z ∈ framedPoints A q D n) :
    z.1 = q := by
  obtain ⟨a, -, b, -, c, rfl⟩ := h
  rfl

/-- Pushing a coloured point forward. -/
theorem mem_framedPoints_push (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) {q D n : ℝ × ℝ × ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (h : z ∈ framedPoints A q D n) :
    (G z.1, fderiv ℝ G z.1 z.2.1, fderiv ℝ G z.1 z.2.2.1, z.2.2.2) ∈
      framedPoints A (G q) (fderiv ℝ G q D) (fderiv ℝ G q n) :=
  (map_framedPoints A G q D n).subset (mem_image_of_mem _ h)

/-! ### The domain -/

/-- A point of the chart with a small depth in the tube is in the domain. -/
theorem mem_pullDomain_of_depth {q : ℝ × ℝ × ℝ} (h : loopUndo ε q ∈ loopDomain ε)
    (hq : |(tubeUndo q).1| < 4 / 5) : q ∈ pullDomain ε :=
  ⟨h, (abs_spiralsUndo_fst_le _).trans_lt (max_lt hq (by norm_num))⟩

/-- A point near the arc is in the domain. -/
theorem mem_pullDomain_near (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {q : ℝ × ℝ × ℝ}
    (hu : q.1 ∈ Icc (-(17 * ε)) (π + 17 * ε)) (hab : |q.2.1| + |q.2.2| ≤ 2 * ε) :
    q ∈ pullDomain ε :=
  mem_pullDomain hε hε1 (loopUndo_mem_columnSlab hε hε1 hu hab) (.inl hab)

/-- The core about the upper arc, up to `80 ε` beyond its ends, is in the domain. -/
theorem core_mem_pullDomain (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u : ℝ}
    (hu : u ∈ Ioo (-(80 * ε)) (π + 80 * ε)) : ((u, 0, 0) : ℝ × ℝ × ℝ) ∈ pullDomain ε := by
  have hπ := pi_gt_three
  obtain ⟨u1, u2⟩ := hu
  have hd : |(tubeUndo (u, 0, 0)).1| < 4 / 5 := by simp [tubeUndo, planeSpin]
  refine mem_pullDomain_of_depth ?_ hd
  rcases le_or_gt u (-(ε / 4)) with h | h
  · have e : loopChart ε (0, π, u) = (u, 0, 0) := by
      rw [loopChart_lowerBottom hε hε1 ⟨by linarith, h⟩ (by simp; linarith)
        (by simp; positivity)]
      simp
    rw [← e, loopUndo_loopChart]
    exact ⟨by simp, ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  rcases le_or_gt (π + ε / 4) u with h' | h'
  · have e : loopChart ε (0, 0, π - u) = (u, 0, 0) := by
      rw [loopChart_upperBottom hε hε1 ⟨by linarith, by linarith⟩ (by simp; linarith)
        (by simp; positivity)]
      simp
    rw [← e, loopUndo_loopChart]
    exact ⟨by simp, ⟨by norm_num, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  exact (mem_pullDomain_near hε hε1 (q := (u, 0, 0)) ⟨by linarith, by linarith⟩
    (by simp; linarith)).1

/-- The axes of the two poles, on their sides away from the arc, are in the domain up to
`80 ε`. -/
theorem axis_mem_pullDomain (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {a : ℝ}
    (ha : a ∈ Ico 0 (80 * ε)) : ((0, a, 0) : ℝ × ℝ × ℝ) ∈ pullDomain ε ∧
      ((π, -a, 0) : ℝ × ℝ × ℝ) ∈ pullDomain ε := by
  have hπ := pi_gt_three
  obtain ⟨a0, a1⟩ := ha
  have hz : cubeDepth (a / ε) = 0 := cubeDepth_of_nonneg (div_nonneg a0 hε.le)
  have e : loopChart ε (0, π, a) = (0, a, 0) := by
    rw [loopChart_lowerPole hε hε1 (by simp [hz]; linarith) (by simp)]
    simp [hz]
  have e' : loopChart ε (0, 0, a) = (π, -a, 0) := by
    rw [loopChart_upperPole hε hε1 (by simp [hz]; linarith) (by simp)]
    simp [hz]
  constructor
  · refine mem_pullDomain_of_depth ?_ ?_
    · rw [← e, loopUndo_loopChart]
      exact ⟨by simp, ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · simp [tubeUndo, planeSpin, tubeTurn_of_ge (show 6 / 5 ≤ π by linarith)]
  · refine mem_pullDomain_of_depth ?_ ?_
    · rw [← e', loopUndo_loopChart]
      exact ⟨by simp, ⟨by norm_num, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · simp [tubeUndo, planeSpin, tubeTurn_of_le (show (0 : ℝ) ≤ 4 / 5 by norm_num)]

/-- The middle line of the picture is in the domain down to `-80 ε`. -/
theorem arcPlace_mem_pullDomain (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε)
    {x : ℝ} (hx : x ∈ Ioc (-(80 * ε)) ε) : arcPlace R x ∈ pullDomain ε := by
  obtain ⟨x1, x2⟩ := hx
  rcases le_or_gt (-ε) x with h | h
  · obtain ⟨u1, u2⟩ := arcPlace_fst_mem hR x
    exact mem_pullDomain_near hε hε1 ⟨by linarith, by linarith⟩
      (arcPlace_near hR hRε le_rfl ⟨h, x2⟩)
  · rw [(arcPlace_of_ge hR (by linarith)).1]
    simpa using (axis_mem_pullDomain hε hε1 (a := -x) ⟨by linarith, by linarith⟩).2

/-- Farther beyond the ends of the arc the core is outside the domain. -/
theorem core_notMem_pullDomain (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u : ℝ}
    (hu : u ≤ -(19 / 100) ∨ π + 19 / 100 ≤ u) : ((u, 0, 0) : ℝ × ℝ × ℝ) ∉ pullDomain ε := by
  rintro ⟨hd, -⟩
  have hπ := pi_gt_three
  obtain ⟨-, ⟨x1, x2⟩, hz⟩ := hd
  obtain ⟨l1, l2⟩ := loopChart_fst_mem hε hε1 (p := loopUndo ε (u, 0, 0))
    ⟨by linarith, by linarith⟩
  rw [loopChart_loopUndo] at l1 l2
  dsimp only at l1 l2
  obtain ⟨t, c, σ, φ, ht, hcase, hφ, hp⟩ : ∃ t c σ φ : ℝ, t ∈ Icc (-(3 / 5)) (-(19 / 100)) ∧
      (σ = -1 ∧ c = π ∨ σ = 1 ∧ c = 0) ∧ φ ∈ Icc 0 (π / 2) ∧
      spiralsUndo (tubeUndo (u, 0, 0)) = (t * sin φ, c + σ * (t * cos φ), 0) := by
    rcases hu with hu | hu
    · refine ⟨u, π, -1, spiralTurn (u ^ 2), ⟨l1, hu⟩, Or.inl ⟨rfl, rfl⟩,
        spiralTurn_angle_mem _, ?_⟩
      have e : spiral π (-1) (0, π - u, 0) =
          (u * sin (spiralTurn (u ^ 2)), π + -1 * (u * cos (spiralTurn (u ^ 2))), 0) := by
        simp [spiral, planeSpin]
        constructor <;> ring
      have e0 : tubeUndo (u, 0, 0) = (0, π - u, 0) := by simp [tubeUndo, planeSpin]
      rw [e0, spiralsUndo, Function.comp_apply, e, spiral_of_far]
      dsimp only
      nlinarith [mul_nonneg (neg_nonneg.2 (hu.trans (by norm_num) : u ≤ 0))
        (spiralTurn_mem (u ^ 2)).1, sq_nonneg (u * sin (spiralTurn (u ^ 2)))]
    · refine ⟨π - u, 0, 1, spiralTurn ((π - u) ^ 2), ⟨by linarith, by linarith⟩,
        Or.inr ⟨rfl, rfl⟩, spiralTurn_angle_mem _, ?_⟩
      have e0 : tubeUndo (u, 0, 0) = (0, π - u, 0) := by simp [tubeUndo, planeSpin]
      rw [e0, spiralsUndo, Function.comp_apply,
        spiral_of_far _ (c := π) (p := (0, π - u, 0)) (by nlinarith)]
      simp [spiral, planeSpin]
      constructor <;> ring
  obtain ⟨t1, t2⟩ := ht
  have hc0 : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], hφ.2⟩
  have hs0 : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2])
  -- the turns about the verticals
  set w := spiralsUndo (tubeUndo (u, 0, 0)) with hw
  obtain ⟨t1', ht1'⟩ : ∃ p, p = discTurn 0 (fun η => -poleTurn ε η) (poleRadius ε) w := ⟨_, rfl⟩
  obtain ⟨t2', ht2'⟩ : ∃ p, p = discTurn π (fun η => -poleTurn ε η) (poleRadius ε) t1' :=
    ⟨_, rfl⟩
  obtain ⟨t3', ht3'⟩ : ∃ p, p = discTurn (π / 2) (fun _ => -(π / 2)) (middleRadius ε) t2' :=
    ⟨_, rfl⟩
  have hρ : ∀ t, (4 * ε) ^ 2 ≤ t → poleRadius ε t = 0 := fun t ht =>
    poleRadius_of_ge hε (by nlinarith)
  obtain ⟨b1, c1⟩ := discTurn_near (R := 4 * ε) (by linarith) hρ (c := 0)
    (φ := fun η => -poleTurn ε η) w
  obtain ⟨b2, c2⟩ := discTurn_near (R := 4 * ε) (by linarith) hρ (c := π)
    (φ := fun η => -poleTurn ε η) t1'
  obtain ⟨b3, c3⟩ := discTurn_near (R := 4 * ε) (by linarith)
    (fun t ht => middleRadius_of_ge hε ht) (c := π / 2) (φ := fun _ => -(π / 2)) t2'
  rw [← ht1'] at b1 c1
  rw [← ht2'] at b2 c2
  rw [← ht3'] at b3 c3
  have h0 : w.2.2 = 0 := by rw [hp]
  have hz3 : |t3'.2.2| ≤ 4 * ε := c3.trans (max_le (c2.trans (max_le
    (c1.trans (max_le (by rw [h0, abs_zero]; linarith) le_rfl)) le_rfl)) le_rfl)
  have hη : t3'.1 = t * sin φ := by
    rw [ht3', ht2', ht1']
    show w.1 = _
    rw [hp]
  have ev : loopUndo ε (u, 0, 0) = bendUndo ε t3' := by
    simp only [loopUndo, turnsUndo, Function.comp_apply, ← hw, ← ht1', ← ht2', ← ht3']
  rw [ev] at x1 x2 hz
  simp only [bendUndo] at x1 x2 hz
  have hw1 : w.2.1 = c + σ * (t * cos φ) := by rw [hp]
  obtain ⟨b4, b5⟩ := abs_le.1 b1
  obtain ⟨b6, b7⟩ := abs_le.1 b2
  obtain ⟨b8, b9⟩ := abs_le.1 b3
  have hx : -(t * cos φ) ≤ 3 / 20 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have htc : 0 ≤ -(t * cos φ) := by nlinarith
  have hcut : bendCutoff t3'.2.1 = 1 := by
    refine bendCutoff_of_near ?_
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (abs_le.2 ⟨by linarith, by linarith⟩)
    · exact Or.inl (abs_le.2 ⟨by linarith, by linarith⟩)
  -- so the depth is below `-1 / 10`
  have hlow : t * sin φ < -(1 / 10) := by
    by_contra hn
    have h1 : -(t * sin φ) ≤ 1 / 10 := by linarith
    have h2 : 0 ≤ -(t * sin φ) := by nlinarith
    have h3 : (t * sin φ) ^ 2 + (t * cos φ) ^ 2 = t ^ 2 := by
      linear_combination t ^ 2 * sin_sq_add_cos_sq φ
    nlinarith [mul_le_mul h1 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 10),
      mul_le_mul hx hx htc (by norm_num : (0 : ℝ) ≤ 3 / 20)]
  rw [hη, hcut, (cubeWeights_of_low ((div_le_iff₀ hε).2 (by linarith : t * sin φ ≤
    -(1 / 8) * ε))).2, mul_one, mul_one] at hz
  obtain ⟨z1, -⟩ := abs_lt.1 hz
  obtain ⟨-, z4⟩ := abs_le.1 hz3
  linarith

/-! ### The feet -/

/-- **The foot of the line of `V'`**: below the arc the pull of the core is vertical. -/
theorem lowerCore_foot (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) {u : ℝ}
    (hu : u ∈ Icc (-(19 / 100)) (-ε)) :
    risingPull ε R (u, 0, 0) = (1 / 2, 3 / 4, columnLevel ε u) ∧
      ∃ k > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ e : ℝ,
        fderiv ℝ (risingPull ε R) (u, 0, 0) (1, 0, 0) = k • (0, 0, 1) ∧
          fderiv ℝ (risingPull ε R) (u, 0, 0) (0, 0, -1) = κ • (1, 0, 0) + e • (0, 0, 1) := by
  obtain ⟨u1, u2⟩ := hu
  obtain ⟨n1, n2⟩ := fderiv_risingPull_coreBottom (R := R) hε hε1 (Or.inl ⟨u1, u2⟩)
  refine ⟨(corePulled_bottom hε hε1 hR).1 u ⟨by linarith, by linarith⟩, 1 / (50 * ε),
    by positivity, 5 / 12, by norm_num,
    (fderiv ℝ (risingPull ε R) (u, 0, 0) (0, 0, -1)).2.2, ?_, ?_⟩
  · rw [fderiv_risingPull_axisVector hε hε1 ⟨by linarith, by linarith [pi_gt_three]⟩,
      (deriv_corePulled_bottom hε hε1 hR).1 ⟨by linarith, by linarith⟩]
    simp
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [n1, n2]

/-- **The foot of the line of `V`.** -/
theorem upperCore_foot (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) {u : ℝ}
    (hu : u ∈ Icc (π + ε) (π + 19 / 100)) :
    risingPull ε R (u, 0, 0) = (1 / 2, 1 / 4, columnLevel ε (π - u)) ∧
      ∃ k > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ e : ℝ,
        fderiv ℝ (risingPull ε R) (u, 0, 0) (-1, 0, 0) = k • (0, 0, 1) ∧
          fderiv ℝ (risingPull ε R) (u, 0, 0) (0, 0, -1) = κ • (1, 0, 0) + e • (0, 0, 1) := by
  obtain ⟨u1, u2⟩ := hu
  obtain ⟨n1, n2⟩ := fderiv_risingPull_coreBottom (R := R) hε hε1 (Or.inr ⟨u1, u2⟩)
  refine ⟨(corePulled_bottom hε hε1 hR).2 u ⟨by linarith, by linarith⟩, 1 / (50 * ε),
    by positivity, 5 / 12, by norm_num,
    (fderiv ℝ (risingPull ε R) (u, 0, 0) (0, 0, -1)).2.2, ?_, ?_⟩
  · rw [show ((-1, 0, 0) : ℝ × ℝ × ℝ) = -(1, 0, 0) by simp, map_neg,
      fderiv_risingPull_axisVector hε hε1 ⟨by linarith [pi_gt_three], by linarith⟩,
      (deriv_corePulled_bottom hε hε1 hR).2 ⟨by linarith, by linarith⟩]
    simp [neg_div]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [n1, n2]

/-- **The foot of the exit**: along the axis of the lower pole the pull is vertical. -/
theorem lowerAxis_foot (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 32)
    {a : ℝ} (ha : 0 < a) (hd : ((0, a, 0) : ℝ × ℝ × ℝ) ∈ pullDomain ε) :
    risingPull ε R (0, a, 0) = (1 / 2, 3 / 4, columnLevel ε (a + shearWeight ε R (0, π, a))) ∧
      ∃ k > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ e : ℝ,
        fderiv ℝ (risingPull ε R) (0, a, 0) (0, 1, 0) = k • (0, 0, 1) ∧
          fderiv ℝ (risingPull ε R) (0, a, 0) (1, 0, 0) = κ • (1, 0, 0) + e • (0, 0, 1) := by
  have hval : ∀ t, -(ε / 4) ≤ t → risingPull ε R (0, t, 0) =
      (1 / 2, 3 / 4, columnLevel ε (t + shearWeight ε R (0, π, t))) := fun t ht => by
    rw [risingPull_lowerSlice hε hε1 ht (by norm_num), add_zero, columnAcross_pi]
  refine ⟨hval a (by linarith), ?_⟩
  have hG := (risingPull_spec hε hε1 hR hRε hd).1.hasFDerivAt
  obtain ⟨d, hd0, hL⟩ := exists_hasDerivAt_sliceLevel hε hR hRε π a
  have hW : 0 ≤ shearWeight ε R (0, π, a) := by
    rw [shearWeight_lowerPole hε (by norm_num)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (smoothTransition.nonneg _)
      (smoothTransition.nonneg _)) (mul_nonneg (smoothTransition.nonneg _)
        (smoothTransition.nonneg _))) (by positivity)
  obtain ⟨n1, n2⟩ := fderiv_risingPull_lowerSlice (R := R) hε hε1 (a := a) (b := 0) (by norm_num)
    (by rw [add_zero]; linarith)
  refine ⟨d, hd0, 5 / 12, by norm_num,
    (fderiv ℝ (risingPull ε R) (0, a, 0) (1, 0, 0)).2.2, ?_, ?_⟩
  · have hc : HasDerivAt (fun t : ℝ => ((0, t, 0) : ℝ × ℝ × ℝ)) (0, 1, 0) a :=
      (hasDerivAt_const _ (0 : ℝ)).prodMk ((hasDerivAt_id' a).prodMk (hasDerivAt_const _ (0 : ℝ)))
    refine (hG.comp_hasDerivAt a hc).unique ?_
    refine (((hasDerivAt_const a (1 / 2 : ℝ)).prodMk ((hasDerivAt_const a (3 / 4 : ℝ)).prodMk
      hL)).congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [Ioi_mem_nhds (show -(ε / 4) < a by linarith)] with t ht
    exact hval t (le_of_lt ht)
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [n1, n2]

/-- **The foot of the middle leg.** -/
theorem upperAxis_foot (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 32)
    {x c : ℝ} (hx : x < 0) (hc : c < 0) (hd : ((π, x, 0) : ℝ × ℝ × ℝ) ∈ pullDomain ε) :
    risingPull ε R (π, x, 0) = (1 / 2, 1 / 4, columnLevel ε (-x + shearWeight ε R (0, 0, -x))) ∧
      ∃ k > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ e : ℝ,
        fderiv ℝ (risingPull ε R) (π, x, 0) (0, -1, 0) = k • (0, 0, 1) ∧
          fderiv ℝ (risingPull ε R) (π, x, 0) (c, 0, 0) = κ • (1, 0, 0) + e • (0, 0, 1) := by
  have hval : ∀ t, t ≤ 0 → risingPull ε R (π, t, 0) =
      (1 / 2, 1 / 4, columnLevel ε (-t + shearWeight ε R (0, 0, -t))) := fun t ht => by
    rw [risingPull_upperSlice hε hε1 hR hRε ht (by norm_num), columnAcross_zero]
  refine ⟨hval x hx.le, ?_⟩
  have hG := (risingPull_spec hε hε1 hR hRε hd).1.hasFDerivAt
  obtain ⟨d, hd0, hL⟩ := exists_hasDerivAt_sliceLevel hε hR hRε 0 (-x)
  have hW : 0 ≤ shearWeight ε R (0, 0, -x) := shearWeight_upperPole hε hR hRε _ (by norm_num)
  obtain ⟨n1, n2⟩ := fderiv_risingPull_upperSlice (R := R) hε hε1 (a := x) (b := 0) (by norm_num)
    (by linarith)
  have e : ((c, 0, 0) : ℝ × ℝ × ℝ) = (-c) • (-1, 0, 0) := by simp
  refine ⟨d, hd0, -c * (5 / 12), mul_pos (neg_pos.2 hc) (by norm_num),
    -c * (fderiv ℝ (risingPull ε R) (π, x, 0) (-1, 0, 0)).2.2, ?_, ?_⟩
  · have hc : HasDerivAt (fun t : ℝ => ((π, -t, 0) : ℝ × ℝ × ℝ)) (0, -1, 0) (-x) :=
      (hasDerivAt_const _ π).prodMk ((hasDerivAt_neg _).prodMk (hasDerivAt_const _ (0 : ℝ)))
    refine (hG.comp_hasDerivAt_of_eq (-x) hc (by simp)).unique ?_
    refine (((hasDerivAt_const (-x) (1 / 2 : ℝ)).prodMk ((hasDerivAt_const (-x) (1 / 4 : ℝ)).prodMk
      hL)).congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < -x by linarith)] with t ht
    simp only [Function.comp_apply]
    rw [hval (-t) (neg_nonpos.2 (le_of_lt ht)), neg_neg]
  · rw [e, map_smul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [n1, n2]

/-! ### The times -/

/-- The angle along the line of `V'` runs from below the lower pole to the coupon. -/
theorem coreTime_spec (hε : 0 < ε) :
    Icc (-(25 * ε)) (π + 12 * ε) ⊆ coreTime ε '' Icc 0 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, coreTime ε s ∈ Icc (-(25 * ε)) (π + 12 * ε) ∧
        ∃ d > 0, HasDerivAt (coreTime ε) d s) ∧
      (ε ≤ 1 / 1000 → ∀ s ∈ Icc (0 : ℝ) ε, coreTime ε s ≤ -(20 * ε)) := by
  obtain ⟨h0, h1, -⟩ := coreTime_values (ε := ε)
  refine ⟨?_, fun s hs => ⟨coreTime_mem hε hs, deriv (coreTime ε) s, deriv_coreTime_pos hε hs,
    (hasDerivAt_coreTime hs).differentiableAt.hasDerivAt⟩,
    fun hε1 s hs => (coreTime_le_of_le hε hε1 hs).trans (by linarith)⟩
  rw [← h0, ← h1]
  exact intermediate_value_Icc zero_le_one
    fun _ hs => (hasDerivAt_coreTime hs).continuousAt.continuousWithinAt

/-- The angle along the line of `V` runs down to the coupon. -/
theorem lineTime_spec (hε : 0 < ε) :
    Icc (π + 16 * ε) (π + 25 * ε) ⊆ lineTime ε '' Icc 0 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, lineTime ε s ∈ Icc (π + 16 * ε) (π + 25 * ε) ∧
        HasDerivAt (lineTime ε) (-(9 * ε)) s := by
  have hev : ∀ s ∈ Icc (-(1 / 100) : ℝ) (101 / 100),
      lineTime ε s = π + 25 * ε - 9 * ε * s := fun s hs => by
    rw [lineTime, stepClamp_of_mem hs]
  refine ⟨fun u hu => ?_, fun s hs => ⟨?_, ?_⟩⟩
  · obtain ⟨t, ht, ht'⟩ : ∃ t ∈ Icc (0 : ℝ) 1, 9 * ε * t = π + 25 * ε - u :=
      ⟨(π + 25 * ε - u) / (9 * ε), ⟨div_nonneg (by linarith [hu.2]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hu.1])⟩, by field_simp⟩
    exact ⟨t, ht, by rw [hev t ⟨by linarith [ht.1], by linarith [ht.2]⟩]; linarith⟩
  · rw [hev s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    constructor <;> nlinarith [hs.1, hs.2]
  · refine (((hasDerivAt_id' s).const_mul (9 * ε)).const_sub (π + 25 * ε)).congr_of_eventuallyEq ?_
      |>.congr_deriv (by ring)
    filter_upwards [Icc_mem_nhds (show -(1 / 100 : ℝ) < s by linarith [hs.1])
      (show s < 101 / 100 by linarith [hs.2])] with t ht using hev t ht

/-- The abscissa along the middle leg falls from the lower vertex to the top. -/
theorem middleTime_spec (hR : 0 < R) (hRl : 32 * R ≤ l) (hlε : l ≤ ε / 64) :
    Icc (-(25 * ε)) (l * (2 - apexHeight 0)) ⊆ middleTime ε R l '' Icc 0 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, middleTime ε R l s ∈ Icc (-(25 * ε)) (l * (2 - apexHeight 0)) ∧
        ∃ d < 0, HasDerivAt (middleTime ε R l) d s) ∧
      ∀ s ∈ Icc (9 / 10 : ℝ) 1, middleTime ε R l s ≤ -(4 / 5 * R) := by
  have hK1' : -(25 * ε) - R * middleProfile 1 ≤ 0 := by
    rw [middleProfile_of_ge (by norm_num)]
    linarith
  have hd : ∀ s, ∃ d < 0, HasDerivAt (middleTime ε R l) d s := fun s => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_middleTime hR hRl hlε s
    exact ⟨d, by linarith, h⟩
  have hanti := (strictAnti_middleTime hR hRl hlε (ε := ε)).antitone
  obtain ⟨h0, h1⟩ := middleTime_ends (ε := ε) (R := R) (l := l)
  refine ⟨?_, fun s hs => ⟨⟨h1 ▸ hanti hs.2, h0 ▸ hanti hs.1⟩, hd s⟩, fun s hs => ?_⟩
  · rw [← h0, ← h1]
    exact intermediate_value_Icc' zero_le_one contDiff_middleTime.continuous.continuousOn
  · rw [middleTime, RibbonGraphB.smoothStep_of_ge (show (0 : ℝ) < 17 / 100 by norm_num)
        (by linarith [hs.1]), middleProfile_of_ge (s := s) (by linarith [hs.1])]
    have := mul_nonpos_of_nonpos_of_nonneg hK1' (RibbonGraphB.smoothStep_nonneg (7 / 10) 1 s)
    nlinarith [mul_le_mul_of_nonneg_left hs.1 hR.le]

/-! ### The ribbons of the drawing -/

/-- **A segment of the loop in the drawing.** -/
theorem ringPulled_segment (X : C) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRl : 32 * R ≤ l) (hlε : l ≤ ε / 64) (σ : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let q := windowPlace false l 3 (loop (segTime true σ t))
    let D := loopVel (segTime true σ t) 1 •
      deriv (fun t => windowPlace false l 3 (loop t)) (segTime true σ t)
    framedPoints X (ringPulled ε R l (![4, 7, 5, 2] σ) t)
        (deriv (ringPulled ε R l (![4, 7, 5, 2] σ)) t)
        (ringPulledFraming ε R l (![4, 7, 5, 2] σ) t) =
      framedPoints X (risingPull ε R q) (fderiv ℝ (risingPull ε R) q D)
        (fderiv ℝ (risingPull ε R) q (windowFraming false)) := by
  intro q D
  have hl : 0 < l := lt_of_lt_of_le (by linarith) hRl
  set T := segTime true σ t with hT
  have hv := CapPiece.segDir_mul_loopVel_pos σ ht
  have hL := CapPiece.segLength_pos true σ
  rw [← hT] at hv
  have hv0 : loopVel T 1 ≠ 0 := fun e => by rw [e, mul_zero] at hv; exact lt_irrefl _ hv
  have hκ : 0 < segDir σ * segLength true σ / loopVel T 1 := by
    rw [show segDir σ * segLength true σ / loopVel T 1 =
      segDir σ * loopVel T 1 * segLength true σ / loopVel T 1 ^ 2 by field_simp]
    exact div_pos (mul_pos hv hL) (sq_pos_of_ne_zero hv0)
  have hs : HasDerivAt (segTime true σ) (segDir σ * segLength true σ) t :=
    (((hasDerivAt_id' t).const_mul (segDir σ * segLength true σ)).const_add
      (CapPiece.segStart true σ)).congr_deriv (mul_one _)
  have hc : HasDerivAt (fun t => windowPlace false l 3 (loop (segTime true σ t)))
      ((segDir σ * segLength true σ / loopVel T 1) • D) t := by
    rw [show D = loopVel T 1 • deriv (fun t => windowPlace false l 3 (loop t)) T from rfl,
      smul_smul, div_mul_cancel₀ _ hv0]
    exact ((hasDerivAt_windowPlace false l 3
      (CapPiece.hasDerivAt_loop T)).differentiableAt.hasDerivAt).scomp t hs
  have hdom : q ∈ pullDomain ε := mem_pullDomain_near hε hε1
    (by simp [q, windowPlace, capAngle]; constructor <;> linarith [pi_pos])
    (windowPlace_near hl hlε false hl le_rfl ⟨by norm_num, le_rfl⟩ (CapPiece.loop_mem_box T))
  have key := framedPoints_pulled (A := X) (β := 0) (n := windowFraming false)
    (c := fun t => windowPlace false l 3 (loop (segTime true σ t)))
    ((risingPull_spec hε hε1 hR (by linarith) hdom).1) hc hκ one_pos ⟨le_rfl, zero_le_one⟩
    (fun h => absurd rfl h)
  rw [one_smul] at key
  fin_cases σ <;> exact key

/-- **The middle leg in the drawing.** -/
theorem ringPulled_middle (X : C) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRl : 32 * R ≤ l) (hlε : l ≤ ε / 64) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let x := middleTime ε R l t
    framedPoints X (ringPulled ε R l 3 t) (deriv (ringPulled ε R l 3) t)
        (ringPulledFraming ε R l 3 t) =
      framedPoints X (risingPull ε R (arcPlace R x))
        (fderiv ℝ (risingPull ε R) (arcPlace R x) (-deriv (arcPlace R) x))
        (fderiv ℝ (risingPull ε R) (arcPlace R x) (arcFraming R x)) := by
  intro x
  obtain ⟨⟨x1, x2⟩, d, hd0, hd⟩ := (middleTime_spec (ε := ε) hR hRl hlε).2.1 t ht
  have hl : 0 < l := lt_of_lt_of_le (by linarith) hRl
  have hdom : arcPlace R x ∈ pullDomain ε := arcPlace_mem_pullDomain hε hε1 hR (by linarith)
    ⟨by linarith, x2.trans (by simp [CapPiece.apexHeight]; linarith)⟩
  have hc : HasDerivAt (fun t => arcPlace R (middleTime ε R l t))
      ((-d) • -deriv (arcPlace R) x) t := by
    rw [neg_smul, smul_neg, neg_neg]
    exact (((contDiff_arcPlace hR).differentiable (by simp) _).hasDerivAt).scomp t hd
  have key := framedPoints_pulled (A := X) (n := arcFraming R x)
    (β := RibbonGraphB.smoothStep (9 / 10) (19 / 20) t)
    (c := fun t => arcPlace R (middleTime ε R l t))
    ((risingPull_spec hε hε1 hR (by linarith) hdom).1) hc (neg_pos.2 hd0) one_pos
    ⟨RibbonGraphB.smoothStep_nonneg _ _ _, RibbonGraphB.smoothStep_le_one _ _ _⟩ ?_
  · rw [one_smul] at key
    exact key
  · intro hβ
    have ht9 : 9 / 10 ≤ t := le_of_not_gt fun h =>
      hβ (RibbonGraphB.smoothStep_of_le (by norm_num) h.le)
    have hx9 : x ≤ -(4 / 5 * R) := (middleTime_spec (ε := ε) hR hRl hlε).2.2 t ⟨ht9, ht.2⟩
    have hx0 : x < 0 := by linarith
    obtain ⟨e1, e2⟩ := arcPlace_of_ge hR hx9
    show ∃ k > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ e : ℝ,
      fderiv ℝ (risingPull ε R) (arcPlace R x) _ = _ ∧ _
    rw [e2, (deriv_arcPlace_outside hR).2 hx9, e1]
    simpa using (upperAxis_foot hε hε1 hR (by linarith) hx0 (one_div_neg.2 hx0) (e1 ▸ hdom)).2

/-- The abscissa along the exit. -/
theorem exitTime_spec (hl : 0 < l) (hlε : l ≤ ε / 64) :
    Icc (l * (2 + apexHeight 1)) (25 * ε) ⊆ (fun t => l * (exitTime ε l t - 3)) '' Icc 0 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        l * (exitTime ε l t - 3) ∈ Icc (l * (2 + apexHeight 1)) (25 * ε) ∧
          ∃ d > 0, HasDerivAt (fun t => l * (exitTime ε l t - 3)) d t := by
  have hle : l * (25 * ε / l - 2 - apexHeight 1) = 25 * ε - l * (2 + apexHeight 1) := by
    field_simp
    ring
  have he0 : 0 < l * (25 * ε / l - 2 - apexHeight 1) := by
    rw [hle]
    simp [CapPiece.apexHeight]
    linarith
  set K := l * (25 * ε / l - 2 - apexHeight 1) with hK
  have ha : ∀ t, l * (exitTime ε l t - 3) = l * (2 + apexHeight 1) + K * t := fun t => by
    rw [exitTime, hK]; ring
  refine ⟨fun a ha' => ⟨(a - l * (2 + apexHeight 1)) / K,
    ⟨div_nonneg (sub_nonneg.2 ha'.1) he0.le, (div_le_one he0).2 (by linarith [ha'.2])⟩, ?_⟩,
    fun t ht => ⟨?_, K, he0, ?_⟩⟩
  · simp only [ha]
    rw [mul_div_cancel₀ _ he0.ne']
    ring
  · rw [ha]
    have := mul_le_mul_of_nonneg_left ht.2 he0.le
    have := mul_nonneg he0.le ht.1
    exact ⟨by linarith, by linarith⟩
  · rw [funext ha]
    exact (((hasDerivAt_id' t).const_mul K).const_add _).congr_deriv (mul_one _)

/-- **The exit in the drawing.** -/
theorem ringPulled_exit (X : C) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRl : 32 * R ≤ l) (hlε : l ≤ ε / 64) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let a := l * (exitTime ε l t - 3)
    framedPoints X (ringPulled ε R l 6 t) (deriv (ringPulled ε R l 6) t)
        (ringPulledFraming ε R l 6 t) =
      framedPoints X (risingPull ε R (0, a, 0)) (fderiv ℝ (risingPull ε R) (0, a, 0) (0, 1, 0))
        (fderiv ℝ (risingPull ε R) (0, a, 0) (1, 0, 0)) := by
  intro a
  have hl : 0 < l := lt_of_lt_of_le (by linarith) hRl
  obtain ⟨⟨a1, a2⟩, d, hd0, hd⟩ := (exitTime_spec hl hlε).2 t ht
  have hpos : 0 < a := lt_of_lt_of_le (mul_pos hl (by simp [CapPiece.apexHeight]; norm_num)) a1
  have hdom : ((0, a, 0) : ℝ × ℝ × ℝ) ∈ pullDomain ε :=
    (axis_mem_pullDomain hε hε1 ⟨hpos.le, by linarith⟩).1
  have hwl : ∀ t, windowPlace false l 3 !₂[0, exitTime ε l t] =
      (0, l * (exitTime ε l t - 3), 0) := fun t => by
    rw [(windowPlace_line false l 3 _).1]
    simp [capAngle, side]
  have hwf : windowFraming false = (1, 0, 0) := by simp [windowFraming, side]
  have hc : HasDerivAt (fun t => windowPlace false l 3 !₂[0, exitTime ε l t])
      (d • (0, 1, 0) : ℝ × ℝ × ℝ) t := by
    rw [funext hwl]
    exact ((hasDerivAt_const t (0 : ℝ)).prodMk (hd.prodMk (hasDerivAt_const t (0 : ℝ)))).congr_deriv
      (by simp)
  have key := framedPoints_pulled (A := X) (n := windowFraming false) (β := 1)
    (c := fun t => windowPlace false l 3 !₂[0, exitTime ε l t]) (D := (0, 1, 0))
    ((risingPull_spec hε hε1 hR (by linarith)
      (show windowPlace false l 3 !₂[0, exitTime ε l t] ∈ _ from (hwl t).symm ▸ hdom)).1)
    hc hd0 one_pos ⟨zero_le_one, le_rfl⟩ (fun _ => by
      show ∃ k > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ e : ℝ,
        fderiv ℝ (risingPull ε R) (windowPlace false l 3 !₂[0, exitTime ε l t]) _ = _ ∧ _
      rw [hwl, hwf]
      exact (lowerAxis_foot hε hε1 hR (by linarith) hpos hdom).2)
  rw [one_smul] at key
  refine Eq.trans key ?_
  rw [hwl, hwf]

/-- **The line of `V'` in the drawing.** -/
theorem ringPulled_core (X : C) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRε : R ≤ ε / 32) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let q : ℝ × ℝ × ℝ := (coreTime ε t, 0, 0)
    framedPoints X (ringPulled ε R l 1 t) (deriv (ringPulled ε R l 1) t)
        (ringPulledFraming ε R l 1 t) =
      framedPoints X (risingPull ε R q) (fderiv ℝ (risingPull ε R) q (1, 0, 0))
        (fderiv ℝ (risingPull ε R) q (0, 0, -1)) := by
  intro q
  obtain ⟨⟨u1, u2⟩, d, hd0, hd⟩ := (coreTime_spec hε).2.1 t ht
  have hdom := core_mem_pullDomain hε hε1 (u := coreTime ε t) ⟨by linarith, by linarith⟩
  have hc : HasDerivAt (fun t => ((coreTime ε t, 0, 0) : ℝ × ℝ × ℝ))
      (d • (1, 0, 0) : ℝ × ℝ × ℝ) t :=
    (hd.prodMk (hasDerivAt_const t ((0 : ℝ), (0 : ℝ)))).congr_deriv (by simp [Prod.ext_iff])
  have key := framedPoints_pulled (A := X) (n := (0, 0, -1))
    (β := 1 - RibbonGraphB.smoothStep (ε / 2) ε t)
    (c := fun t => ((coreTime ε t, 0, 0) : ℝ × ℝ × ℝ))
    ((risingPull_spec hε hε1 hR hRε hdom).1) hc hd0 one_pos
    ⟨sub_nonneg.2 (RibbonGraphB.smoothStep_le_one _ _ _),
      sub_le_self _ (RibbonGraphB.smoothStep_nonneg _ _ _)⟩
    (fun hβ => by
      have ht' : t ≤ ε := le_of_not_gt fun h =>
        hβ (by rw [RibbonGraphB.smoothStep_of_ge (by linarith) h.le, sub_self])
      have := (coreTime_spec hε).2.2 hε1 t ⟨ht.1, ht'⟩
      exact (lowerCore_foot hε hε1 hR ⟨by linarith, by linarith⟩).2)
  rw [one_smul] at key
  exact key

/-- **The line of `V` in the drawing.** -/
theorem ringPulled_line (X : C) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRε : R ≤ ε / 32) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let q : ℝ × ℝ × ℝ := (lineTime ε t, 0, 0)
    framedPoints X (ringPulled ε R l 0 t) (deriv (ringPulled ε R l 0) t)
        (ringPulledFraming ε R l 0 t) =
      framedPoints X (risingPull ε R q) (fderiv ℝ (risingPull ε R) q (-1, 0, 0))
        (fderiv ℝ (risingPull ε R) q (0, 0, -1)) := by
  intro q
  obtain ⟨⟨u1, u2⟩, hd⟩ := (lineTime_spec hε).2 t ht
  have hdom := core_mem_pullDomain hε hε1 (u := lineTime ε t)
    ⟨by linarith [pi_gt_three], by linarith⟩
  have hc : HasDerivAt (fun t => ((lineTime ε t, 0, 0) : ℝ × ℝ × ℝ))
      ((9 * ε) • (-1, 0, 0) : ℝ × ℝ × ℝ) t :=
    (hd.prodMk (hasDerivAt_const t ((0 : ℝ), (0 : ℝ)))).congr_deriv (by simp [Prod.ext_iff])
  have key := framedPoints_pulled (A := X) (n := (0, 0, -1)) (β := 1)
    (c := fun t => ((lineTime ε t, 0, 0) : ℝ × ℝ × ℝ))
    ((risingPull_spec hε hε1 hR hRε hdom).1) hc (by linarith) one_pos ⟨zero_le_one, le_rfl⟩
    (fun _ => (upperCore_foot hε hε1 hR ⟨by linarith, by linarith⟩).2)
  rw [one_smul] at key
  exact key

/-! ### The straight ribbons beyond the cube -/

/-- The levels of the bottom and of the top of the cube. -/
theorem columnLevel_bounds (hε : 0 < ε) {z : ℝ} :
    (z ≤ -(25 * ε) → columnLevel ε z ≤ 0) ∧ (25 * ε ≤ z → 1 ≤ columnLevel ε z) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : z / (50 * ε) ≤ -(1 / 2) := (div_le_iff₀ (by linarith)).2 (by linarith)
    rw [columnLevel]
    linarith
  · have : 1 / 2 ≤ z / (50 * ε) := (le_div_iff₀ (by linarith)).2 (by linarith)
    rw [columnLevel]
    linarith

/-- **The four feet are straight ribbons** beyond the radius `20 ε`. -/
theorem push_feet (X : C) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 32)
    {a : ℝ} (ha : a ∈ Ico (20 * ε) (80 * ε)) :
    (∀ q : ℝ × ℝ × ℝ, q = (-a, 0, 0) → framedPoints X (risingPull ε R q)
        (fderiv ℝ (risingPull ε R) q (1, 0, 0)) (fderiv ℝ (risingPull ε R) q (0, 0, -1)) =
      framedPoints X (1 / 2, 3 / 4, columnLevel ε (-a)) (0, 0, 1) (1, 0, 0)) ∧
    (∀ q : ℝ × ℝ × ℝ, q = (π + a, 0, 0) → framedPoints X (risingPull ε R q)
        (fderiv ℝ (risingPull ε R) q (-1, 0, 0)) (fderiv ℝ (risingPull ε R) q (0, 0, -1)) =
      framedPoints X (1 / 2, 1 / 4, columnLevel ε (-a)) (0, 0, 1) (1, 0, 0)) ∧
    (∀ q : ℝ × ℝ × ℝ, q = (0, a, 0) → framedPoints X (risingPull ε R q)
        (fderiv ℝ (risingPull ε R) q (0, 1, 0)) (fderiv ℝ (risingPull ε R) q (1, 0, 0)) =
      framedPoints X (1 / 2, 3 / 4, columnLevel ε a) (0, 0, 1) (1, 0, 0)) ∧
    ∀ q : ℝ × ℝ × ℝ, q = arcPlace R (-a) → framedPoints X (risingPull ε R q)
        (fderiv ℝ (risingPull ε R) q (-deriv (arcPlace R) (-a)))
        (fderiv ℝ (risingPull ε R) q (arcFraming R (-a))) =
      framedPoints X (1 / 2, 1 / 4, columnLevel ε a) (0, 0, 1) (1, 0, 0) := by
  obtain ⟨a1, a2⟩ := ha
  have hπ := pi_gt_three
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hW : ∀ {x : ℝ}, shearWeight ε R (0, x, a) = 0 := fun {x} =>
    shearWeight_eq_zero hε (Or.inr (Or.inr (show 20 * ε ≤ |a| from a1.trans (le_abs_self a))))
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro _ rfl
  · obtain ⟨e, hf⟩ := lowerCore_foot hε hε1 hR (u := -a) ⟨by linarith, by linarith⟩
    rw [← e]
    exact (framedPoints_foot _ hf h01 one_pos).1
  · obtain ⟨e, hf⟩ := upperCore_foot hε hε1 hR (u := π + a) ⟨by linarith, by linarith⟩
    rw [sub_add_cancel_left] at e
    rw [← e]
    exact (framedPoints_foot _ hf h01 one_pos).1
  · obtain ⟨e, hf⟩ := lowerAxis_foot hε hε1 hR hRε (a := a) (by linarith)
      (axis_mem_pullDomain hε hε1 ⟨by linarith, a2⟩).1
    rw [hW, add_zero] at e
    rw [← e]
    exact (framedPoints_foot _ hf h01 one_pos).1
  · have hx : -a ≤ -(4 / 5 * R) := by linarith
    obtain ⟨e1, e2⟩ := arcPlace_of_ge hR hx
    obtain ⟨e, hf⟩ := upperAxis_foot hε hε1 hR hRε (x := -a) (c := 1 / -a) (by linarith)
      (one_div_neg.2 (by linarith)) (axis_mem_pullDomain hε hε1 ⟨by linarith, a2⟩).2
    rw [neg_neg, hW, add_zero] at e
    rw [e1, e2, (deriv_arcPlace_outside hR).2 hx, ← e]
    simpa using (framedPoints_foot _ hf h01 one_pos).1

/-! ### The pieces of the picture -/

section Picture

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [FrobeniusObj A]
  {V V' : C} {ρ w s : ℝ}

/-- **The picture place by place**: the loop, the middle line, the exit and the two pieces of the
core. -/
theorem ringPicture_fst (h : V ⟶ (V'ᘁ : C)) (hl : 0 < l) (hR : 0 < R) (hRρ : R ≤ ρ)
    (hρl : ρ ≤ l) (top bot : ℝ) :
    (ringPicture A h l R ρ s w top bot).1 =
      (⋃ t ∈ {t | loop t ∉ ⋃ i, apexInside i}, framedPoints A (windowPlace false l 3 (loop t))
          (loopVel t 1 • deriv (fun t => windowPlace false l 3 (loop t)) t)
          (windowFraming false)) ∪
        (⋃ x ∈ Iic (l * (2 - apexHeight 0)),
          framedPoints A (arcPlace R x) (-deriv (arcPlace R) x) (arcFraming R x)) ∪
        (⋃ a ∈ Ici (l * (2 + apexHeight 1)), framedPoints A (0, a, 0) (0, 1, 0) (1, 0, 0)) ∪
        (⋃ u ∈ Icc (-(π / 2) + π * s / 2) top, framedPoints V' (u, 0, 0) (1, 0, 0) (0, 0, -1)) ∪
        ⋃ u ∈ Icc bot (3 * π / 2 - π * s / 2),
          framedPoints V (u, 0, 0) (-1, 0, 0) (0, 0, -1) := by
  have h45 : 4 / 5 * R ≤ ρ := by linarith
  have hρ : 0 < ρ := hR.trans_le hRρ
  have hwf : windowFraming false = (1, 0, 0) ∧ windowFraming true = (-1, 0, 0) := by
    simp [windowFraming, side]
  -- the lower vertical
  have hA : ∀ t, ρ ≤ l * (3 - t) →
      framedPoints A (windowPlace false l 3 !₂[0, t])
          ((1 : ℝ) • deriv (fun t => windowPlace false l 3 !₂[0, t]) t) (windowFraming false) =
        framedPoints A (arcPlace R (l * (3 - t))) (-deriv (arcPlace R) (l * (3 - t)))
          (arcFraming R (l * (3 - t))) := fun t ht => by
    obtain ⟨e1, e2⟩ := windowPlace_line false l 3 t
    obtain ⟨e3, e4⟩ := arcPlace_of_le hR (h45.trans ht)
    rw [e1, e2, e3, e4, (deriv_arcPlace_outside hR).1 (h45.trans ht), hwf.1, one_smul]
    refine Eq.trans ?_ ((framedPoints_smul A (0, -(l * (3 - t)), 0) ((0, 1, 0) : ℝ × ℝ × ℝ)
      (1, 0, 0) hl one_pos).trans ((framedPoints_smul A _ _ _ one_pos
        (one_div_pos.2 (hρ.trans_le ht))).symm.trans ?_))
    · simp [capAngle, side]
      ring_nf
    · simp
  -- the upper vertical
  have hB : ∀ t, ρ ≤ t →
      framedPoints A (windowPlace true 1 0 !₂[0, t])
          ((1 : ℝ) • deriv (fun t => windowPlace true 1 0 !₂[0, t]) t) (windowFraming true) =
        framedPoints A (arcPlace R (-t)) (-deriv (arcPlace R) (-t)) (arcFraming R (-t)) :=
    fun t ht => by
    obtain ⟨e1, e2⟩ := windowPlace_line true 1 0 t
    obtain ⟨e3, e4⟩ := arcPlace_of_ge hR (neg_le_neg (h45.trans ht))
    rw [e1, e2, e3, e4, (deriv_arcPlace_outside hR).2 (neg_le_neg (h45.trans ht)), hwf.2, one_smul]
    refine Eq.trans ?_ ((framedPoints_smul A (π, -t, 0) ((0, -1, 0) : ℝ × ℝ × ℝ)
      (-1, 0, 0) one_pos one_pos).trans ((framedPoints_smul A _ _ _ one_pos
        (one_div_pos.2 (hρ.trans_le ht))).symm.trans ?_))
    · simp [capAngle, side]
    · simp
  -- the exit
  have hE : ∀ t, framedPoints A (windowPlace false l 3 !₂[0, t])
      ((1 : ℝ) • deriv (fun t => windowPlace false l 3 !₂[0, t]) t) (windowFraming false) =
      framedPoints A (0, l * (t - 3), 0) (0, 1, 0) (1, 0, 0) := fun t => by
    obtain ⟨e1, e2⟩ := windowPlace_line false l 3 t
    rw [e1, e2, hwf.1, one_smul,
      ← framedPoints_smul A _ ((0, 1, 0) : ℝ × ℝ × ℝ) (1, 0, 0) hl one_pos]
    simp [capAngle, side]
  have harc : arcPoints R ρ A = ⋃ x ∈ Icc (-ρ) ρ,
      framedPoints A (arcPlace R x) (-deriv (arcPlace R) x) (arcFraming R x) := by
    refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, a, ha, b, hb, c, rfl⟩
      exact mem_iUnion₂.2 ⟨x, hx, a, ha, b, hb, -c, by simp⟩
    · obtain ⟨x, hx, a, ha, b, hb, c, rfl⟩ := mem_iUnion₂.1 hy
      exact ⟨x, hx, a, ha, b, hb, -c, by simp⟩
  simp only [ringPicture, Prod.fst_sup, sup_eq_union, union_empty, windowLoop_fst, windowLine,
    curveFigureOn_fst _ _ _ _ one_ne_zero, curveFigureOn_fst _ _ _ _ (neg_ne_zero.2 one_ne_zero),
    harc]
  simp only [deriv_coreLine, one_smul, neg_smul, Prod.neg_mk, neg_zero]
  congr 2
  rw [union_assoc, union_assoc, union_assoc]
  congr 1
  have hh0 := (CapPiece.apex_pos 0).2.1
  refine Set.ext fun y => ⟨?_, ?_⟩
  · rintro (hy | hy | hy)
    · obtain ⟨t, ht | ht, hy⟩ := mem_iUnion₂.1 hy
      · have h3 : ρ ≤ l * (3 - t) := by
          have := ht.2
          rw [le_sub_comm, div_le_iff₀ hl] at this
          linarith
        rw [← one_smul ℝ (deriv _ _)] at hy
        rw [hA t h3] at hy
        exact Or.inl (mem_iUnion₂.2 ⟨_, mem_Iic.2
          (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hl.le), hy⟩)
      · rw [← one_smul ℝ (deriv _ _), hE t] at hy
        exact Or.inr (mem_iUnion₂.2 ⟨_, mem_Ici.2
          (mul_le_mul_of_nonneg_left (by linarith [mem_Ici.1 ht]) hl.le), hy⟩)
    · obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 hy
      rw [← one_smul ℝ (deriv _ _), hB t ht] at hy
      refine Or.inl (mem_iUnion₂.2 ⟨_, mem_Iic.2 ?_, hy⟩)
      have : 0 ≤ l * (2 - apexHeight 0) := mul_nonneg hl.le (by norm_num [CapPiece.apexHeight])
      linarith [mem_Ici.1 ht]
    · obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
      refine Or.inl (mem_iUnion₂.2 ⟨x, mem_Iic.2 ?_, hy⟩)
      have : l * 1 ≤ l * (2 - apexHeight 0) :=
        mul_le_mul_of_nonneg_left (by norm_num [CapPiece.apexHeight]) hl.le
      linarith [hx.2]
  · rintro (hy | hy)
    · obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
      rcases lt_or_ge ρ x with h1 | h1
      · refine Or.inl (mem_iUnion₂.2 ⟨3 - x / l, Or.inl ⟨?_, ?_⟩, ?_⟩)
        · have : x / l ≤ 2 - apexHeight 0 := by
            rw [div_le_iff₀ hl]
            linarith [mem_Iic.1 hx]
          linarith
        · linarith [div_le_div_of_nonneg_right h1.le hl.le]
        · have h2 : l * (3 - (3 - x / l)) = x := by field_simp; ring
          rw [← one_smul ℝ (deriv _ _), hA _ (by rw [h2]; exact h1.le), h2]
          exact hy
      rcases lt_or_ge x (-ρ) with h2 | h2
      · refine Or.inr (Or.inl (mem_iUnion₂.2 ⟨-x, mem_Ici.2 (by linarith), ?_⟩))
        rw [← one_smul ℝ (deriv _ _), hB _ (by linarith), neg_neg]
        exact hy
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨x, ⟨h2, h1⟩, hy⟩))
    · obtain ⟨a, ha, hy⟩ := mem_iUnion₂.1 hy
      refine Or.inl (mem_iUnion₂.2 ⟨3 + a / l, Or.inr (mem_Ici.2 ?_), ?_⟩)
      · have : 2 + apexHeight 1 ≤ a / l := by
          rw [le_div_iff₀ hl]
          linarith [mem_Ici.1 ha]
        linarith
      · rw [← one_smul ℝ (deriv _ _), hE, add_sub_cancel_left, mul_div_cancel₀ _ hl.ne']
        exact hy

/-- The morphism at a site is the colour of the rectangle there. -/
theorem siteMorphism_eq (h : V ⟶ (V'ᘁ : C)) (i : Fin 4) :
    siteMorphism A i = Arrow.mk ((ringColumnColouring A V V' h).coupon i.castSucc) := by
  fin_cases i <;> simp [siteMorphism]
  all_goals first
    | exact congrArg Arrow.mk (FrobeniusNetwork.fan_two A).symm
    | rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The straight ribbons over a boundary, moved by a height. -/
theorem cylinder_map_shift_fst (B : Boundary C) (c : ℝ) :
    (B.cylinder.map (shift c)).1 = ⋃ p ∈ B.pts, ⋃ t ∈ Icc (0 : ℝ) 1,
      framedPoints p.2.2.1 (p.1.1, p.1.2, t + c) (0, 0, outward p.2.2.2)
        (p.2.1.1, p.2.1.2, 0) := by
  have hs : ∀ q v, fderiv ℝ (shift c) q v = v := fun q v => by
    rw [show (shift c : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) = fun p => id p + (0, 0, c) from
      funext fun p => by simp [shift, Prod.ext_iff], fderiv_add_const, fderiv_id]
    rfl
  refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨_, ⟨p, hp, t, ht, x, hx, b, hb, e, rfl⟩, rfl⟩
    refine mem_iUnion₂.2 ⟨p, hp, mem_iUnion₂.2 ⟨t, ht, x, hx, b, hb, e * outward p.2.2.2, ?_⟩⟩
    have ho : outward p.2.2.2 * outward p.2.2.2 = 1 := by cases p.2.2.2 <;> simp [outward]
    simp [hs, shift, mul_assoc, ho]
  · obtain ⟨p, hp, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨t, ht, x, hx, b, hb, e, rfl⟩ := mem_iUnion₂.1 hy
    exact ⟨_, ⟨p, hp, t, ht, x, hx, b, hb, e * outward p.2.2.2, rfl⟩, by simp [hs, shift]⟩

/-! ### The rectangles -/

omit [RightRigidCategory C] in
/-- The pull draws the squares of the sites as the rectangles in the window. -/
theorem risingPull_siteCoupon (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    (i : Fin 4) :
    risingPull ε R ∘ (siteCoupon A false l 3 i).1 =
      unitSquare.domRestrict (ringPulledSquare ε l w i.castSucc) :=
  funext fun q => by
    simp only [Function.comp_apply, Set.domRestrict_apply]
    obtain ⟨⟨z1, z2⟩, z3, z4⟩ := (affineSquare_mem_box q.2).1 i
    obtain ⟨⟨q1, q2⟩, -⟩ := q.2
    rw [show (siteCoupon A false l 3 i).1 q = windowPlace false l 3
        (affineSquare (apexCorner i) (apexBase i) (apexSide i) q) from rfl,
      risingPull_window hε hε1 hl hlε (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_le.2 ⟨by linarith, by linarith⟩)]
    have hc := stepClamp_of_mem (s := (q : ℝ × ℝ).1) ⟨by linarith, by linarith⟩
    fin_cases i <;>
      simp [ringPulledSquare, ringBoxPlace, ringBoxLevel, windowBoxPlace, windowBoxLevel, hc,
        affineSquare, apexBase, apexSide] <;> ring_nf <;> simp

/-- And the square of the coupon on the core as that of the handle. -/
theorem risingPull_legSquare (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hw : 0 < w) (hwε : w ≤ ε) :
    risingPull ε R ∘ legSquare w (π + 12 * ε) (π + 16 * ε) =
      unitSquare.domRestrict (ringPulledSquare ε l w 4) :=
  funext fun q => by
    simp only [Function.comp_apply, Set.domRestrict_apply]
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := q.2
    have hc := stepClamp_of_mem (s := (q : ℝ × ℝ).1) ⟨by linarith, by linarith⟩
    simp only [legSquare]
    rw [risingPull_upperBottom hε hε1 ⟨by nlinarith, by nlinarith⟩ (by simp; linarith) ?_,
      columnUndo_mk]
    · simp [ringPulledSquare, ringBoxPlace, ringBoxLevel, hc]
      ring_nf
    · have h1 : |(q : ℝ × ℝ).1 - 1 / 2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have h2 : |w * ((q : ℝ × ℝ).1 - 1 / 2)| ≤ ε := by
        rw [abs_mul, abs_of_pos hw]
        exact (mul_le_of_le_one_right hw.le h1).trans (by linarith)
      nlinarith [sq_abs (w * ((q : ℝ × ℝ).1 - 1 / 2)), abs_nonneg (w * ((q : ℝ × ℝ).1 - 1 / 2))]

/-- A point of the picture is within one turn, and its depth in the tube is small. -/
theorem ringPicture_near (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hlε : l ≤ ε / 64)
    (hRρ : R ≤ ρ) (hρl : ρ ≤ l) (hs : s ∈ Ioo (0 : ℝ) (1 / 4)) (h : V ⟶ (V'ᘁ : C)) {z}
    (hz : z ∈ (ringPicture A h l R ρ s w (π + 12 * ε) (π + 16 * ε)).1) :
    z.1.1 ∈ Icc (-(π / 2)) (3 * π / 2) ∧ |(tubeUndo z.1).1| < 4 / 5 := by
  have hπ := pi_gt_three
  have hπs0 : 0 < π * s := mul_pos pi_pos hs.1
  have hπs : π * s < π := by nlinarith [hs.2, pi_pos]
  have hl : 0 < l := hR.trans_le (hRρ.trans hρl)
  rw [ringPicture_fst h hl hR hRρ hρl] at hz
  rcases hz with (((hz | hz) | hz) | hz) | hz <;>
    obtain ⟨t, ht, hz⟩ := mem_iUnion₂.1 hz <;>
    rw [fst_of_mem_framedPoints hz]
  · refine ⟨by simp [windowPlace, capAngle]; constructor <;> linarith, ?_⟩
    exact (((abs_planeSpin_le _ _).2).trans (windowPlace_near hl hlε false hl le_rfl
      ⟨by norm_num, le_rfl⟩ (CapPiece.loop_mem_box t))).trans_lt (by linarith)
  · refine ⟨⟨by linarith [(arcPlace_fst_mem hR t).1], by linarith [(arcPlace_fst_mem hR t).2]⟩,
      ?_⟩
    rcases le_or_gt (-ε) t with h1 | h1
    · refine (((abs_planeSpin_le _ _).2).trans (arcPlace_near (ρ := ε) hR (by linarith) le_rfl
        ⟨h1, ?_⟩)).trans_lt (by linarith)
      have := mem_Iic.1 ht
      simp [CapPiece.apexHeight] at this
      linarith
    · rw [(arcPlace_of_ge hR (by linarith)).1]
      simp [tubeUndo, planeSpin, tubeTurn_of_le (show (0 : ℝ) ≤ 4 / 5 by norm_num)]
  · refine ⟨by simp; constructor <;> linarith, ?_⟩
    simp [tubeUndo, planeSpin, tubeTurn_of_ge (show 6 / 5 ≤ π by linarith)]
  · exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp [tubeUndo, planeSpin]⟩
  · exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp [tubeUndo, planeSpin]⟩

/-- **The drawing in the column consists of pieces of the picture.** -/
theorem drawingColumn_ringPulled_subset (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRl : 32 * R ≤ l) (hlε : l ≤ ε / 64) (h : V ⟶ (V'ᘁ : C)) (hRρ : R ≤ ρ) (hρl : ρ ≤ l)
    (hs : s ∈ Ioo (0 : ℝ) (1 / 4))
    (d : Diagram (boundary (up V ⊗ up V')) (boundary (up A ⊗ up A)))
    (hd : d.shape = ⟨ringColumnGraph, ringColumnColouring A V V' h, ringPulled ε R l,
      ringPulledFraming ε R l, ringPulledSquare ε l w⟩) :
    let P := ringPicture A h l R ρ s w (π + 12 * ε) (π + 16 * ε)
    (drawingColumn (boundary (up V ⊗ up V')) (boundary (up A ⊗ up A))
        (d.ofShape _ hd).figure).1 ⊆
      (Figure.map (risingPull ε R) ({z ∈ P.1 | z.1 ∈ pullDomain ε}, P.2)).1 := by
  intro P
  have hl : 0 < l := lt_of_lt_of_le (by linarith) hRl
  have hπ := pi_gt_three
  have hπs : π * s < 1 := by nlinarith [hs.1, hs.2, pi_lt_four, pi_pos]
  have hRε : R ≤ ε / 32 := by linarith
  have hh0 : apexHeight 0 = 148 / 625 := by simp [CapPiece.apexHeight]
  have hh1 : apexHeight 1 = 48 / 625 := by simp [CapPiece.apexHeight]
  have hpic := ringPicture_fst (A := A) (w := w) (s := s) h hl hR hRρ hρl (π + 12 * ε) (π + 16 * ε)
  rintro y ⟨hy, hys⟩
  have hback : ∀ {X q D n}, q ∈ pullDomain ε → framedPoints X q D n ⊆ P.1 →
      y ∈ framedPoints X (risingPull ε R q) (fderiv ℝ (risingPull ε R) q D)
        (fderiv ℝ (risingPull ε R) q n) →
      y ∈ (Figure.map (risingPull ε R) ({z ∈ P.1 | z.1 ∈ pullDomain ε}, P.2)).1 := by
    intro X q D n hq hsub hy
    obtain ⟨z, hz, rfl⟩ := (map_framedPoints X (risingPull ε R) q D n).symm.subset hy
    exact ⟨z, ⟨hsub hz, fst_of_mem_framedPoints hz ▸ hq⟩, rfl⟩
  have hlev : ∀ z, columnLevel ε (50 * ε * (z - 1 / 2)) = z := fun z => by
    rw [columnLevel]; field_simp; ring
  have hV : (boundary (up V ⊗ up V')).pts =
      {((1 / 2, 1 / 4), (1, 0), V, true), ((1 / 2, 3 / 4), (1, 0), V', true)} := by
    simpa using boundary_ringColumn A false V V'
  have hA : (boundary (up A ⊗ up A)).pts =
      {((1 / 2, 1 / 4), (1, 0), A, true), ((1 / 2, 3 / 4), (1, 0), A, true)} := by
    simpa using boundary_ringColumn A true V V'
  rcases hy with (hy | hy) | hy
  · rw [cylinder_map_shift_fst, hV] at hy
    obtain ⟨p, hp, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨t, ⟨t0, t1⟩, hy⟩ := mem_iUnion₂.1 hy
    have hz := hys.2
    rw [fst_of_mem_framedPoints hy] at hz
    obtain ⟨hz, -⟩ := hz
    have ha : -(50 * ε * (t + -1 - 1 / 2)) ∈ Ico (25 * ε) (75 * ε) :=
      ⟨by nlinarith, by nlinarith⟩
    obtain ⟨a, hadef⟩ : ∃ a, a = -(50 * ε * (t + -1 - 1 / 2)) := ⟨_, rfl⟩
    rw [← hadef] at ha
    obtain ⟨a1, a2⟩ := ha
    have hlev' : columnLevel ε (-a) = t + -1 := by rw [hadef, neg_neg, hlev]
    obtain ⟨hK, hK', -, -⟩ := push_feet (R := R) p.2.2.1 hε hε1 hR hRε
      (a := a) ⟨by linarith, by linarith⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · refine hback (q := (π + a, 0, 0)) (D := (-1, 0, 0)) (n := (0, 0, -1)) (X := V)
        (core_mem_pullDomain hε hε1 ⟨by linarith, by linarith⟩) (fun z hz => ?_) ?_
      · rw [hpic]
        exact Or.inr (mem_iUnion₂.2 ⟨π + a, ⟨by linarith, by linarith⟩, hz⟩)
      · rw [hK' _ rfl, hlev']
        simpa [outward] using hy
    · refine hback (q := (-a, 0, 0)) (D := (1, 0, 0)) (n := (0, 0, -1)) (X := V')
        (core_mem_pullDomain hε hε1 ⟨by linarith, by linarith⟩) (fun z hz => ?_) ?_
      · rw [hpic]
        exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨-a, ⟨by linarith, by linarith⟩, hz⟩))
      · rw [hK _ rfl, hlev']
        simpa [outward] using hy
  · obtain ⟨r₀, t, ht, a, ha, b, hb, c, rfl⟩ := hy
    obtain ⟨r, rfl⟩ : ∃ r : Fin 8, r = r₀ := ⟨r₀, rfl⟩
    have hr : r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 6 ∨ ∃ σ : Fin 4, r = ![4, 7, 5, 2] σ := by
      have key : ∀ r : Fin 8, r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 6 ∨
          ∃ σ : Fin 4, r = ![4, 7, 5, 2] σ := by decide
      exact key r
    have hy : (ringPulled ε R l r t, a • deriv (ringPulled ε R l r) t,
        b • ringPulledFraming ε R l r t + c • deriv (ringPulled ε R l r) t,
        (ringColumnColouring A V V' h).ribbon r) ∈
        framedPoints ((ringColumnColouring A V V' h).ribbon r) (ringPulled ε R l r t)
          (deriv (ringPulled ε R l r) t) (ringPulledFraming ε R l r t) :=
      ⟨a, ha, b, hb, c, rfl⟩
    rcases hr with rfl | rfl | rfl | rfl | ⟨σ, rfl⟩
    · obtain ⟨⟨u1, u2⟩, -⟩ := (lineTime_spec hε).2 t ht
      refine hback (X := V) (core_mem_pullDomain hε hε1 ⟨by linarith, by linarith⟩) (fun z hz => ?_)
        ((ringPulled_line (l := l) V hε hε1 hR hRε ht).subset ?_)
      · rw [hpic]
        exact Or.inr (mem_iUnion₂.2 ⟨_, ⟨u1, by linarith⟩, hz⟩)
      · simpa [outward, ringColumnGraph, ringColumnColouring, Diagram.ofShape] using hy
    · obtain ⟨⟨u1, u2⟩, -⟩ := (coreTime_spec hε).2.1 t ht
      refine hback (X := V') (core_mem_pullDomain hε hε1 ⟨by linarith, by linarith⟩)
        (fun z hz => ?_) ((ringPulled_core (l := l) V' hε hε1 hR hRε ht).subset ?_)
      · rw [hpic]
        exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨_, ⟨by linarith, u2⟩, hz⟩))
      · simpa [outward, ringColumnGraph, ringColumnColouring, Diagram.ofShape] using hy
    · obtain ⟨⟨x1, x2⟩, -⟩ := (middleTime_spec (ε := ε) hR hRl hlε).2.1 t ht
      refine hback (X := A) (arcPlace_mem_pullDomain hε hε1 hR (by linarith)
        ⟨by linarith, x2.trans (by rw [hh0]; linarith)⟩) (fun z hz => ?_)
        ((ringPulled_middle A hε hε1 hR hRl hlε ht).subset ?_)
      · rw [hpic]
        exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨_, mem_Iic.2 x2, hz⟩))))
      · simpa [outward, ringColumnGraph, ringColumnColouring, Diagram.ofShape] using hy
    · obtain ⟨⟨x1, x2⟩, -⟩ := (exitTime_spec hl hlε).2 t ht
      refine hback (X := A) (axis_mem_pullDomain hε hε1
        ⟨le_trans (mul_nonneg hl.le (by rw [hh1]; norm_num)) x1, by linarith⟩).1 (fun z hz => ?_)
        ((ringPulled_exit A hε hε1 hR hRl hlε ht).subset ?_)
      · rw [hpic]
        exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨_, mem_Ici.2 x1, hz⟩)))
      · simpa [outward, ringColumnGraph, ringColumnColouring, Diagram.ofShape] using hy
    · refine hback (X := A) (mem_pullDomain_near hε hε1 ?_ (windowPlace_near hl hlε false hl le_rfl
        ⟨by norm_num, le_rfl⟩ (CapPiece.loop_mem_box (segTime true σ t)))) (fun z hz => ?_)
        ((ringPulled_segment A hε hε1 hR hRl hlε σ ht).subset ?_)
      · simp [windowPlace, capAngle]
        constructor <;> linarith
      · rw [hpic]
        refine Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion₂.2 ⟨_, fun hm => ?_, hz⟩))))
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        exact CapPiece.notMem_apex_segTime σ ht i (mem_apexInside_iff.1 hi)
      · fin_cases σ <;>
          simpa [outward, ringColumnGraph, ringColumnColouring, Diagram.ofShape] using hy
  · rw [cylinder_map_shift_fst, hA] at hy
    obtain ⟨p, hp, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨t, ⟨t0, t1⟩, hy⟩ := mem_iUnion₂.1 hy
    have hz := hys.2
    rw [fst_of_mem_framedPoints hy] at hz
    obtain ⟨-, hz⟩ := hz
    have ha : 50 * ε * (t + 1 - 1 / 2) ∈ Ico (25 * ε) (75 * ε) := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨a, hadef⟩ : ∃ a, a = 50 * ε * (t + 1 - 1 / 2) := ⟨_, rfl⟩
    rw [← hadef] at ha
    obtain ⟨a1, a2⟩ := ha
    have hlev' : columnLevel ε a = t + 1 := by rw [hadef, hlev]
    obtain ⟨-, -, hE, hM⟩ := push_feet (R := R) p.2.2.1 hε hε1 hR hRε
      (a := a) ⟨by linarith, by linarith⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · refine hback (q := arcPlace R (-a)) (D := -deriv (arcPlace R) (-a))
        (n := arcFraming R (-a)) (X := A) (arcPlace_mem_pullDomain hε hε1 hR (by linarith)
          ⟨by linarith, by linarith⟩) (fun z hz => ?_) ?_
      · rw [hpic]
        refine Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨-a, mem_Iic.2 ?_, hz⟩))))
        have : 0 ≤ l * (2 - apexHeight 0) := mul_nonneg hl.le (by rw [hh0]; norm_num)
        linarith
      · rw [hM _ rfl, hlev']
        simpa [outward] using hy
    · refine hback (q := (0, a, 0)) (D := (0, 1, 0)) (n := (1, 0, 0)) (X := A)
        (axis_mem_pullDomain hε hε1 ⟨by linarith, by linarith⟩).1 (fun z hz => ?_) ?_
      · rw [hpic]
        exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨a, mem_Ici.2 (by rw [hh1]; linarith), hz⟩)))
      · rw [hE _ rfl, hlev']
        simpa [outward] using hy

/-- **And they are all its pieces in the slab.** -/
theorem subset_drawingColumn_ringPulled (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRl : 32 * R ≤ l) (hlε : l ≤ ε / 64) (h : V ⟶ (V'ᘁ : C)) (hRρ : R ≤ ρ) (hρl : ρ ≤ l)
    (d : Diagram (boundary (up V ⊗ up V')) (boundary (up A ⊗ up A)))
    (hd : d.shape = ⟨ringColumnGraph, ringColumnColouring A V V' h, ringPulled ε R l,
      ringPulledFraming ε R l, ringPulledSquare ε l w⟩) :
    let P := ringPicture A h l R ρ s w (π + 12 * ε) (π + 16 * ε)
    {y ∈ (Figure.map (risingPull ε R) ({z ∈ P.1 | z.1 ∈ pullDomain ε}, P.2)).1 |
        y.1 ∈ columnSlab} ⊆
      (drawingColumn (boundary (up V ⊗ up V')) (boundary (up A ⊗ up A))
        (d.ofShape _ hd).figure).1 := by
  intro P
  have hl : 0 < l := lt_of_lt_of_le (by linarith) hRl
  have hπ := pi_gt_three
  have hRε : R ≤ ε / 32 := by linarith
  have hV : (boundary (up V ⊗ up V')).pts =
      {((1 / 2, 1 / 4), (1, 0), V, true), ((1 / 2, 3 / 4), (1, 0), V', true)} := by
    simpa using boundary_ringColumn A false V V'
  have hA : (boundary (up A ⊗ up A)).pts =
      {((1 / 2, 1 / 4), (1, 0), A, true), ((1 / 2, 3 / 4), (1, 0), A, true)} := by
    simpa using boundary_ringColumn A true V V'
  rintro _ ⟨⟨z, ⟨hzP, hdom⟩, rfl⟩, hys⟩
  refine ⟨?_, hys⟩
  have hz := hys.2
  dsimp only at hz
  have hstrand : ∀ (r : Fin 8), ∀ t ∈ Icc (0 : ℝ) 1, ∀ {y},
      y ∈ framedPoints ((ringColumnColouring A V V' h).ribbon r) (ringPulled ε R l r t)
        (deriv (ringPulled ε R l r) t) (ringPulledFraming ε R l r t) →
      y ∈ (d.ofShape _ hd).figure.1 := by
    rintro r t ht _ ⟨a, ha, b, hb, c, rfl⟩
    refine ⟨r, t, ht, a, ha, b, hb, c, ?_⟩
    simp [outward, ringColumnGraph, Diagram.ofShape]
  have hlev := fun z => columnLevel_bounds (z := z) hε
  simp only [P] at hzP
  rw [ringPicture_fst h hl hR hRρ hρl] at hzP
  rcases hzP with (((hzP | hzP) | hzP) | hzP) | hzP <;>
    obtain ⟨T, hT, hzP⟩ := mem_iUnion₂.1 hzP <;>
    have hy := mem_framedPoints_push (risingPull ε R) hzP <;>
    rw [fst_of_mem_framedPoints hzP] at hdom hz
  · obtain ⟨σ, t, ht, e1, e2⟩ := exists_segTime_of_notMem hT
    refine Or.inl (Or.inr (hstrand (![4, 7, 5, 2] σ) t ht ?_))
    have key := ringPulled_segment A hε hε1 hR hRl hlε σ ht
    dsimp only at key
    rw [e1, e2, (hasDerivAt_windowPlace false l 3 (CapPiece.hasDerivAt_loop _)).deriv, e2,
      ← (hasDerivAt_windowPlace false l 3 (CapPiece.hasDerivAt_loop T)).deriv] at key
    fin_cases σ <;> exact key.symm.subset hy
  · rcases le_or_gt (-(25 * ε)) T with h1 | h1
    · obtain ⟨t, ht, rfl⟩ := (middleTime_spec hR hRl hlε).1 ⟨h1, mem_Iic.1 hT⟩
      exact Or.inl (Or.inr (hstrand 3 t ht
        ((ringPulled_middle A hε hε1 hR hRl hlε ht).symm.subset hy)))
    · obtain ⟨e1, -⟩ := arcPlace_of_ge hR (show T ≤ -(4 / 5 * R) by linarith)
      have hT80 : -(80 * ε) < T := by
        by_contra hn
        rw [e1] at hdom
        exact loopUndo_axis_notMem hε (Or.inr rfl)
          (le_trans (by linarith) (neg_le_abs T)) hdom.1
      obtain ⟨-, -, -, hM⟩ := push_feet (R := R) A hε hε1 hR hRε (a := -T)
        ⟨by linarith, by linarith⟩
      have e := hM (arcPlace R T) (by rw [neg_neg])
      rw [neg_neg] at e
      rw [e] at hy
      have hy1 := fst_of_mem_framedPoints hy
      dsimp only at hy1
      rw [fst_of_mem_framedPoints hzP] at hy1
      rw [hy1] at hz
      refine Or.inr ?_
      rw [cylinder_map_shift_fst, hA]
      refine mem_iUnion₂.2 ⟨((1 / 2, 1 / 4), (1, 0), A, true), by simp,
        mem_iUnion₂.2 ⟨columnLevel ε (-T) - 1,
          ⟨sub_nonneg.2 ((hlev _).2 (by linarith)), by linarith [hz.2]⟩, ?_⟩⟩
      simpa [outward] using hy
  · rcases le_or_gt T (25 * ε) with h1 | h1
    · obtain ⟨t, ht, rfl⟩ := (exitTime_spec hl hlε).1 ⟨mem_Ici.1 hT, h1⟩
      exact Or.inl (Or.inr (hstrand 6 t ht
        ((ringPulled_exit A hε hε1 hR hRl hlε ht).symm.subset hy)))
    · have hT80 : T < 80 * ε := by
        by_contra hn
        exact loopUndo_axis_notMem hε (Or.inl rfl) (le_trans (not_lt.1 hn) (le_abs_self T)) hdom.1
      obtain ⟨-, -, hE, -⟩ := push_feet (R := R) A hε hε1 hR hRε (a := T)
        ⟨by linarith, hT80⟩
      rw [hE _ rfl] at hy
      have hy1 := fst_of_mem_framedPoints hy
      dsimp only at hy1
      rw [fst_of_mem_framedPoints hzP] at hy1
      rw [hy1] at hz
      refine Or.inr ?_
      rw [cylinder_map_shift_fst, hA]
      refine mem_iUnion₂.2 ⟨((1 / 2, 3 / 4), (1, 0), A, true), by simp,
        mem_iUnion₂.2 ⟨columnLevel ε T - 1,
          ⟨sub_nonneg.2 ((hlev _).2 (by linarith)), by linarith [hz.2]⟩, ?_⟩⟩
      simpa [outward] using hy
  · rcases le_or_gt (-(25 * ε)) T with h1 | h1
    · obtain ⟨t, ht, rfl⟩ := (coreTime_spec hε).1 ⟨h1, hT.2⟩
      exact Or.inl (Or.inr (hstrand 1 t ht
        ((ringPulled_core (l := l) V' hε hε1 hR hRε ht).symm.subset hy)))
    · have h2 : -(19 / 100) < T := lt_of_not_ge fun hle =>
        core_notMem_pullDomain hε hε1 (Or.inl hle) hdom
      obtain ⟨e, hf⟩ := lowerCore_foot hε hε1 hR (u := T) ⟨by linarith, by linarith⟩
      rw [e] at hz
      rw [(framedPoints_foot _ hf ⟨le_rfl, zero_le_one⟩ one_pos).1, e] at hy
      refine Or.inl (Or.inl ?_)
      rw [cylinder_map_shift_fst, hV]
      refine mem_iUnion₂.2 ⟨((1 / 2, 3 / 4), (1, 0), V', true), by simp,
        mem_iUnion₂.2 ⟨columnLevel ε T + 1,
          ⟨by linarith [hz.1], by linarith [(hlev T).1 h1.le]⟩, ?_⟩⟩
      simpa [outward] using hy
  · rcases le_or_gt T (π + 25 * ε) with h1 | h1
    · obtain ⟨t, ht, rfl⟩ := (lineTime_spec hε).1 ⟨hT.1, h1⟩
      exact Or.inl (Or.inr (hstrand 0 t ht
        ((ringPulled_line (l := l) V hε hε1 hR hRε ht).symm.subset hy)))
    · have h2 : T < π + 19 / 100 := lt_of_not_ge fun hle =>
        core_notMem_pullDomain hε hε1 (Or.inr hle) hdom
      obtain ⟨e, hf⟩ := upperCore_foot hε hε1 hR (u := T) ⟨by linarith, by linarith⟩
      rw [e] at hz
      rw [(framedPoints_foot _ hf ⟨le_rfl, zero_le_one⟩ one_pos).1, e] at hy
      refine Or.inl (Or.inl ?_)
      rw [cylinder_map_shift_fst, hV]
      refine mem_iUnion₂.2 ⟨((1 / 2, 1 / 4), (1, 0), V, true), by simp,
        mem_iUnion₂.2 ⟨columnLevel ε (π - T) + 1,
          ⟨by linarith [hz.1], by linarith [(hlev (π - T)).1 (by linarith)]⟩, ?_⟩⟩
      simpa [outward] using hy

/-- **The picture in the slab is the drawing.** -/
theorem isColumnDrawing_ringPulled (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRl : 32 * R ≤ l) (hlε : l ≤ ε / 64) (hw : 0 < w) (hwR : w < 3 / 5 * R)
    (h : V ⟶ (V'ᘁ : C)) (hRρ : R ≤ ρ) (hρl : ρ ≤ l) (hs : s ∈ Ioo (0 : ℝ) (1 / 4))
    (d : Diagram (boundary (up V ⊗ up V')) (boundary (up A ⊗ up A)))
    (hd : d.shape = ⟨ringColumnGraph, ringColumnColouring A V V' h, ringPulled ε R l,
      ringPulledFraming ε R l, ringPulledSquare ε l w⟩) :
    IsColumnDrawing ε (risingPull ε R)
      (ringPicture A h l R ρ s w (π + 12 * ε) (π + 16 * ε)) d := by
  have hl : 0 < l := lt_of_lt_of_le (by linarith) hRl
  have hπ := pi_gt_three
  set P := ringPicture A h l R ρ s w (π + 12 * ε) (π + 16 * ε) with hP
  have hP₂ : P.2 = range (siteCoupon A false l 3) ∪
      {(legSquare w (π + 12 * ε) (π + 16 * ε), Arrow.mk h)} := by
    simp [hP, ringPicture, windowLoop, windowLine]
  have hsite := fun i => risingPull_siteCoupon (R := R) (A := A) (w := w) hε hε1 hl hlε i
  have hleg := risingPull_legSquare (R := R) (l := l) hε hε1 hw (by linarith)
  have hnear : ∀ z ∈ P.1, z.1.1 ∈ Icc (-(π / 2)) (3 * π / 2) ∧ |(tubeUndo z.1).1| < 4 / 5 :=
    fun z hz => ringPicture_near hε hε1 hR hlε hRρ hρl hs h hz
  have hsub := drawingColumn_ringPulled_subset (ρ := ρ) (s := s) hε hε1 hR hRl hlε h hRρ hρl hs d hd
  have hsup := subset_drawingColumn_ringPulled (ρ := ρ) (s := s) hε hε1 hR hRl hlε h hRρ hρl d hd
  rw [← Diagram.ofShape_eq d _ hd]
  refine ⟨fun z hz => (hnear z hz).1, fun z hz hm => ?_, fun w' hw' q => ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp, e⟩ := hm
    exact mem_pullDomain_of_depth
      (e ▸ columnCoord_mem hε (DGGPR.Spanning.columnSlab_subset_column hp)) (hnear z hz).2
  · rw [hP₂] at hw'
    rcases hw' with ⟨i, rfl⟩ | rfl
    · exact mem_pullDomain_near hε hε1 (by simp [windowPlace, siteCoupon, capAngle]
                                           constructor <;> linarith)
        (windowPlace_near hl hlε false hl le_rfl ⟨by norm_num, le_rfl⟩
          ((affineSquare_mem_box q.2).1 i))
    · obtain ⟨⟨q1, q2⟩, q3, q4⟩ := q.2
      refine mem_pullDomain_near hε hε1 ?_ ?_
      · simp only [legSquare]
        constructor <;> nlinarith
      · simp only [legSquare, abs_zero, add_zero, abs_mul, abs_of_pos hw]
        exact (mul_le_of_le_one_right hw.le (abs_le.2 ⟨by linarith, by linarith⟩)).trans
          (by linarith)
  · exact Set.ext fun y => ⟨fun hy => ⟨hsub hy, hy.2⟩, fun hy => hsup hy⟩
  · rintro _ ⟨c, rfl⟩
    rw [hP₂]
    obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last (n := 4) c
    · exact ⟨_, Or.inl ⟨i, rfl⟩, siteMorphism_eq h i, hsite i ▸ IsSameCoupon.refl _⟩
    · exact ⟨_, Or.inr rfl, rfl, hleg ▸ IsSameCoupon.refl _⟩
  · intro w' hw'
    rw [hP₂] at hw'
    rcases hw' with ⟨i, rfl⟩ | rfl
    · exact ⟨_, ⟨i.castSucc, rfl⟩, siteMorphism_eq h i, hsite i ▸ IsSameCoupon.refl _⟩
    · exact ⟨_, ⟨Fin.last 4, rfl⟩, rfl, hleg ▸ IsSameCoupon.refl _⟩

end Picture

end DefectTQFT.FRS.Horseshoe

end
