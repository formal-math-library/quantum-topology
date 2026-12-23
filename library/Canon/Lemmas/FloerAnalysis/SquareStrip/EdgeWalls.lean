/-
Walls behind one edge of a wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.HighWalls

/-!
# Walls behind one edge

A wide strip has walls behind both edges of the strip `[0, 1] × ℝ`. We describe one of them, as a
function of the distance from its edge, and put two of them together.

## Main definition

* `FloerAnalysis.IsEdgeWall`: a wall behind one edge.

## Main results

* `FloerAnalysis.exists_isEdgeWall`: walls from smooth functions on a part of the plane.
* `FloerAnalysis.IsEdgeWall.isSlowWall`, `FloerAnalysis.IsEdgeWall.isHighWall`: both walls.
* `FloerAnalysis.hasBarriers_of_isEdgeWall`: walls with barriers.
-/

open Complex MeasureTheory FurtherProofs.InstantonKnot Set
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace FloerAnalysis

/-- The wall behind an edge, as a function of the distance from the edge. Behind the edge the
distance is negative, and the barrier is between `x₁` and `x₀`. Behind it the wall is constant. -/
structure IsEdgeWall (K κ r x₀ x₁ : ℝ) (B : Set ℝ) (G G' N N' : ℝ × ℝ →ᵇ ℝ) : Prop where
  measurableSet : MeasurableSet B
  volume_le : volume B ≤ ENNReal.ofReal (K * r)
  subset : B ⊆ Ico x₀ 0
  le : x₁ ≤ x₀
  neg : x₀ < 0
  page {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    G (x, t) = 0 ∧ G' (x, t) = 0 ∧ N (x, t) = 0 ∧ N' (x, t) = 0
  mass (x t : ℝ) : -B.indicator (fun _ => K / r) x ≤ G (x, t)
  high {x : ℝ} (hx : x < 0) (hB : x ∉ B) (t : ℝ) : r⁻¹ ≤ G (x, t)
  shear (x t : ℝ) : |N (x, t)| ≤ B.indicator (fun _ => K / r) x
  rate (x t : ℝ) : |G' (x, t)| + 2 * |N' (x, t)| ≤
    3 * κ * (|G (x, t)| + B.indicator (fun _ => K / r) x)
  hasDerivAt_mass (x t : ℝ) : HasDerivAt (fun t => G (x, t)) (G' (x, t)) t
  hasDerivAt_shear (x t : ℝ) : HasDerivAt (fun t => N (x, t)) (N' (x, t)) t
  barrier {x : ℝ} (hx : x ≤ x₀) (t : ℝ) : G (x, t) = G (x, 0) ∧ 1 ≤ G (x, t) ∧ N (x, t) = 0
  behind (x t : ℝ) : G (x, t) = G (max (x₁ - r) x, t) ∧ N (x, t) = N (max (x₁ - r) x, t)

/-- A smooth function on a part of the plane. Off the strip `x₁ ≤ re z ≤ 0` we continue it such that
it does not depend on the real part. -/
private theorem exists_extension {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {x₁ M : ℝ} (hx₁ : x₁ ≤ 0) (h : ∀ z : ℂ, z.re ∈ Icc x₁ 0 →
      z ∈ U ∧ |f z| ≤ M ∧ |fderiv ℝ f z I| ≤ M) :
    ∃ G G' : ℝ × ℝ →ᵇ ℝ, ∀ x t, let z : ℂ := ⟨max x₁ (min x 0), t⟩
      G (x, t) = f z ∧ G' (x, t) = fderiv ℝ f z I ∧
        HasDerivAt (fun t => G (x, t)) (G' (x, t)) t := by
  have hx (x t : ℝ) := h ⟨max x₁ (min x 0), t⟩ ⟨le_max_left _ _, max_le hx₁ (min_le_right _ _)⟩
  have hz : Continuous fun p : ℝ × ℝ => (⟨max x₁ (min p.1 0), p.2⟩ : ℂ) := by
    simp only [mk_eq_add_mul_I]
    fun_prop
  have h1 : Continuous fun p : ℝ × ℝ => f ⟨max x₁ (min p.1 0), p.2⟩ :=
    hf.continuousOn.comp_continuous hz fun p => (hx p.1 p.2).1
  have h2 : Continuous fun p : ℝ × ℝ => fderiv ℝ f ⟨max x₁ (min p.1 0), p.2⟩ I :=
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).comp_continuous hz
      fun p => (hx p.1 p.2).1).clm_apply continuous_const
  refine ⟨.ofNormedAddCommGroup _ h1 M fun p => (hx p.1 p.2).2.1,
    .ofNormedAddCommGroup _ h2 M fun p => (hx p.1 p.2).2.2, fun x t => ⟨rfl, rfl, ?_⟩⟩
  have h3 : HasDerivAt (fun t : ℝ => (⟨max x₁ (min x 0), t⟩ : ℂ)) I t := by
    simp only [mk_eq_add_mul_I]
    exact (((hasDerivAt_id t).ofReal_comp.mul_const I).const_add _).congr_deriv (by simp)
  exact ((hf.contDiffAt (hU.mem_nhds (hx x t).1)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t h3

/-- **Walls from smooth functions** on a part of the plane. -/
theorem exists_isEdgeWall {K κ r x₀ x₁ ℓ M : ℝ} (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hr : r ∈ Ioc 0 1)
    (hℓ : 0 < ℓ) (hx : x₁ ≤ x₀) (hx₀ : x₀ < 0) {B : Set ℝ} (hB : MeasurableSet B)
    (hBr : volume B ≤ ENNReal.ofReal (K * r)) (hBx : Disjoint B (Iio x₀)) {m c : ℂ → ℝ}
    (hm : ContDiffOn ℝ ∞ m {z | z.re ∈ Ioo (x₁ - 2 * r) ℓ})
    (hc : ContDiffOn ℝ ∞ c {z | z.re ∈ Ioo (x₁ - 2 * r) ℓ})
    (h : ∀ z : ℂ, z.re ∈ Ioo (x₁ - 2 * r) ℓ → |m z| ≤ M ∧ |c z| ≤ M ∧
      (0 ≤ z.re → m z = 0 ∧ c z = 0) ∧ (z.re ≤ x₀ → m z = m z.re) ∧
      (z.re ∈ B → z.re < 0 → -(K / r) ≤ m z ∧ |c z| ≤ K / r ∧
        |fderiv ℝ m z I| ≤ κ * (K / r + |m z|) ∧ |fderiv ℝ c z I| ≤ κ * K / r) ∧
      (z.re ∉ B → z.re < 0 → r⁻¹ ≤ m z ∧ c z = 0 ∧ |fderiv ℝ m z I| ≤ κ * m z ∧
        fderiv ℝ c z I = 0)) :
    ∃ G G' N N' : ℝ × ℝ →ᵇ ℝ, IsEdgeWall K κ r x₀ x₁ (B ∩ Iio 0) G G' N N' ∧
      ∀ z : ℂ, z.re ∈ Ioo (x₁ - r) ℓ → G (z.re, z.im) = m z ∧ N (z.re, z.im) = c z := by
  have hr0 := hr.1
  set U : Set ℂ := {z | z.re ∈ Ioo (x₁ - 2 * r) ℓ}
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_re
  have hy {y : ℝ} (hy : y ∈ Icc (x₁ - r) 0) : y ∈ Ioo (x₁ - 2 * r) ℓ :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  -- functions that are zero in the page
  have hzero {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hf0 : ∀ z ∈ U, 0 ≤ z.re → f z = 0)
      (z : ℂ) (hz : z ∈ U) (hz0 : 0 ≤ z.re) : fderiv ℝ f z I = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (⟨z.re, t⟩ : ℂ)) I z.im := by
      simp only [mk_eq_add_mul_I]
      exact (((hasDerivAt_id z.im).ofReal_comp.mul_const I).const_add _).congr_deriv (by simp)
    have h2 := ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt z.im h1
    exact h2.unique ((hasDerivAt_const z.im (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun t => hf0 ⟨z.re, t⟩ hz hz0))
  have hpage (z : ℂ) (hz : z ∈ U) (hz0 : 0 ≤ z.re) :
      m z = 0 ∧ fderiv ℝ m z I = 0 ∧ c z = 0 ∧ fderiv ℝ c z I = 0 :=
    ⟨((h z hz).2.2.1 hz0).1, hzero hm (fun z hz hz0 => ((h z hz).2.2.1 hz0).1) z hz hz0,
      ((h z hz).2.2.1 hz0).2, hzero hc (fun z hz hz0 => ((h z hz).2.2.1 hz0).2) z hz hz0⟩
  -- the bounds
  have hKr : 0 ≤ K / r := by positivity
  set b := (B ∩ Iio 0).indicator fun _ : ℝ => K / r with hb
  have hb0 (y : ℝ) : b y ∈ Icc 0 (K / r) :=
    ⟨indicator_nonneg (fun _ _ => hKr) y, indicator_le_self' (fun _ _ => hKr) y⟩
  have key (z : ℂ) (hz : z.re ∈ Icc (x₁ - r) 0) : |c z| ≤ b z.re ∧ -b z.re ≤ m z ∧
      |fderiv ℝ m z I| + 2 * |fderiv ℝ c z I| ≤ 3 * κ * (|m z| + b z.re) := by
    obtain ⟨-, -, -, -, h1, h2⟩ := h z (hy hz)
    obtain h0 | h0 := hz.2.lt_or_eq
    · by_cases hzB : z.re ∈ B
      · obtain ⟨h3, h4, h5, h6⟩ := h1 hzB h0
        rw [hb, indicator_of_mem (show z.re ∈ B ∩ Iio 0 from ⟨hzB, h0⟩)]
        refine ⟨h4, h3, ?_⟩
        have h7 := mul_nonneg hκ (abs_nonneg (m z))
        rw [mul_div_assoc] at h6
        linarith
      · obtain ⟨h3, h4, h5, h6⟩ := h2 hzB h0
        have h7 : 0 ≤ m z := (by positivity : 0 ≤ r⁻¹).trans h3
        rw [hb, indicator_of_notMem fun h1 : z.re ∈ B ∩ Iio 0 => hzB h1.1, h4, h6, abs_of_nonneg h7]
        refine ⟨by simp, by simpa using h7, ?_⟩
        rw [abs_zero]
        nlinarith
    · obtain ⟨h1, h2, h3, h4⟩ := hpage z (hy hz) h0.ge
      rw [hb, indicator_of_notMem fun h1 : z.re ∈ B ∩ Iio 0 => h1.2.ne h0, h1, h2, h3, h4]
      simp
  set M' := |M| + 3 * κ * (|M| + K / r)
  have hM (z : ℂ) (hz : z.re ∈ Icc (x₁ - r) 0) : (z ∈ U ∧ |m z| ≤ M' ∧ |fderiv ℝ m z I| ≤ M') ∧
      z ∈ U ∧ |c z| ≤ M' ∧ |fderiv ℝ c z I| ≤ M' := by
    obtain ⟨h1, h2, -⟩ := h z (hy hz)
    obtain ⟨-, -, h3⟩ := key z hz
    have h4 : 3 * κ * (|m z| + b z.re) ≤ 3 * κ * (|M| + K / r) := mul_le_mul_of_nonneg_left
      (add_le_add (h1.trans (le_abs_self M)) (hb0 _).2) (by positivity)
    have h5 : 0 ≤ 3 * κ * (|M| + K / r) := by positivity
    have h6 := le_abs_self M
    have h7 := abs_nonneg (fderiv ℝ m z I)
    have h8 := abs_nonneg (fderiv ℝ c z I)
    have h9 := abs_nonneg M
    exact ⟨⟨hy hz, by linarith, by linarith⟩, hy hz, by linarith, by linarith⟩
  obtain ⟨G, G', hG⟩ := exists_extension hU hm (by linarith) fun z hz => (hM z hz).1
  obtain ⟨N, N', hN⟩ := exists_extension hU hc (by linarith) fun z hz => (hM z hz).2
  have hx' (x : ℝ) : max (x₁ - r) (min x 0) ∈ Icc (x₁ - r) 0 :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hB0 : B ∩ Iio 0 ⊆ Ico x₀ 0 := fun x hx =>
    ⟨not_lt.1 fun h1 => hBx.le_bot ⟨hx.1, h1⟩, hx.2⟩
  have hb' (x : ℝ) : b x = b (max (x₁ - r) (min x 0)) := by
    have h1 {x : ℝ} (hx : x ∉ Ico x₀ 0) : b x = 0 := indicator_of_notMem (fun h => hx (hB0 h)) _
    obtain h2 | h2 := lt_or_ge x (x₁ - r)
    · rw [min_eq_left (by linarith), max_eq_left h2.le, h1 fun h => by linarith [h.1],
        h1 fun h => by linarith [h.1]]
    · obtain h3 | h3 := le_or_gt x 0
      · rw [min_eq_left h3, max_eq_right h2]
      · rw [min_eq_right h3.le, max_eq_right (by linarith), h1 fun h => by linarith [h.2],
          h1 fun h => h.2.false]
  refine ⟨G, G', N, N', {
    measurableSet := hB.inter measurableSet_Iio
    volume_le := (measure_mono inter_subset_left).trans hBr
    subset := hB0
    le := hx
    neg := hx₀
    page := fun {x} hx t => ?_
    mass := fun x t => ?_
    high := fun {x} hx hB t => ?_
    shear := fun x t => ?_
    rate := fun x t => ?_
    hasDerivAt_mass := fun x t => (hG x t).2.2
    hasDerivAt_shear := fun x t => (hN x t).2.2
    barrier := fun {x} hx t => ?_
    behind := fun x t => ?_ }, fun z hz => ?_⟩
  · have h1 : max (x₁ - r) (min x 0) = 0 := by rw [min_eq_right hx, max_eq_right (by linarith)]
    rw [(hG x t).1, (hG x t).2.1, (hN x t).1, (hN x t).2.1, h1]
    exact hpage ⟨0, t⟩ (hy ⟨by linarith, le_rfl⟩) le_rfl
  · rw [(hG x t).1, ← hb, hb']
    exact (key ⟨_, t⟩ (hx' x)).2.1
  · have h1 : max (x₁ - r) (min x 0) < 0 := max_lt (by linarith) ((min_le_left _ _).trans_lt hx)
    have h2 : max (x₁ - r) (min x 0) ∉ B := fun h2 => by
      obtain h3 | h3 := max_choice (x₁ - r) (min x 0)
      · exact (hB0 ⟨h2, h1⟩).1.not_gt (by linarith)
      · rw [h3, min_eq_left hx.le] at h2
        exact hB ⟨h2, hx⟩
    rw [(hG x t).1]
    exact ((h ⟨_, t⟩ (hy (hx' x))).2.2.2.2.2 h2 h1).1
  · rw [(hN x t).1, ← hb, hb']
    exact (key ⟨_, t⟩ (hx' x)).1
  · rw [(hG x t).1, (hG x t).2.1, (hN x t).2.1, ← hb, hb']
    exact (key ⟨_, t⟩ (hx' x)).2.2
  · have h1 : max (x₁ - r) (min x 0) ≤ x₀ := max_le (by linarith) ((min_le_left _ _).trans hx)
    have h2 (t : ℝ) := (h ⟨max (x₁ - r) (min x 0), t⟩ (hy (hx' x))).2.2.2.1 h1
    have h3 (x : ℝ) (hx : x < x₀) : 1 ≤ G (x, t) ∧ N (x, t) = 0 := by
      have h2 : max (x₁ - r) (min x 0) < x₀ :=
        max_lt (by linarith) ((min_le_left _ _).trans_lt hx)
      have h3 := (h ⟨max (x₁ - r) (min x 0), t⟩ (hy (hx' x))).2.2.2.2.2
        (fun h3 => hBx.le_bot ⟨h3, h2⟩) (h2.trans hx₀)
      rw [(hG x t).1, (hN x t).1]
      exact ⟨((one_le_inv₀ hr0).2 hr.2).trans h3.1, h3.2.1⟩
    have h4 : IsClosed {x : ℝ | 1 ≤ G (x, t) ∧ N (x, t) = 0} :=
      (isClosed_le continuous_const (f := fun _ => (1 : ℝ)) (g := fun x => G (x, t))
        (by fun_prop)).inter (isClosed_eq (f := fun x => N (x, t)) (by fun_prop)
          continuous_const)
    exact ⟨by rw [(hG x t).1, (hG x 0).1, h2, h2], closure_minimal h3 h4 (closure_Iio x₀ ▸ hx)⟩
  · have h1 : max (x₁ - r) (min (max (x₁ - r) x) 0) = max (x₁ - r) (min x 0) := by
      rw [max_min_distrib_left, max_min_distrib_left, max_eq_right (le_max_left _ _)]
    rw [(hG x t).1, (hN x t).1, (hG _ t).1, (hN _ t).1, h1]
    exact ⟨rfl, rfl⟩
  · rw [(hG _ _).1, (hN _ _).1]
    obtain h1 | h1 := le_or_gt z.re 0
    · rw [min_eq_left h1, max_eq_right hz.1.le]
      exact ⟨rfl, rfl⟩
    · obtain ⟨h2, -, h3, -⟩ := hpage z ⟨by linarith [hz.1], hz.2⟩ h1.le
      obtain ⟨h4, -, h5, -⟩ := hpage ⟨0, z.im⟩ (hy ⟨by linarith, le_rfl⟩) le_rfl
      rw [min_eq_right h1.le, max_eq_right (by linarith), h2, h3]
      exact ⟨h4, h5⟩

/-- A function of the distance from the right edge, on the strip. -/
def fromRight (G : ℝ × ℝ →ᵇ ℝ) : ℝ × ℝ →ᵇ ℝ :=
  G.compContinuous ⟨fun p => (1 - p.1, p.2), by fun_prop⟩

namespace IsEdgeWall

variable {K κ r α β : ℝ} {B B' : Set ℝ} {G G' N N' O O' R R' : ℝ × ℝ →ᵇ ℝ}

/-- Behind both barriers the walls are constant. -/
theorem apply_eq {x₀ x₁ x₀' x₁' : ℝ} (hr : 0 < r) (h : IsEdgeWall K κ r x₀ x₁ B G G' N N')
    (h' : IsEdgeWall K κ r x₀' x₁' B' O O' R R') (s t : ℝ) :
    let s' := max (x₁ - r) (min s (1 - x₁' + r))
    (G - fromRight O) (s, t) = (G - fromRight O) (s', t) ∧
      (N + fromRight R) (s, t) = (N + fromRight R) (s', t) := by
  intro s'
  have hx := h.le.trans_lt h.neg
  have hx' := h'.le.trans_lt h'.neg
  have h1 : G (s, t) = G (s', t) ∧ N (s, t) = N (s', t) := by
    obtain h1 | h1 := le_total s (1 - x₁' + r)
    · rw [show s' = max (x₁ - r) s from congrArg _ (min_eq_left h1)]
      exact h.behind s t
    · have h2 : s' = 1 - x₁' + r :=
        (congrArg _ (min_eq_right h1)).trans (max_eq_right (by linarith))
      have h3 := h.page (x := s) (by linarith) t
      have h4 := h.page (x := s') (by linarith) t
      exact ⟨h3.1.trans h4.1.symm, h3.2.2.1.trans h4.2.2.1.symm⟩
  have h2 : O (1 - s, t) = O (1 - s', t) ∧ R (1 - s, t) = R (1 - s', t) := by
    obtain h2 | h2 := le_total (x₁ - r) s
    · have h3 : 1 - s' = max (x₁' - r) (1 - s) := by
        rw [show s' = min s (1 - x₁' + r) from max_eq_right (le_min h2 (by linarith)),
          min_comm, ← max_sub_sub_left]
        ring_nf
      rw [h3]
      exact h'.behind (1 - s) t
    · have h3 : s' = x₁ - r := max_eq_left ((min_le_left _ _).trans h2)
      have h4 := h'.page (x := 1 - s) (by linarith) t
      have h5 := h'.page (x := 1 - s') (by linarith) t
      exact ⟨h4.1.trans h5.1.symm, h4.2.2.1.trans h5.2.2.1.symm⟩
  exact ⟨congrArg₂ (· - ·) h1.1 h2.1, congrArg₂ (· + ·) h1.2 h2.2⟩

/-- **The walls behind both edges** are walls of a wide strip. -/
theorem isSlowWall {x₀ x₁ x₀' x₁' : ℝ} (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hr : 0 < r)
    (h : IsEdgeWall K κ r x₀ x₁ B G G' N N') (h' : IsEdgeWall K κ r x₀' x₁' B' O O' R R') :
    IsSlowWall (2 * K) (3 * κ) r α β (B ∪ (fun x => 1 - x) ⁻¹' B') (G - fromRight O)
      (G' - fromRight O') (N + fromRight R) (N' + fromRight R') := by
  have hKr : 0 ≤ K / r := by positivity
  set b := (B ∪ (fun x => 1 - x) ⁻¹' B').indicator fun _ : ℝ => 2 * K / r with hb
  have hb1 (s : ℝ) : B.indicator (fun _ => K / r) s + B'.indicator (fun _ => K / r) (1 - s) ≤
      b s := by
    by_cases h1 : s ∈ B ∪ (fun x => 1 - x) ⁻¹' B'
    · rw [hb, indicator_of_mem h1, two_mul, add_div]
      exact add_le_add (indicator_le_self' (fun _ _ => hKr) s)
        (indicator_le_self' (fun _ _ => hKr) (1 - s))
    · rw [hb, indicator_of_notMem h1, indicator_of_notMem fun h2 => h1 (.inl h2),
        indicator_of_notMem (show 1 - s ∉ B' from fun h2 => h1 (.inr h2)), add_zero]
  have hb2 (B : Set ℝ) (s : ℝ) : 0 ≤ B.indicator (fun _ => K / r) s :=
    indicator_nonneg (fun _ _ => hKr) s
  have hG (s t : ℝ) : (G - fromRight O) (s, t) = G (s, t) - O (1 - s, t) := rfl
  have hG' (s t : ℝ) : (G' - fromRight O') (s, t) = G' (s, t) - O' (1 - s, t) := rfl
  have hN (s t : ℝ) : (N + fromRight R) (s, t) = N (s, t) + R (1 - s, t) := rfl
  have hN' (s t : ℝ) : (N' + fromRight R') (s, t) = N' (s, t) + R' (1 - s, t) := rfl
  refine ⟨fun t => ⟨?_, ?_, fun {s} hs => ?_, fun {s} hs => ?_, fun {s} hs => ?_, fun {s} hs => ?_⟩,
    fun {s} hs t => ?_, fun {s} hs t => ?_, fun {s} hs t => ?_⟩
  · exact h.measurableSet.union (h'.measurableSet.preimage (by fun_prop))
  · have h1 := (volume.measurePreserving_sub_left (1 : ℝ)).measure_preimage
      h'.measurableSet.nullMeasurableSet
    refine (measure_union_le _ _).trans ((add_le_add h.volume_le (h1.trans_le h'.volume_le)).trans
      (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  · rw [timeSlice_apply, timeSlice_apply, hG, hN, (h.page hs.1 t).1, (h.page hs.1 t).2.2.1,
      (h'.page (sub_nonneg.2 hs.2) t).1, (h'.page (sub_nonneg.2 hs.2) t).2.2.1]
    simp
  · rw [timeSlice_apply, hG, (h'.page (by linarith [hs.2]) t).1, sub_zero]
    linarith [h.mass s t, hb1 s, hb2 B' (1 - s)]
  · rw [timeSlice_apply, hG, (h.page (by linarith [hs.1]) t).1]
    linarith [h'.mass (1 - s) t, hb1 s, hb2 B s]
  · rw [timeSlice_apply, hN]
    exact (abs_add_le _ _).trans ((add_le_add (h.shear s t) (h'.shear (1 - s) t)).trans (hb1 s))
  · exact (h.hasDerivAt_mass s t).sub (h'.hasDerivAt_mass (1 - s) t)
  · exact (h.hasDerivAt_shear s t).add (h'.hasDerivAt_shear (1 - s) t)
  · have h1 : |G (s, t)| + |O (1 - s, t)| = |(G - fromRight O) (s, t)| := by
      rw [hG]
      obtain h1 | h1 := le_or_gt 0 s
      · rw [(h.page h1 t).1]
        simp
      · rw [(h'.page (by linarith) t).1]
        simp
    have h2 := add_le_add (h.rate s t) (h'.rate (1 - s) t)
    have h3 := abs_sub (G' (s, t)) (O' (1 - s, t))
    have h4 := abs_add_le (N' (s, t)) (R' (1 - s, t))
    have h5 := mul_le_mul_of_nonneg_left (hb1 s) (by positivity : 0 ≤ 3 * κ)
    rw [hG', hN', ← h1]
    linarith

/-- **The walls behind both edges are high.** -/
theorem isHighWall {q q' : Bool → ℝ} (h : IsEdgeWall K κ r (q false) (q' false) B G G' N N')
    (h' : IsEdgeWall K κ r (1 - q true) (1 - q' true) B' O O' R R')
    (hG : ∀ t, Real.log r⁻¹ ≤ ∫ x in q' false..0, G (x, t))
    (hO : ∀ t, Real.log r⁻¹ ≤ ∫ x in (1 - q' true)..0, O (x, t)) :
    IsHighWall r α β (B ∪ (fun x => 1 - x) ⁻¹' B') (G - fromRight O) q q' := by
  have hM (s t : ℝ) : (G - fromRight O) (s, t) = G (s, t) - O (1 - s, t) := rfl
  exact {
    subset := by
      rintro x (hx | hx)
      · have h1 := h.subset hx
        exact ⟨h1.1, by linarith [h1.2, h'.neg]⟩
      · have h1 : 1 - x ∈ Ico (1 - q true) 0 := h'.subset hx
        exact ⟨by linarith [h1.2, h.neg], by linarith [h1.1]⟩
    left := fun {s} hs hB t => by
      rw [hM, (h'.page (by linarith [hs.2]) t).1, sub_zero]
      exact h.high hs.2 (fun h2 => hB (.inl h2)) t
    right := fun {s} hs hB t => by
      rw [hM, (h.page (by linarith [hs.1]) t).1, zero_sub, neg_neg]
      exact h'.high (by linarith [hs.1]) (fun h2 => hB (.inr h2)) t
    static := fun {s} _ hs t => by
      obtain h1 | h1 := le_or_gt s (q false)
      · have h2 := h.neg
        rw [hM, hM, (h.barrier h1 t).1, (h'.page (by linarith) t).1, (h'.page (by linarith) 0).1]
      · have h2 : 1 - s ≤ 1 - q true := by
          by_contra! h2
          exact hs ⟨h1, by linarith⟩
        have h3 := h'.neg
        rw [hM, hM, (h'.barrier h2 t).1, (h.page (by linarith) t).1, (h.page (by linarith) 0).1]
    log_left := fun t => (hG t).trans_eq (intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (h.le.trans h.neg.le)] at hx
      show G (x, t) = G (x, t) - O (1 - x, t)
      rw [(h'.page (by linarith [hx.2]) t).1, sub_zero])
    log_right := fun t => by
      have h1 := intervalIntegral.integral_comp_sub_left (a := 1) (b := q' true)
        (fun x => O (x, t)) 1
      rw [sub_self] at h1
      refine (hO t).trans_eq (h1.symm.trans ?_)
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x hx => ?_
      replace hx : x ∈ uIcc 1 (q' true) := hx
      rw [uIcc_of_le (by linarith [h'.le, h'.neg])] at hx
      show O (1 - x, t) = -(G (x, t) - O (1 - x, t))
      rw [(h.page (by linarith [hx.1]) t).1, zero_sub, neg_neg] }

end IsEdgeWall

/-- **Walls with barriers** behind both edges, for all components. -/
theorem hasBarriers_of_isEdgeWall {d : ℕ} {K κ r α β a : ℝ} {p q q' : Fin d → Bool → ℝ}
    {B B' : Fin d → Set ℝ} {G G' N N' O O' R R' : Fin d → ℝ × ℝ →ᵇ ℝ}
    (h : ∀ i, IsEdgeWall K κ r (q i false) (q' i false) (B i) (G i) (G' i) (N i) (N' i))
    (h' : ∀ i, IsEdgeWall K κ r (1 - q i true) (1 - q' i true) (B' i) (O i) (O' i) (R i) (R' i))
    (hp : ∀ i, q i false < p i false ∧ p i false ≤ 0 ∧ 1 ≤ p i true ∧ p i true < q i true)
    (hαβ : ∀ i, α ≤ q' i false - r ∧ q' i true + r ≤ β)
    (hG : ∀ i, a ≤ ∫ x in q' i false..q i false, G i (x, 0))
    (hO : ∀ i, a ≤ ∫ x in (1 - q' i true)..(1 - q i true), O i (x, 0)) :
    HasBarriers r α β a (fun i => G i - fromRight (O i)) (fun i => N i + fromRight (R i)) p q
      q' where
  left i := ⟨(hαβ i).1, (h i).le, (hp i).1, (hp i).2.1⟩
  right i := ⟨(hp i).2.2.1, (hp i).2.2.2, by linarith [(h' i).le], (hαβ i).2⟩
  exists_left i := by
    have h0 := (h i).neg
    refine ⟨fun s => G i (min s (q i false), 0), by fun_prop, fun s =>
      ((h i).barrier (min_le_right _ _) 0).2.1, (hG i).trans_eq
        (intervalIntegral.integral_congr fun x hx => ?_), fun s hs t => ?_⟩
    · rw [uIcc_of_le (h i).le] at hx
      exact congrArg (fun y => G i (y, 0)) (min_eq_left hx.2).symm
    · obtain ⟨h1, -, h2⟩ := (h i).barrier hs.2 t
      obtain ⟨h3, -, h4, -⟩ := (h' i).page (x := 1 - s) (by linarith [hs.2]) t
      change G i (min s _, 0) ≤ G i (s, t) - O i (1 - s, t) ∧ N i (s, t) + R i (1 - s, t) = 0
      rw [min_eq_left hs.2, h1, h2, h3, h4]
      simp
  exists_right i := by
    have h0 := (h' i).neg
    refine ⟨fun s => O i (min (1 - s) (1 - q i true), 0), by fun_prop, fun s =>
      ((h' i).barrier (min_le_right _ _) 0).2.1, (hO i).trans_eq ?_, fun s hs t => ?_⟩
    · refine (intervalIntegral.integral_congr (g := fun x => O i (min x (1 - q i true), 0))
        fun x hx => ?_).trans (intervalIntegral.integral_comp_sub_left
          (fun x => O i (min x (1 - q i true), 0)) 1).symm
      rw [uIcc_of_le (h' i).le] at hx
      exact congrArg (fun y => O i (y, 0)) (min_eq_left hx.2).symm
    · have h5 : 1 - s ≤ 1 - q i true := by linarith [hs.1]
      obtain ⟨h1, -, h2⟩ := (h' i).barrier h5 t
      obtain ⟨h3, -, h4, -⟩ := (h i).page (x := s) (by linarith) t
      change O i (min (1 - s) _, 0) ≤ -(G i (s, t) - O i (1 - s, t)) ∧
        N i (s, t) + R i (1 - s, t) = 0
      rw [min_eq_left h5, h1, h2, h3, h4]
      simp

end FloerAnalysis
