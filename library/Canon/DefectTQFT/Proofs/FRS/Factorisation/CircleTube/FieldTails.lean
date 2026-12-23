/-
The picture of a sheet that is cut over the roof and under the floor of the cube.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.FieldColumns
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.FieldWindows
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PictureTails
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ValleyFraming
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Standard.Expressions
import Canon.Lemmas.DefectTQFT.FRS.Sketch.LanedExpression

/-!
# The picture of a sheet that is cut over the roof and under the floor of the cube

The pull with a valley draws the exit of each window from the level `25 ε` on, and the lower
column of each field from the way `25 ε` on, as the straight vertical over the middle of a half
of the column, framed in depth.  These are the straight ribbons which continue a drawing in the
cube through the slab of the column.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.Horseshoe.halfLine`: the straight line over a half.

## Main results

* `DefectTQFT.FRS.Horseshoe.map_roof`: the exit over the roof.
* `DefectTQFT.FRS.Horseshoe.map_floor`: the column below the floor.
* `DefectTQFT.FRS.Horseshoe.cylinder_pair`: the straight ribbons over two points.
-/

open CategoryTheory MonoidalCategory Set Filter Real RibbonGraphB
open DefectTQFT.FRS.FieldsColumn (middle)
open DefectTQFT.FrobeniusNetwork.Standard (up)
open RibbonDiagramB (boundary)
open DGGPR.Spanning (columnSlab shift)
open scoped Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

namespace Horseshoe

variable {C : Type u} [Category.{v} C] {ε l s₀ s : ℝ}

/-- The straight line over the half `b` at the levels `J`. -/
def halfLine (b : Bool) (J : Set ℝ) (X : C) : Figure C :=
  curveFigureOn J (fun t => (1 / 2, middle b, t)) (fun _ => (1, 0, 0)) 1 X

private theorem deriv_halfLine (b : Bool) (t : ℝ) :
    deriv (fun t : ℝ => ((1 / 2, middle b, t) : ℝ × ℝ × ℝ)) t = (0, 0, 1) :=
  ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk
    ((hasDerivAt_const t (middle b)).prodMk (hasDerivAt_id' t))).deriv

/-- The place of the half `b` of the column is that of the pole of the other side. -/
private theorem columnAcross_base (b : Bool) :
    columnAcross (if (!b) then 0 else π) = middle b := by
  cases b <;> simp [columnAcross_zero, columnAcross_pi, middle]

/-- The pull takes a curve to the straight line over a half, when it does so point by point,
keeping the direction and the side of the framing, and reaches all levels. -/
private theorem map_eq_halfLine (b : Bool) {I J : Set ℝ} {γ ν : ℝ → ℝ × ℝ × ℝ} (X : C)
    (hmap : ∀ t ∈ I, γ t ∈ pullDomain ε → valleyPull ε (γ t) ∈ columnSlab → ∃ L ∈ J,
      valleyPull ε (γ t) = (1 / 2, middle b, L) ∧
      (∃ r > 0, fderiv ℝ (valleyPull ε) (γ t) (deriv γ t) = (0, 0, r)) ∧
      ∃ k > 0, ∃ e, fderiv ℝ (valleyPull ε) (γ t) (ν t) = (k, 0, e))
    (hsurj : ∀ L ∈ J, L ∈ Ioo (-1 : ℝ) 2 → ∃ t ∈ I, γ t ∈ pullDomain ε ∧
      valleyPull ε (γ t) = (1 / 2, middle b, L)) :
    {z ∈ (Figure.map (valleyPull ε)
        ({z ∈ (curveFigureOn I γ ν 1 X).1 | z.1 ∈ pullDomain ε}, ∅)).1 | z.1 ∈ columnSlab} =
      {z ∈ (halfLine b J X).1 | z.1 ∈ columnSlab} := by
  ext z
  constructor
  · rintro ⟨⟨w, ⟨⟨t, ht, α, hα, β, hβ, e, rfl⟩, hdom⟩, rfl⟩, hslab⟩
    obtain ⟨L, hL, hP, ⟨r, hr, hv⟩, k, hk, f, hf⟩ := hmap t ht hdom hslab
    refine ⟨⟨L, hL, α * r, mul_pos hα hr, β * k, mul_pos hβ hk, β * f + e * r, ?_⟩, hslab⟩
    rw [deriv_halfLine]
    simp [hP, map_add, map_smul, hv, hf]
  · rintro ⟨⟨L, hL, α, hα, β, hβ, e, rfl⟩, hslab⟩
    obtain ⟨t, ht, hdom, hP⟩ := hsurj L hL hslab.2
    obtain ⟨L', -, hP', ⟨r, hr, hv⟩, k, hk, f, hf⟩ := hmap t ht hdom (by rw [hP]; exact hslab)
    refine ⟨⟨_, ⟨⟨t, ht, α / r, div_pos hα hr, β / k, div_pos hβ hk, (e - β / k * f) / r, rfl⟩,
      hdom⟩, ?_⟩, hslab⟩
    rw [deriv_halfLine]
    simp [hP, map_add, map_smul, hv, hf, hr.ne', hk.ne']

/-- A level of the slab is of a height less than `75 ε` from the middle. -/
private theorem abs_lt_of_level_mem (hε : 0 < ε) {z : ℝ}
    (h : columnLevel ε z ∈ Ioo (-1 : ℝ) 2) : |z| < 75 * ε := by
  obtain ⟨h1, h2⟩ := h
  rw [columnLevel, ← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)] at h1
  rw [columnLevel, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)] at h2
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The height of a level. -/
private theorem columnLevel_height (hε : 0 < ε) (L : ℝ) :
    columnLevel ε ((L - 1 / 2) * (50 * ε)) = L := by
  rw [columnLevel, mul_div_cancel_right₀ _ (by positivity), sub_add_cancel]

/-! ### Over the roof -/

/-- **The exit over the roof** is the straight line over its half. -/
theorem map_roof (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64) (b : Bool)
    (A : C) :
    {z ∈ (Figure.map (valleyPull ε)
        ({z ∈ (windowLine (!b) (l / 16) 0 (Ici (25 * ε / (l / 16))) A).1 | z.1 ∈ pullDomain ε},
          ∅)).1 | z.1 ∈ columnSlab} =
      {z ∈ (halfLine b (Ici 1) A).1 | z.1 ∈ columnSlab} := by
  set c := l / 16 with hc'
  have hc : 0 < c := by positivity
  have hval : ∀ t : ℝ, 20 * ε ≤ c * t → valleyPull ε (windowPlace (!b) c 0 !₂[0, t]) =
      (1 / 2, middle b, columnLevel ε (c * t)) := fun t ht => by
    have e := valleyPull_windowPlace hε hε1 (!b) (c := c) (z := !₂[0, t])
      (by simp; linarith) (by simp)
    have h0 : valleyWeight ε (0, if (!b) then 0 else π, c * t) = 0 := by
      rw [valleyWeight, shearCutoff_eq_zero hε (Or.inr (Or.inr (by
        rwa [abs_of_nonneg (by linarith)])))]
      simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
      add_zero] at e
    rw [e, h0, add_zero, columnUndo_mk, columnAcross_base]
    simp
  refine map_eq_halfLine b A (fun t ht hdom hslab => ?_) fun L hL hL2 => ?_
  · have ht' : 25 * ε ≤ c * t := (div_le_iff₀' hc).1 ht
    have hP := hval t (by linarith)
    rw [hP] at hslab
    obtain ⟨-, hlev⟩ := abs_lt.1 (abs_lt_of_level_mem hε hslab.2)
    refine ⟨columnLevel ε (c * t), ?_, hP, ⟨c / (50 * ε), by positivity, ?_⟩, 5 / 12,
      by norm_num, 0, fderiv_valleyPull_windowFraming hε hε1 hl hlε (!b) (by simp)
        (show c * !₂[(0 : ℝ), t] 1 ∈ _ by simp; constructor <;> linarith)⟩
    · rw [mem_Ici, columnLevel, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      linarith
    have hγ : HasDerivAt (fun t => windowPlace (!b) c 0 !₂[0, t]) (0, -side (!b) * c, 0) t := by
      have h : HasDerivAt (fun t : ℝ => (capAngle (!b), -side (!b) * (c * (t - 0)), (0 : ℝ)))
          (0, -side (!b) * c, 0) t :=
        (hasDerivAt_const t _).prodMk (((((hasDerivAt_id' t).sub_const 0).const_mul c).const_mul
          (-side (!b))).congr_deriv (by ring) |>.prodMk (hasDerivAt_const t 0))
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => (windowPlace_line _ _ _ t).1)
    rw [hγ.deriv]
    refine ((valleyPull_spec hε hε1 hdom).1.hasFDerivAt.comp_hasDerivAt t hγ).unique ?_
    refine ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk ((hasDerivAt_const t (middle b)).prodMk
      (((((hasDerivAt_id' t).const_mul c).congr_deriv (mul_one c)).div_const (50 * ε)).add_const
        (1 / 2)))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually
      (Ioi_mem_nhds (show 20 * ε < c * t by linarith))] with t' ht''
    exact hval t' (le_of_lt ht'')
  · have hL' : 25 * ε ≤ (L - 1 / 2) * (50 * ε) := by nlinarith [mem_Ici.1 hL]
    have e : c * ((L - 1 / 2) * (50 * ε) / c) = (L - 1 / 2) * (50 * ε) :=
      mul_div_cancel₀ _ hc.ne'
    obtain ⟨-, hlev⟩ := abs_lt.1 (abs_lt_of_level_mem hε (by rwa [columnLevel_height hε]))
    refine ⟨(L - 1 / 2) * (50 * ε) / c, (div_le_div_iff_of_pos_right hc).2 hL', ?_, ?_⟩
    · refine windowPlace_mem_pullDomain hε hε1 hl hlε (!b) (by simp) ?_
      show c * !₂[(0 : ℝ), (L - 1 / 2) * (50 * ε) / c] 1 ∈ _
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, e]
      exact ⟨by linarith, by linarith⟩
    · rw [hval _ (by rw [e]; linarith), e, columnLevel_height hε]

/-! ### Under the floor -/

/-- Far beyond a pole the core leaves the domain of the chart. -/
private theorem loopUndo_below_notMem (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b : Bool) {w : ℝ}
    (hw : 7 / 20 ≤ w) :
    loopUndo ε (capAngle b - side b * -w, 0, 0) ∉ loopDomain ε := by
  have hπ := pi_gt_three
  set θ := spiralTurn (w ^ 2)
  set xb : ℝ := if b then 0 else π with hxb
  obtain ⟨hc, hs⟩ := spiralTurn_mem (w ^ 2)
  have hwc : 0 ≤ w * cos θ := mul_nonneg (by linarith) hc
  -- before the turns
  have hp : spiralsUndo (tubeUndo (capAngle b - side b * -w, 0, 0)) =
      (-(w * sin θ), xb - side b * (w * cos θ), 0) := by
    rw [show tubeUndo (capAngle b - side b * -w, 0, 0) =
      (0, π - (capAngle b - side b * -w), 0) by simp [tubeUndo, planeSpin]]
    cases b
    · have e : spiral π (-1) (0, π - (capAngle false - side false * -w), 0) =
          (-(w * sin θ), π + w * cos θ, 0) := by
        simp [spiral, capAngle, side, planeSpin, θ]
        constructor <;> ring
      simp only [spiralsUndo, Function.comp_apply, e]
      rw [spiral_of_far _ (by nlinarith [sq_nonneg (w * sin θ)])]
      simp [xb, side]
    · simp only [spiralsUndo, Function.comp_apply]
      rw [spiral_of_far _ (c := π) (by simp [capAngle, side]; nlinarith)]
      simp [spiral, capAngle, side, planeSpin, θ, xb]
      constructor <;> ring
  obtain ⟨p, hp'⟩ : ∃ p, p = spiralsUndo (tubeUndo (capAngle b - side b * -w, 0, 0)) := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ t, t = discTurn 0 (fun η => -poleTurn ε η) (poleRadius ε) p := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t, t = discTurn π (fun η => -poleTurn ε η) (poleRadius ε) t1 := ⟨_, rfl⟩
  obtain ⟨t3, ht3⟩ : ∃ t, t = discTurn (π / 2) (fun _ => -(π / 2)) (middleRadius ε) t2 :=
    ⟨_, rfl⟩
  have hρ : ∀ t, (4 * ε) ^ 2 ≤ t → poleRadius ε t = 0 := fun t ht =>
    poleRadius_of_ge hε (by nlinarith)
  obtain ⟨b1, c1⟩ := discTurn_near (R := 4 * ε) (by linarith) hρ (c := 0)
    (φ := fun η => -poleTurn ε η) p
  obtain ⟨b2, c2⟩ := discTurn_near (R := 4 * ε) (by linarith) hρ (c := π)
    (φ := fun η => -poleTurn ε η) t1
  obtain ⟨b3, c3⟩ := discTurn_near (R := 4 * ε) (by linarith)
    (fun t ht => middleRadius_of_ge hε ht) (c := π / 2) (φ := fun _ => -(π / 2)) t2
  rw [← ht1] at b1 c1
  rw [← ht2] at b2 c2
  rw [← ht3] at b3 c3
  rw [hp] at hp'
  have hx : |t3.2.1 - (xb - side b * (w * cos θ))| ≤ 24 * ε := by
    rw [hp'] at b1
    exact (abs_sub_le _ t2.2.1 _).trans (by
      linarith [abs_sub_le t2.2.1 t1.2.1 (xb - side b * (w * cos θ))])
  have hz : |t3.2.2| ≤ 4 * ε := c3.trans (max_le (c2.trans (max_le
    (c1.trans (max_le (by rw [hp']; simpa using by positivity) le_rfl)) le_rfl)) le_rfl)
  have h1 : t3.1 = -(w * sin θ) := by rw [ht3, ht2, ht1, hp']; rfl
  have ev : loopUndo ε (capAngle b - side b * -w, 0, 0) = bendUndo ε t3 := by
    simp only [loopUndo, turnsUndo, Function.comp_apply, hp, ← hp', ← ht1, ← ht2, ← ht3]
  rw [ev]
  rintro ⟨-, ⟨x1, x2⟩, z⟩
  simp only [bendUndo] at x1 x2 z
  obtain ⟨x3, x4⟩ := abs_le.1 hx
  have hcw : w * cos θ ≤ 3 / 20 := by
    cases b <;> simp [xb, side] at x3 x4 <;> linarith
  have hsw : 3 / 10 ≤ w * sin θ := by
    have : (w * cos θ) ^ 2 + (w * sin θ) ^ 2 = w ^ 2 := by
      linear_combination w ^ 2 * cos_sq_add_sin_sq θ
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ w by linarith) hs]
  have hlow : lowerWeight (t3.1 / ε) = 1 :=
    (cubeWeights_of_low ((div_le_iff₀ hε).2 (by rw [h1]; linarith))).2
  have hcut : bendCutoff t3.2.1 = 1 := bendCutoff_of_near (by
    cases b <;> simp [xb, side] at x3 x4 <;> [right; left] <;> rw [abs_le] <;>
      constructor <;> linarith)
  rw [hlow, hcut, mul_one, mul_one, h1] at z
  linarith [(abs_lt.1 z).1, (abs_le.1 hz).2]

/-- **The column of `V` under the floor** is the straight line over its half. -/
theorem map_floor (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    (hsε : s ≤ ε / 4000) (hs₀ : s₀ < 1) (hs₀ε : (1 - s₀) ^ 2 ≤ ε / 256) (b : Bool) (X : C) :
    {z ∈ (Figure.map (valleyPull ε)
        ({z ∈ (curveFigureOn {t ∈ columnTimes s | t ≤ columnFloor ε}
            (columnStrand (!b) false l s₀) (columnFraming (!b) false s₀) 1 X).1 |
          z.1 ∈ pullDomain ε}, ∅)).1 | z.1 ∈ columnSlab} =
      {z ∈ (halfLine b (Iic 0) X).1 | z.1 ∈ columnSlab} := by
  have hπ := pi_gt_three
  have hπ4 := pi_le_four
  -- the times
  have hle : ∀ t, t ≤ columnFloor ε → t < s₀ ∧ 25 * ε ≤ columnWay t := fun t ht => by
    rw [columnFloor] at ht
    have h0 : 0 ≤ 50 * ε / π := by positivity
    have h1 : 50 * ε / π ≤ (1 - t) ^ 2 := by
      nlinarith [sq_sqrt h0, sqrt_nonneg (50 * ε / π)]
    have h2 : 50 * ε ≤ π * (1 - t) ^ 2 := (div_le_iff₀' pi_pos).1 h1
    refine ⟨?_, by rw [columnWay]; linarith⟩
    by_contra hn
    have hn' := not_lt.1 hn
    have hsq : 0 ≤ 1 - t := by linarith [sqrt_nonneg (50 * ε / π)]
    nlinarith [mul_le_mul hπ4 (show (1 - t) ^ 2 ≤ (1 - s₀) ^ 2 by nlinarith) (sq_nonneg _)
      (by norm_num)]
  have hat : ∀ t < s₀, columnStrand (!b) false l s₀ t =
      (capAngle (!b) - side (!b) * -columnWay t, 0, 0) := fun t ht => by
    rw [(columnStrand_of_le (!b) false l hs₀ ht.le).1, columnTurn_eq]
    simp [side]
  have hval : ∀ t < s₀, ε ≤ columnWay t → columnWay t ≤ 7 / 20 →
      valleyPull ε (columnStrand (!b) false l s₀ t) =
        (1 / 2, middle b, columnLevel ε (-columnWay t)) := fun t ht h1 h2 => by
    rw [hat t ht, valleyPull_below hε hε1 _ (by linarith) (by nlinarith)
      (by rw [abs_zero]; positivity), columnUndo_mk, columnAcross_base, add_zero]
    simp
  refine map_eq_halfLine b X (fun t ht hdom hslab => ?_) fun L hL hL2 => ?_
  · obtain ⟨hts, hw⟩ := hle t ht.2
    have hlt : t < 1 := hts.trans hs₀
    have hw7 : columnWay t < 7 / 20 := by
      by_contra hn
      rw [hat t hts] at hdom
      exact loopUndo_below_notMem hε hε1 _ (not_lt.1 hn) hdom.1
    have hP := hval t hts (by linarith) hw7.le
    have hq : DifferentiableAt ℝ (valleyPull ε) (columnStrand (!b) false l s₀ t) :=
      (valleyPull_spec hε hε1 hdom).1
    refine ⟨_, ?_, hP, ⟨π * (1 - t) / (50 * ε), ?_, ?_⟩, 5 / 12, by norm_num,
      -(1 / (50 * ε)), ?_⟩
    · rw [mem_Iic, columnLevel, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
      linarith
    · have : 0 < 1 - t := by linarith
      positivity
    · set γ₀ : ℝ → ℝ × ℝ × ℝ := fun t => (capAngle (!b) - side (!b) * -columnWay t, 0, 0)
      have hev : columnStrand (!b) false l s₀ =ᶠ[𝓝 t] γ₀ :=
        mem_of_superset (Iio_mem_nhds hts) hat
      have hγ₀ : HasDerivAt γ₀ (-(side (!b) * (π * (1 - t))), (0 : ℝ), (0 : ℝ)) t :=
        ((((hasDerivAt_columnWay t).fun_neg).const_mul _).const_sub _ |>.congr_deriv
          (by ring)).prodMk ((hasDerivAt_const t 0).prodMk (hasDerivAt_const t 0))
      rw [hev.deriv_eq, hγ₀.deriv]
      refine ((hq.hasFDerivAt.comp_hasDerivAt t (hγ₀.congr_of_eventuallyEq hev))).unique ?_
      refine ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk ((hasDerivAt_const t (middle b)).prodMk
        ((((hasDerivAt_columnWay t).fun_neg).congr_deriv (neg_neg _)).div_const
          (50 * ε) |>.add_const (1 / 2)))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hts, (hasDerivAt_columnWay t).continuousAt.eventually
        (Ioo_mem_nhds (show ε < columnWay t by linarith) hw7)] with t' ht' hw'
      exact hval t' ht' hw'.1.le hw'.2.le
    · rw [(columnStrand_of_le (!b) false l hs₀ hts.le).2,
        show ((0 : ℝ), (0 : ℝ), side false) = (0, 0, -1) by simp [side]]
      refine fderiv_valleyPull_eq hq ?_
      have hsm : ∀ᶠ τ in 𝓝 (0 : ℝ), τ ^ 2 + columnWay t ^ 2 ≤ 49 / 400 ∧ |τ| ≤ ε / 16 :=
        (((show Continuous fun τ : ℝ => τ ^ 2 + columnWay t ^ 2 by fun_prop).tendsto' 0 _
          (by simp)).eventually (Iic_mem_nhds (show columnWay t ^ 2 < 49 / 400 by nlinarith))).and
            ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
              (Iic_mem_nhds (by positivity)))
      refine HasDerivAt.congr_of_eventuallyEq (f := fun τ : ℝ =>
        ((5 / 12 * τ + 1 / 2, middle b, columnLevel ε (-columnWay t - τ)) : ℝ × ℝ × ℝ)) ?_ ?_
      · refine HasDerivAt.prodMk (by simpa using
          ((hasDerivAt_id' (0 : ℝ)).const_mul (5 / 12 : ℝ)).add_const (1 / 2 : ℝ))
          ((hasDerivAt_const _ _).prodMk ?_)
        exact ((((hasDerivAt_id' (0 : ℝ)).const_sub _).div_const _).add_const _).congr_deriv
          (by ring)
      filter_upwards [hsm] with τ hτ
      rw [hat t hts, show ((capAngle (!b) - side (!b) * -columnWay t, (0 : ℝ), (0 : ℝ)) +
          τ • ((0 : ℝ), (0 : ℝ), (-1 : ℝ))) =
          (capAngle (!b) - side (!b) * -columnWay t, 0, -τ) by simp,
        valleyPull_below hε hε1 _ (by linarith) (by rw [neg_sq, neg_sq]; exact hτ.1)
          (by rw [abs_neg]; exact hτ.2), columnUndo_mk, columnAcross_base, neg_neg,
        ← sub_eq_add_neg]
  · obtain ⟨w, hw⟩ : ∃ w, w = -((L - 1 / 2) * (50 * ε)) := ⟨_, rfl⟩
    have hlev : columnLevel ε (-w) = L := by rw [hw, neg_neg, columnLevel_height hε]
    have hw1 : 25 * ε ≤ w := by nlinarith [mem_Iic.1 hL]
    obtain ⟨hw2, -⟩ := abs_lt.1 (abs_lt_of_level_mem hε (by rwa [hlev]))
    have h0 : 0 ≤ 2 * w / π := by
      have : 0 ≤ w := by linarith
      positivity
    have hway : columnWay (1 - √(2 * w / π)) = w := by
      rw [columnWay, sub_sub_cancel, sq_sqrt h0]
      field_simp
    have hfl : 1 - √(2 * w / π) ≤ columnFloor ε := by
      have : √(50 * ε / π) ≤ √(2 * w / π) :=
        sqrt_le_sqrt ((div_le_div_iff_of_pos_right pi_pos).2 (by linarith))
      rw [columnFloor]
      linarith
    have h1 : 2 * w / π ≤ 1 - s := (div_le_iff₀ pi_pos).2 (by nlinarith)
    obtain ⟨hts, -⟩ := hle _ hfl
    have ht : 1 - √(2 * w / π) ∈ columnTimes s := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · linarith [sqrt_le_one.2 ((div_le_iff₀ pi_pos).2 (by linarith : 2 * w ≤ 1 * π))]
      · linarith [sqrt_nonneg (2 * w / π)]
      · rwa [sub_sub_cancel, sq_sqrt h0]
    refine ⟨1 - √(2 * w / π), ⟨ht, hfl⟩, columnStrand_mem_pullDomain hε hε1 hl hlε hs₀ hs₀ε
      (!b) false ht (Or.inr ?_), ?_⟩
    · rw [hway]
      linarith
    · rw [hval _ hts (by rw [hway]; linarith) (by rw [hway]; linarith), hway, hlev]

/-! ### The straight ribbons -/

/-- **The straight ribbons over two points**, continued below and above the cube. -/
theorem cylinder_pair [MonoidalCategory C] [RightRigidCategory C] (X Y : C) :
    ({z ∈ ((boundary (up X ⊗ up Y)).cylinder.map (shift (-1))).1 | z.1 ∈ columnSlab} =
        {z ∈ (halfLine false (Iic 0) X).1 ∪ (halfLine true (Iic 0) Y).1 | z.1 ∈ columnSlab}) ∧
      ({z ∈ ((boundary (up X ⊗ up Y)).cylinder.map (shift 1)).1 | z.1 ∈ columnSlab} =
        {z ∈ (halfLine false (Ici 1) X).1 ∪ (halfLine true (Ici 1) Y).1 | z.1 ∈ columnSlab}) := by
  have hpts : (boundary (up X ⊗ up Y)).pts =
      {((1 / 2, middle false), (1, 0), X, true), ((1 / 2, middle true), (1, 0), Y, true)} :=
    IsLaned.boundary_pair X Y
  have hd : ∀ (a : ℝ) (p v : ℝ × ℝ × ℝ), fderiv ℝ (shift a) p v = v := fun a p v => by
    have h : shift a = fun p : ℝ × ℝ × ℝ => p + ((0 : ℝ), (0 : ℝ), a) :=
      funext fun p => by simp [shift, Prod.ext_iff]
    rw [h, fderiv_add_const, fderiv_fun_id]
    rfl
  have key : ∀ (a : ℝ) (J : Set ℝ), (∀ L ∈ Ioo (-1 : ℝ) 2, L ∈ J ↔ L - a ∈ Icc (0 : ℝ) 1) →
      {z ∈ ((boundary (up X ⊗ up Y)).cylinder.map (shift a)).1 | z.1 ∈ columnSlab} =
        {z ∈ (halfLine false J X).1 ∪ (halfLine true J Y).1 | z.1 ∈ columnSlab} := by
    intro a J hJ
    ext z
    constructor
    · rintro ⟨⟨w, ⟨p, hp, t, ht, α, hα, β, hβ, e, rfl⟩, rfl⟩, hslab⟩
      have hJ' : t + a ∈ J := (hJ (t + a) hslab.2).2 (by simpa using ht)
      rw [hpts] at hp
      refine ⟨?_, hslab⟩
      rcases hp with rfl | rfl
      on_goal 1 => refine Or.inl ?_
      on_goal 2 => refine Or.inr ?_
      all_goals
        refine ⟨t + a, hJ', α, hα, β, hβ, e, ?_⟩
        rw [deriv_halfLine]
        simp [hd, shift, outward]
    · rintro ⟨hz, hslab⟩
      refine ⟨?_, hslab⟩
      rcases hz with ⟨L, hL, α, hα, β, hβ, e, rfl⟩ | ⟨L, hL, α, hα, β, hβ, e, rfl⟩
      on_goal 1 => refine ⟨_, ⟨((1 / 2, middle false), (1, 0), X, true), by simp [hpts],
        L - a, (hJ _ hslab.2).1 hL, α, hα, β, hβ, e, rfl⟩, ?_⟩
      on_goal 2 => refine ⟨_, ⟨((1 / 2, middle true), (1, 0), Y, true), by simp [hpts],
        L - a, (hJ _ hslab.2).1 hL, α, hα, β, hβ, e, rfl⟩, ?_⟩
      all_goals
        rw [deriv_halfLine]
        simp [hd, shift, outward]
  exact ⟨key _ _ fun L hL => ⟨fun h => ⟨by linarith [hL.1], by linarith [mem_Iic.1 h]⟩,
      fun h => mem_Iic.2 (by linarith [h.2])⟩,
    key _ _ fun L hL => ⟨fun h => ⟨by linarith [mem_Ici.1 h], by linarith [hL.2]⟩,
      fun h => mem_Ici.2 (by linarith [h.1])⟩⟩

end Horseshoe

end DefectTQFT.FRS

end
