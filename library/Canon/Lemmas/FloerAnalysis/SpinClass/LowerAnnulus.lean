/-
Annuli about the lower circles: exits of small cylinders about the saddles.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.LowerFlow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Compactness.Compact

/-!
# Annuli about the lower circles

About a saddle whose stable line is the first axis take the cylinders of radius `R` about that
axis.  If the lower circle is compact and not empty, the whole equator of the cylinder reaches
the level and its exit is the circle; a short cylinder then exits one to one onto a
neighbourhood of the circle in the level.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.equator_mem_crossing`
* `FloerAnalysis.SpinClass.LowerFlow.mem_circle_iff`
* `FloerAnalysis.SpinClass.LowerFlow.exists_annulus`
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace FloerAnalysis.SpinClass

/-- The point of the cylinder of radius `R` about the first axis. -/
def cylPoint (R δ θ : ℝ) : R3 := !₂[δ, R * Real.cos θ, R * Real.sin θ]

/-- The cylinder depends continuously on its parameters. -/
theorem continuous_cylPoint (R : ℝ) : Continuous fun p : ℝ × ℝ => cylPoint R p.1 p.2 := by
  unfold cylPoint
  fun_prop

/-- It is periodic in the angle. -/
theorem cylPoint_add_two_pi (R δ θ : ℝ) : cylPoint R δ (θ + 2 * Real.pi) = cylPoint R δ θ := by
  simp [cylPoint, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The size of a point of the cylinder. -/
theorem norm_cylPoint_le {R δ θ : ℝ} (hR : 0 ≤ R) : ‖cylPoint R δ θ‖ ≤ |δ| + R := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  simp only [cylPoint, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [Real.sin_sq_add_cos_sq θ, mul_nonneg (abs_nonneg δ) hR, sq_abs δ]

/-- The equator has radius `R`. -/
theorem norm_equator {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) : ‖cylPoint R 0 θ‖ = R := by
  rw [EuclideanSpace.norm_eq]
  simp only [cylPoint, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [show (0 : ℝ) ^ 2 + (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 = R ^ 2 by
    linear_combination R ^ 2 * Real.sin_sq_add_cos_sq θ, Real.sqrt_sq hR]

/-- The diagonal exponents of a saddle of index one on the coordinates. -/
theorem expDiag_saddle (t : ℝ) (y : R3) : expDiag ![-1, 1, 1] t y =
    !₂[Real.exp (-t) * y 0, Real.exp t * y 1, Real.exp t * y 2] := by
  ext i
  fin_cases i <;> simp [expDiag]

/-- The exponentials of a saddle grow at most like the exponential of the time. -/
theorem norm_expDiag_saddle_le (t : ℝ) (y : R3) :
    ‖expDiag ![-1, 1, 1] t y‖ ≤ Real.exp |t| * ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq (Real.exp_pos |t|).le,
    ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [expDiag, PiLp.toLp_apply, norm_mul, mul_pow, Real.norm_eq_abs, Real.abs_exp]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.2 ?_) 2) (sq_nonneg _)
  fin_cases i <;> simp [neg_le_abs, le_abs_self]

/-- Every point off the axis has an angle. -/
theorem exists_angle (y : R3) : ∃ r θ : ℝ, 0 ≤ r ∧ y = cylPoint r (y 0) θ := by
  refine ⟨‖(⟨y 1, y 2⟩ : ℂ)‖, Complex.arg ⟨y 1, y 2⟩, norm_nonneg _, ?_⟩
  ext i
  fin_cases i
  · simp [cylPoint]
  · simp [cylPoint]
  · simp [cylPoint]

namespace LowerFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {w : ∀ q : M, TangentSpace (𝓡 3) q} (F : LowerFlow w g) (i : Fin g)

/-- A radius at a saddle: the ball of three times the radius is in the chart and below. -/
def IsRadius (R : ℝ) : Prop :=
  0 < R ∧ ∀ y ∈ ball (0 : R3) (3 * R), y ∈ (F.e i).target ∧ F.f ((F.e i).symm y) < F.c

/-- The point of the manifold with given cylinder coordinates at a saddle. -/
def cyl (R : ℝ) (p : ℝ × ℝ) : M := (F.e i).symm (cylPoint R p.1 p.2)

/-- Its exit. -/
def annulus (R : ℝ) (p : ℝ × ℝ) : M := F.exit (F.cyl i R p)

/-- Radii exist. -/
theorem exists_isRadius : ∃ R, F.IsRadius i R := by
  have h0 : (0 : R3) ∈ (F.e i).target := F.e_a i ▸ (F.e i).map_source (F.mem_e i)
  have hlow : ∀ᶠ y in 𝓝 (0 : R3), F.f ((F.e i).symm y) < F.c := by
    refine (F.f_smooth.continuous.continuousAt.comp ((F.e i).continuousAt_symm h0)).eventually
      (gt_mem_nhds ?_)
    show F.f ((F.e i).symm 0) < F.c
    rw [← F.e_a i, (F.e i).left_inv (F.mem_e i)]
    exact F.a_lt i
  obtain ⟨r, hr, hsub⟩ :=
    eventually_nhds_iff_ball.1 ((Filter.eventually_mem_set.2 ((F.e i).open_target.mem_nhds h0)).and hlow)
  exact ⟨r / 3, by linarith, fun y hy => hsub y (by rwa [mul_div_cancel₀ r (by norm_num)] at hy)⟩

variable {F} {i} {R : ℝ} (hR : F.IsRadius i R)
include hR

/-- The cylinder of the parameters less than `R` is in the ball. -/
theorem norm_cylPoint_lt {δ : ℝ} (hδ : |δ| ≤ R) (θ : ℝ) : ‖cylPoint R δ θ‖ < 3 * R :=
  (norm_cylPoint_le hR.1.le).trans_lt (by linarith [hR.1])

/-- The cylinder depends continuously on the parameters. -/
theorem continuousAt_cyl {p : ℝ × ℝ} (hp : |p.1| ≤ R) : ContinuousAt (F.cyl i R) p :=
  ContinuousAt.comp (f := fun p : ℝ × ℝ => cylPoint R p.1 p.2)
    ((F.e i).continuousAt_symm (hR.2 _ (mem_ball_zero_iff.2 (norm_cylPoint_lt hR hp p.2))).1)
    (continuous_cylPoint R).continuousAt

/-- A point of the ball other than the saddle is no zero. -/
theorem ne_zero_of_ball {y : R3} (hy : y ∈ ball 0 (3 * R)) (h0 : y ≠ 0) :
    w ((F.e i).symm y) ≠ 0 := fun h => by
  have ht := (hR.2 y hy).1
  have h1 := (F.linear i).2 _ ((F.e i).map_target ht)
  rw [(F.e i).right_inv ht] at h1
  have h1' : mfderiv (𝓡 3) (𝓡 3) (F.e i) ((F.e i).symm y) (w ((F.e i).symm y)) = 0 := by
    rw [h]
    exact ContinuousLinearMap.map_zero _
  replace h1 := h1'.symm.trans h1
  refine h0 (PiLp.ext fun k => ?_)
  have h2 : (0 : ℝ) = (![-1, 1, 1] : Fin 3 → ℝ) k * y k :=
    congrArg (fun v : R3 => v k) h1
  fin_cases k <;> simpa using h2.symm

variable [T2Space M]

/-- The flow near the saddle. -/
theorem flow_saddle {y : R3} {t : ℝ} (h : Real.exp |t| * ‖y‖ < 3 * R) :
    F.Θ t ((F.e i).symm y) = (F.e i).symm (expDiag ![-1, 1, 1] t y) := by
  obtain ⟨d, hd, hdy⟩ : ∃ d > (0 : ℝ), Real.exp (|t| + d) * ‖y‖ < 3 * R := by
    have hc : ContinuousAt (fun d : ℝ => Real.exp (|t| + d) * ‖y‖) 0 := by fun_prop
    exact ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      ((hc.eventually (gt_mem_nhds (by simpa using h))).filter_mono nhdsWithin_le_nhds)).exists
  have := (F.linear i).eq_symm F.field_smooth (F.integral ((F.e i).symm y)) (u := y)
    (a := -(|t| + d)) (b := |t| + d) (t₀ := 0)
    ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩ (F.flow_zero _) (fun s hs => ?_) t
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  · rwa [sub_zero] at this
  · rw [sub_zero]
    refine (hR.2 _ (mem_ball_zero_iff.2 ((norm_expDiag_saddle_le s y).trans_lt
      (lt_of_le_of_lt ?_ hdy)))).1
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (abs_lt.2 hs).le) (norm_nonneg y)

/-- The flow backwards in the unstable plane. -/
theorem flow_plane {y : R3} (hy : y ∈ ball 0 (3 * R)) (h0 : y 0 = 0) {t : ℝ} (ht : t ≤ 0) :
    F.Θ t ((F.e i).symm y) = (F.e i).symm (Real.exp t • y) := by
  rw [mem_ball_zero_iff] at hy
  obtain ⟨d, hd, hdy⟩ : ∃ d > (0 : ℝ), Real.exp d * ‖y‖ < 3 * R := by
    have hc : ContinuousAt (fun d : ℝ => Real.exp d * ‖y‖) 0 := by fun_prop
    exact ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      ((hc.eventually (gt_mem_nhds (by simpa using hy))).filter_mono nhdsWithin_le_nhds)).exists
  have he : ∀ s, expDiag ![-1, 1, 1] s y = Real.exp s • y := fun s => by
    simpa using expDiag_eq_smul (c := 1) (y := y) (fun k => by fin_cases k <;> simp [h0]) s
  have := (F.linear i).eq_symm F.field_smooth (F.integral ((F.e i).symm y)) (u := y)
    (a := t - 1) (b := d) (t₀ := 0)
    ⟨by linarith, hd⟩ (F.flow_zero _) (fun s hs => ?_) t ⟨by linarith, by linarith⟩
  · rwa [sub_zero, he] at this
  · rw [sub_zero, he]
    refine (hR.2 _ (mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ hdy))).1
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hs.2.le) (norm_nonneg y)

/-- The unstable plane flows back to the saddle. -/
theorem tendsto_plane {y : R3} (hy : y ∈ ball 0 (3 * R)) (h0 : y 0 = 0) :
    Tendsto (fun t => F.Θ t ((F.e i).symm y)) atBot (𝓝 (F.a i)) := by
  have h1 : Tendsto (fun t => (F.e i).symm (Real.exp t • y)) atBot (𝓝 (F.a i)) := by
    have h2 : Tendsto (fun t => Real.exp t • y) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.smul_const y
    have h3 := ((F.e i).continuousAt_symm
      (hR.2 0 (mem_ball_self (by linarith [hR.1]))).1).tendsto.comp h2
    rwa [← F.e_a i, (F.e i).left_inv (F.mem_e i)] at h3
  exact h1.congr' ((eventually_le_atBot 0).mono fun t ht => (flow_plane hR hy h0 ht).symm)

/-- An equator point which reaches the level does so on the circle. -/
theorem equator_exit_mem_circle {θ : ℝ} (h : F.cyl i R (0, θ) ∈ F.crossing) :
    F.annulus i R (0, θ) ∈ F.circle i := by
  refine ⟨F.exit_mem_level h, ?_⟩
  have hlim := (tendsto_plane hR (y := cylPoint R 0 θ) (mem_ball_zero_iff.2
    (norm_cylPoint_lt hR (by simp [hR.1.le]) θ)) (by simp [cylPoint])).comp
    (tendsto_atBot_add_const_right atBot (F.time (F.cyl i R (0, θ))) tendsto_id)
  refine hlim.congr fun t => ?_
  show F.Θ (t + _) _ = F.Θ t (F.Θ _ _)
  rw [F.flow_add]
  rfl

/-- Every point of the circle is the exit of an equator point. -/
theorem exists_equator {q : M} (hq : q ∈ F.circle i) :
    ∃ θ, F.cyl i R (0, θ) ∈ F.crossing ∧ F.annulus i R (0, θ) = q := by
  have h3 : (0 : ℝ) < 3 * R := by linarith [hR.1]
  obtain ⟨T, hT0, hT⟩ := exists_ray_atBot (F.linear i) (fun k => by fin_cases k <;> simp)
    (F.mem_e i) (F.e_a i) (F.integral q) hq.2
  set u := F.e i (F.Θ T q) with hu
  have hu0 : u 0 = 0 := hT0 0 rfl
  have hune : u ≠ 0 := fun h => F.ne_zero_of_level hq.1 (by
    have h1 : F.Θ T q = F.a i := (F.e i).injOn (hT T le_rfl).1 (F.mem_e i) (by
      rw [F.e_a, ← hu, h])
    have h2 := congrArg (F.Θ (-T)) h1
    rw [F.flow_neg, F.flow_of_zero (F.field_a i)] at h2
    rw [h2]
    exact F.field_a i)
  obtain ⟨r, θ, hr, hθ⟩ := exists_angle u
  rw [hu0] at hθ
  have hrpos : 0 < r := hr.lt_of_ne fun h => hune (by
    rw [hθ, ← h]
    ext k
    fin_cases k <;> simp [cylPoint])
  obtain ⟨t, htT, htR⟩ : ∃ t ≤ T, Real.exp (t - T) * r ≤ R := by
    refine ⟨T + min 0 (Real.log (R / r)), by simp, ?_⟩
    rw [add_sub_cancel_left, ← le_div_iff₀ hrpos]
    exact (Real.exp_le_exp.2 (min_le_right _ _)).trans_eq (Real.exp_log (div_pos hR.1 hrpos))
  set k := Real.exp (t - T) * r with hk
  have hk0 : 0 < k := mul_pos (Real.exp_pos _) hrpos
  have hpoint : F.Θ t q = (F.e i).symm (cylPoint k 0 θ) := by
    have h := hT t htT
    rw [← (F.e i).left_inv h.1, h.2, hθ]
    congr 1
    ext j
    fin_cases j <;> simp [cylPoint, hk, mul_assoc]
  have hflow : F.Θ (Real.log (k / R)) (F.cyl i R (0, θ)) = F.Θ t q := by
    rw [hpoint, cyl, flow_plane hR (mem_ball_zero_iff.2 (norm_cylPoint_lt hR (by simp [hR.1.le]) θ))
      (by simp [cylPoint]) (Real.log_nonpos (div_nonneg hk0.le hR.1.le) ((div_le_one hR.1).2 htR)),
      Real.exp_log (div_pos hk0 hR.1)]
    congr 1
    ext j
    fin_cases j <;> simp [cylPoint] <;> field_simp [hR.1.ne']
  have hsum : F.f (F.Θ (-t + Real.log (k / R)) (F.cyl i R (0, θ))) = F.c := by
    rw [F.flow_add, hflow, F.flow_neg]
    exact hq.1
  refine ⟨θ, ⟨_, hsum⟩, ?_⟩
  rw [annulus, F.exit_eq hsum, F.flow_add, hflow, F.flow_neg]

variable (hC : IsCompact (F.circle i)) (hne : (F.circle i).Nonempty)
include hC hne

/-- **The equator reaches the level.** -/
theorem equator_mem_crossing (θ : ℝ) : F.cyl i R (0, θ) ∈ F.crossing := by
  have hball : ∀ θ, cylPoint R 0 θ ∈ ball (0 : R3) (3 * R) := fun θ =>
    mem_ball_zero_iff.2 (norm_cylPoint_lt hR (by simp [hR.1.le]) θ)
  have hw : ∀ θ, w (F.cyl i R (0, θ)) ≠ 0 := fun θ => ne_zero_of_ball hR (hball θ) fun h => by
    have := norm_equator hR.1.le θ
    rw [h, norm_zero] at this
    exact hR.1.ne this
  -- a value between those of the saddle and of the equator
  have hlt : ∀ θ, F.f (F.a i) < F.f (F.cyl i R (0, θ)) := fun θ => by
    have hm := F.strictMono_flow (hw θ)
    have hl := (F.f_smooth.continuous.tendsto _).comp
      (tendsto_plane hR (hball θ) (y := cylPoint R 0 θ) (by simp [cylPoint]))
    calc F.f (F.a i) ≤ F.f (F.Θ (-1) (F.cyl i R (0, θ))) := hm.monotone.le_of_tendsto hl (-1)
      _ < F.f (F.Θ 0 (F.cyl i R (0, θ))) := hm (by norm_num)
      _ = _ := by rw [F.flow_zero]
  have hcont : Continuous fun θ : ℝ => F.cyl i R (0, θ) := continuous_iff_continuousAt.2 fun θ =>
    (continuousAt_cyl hR (p := (0, θ)) (by simp [hR.1.le])).comp
      (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨θ₀, -, hθ₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 Real.two_pi_pos.le)
    (F.f_smooth.continuous.comp hcont).continuousOn
  have hmin : ∀ θ, F.f (F.cyl i R (0, θ₀)) ≤ F.f (F.cyl i R (0, θ)) := fun θ => by
    obtain ⟨θ', hθ', e⟩ := (show Function.Periodic (fun θ => F.cyl i R (0, θ)) (2 * Real.pi) from
      fun θ => by simp only [cyl, cylPoint_add_two_pi]).exists_mem_Ico₀ Real.two_pi_pos θ
    rw [e]
    exact hθ₀ ⟨hθ'.1, hθ'.2.le⟩
  obtain ⟨m, hm₁, hm₂⟩ := exists_between (hlt θ₀)
  obtain ⟨n, hn⟩ := hC.elim_directed_cover (fun n : ℕ => {q | F.f (F.Θ (-(n : ℝ)) q) < m})
    (fun n => isOpen_lt (F.f_smooth.continuous.comp (F.continuous_flow_at _)) continuous_const)
    (fun q hq => by
      obtain ⟨n, hn⟩ := (((F.f_smooth.continuous.tendsto _).comp (hq.2.comp
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))).eventually
        (gt_mem_nhds hm₁)).exists
      exact mem_iUnion.2 ⟨n, hn⟩)
    (Monotone.directed_le fun k n hkn q (hq : F.f _ < m) => by
      refine lt_of_le_of_lt ?_ hq
      by_cases h0 : w q = 0
      · rw [F.flow_of_zero h0, F.flow_of_zero h0]
      · exact (F.strictMono_flow h0).monotone (by simp [hkn]))
  set S : Set M := (fun a : ℝ × M => F.Θ a.1 a.2) '' (Icc (-(n : ℝ)) 0 ×ˢ F.circle i)
  have hS : IsClosed S := ((isCompact_Icc.prod hC).image F.continuous_flow).isClosed
  have hU : {θ | F.cyl i R (0, θ) ∈ F.crossing} = {θ | F.cyl i R (0, θ) ∈ S} := by
    ext θ
    refine ⟨fun (h : _ ∈ F.crossing) => ?_, ?_⟩
    · have hq := equator_exit_mem_circle hR h
      have hb : F.cyl i R (0, θ) ∈ F.below := (hR.2 _ (hball θ)).2.le
      have hback : F.Θ (-F.time (F.cyl i R (0, θ))) (F.annulus i R (0, θ)) = F.cyl i R (0, θ) :=
        F.flow_neg _ _
      refine ⟨(-F.time (F.cyl i R (0, θ)), F.annulus i R (0, θ)),
        ⟨⟨?_, neg_nonpos.2 (F.time_nonneg hb h)⟩, hq⟩, hback⟩
      by_contra hgt
      have h1 := F.strictMono_flow (F.ne_zero_of_level hq.1) (not_le.1 hgt)
      simp only [hback] at h1
      exact absurd (hm₂.trans_le (hmin θ)) (not_lt.2 (h1.le.trans (le_of_lt (hn hq))))
    · rintro ⟨⟨t, q⟩, ⟨-, hq⟩, e⟩
      show F.cyl i R (0, θ) ∈ F.crossing
      rw [← e]
      exact F.flow_mem_crossing (F.mem_crossing_of_level hq.1) t
  have hclopen : IsClopen {θ | F.cyl i R (0, θ) ∈ F.crossing} :=
    ⟨hU ▸ hS.preimage hcont, F.isOpen_crossing.preimage hcont⟩
  obtain ⟨q, hq⟩ := hne
  obtain ⟨θ', hθ', -⟩ := exists_equator hR hq
  have h := hclopen.eq_univ ⟨θ', hθ'⟩
  exact (eq_univ_iff_forall.1 h θ : _)

/-- The circle is the exit of the equator. -/
theorem mem_circle_iff {q : M} : q ∈ F.circle i ↔ ∃ θ, F.annulus i R (0, θ) = q :=
  ⟨fun h => (exists_equator hR h).imp fun _ h => h.2,
    fun ⟨θ, e⟩ => e ▸ equator_exit_mem_circle hR (equator_mem_crossing hR hC hne θ)⟩

omit hC hne in
/-- Points of the cylinder with one exit a short time apart are equal. -/
theorem eq_of_flow {δ θ δ' θ' t : ℝ} (hδ : |δ| ≤ R / 2) (hδ' : |δ'| ≤ R / 2)
    (ht : Real.exp |t| < 2) (h : F.Θ t (F.cyl i R (δ, θ)) = F.cyl i R (δ', θ')) :
    t = 0 ∧ cylPoint R δ θ = cylPoint R δ' θ' := by
  have hn := norm_cylPoint_le (R := R) (δ := δ) (θ := θ) hR.1.le
  have hb : Real.exp |t| * ‖cylPoint R δ θ‖ < 3 * R :=
    calc Real.exp |t| * ‖cylPoint R δ θ‖ ≤ Real.exp |t| * (3 / 2 * R) :=
          mul_le_mul_of_nonneg_left (hn.trans (by linarith)) (Real.exp_pos _).le
      _ < 2 * (3 / 2 * R) := mul_lt_mul_of_pos_right ht (by linarith [hR.1])
      _ = 3 * R := by ring
  rw [cyl, flow_saddle hR hb] at h
  have heq := (F.e i).symm.injOn
    (hR.2 _ (mem_ball_zero_iff.2 ((norm_expDiag_saddle_le _ _).trans_lt hb))).1
    (hR.2 _ (mem_ball_zero_iff.2 (norm_cylPoint_lt hR (by linarith [hR.1]) θ'))).1 h
  have h1 := congrArg (fun v : R3 => v 1) heq
  have h2 := congrArg (fun v : R3 => v 2) heq
  simp [expDiag_saddle, cylPoint] at h1 h2
  have ht0 : t = 0 := by
    have hsq : Real.exp t ^ 2 = 1 := by
      have : Real.exp t ^ 2 * R ^ 2 = 1 * R ^ 2 := by
        linear_combination (Real.exp t * (R * Real.cos θ) + R * Real.cos θ') * h1 +
          (Real.exp t * (R * Real.sin θ) + R * Real.sin θ') * h2 -
          Real.exp t ^ 2 * R ^ 2 * Real.sin_sq_add_cos_sq θ + R ^ 2 * Real.sin_sq_add_cos_sq θ'
      exact mul_right_cancel₀ (pow_ne_zero 2 hR.1.ne') this
    rcases sq_eq_one_iff.1 hsq with h | h
    · exact (Real.exp_eq_one_iff t).1 h
    · exact absurd h (by linarith [Real.exp_pos t])
  refine ⟨ht0, ?_⟩
  rw [← heq, ht0]
  ext k
  fin_cases k <;> simp [expDiag_saddle]

omit hC hne in
/-- The exit tells the points of the equator apart. -/
theorem equator_injective {θ θ' : ℝ} (h : F.annulus i R (0, θ) = F.annulus i R (0, θ')) :
    cylPoint R 0 θ = cylPoint R 0 θ' := by
  wlog hle : F.time (F.cyl i R (0, θ)) ≤ F.time (F.cyl i R (0, θ')) generalizing θ θ'
  · exact (this h.symm (le_of_not_ge hle)).symm
  set t := F.time (F.cyl i R (0, θ)) - F.time (F.cyl i R (0, θ'))
  have hf : F.Θ t (F.cyl i R (0, θ)) = F.cyl i R (0, θ') := by
    rw [show t = -F.time (F.cyl i R (0, θ')) + F.time (F.cyl i R (0, θ)) by ring, F.flow_add]
    show F.Θ _ (F.annulus i R (0, θ)) = _
    rw [h]
    exact F.flow_neg _ _
  have hball : ∀ θ, cylPoint R 0 θ ∈ ball (0 : R3) (3 * R) := fun θ =>
    mem_ball_zero_iff.2 (norm_cylPoint_lt hR (by simp [hR.1.le]) θ)
  rw [cyl, flow_plane hR (hball θ) (by simp [cylPoint]) (by simp only [t]; linarith)] at hf
  have heq := (F.e i).symm.injOn (hR.2 _ (mem_ball_zero_iff.2 (by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le, norm_equator hR.1.le]
    nlinarith [Real.exp_le_one_iff.2 (show t ≤ 0 by simp only [t]; linarith), hR.1]))).1
    (hR.2 _ (hball θ')).1 hf
  have hnorm := congrArg norm heq
  rw [norm_smul, norm_equator hR.1.le, norm_equator hR.1.le,
    Real.norm_of_nonneg (Real.exp_pos t).le] at hnorm
  rw [← heq, show Real.exp t = 1 from mul_right_cancel₀ hR.1.ne' (hnorm.trans (one_mul R).symm),
    one_smul]

/-- The continuous exit of a short cylinder. -/
theorem exists_annulus : ∃ ε, 0 < ε ∧ ε ≤ R / 2 ∧
    (∀ δ θ, |δ| ≤ ε → F.cyl i R (δ, θ) ∈ F.crossing) ∧
    (∀ δ θ δ' θ', |δ| ≤ ε → |δ'| ≤ ε → F.annulus i R (δ, θ) = F.annulus i R (δ', θ') →
      cylPoint R δ θ = cylPoint R δ' θ') := by
  have hπ := Real.two_pi_pos
  have hper : ∀ δ θ, ∃ θ' ∈ Icc (0 : ℝ) (2 * Real.pi),
      cylPoint R δ θ = cylPoint R δ θ' := fun δ θ => by
    obtain ⟨θ', hθ', e⟩ := (show Function.Periodic (cylPoint R δ) (2 * Real.pi) from
      cylPoint_add_two_pi R δ).exists_mem_Ico₀ hπ θ
    exact ⟨θ', ⟨hθ'.1, hθ'.2.le⟩, e⟩
  have hcy : ∀ θ, ContinuousAt (F.cyl i R) (0, θ) := fun θ =>
    continuousAt_cyl hR (by simp [hR.1.le])
  have hex : ∀ θ, ContinuousAt (F.annulus i R) (0, θ) := fun θ =>
    (F.continuousAt_exit (equator_mem_crossing hR hC hne θ)).comp (hcy θ)
  have htm : ∀ θ, ContinuousAt (fun p => F.time (F.cyl i R p)) (0, θ) := fun θ =>
    (F.continuousAt_time (equator_mem_crossing hR hC hne θ)).comp (hcy θ)
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), F.cyl i R (δ, θ) ∈ F.crossing :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ =>
      (hcy θ).eventually (F.isOpen_crossing.mem_nhds (equator_mem_crossing hR hC hne θ))
  have h2 : ∀ᶠ d in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ a ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi),
      F.annulus i R (d.1, a.1) = F.annulus i R (d.2, a.2) →
        Real.exp |F.time (F.cyl i R (d.1, a.1)) - F.time (F.cyl i R (d.2, a.2))| < 2 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun a _ => ?_
    have hfst : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.2.1)) ((0, 0), a) := by
      fun_prop
    have hsnd : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.2, z.2.2)) ((0, 0), a) := by
      fun_prop
    have e1 := ContinuousAt.comp (g := F.annulus i R)
      (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.2.1)) (x := ((0, 0), a)) (hex a.1) hfst
    have e2 := ContinuousAt.comp (g := F.annulus i R)
      (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.2, z.2.2)) (x := ((0, 0), a)) (hex a.2) hsnd
    by_cases h : F.annulus i R (0, a.1) = F.annulus i R (0, a.2)
    · have hc := equator_injective hR h
      have t1 := ContinuousAt.comp (g := fun p => F.time (F.cyl i R p))
        (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.2.1)) (x := ((0, 0), a)) (htm a.1) hfst
      have t2 := ContinuousAt.comp (g := fun p => F.time (F.cyl i R p))
        (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.2, z.2.2)) (x := ((0, 0), a)) (htm a.2) hsnd
      refine (((Real.continuous_exp.continuousAt.comp
        (continuous_abs.continuousAt.comp (t1.sub t2)))).eventually (gt_mem_nhds ?_)).mono
        fun _ hz _ => hz
      simp only [Function.comp_apply, Pi.sub_apply, cyl]
      rw [hc, sub_self, abs_zero, Real.exp_zero]
      norm_num
    · exact ((e1.prodMk e2).eventually (isClosed_diagonal.isOpen_compl.mem_nhds h)).mono
        fun _ hz e => absurd e hz
  obtain ⟨η₁, hη₁, hs₁⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨η₂, hη₂, hs₂⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨min (R / 2) (min (η₁ / 2) (η₂ / 2)), lt_min (by linarith [hR.1])
    (lt_min (by linarith) (by linarith)), min_le_left _ _, fun δ θ hδ => ?_,
    fun δ θ δ' θ' hδ hδ' e => ?_⟩
  · obtain ⟨θ', hθ', ec⟩ := hper δ θ
    rw [cyl, ec]
    exact hs₁ (by
      rw [Real.dist_eq, sub_zero]
      linarith [hδ.trans ((min_le_right _ _).trans (min_le_left _ _))]) θ' hθ'
  · obtain ⟨α, hα, ea⟩ := hper δ θ
    obtain ⟨β, hβ, eb⟩ := hper δ' θ'
    simp only [annulus, cyl, ea, eb] at e
    rw [ea, eb]
    have hle := fun {x : ℝ} (h : |x| ≤ min (R / 2) (min (η₁ / 2) (η₂ / 2))) =>
      And.intro (h.trans (min_le_left _ _)) (h.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have ht := hs₂ (y := (δ, δ')) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff]
      constructor <;> linarith [(hle hδ).2, (hle hδ').2]) (α, β) ⟨hα, hβ⟩ e
    refine (eq_of_flow hR (hle hδ).1 (hle hδ').1 ht ?_).2
    rw [sub_eq_add_neg, add_comm, F.flow_add]
    show F.Θ _ (F.exit (F.cyl i R (δ, α))) = _
    rw [show F.exit (F.cyl i R (δ, α)) = F.exit (F.cyl i R (δ', β)) from e]
    exact F.flow_neg _ _

omit hC hne in
/-- **The annulus is a neighbourhood in the level.** -/
theorem image_annulus_mem_nhdsWithin {ε δ₀ θ₀ : ℝ} (hε : ε ≤ R / 2)
    (hcr : ∀ δ θ, |δ| ≤ ε → F.cyl i R (δ, θ) ∈ F.crossing) (hδ : |δ₀| < ε) :
    F.annulus i R '' (Ioo (-ε) ε ×ˢ univ) ∈ 𝓝[F.level] F.annulus i R (δ₀, θ₀) := by
  set p := F.cyl i R (δ₀, θ₀)
  have hpc : p ∈ F.crossing := hcr δ₀ θ₀ hδ.le
  have hyball : cylPoint R δ₀ θ₀ ∈ (F.e i).target :=
    (hR.2 _ (mem_ball_zero_iff.2 (norm_cylPoint_lt hR (by linarith [hR.1, abs_nonneg δ₀]) θ₀))).1
  -- coordinates of nearby points of the level flowed back
  set Y : M → R3 := fun q => F.e i (F.Θ (-F.time p) q) with hY
  have hback : F.Θ (-F.time p) (F.annulus i R (δ₀, θ₀)) = p := F.flow_neg _ _
  have hYc : ContinuousAt Y (F.annulus i R (δ₀, θ₀)) := by
    refine ContinuousAt.comp ?_ (F.continuous_flow_at _).continuousAt
    rw [hback]
    exact (F.e i).continuousAt ((F.e i).map_target hyball)
  have hY0 : Y (F.annulus i R (δ₀, θ₀)) = cylPoint R δ₀ θ₀ := by
    simp only [hY]
    rw [hback]
    exact (F.e i).right_inv hyball
  have hr0 : ‖(⟨cylPoint R δ₀ θ₀ 1, cylPoint R δ₀ θ₀ 2⟩ : ℂ)‖ = R := by
    rw [Complex.norm_def, Complex.normSq_mk]
    simp only [cylPoint, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero]
    rw [show R * Real.cos θ₀ * (R * Real.cos θ₀) + R * Real.sin θ₀ * (R * Real.sin θ₀) = R ^ 2 by
      linear_combination R ^ 2 * Real.sin_sq_add_cos_sq θ₀, Real.sqrt_sq hR.1.le]
  set ρ : R3 → ℝ := fun y => ‖(⟨y 1, y 2⟩ : ℂ)‖ with hρdef
  have hρ : Continuous ρ := by
    simp only [hρdef, Complex.norm_def, Complex.normSq_mk]
    fun_prop
  set t : R3 → ℝ := fun y => Real.log (R / ρ y) with htdef
  have htc : ContinuousAt t (cylPoint R δ₀ θ₀) := by
    refine ContinuousAt.log (ContinuousAt.div continuousAt_const hρ.continuousAt ?_) ?_
    · exact hr0.trans_ne hR.1.ne'
    · show R / ρ _ ≠ 0
      rw [show ρ (cylPoint R δ₀ θ₀) = R from hr0, div_self hR.1.ne']
      exact one_ne_zero
  have ht0 : t (cylPoint R δ₀ θ₀) = 0 := by
    simp only [htdef, show ρ (cylPoint R δ₀ θ₀) = R from hr0, div_self hR.1.ne', Real.log_one]
  have hgood : ∀ᶠ y in 𝓝 (cylPoint R δ₀ θ₀), 0 < ρ y ∧
      Real.exp |t y| * ‖y‖ < 3 * R ∧ |Real.exp (-t y) * y 0| < ε := by
    have c1 : ContinuousAt (fun y => Real.exp |t y| * ‖y‖) (cylPoint R δ₀ θ₀) := by fun_prop
    have c2 : ContinuousAt (fun y => |Real.exp (-t y) * y 0|) (cylPoint R δ₀ θ₀) := by fun_prop
    refine (hρ.continuousAt.eventually (lt_mem_nhds ?_)).and
      ((c1.eventually (gt_mem_nhds ?_)).and (c2.eventually (gt_mem_nhds ?_)))
    · exact hR.1.trans_eq hr0.symm
    · simpa [ht0] using norm_cylPoint_lt hR (by linarith [hR.1, abs_nonneg δ₀]) θ₀
    · simp only []
      rw [ht0]
      simpa [cylPoint] using hδ
  have hsrc : ∀ᶠ q in 𝓝 (F.annulus i R (δ₀, θ₀)), F.Θ (-F.time p) q ∈ (F.e i).source :=
    (F.continuous_flow_at _).continuousAt.eventually
      ((F.e i).open_source.mem_nhds (by rw [hback]; exact (F.e i).map_target hyball))
  filter_upwards [(hY0 ▸ hYc.tendsto).eventually hgood |>.filter_mono nhdsWithin_le_nhds,
    hsrc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hqs hql
  obtain ⟨r, θ, hr, hyθ⟩ := exists_angle (Y q)
  refine ⟨(Real.exp (-t (Y q)) * Y q 0, θ), ⟨abs_lt.1 hq.2.2, mem_univ _⟩, ?_⟩
  have hρr : ρ (Y q) = r := by
    show ‖(⟨Y q 1, Y q 2⟩ : ℂ)‖ = r
    rw [hyθ, Complex.norm_def, Complex.normSq_mk]
    simp only [cylPoint, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero]
    rw [show r * Real.cos θ * (r * Real.cos θ) + r * Real.sin θ * (r * Real.sin θ) = r ^ 2 by
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ, Real.sqrt_sq hr]
  have hexp : Real.exp (t (Y q)) = R / r := by
    rw [← hρr]
    exact Real.exp_log (div_pos hR.1 hq.1)
  have hpoint : F.Θ (t (Y q)) (F.Θ (-F.time p) q) =
      F.cyl i R (Real.exp (-t (Y q)) * Y q 0, θ) := by
    rw [← (F.e i).left_inv hqs, flow_saddle hR hq.2.1, cyl]
    congr 1
    have hr' : 0 < r := hρr ▸ hq.1
    ext k
    fin_cases k
    · simp [expDiag_saddle, cylPoint, hY]
    · have h1 : Y q 1 = r * Real.cos θ := congrArg (fun v : R3 => v 1) hyθ
      simp [expDiag_saddle, cylPoint, hY] at h1 ⊢
      rw [h1, show Real.exp (t _) = R / r from hexp]
      field_simp
    · have h2 : Y q 2 = r * Real.sin θ := congrArg (fun v : R3 => v 2) hyθ
      simp [expDiag_saddle, cylPoint, hY] at h2 ⊢
      rw [h2, show Real.exp (t _) = R / r from hexp]
      field_simp
  rw [annulus, ← hpoint, ← F.flow_add, F.exit_flow (F.mem_crossing_of_level hql),
    F.exit_level hql]

end LowerFlow

end FloerAnalysis.SpinClass
