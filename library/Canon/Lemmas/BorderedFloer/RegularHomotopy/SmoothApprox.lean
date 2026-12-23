import Canon.Lemmas.BorderedFloer.PuncturedTorus.Homotopy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.UniformSpace.Compact

/-!
# Smoothing a free homotopy in the parameter of the curves

A free homotopy between smooth closed curves in the punctured torus can be replaced by one through
smooth curves whose velocities are continuous in both variables: sample each curve at equal steps,
interpolate with a smooth transition, and interpolate linearly at the two ends.

## Main definitions

* `BorderedFloer.RegularHomotopy.smoothInterp`: interpolation by a smooth transition.

## Main results

* `BorderedFloer.RegularHomotopy.exists_margin`: a homotopy keeps a distance from the lattice.
* `BorderedFloer.RegularHomotopy.exists_smooth_family`: the smoothed homotopy.
-/

open Set Filter Topology
open Real (smoothTransition)
open scoped ContDiff

noncomputable section

namespace BorderedFloer.RegularHomotopy

/-- Interpolation of a sequence of points that is smooth, flat at the integers. -/
def smoothInterp (v : ℤ → ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  v ⌊x⌋ + smoothTransition (Int.fract x) • (v (⌊x⌋ + 1) - v ⌊x⌋)

/-- The formula of the smooth interpolation near the integer `m`. -/
def smoothPiece (v : ℤ → ℝ × ℝ) (m : ℤ) (x : ℝ) : ℝ × ℝ :=
  v m + smoothTransition (x - m) • (v (m + 1) - v m) +
    (1 - smoothTransition (x - m + 1)) • (v (m - 1) - v m)

/-- Within one unit of an integer the interpolation is given by its formula there. -/
theorem smoothInterp_eq (v : ℤ → ℝ × ℝ) {m : ℤ} {x : ℝ} (h₁ : (m : ℝ) - 1 < x) (h₂ : x < m + 1) :
    smoothInterp v x = smoothPiece v m x := by
  rcases lt_or_ge x (m : ℝ) with h | h
  · have hf : ⌊x⌋ = m - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [smoothInterp, smoothPiece, Int.fract, hf, sub_add_cancel,
      smoothTransition.zero_of_nonpos (by linarith : x - (m : ℝ) ≤ 0)]
    push_cast
    rw [show x - ((m : ℝ) - 1) = x - m + 1 by ring]
    module
  · have hf : ⌊x⌋ = m := Int.floor_eq_iff.2 ⟨h, h₂⟩
    rw [smoothInterp, smoothPiece, Int.fract, hf,
      smoothTransition.one_of_one_le (by linarith : 1 ≤ x - (m : ℝ) + 1)]
    simp

/-- The derivative of the formula near an integer. -/
theorem deriv_smoothPiece (v : ℤ → ℝ × ℝ) (m : ℤ) (x : ℝ) :
    deriv (smoothPiece v m) x = deriv smoothTransition (x - m) • (v (m + 1) - v m) -
      deriv smoothTransition (x - m + 1) • (v (m - 1) - v m) := by
  have hd : ∀ y, HasDerivAt smoothTransition (deriv smoothTransition y) y := fun y =>
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ => smoothTransition (y - m)) _ x := (hd _).comp_sub_const x m
  have h2 : HasDerivAt (fun y : ℝ => smoothTransition (y - m + 1)) _ x :=
    ((hd (x - m + 1)).comp_add_const (x - m) 1).comp_sub_const x m
  have h : HasDerivAt (smoothPiece v m) _ x :=
    ((h1.smul_const (v (m + 1) - v m)).const_add (v m)).add
      (((h2.const_sub 1)).smul_const (v (m - 1) - v m))
  rw [h.deriv]
  module

/-- The interpolation is smooth. -/
theorem contDiff_smoothInterp (v : ℤ → ℝ × ℝ) : ContDiff ℝ ∞ (smoothInterp v) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  have hm : (⌊x⌋ : ℝ) - 1 < x ∧ x < ⌊x⌋ + 1 :=
    ⟨by linarith [Int.floor_le x], Int.lt_floor_add_one x⟩
  have hs : ContDiff ℝ ∞ (smoothPiece v ⌊x⌋) :=
    (contDiff_const.add ((smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).smul
      contDiff_const)).add
      ((contDiff_const.sub (smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).add contDiff_const))).smul contDiff_const)
  exact hs.contDiffAt.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hm.1 hm.2)
    fun y hy => smoothInterp_eq v hy.1 hy.2)

/-- The interpolation and its derivative are continuous in a parameter of the sequence. -/
theorem continuous_smoothInterp {A : Type*} [TopologicalSpace A] {V : A → ℤ → ℝ × ℝ}
    (hV : ∀ n, Continuous fun a => V a n) {g : A → ℝ} (hg : Continuous g) :
    Continuous (fun a => smoothInterp (V a) (g a)) ∧
      Continuous fun a => deriv (smoothInterp (V a)) (g a) := by
  constructor <;> refine continuous_iff_continuousAt.2 fun a => ?_
  all_goals
    set m := ⌊g a⌋
    have hev : ∀ᶠ b in 𝓝 a, g b ∈ Ioo ((m : ℝ) - 1) (m + 1) := hg.continuousAt.eventually
      (Ioo_mem_nhds (by linarith [Int.floor_le (g a)]) (Int.lt_floor_add_one (g a)))
    have h1 := hV m
    have h2 := hV (m + 1)
    have h3 := hV (m - 1)
  · refine ContinuousAt.congr (f := fun b => smoothPiece (V b) m (g b)) ?_
      (hev.mono fun b hb => (smoothInterp_eq _ hb.1 hb.2).symm)
    refine Continuous.continuousAt ?_
    have h4 : Continuous smoothTransition := smoothTransition.continuous
    unfold smoothPiece
    fun_prop
  · refine ContinuousAt.congr (f := fun b => deriv smoothTransition (g b - m) •
        (V b (m + 1) - V b m) - deriv smoothTransition (g b - m + 1) • (V b (m - 1) - V b m)) ?_
      (hev.mono fun b hb => ?_)
    · refine Continuous.continuousAt ?_
      have h4 : Continuous (deriv smoothTransition) :=
        (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
      fun_prop
    · refine (deriv_smoothPiece (V b) m (g b)).symm.trans
        (Filter.EventuallyEq.deriv_eq ?_).symm
      exact eventually_of_mem (Ioo_mem_nhds hb.1 hb.2) fun y hy => smoothInterp_eq _ hy.1 hy.2

/-- A free homotopy stays away from the lattice by a fixed distance. -/
theorem exists_margin {F : ℝ → ℝ → ℝ × ℝ} {p : ℤ × ℤ} (hF : Continuous (Function.uncurry F))
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, F u (t + 1) = F u t + latticePoint p)
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t q, F u t ≠ latticePoint q) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t q, δ ≤ dist (F u t) (latticePoint q) := by
  have hclosed : IsClosed (range latticePoint) :=
    (Int.isClosedEmbedding_coe_real.prodMap Int.isClosedEmbedding_coe_real).isClosed_range
  have hK : IsCompact (Function.uncurry F '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image hF
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn (f := fun z => Metric.infDist z (range latticePoint))
    (((nonempty_Icc.2 zero_le_one).prod (nonempty_Icc.2 zero_le_one)).image _)
    (Metric.continuous_infDist_pt _).continuousOn
  refine ⟨Metric.infDist x (range latticePoint), ?_, fun u hu t q => ?_⟩
  · refine (hclosed.notMem_iff_infDist_pos (range_nonempty _)).1 ?_
    obtain ⟨⟨u, t⟩, hut, rfl⟩ := hx
    rintro ⟨q, hq⟩
    exact ha u hut.1 t q hq.symm
  obtain ⟨k, hk⟩ : ∃ k : ℤ × ℤ, latticePoint k = latticePoint q - (⌊t⌋ : ℝ) • latticePoint p :=
    ⟨q - ⌊t⌋ • p, by simp [latticePoint]⟩
  have e : F u t = F u (Int.fract t) + (⌊t⌋ : ℝ) • latticePoint p := by
    rw [← PuncturedTorus.apply_add_intCast (hp u hu), Int.fract_add_floor]
  rw [e, ← sub_add_cancel (latticePoint q) ((⌊t⌋ : ℝ) • latticePoint p), dist_add_right, ← hk]
  exact (hmin ⟨(u, Int.fract t), ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩).trans
    (Metric.infDist_le_dist_of_mem (mem_range_self k))

/-- **Smoothing a free homotopy.** Two smooth closed curves joined by a free homotopy with one
displacement are joined by one through smooth curves with velocities continuous in both
variables. -/
theorem exists_smooth_family {F : ℝ → ℝ → ℝ × ℝ} {p : ℤ × ℤ}
    (hF : Continuous (Function.uncurry F))
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, F u (t + 1) = F u t + latticePoint p)
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t q, F u t ≠ latticePoint q)
    (h0 : ContDiff ℝ ∞ (F 0)) (h1 : ContDiff ℝ ∞ (F 1)) :
    ∃ K : ℝ → ℝ → ℝ × ℝ, Continuous (Function.uncurry K) ∧
      Continuous (fun x : ℝ × ℝ => deriv (K x.1) x.2) ∧ (∀ u, ContDiff ℝ ∞ (K u)) ∧
      (∀ u t, K u (t + 1) = K u t + latticePoint p) ∧ (∀ u t q, K u t ≠ latticePoint q) ∧
      K 0 = F 0 ∧ K 1 = F 1 := by
  obtain ⟨δ, hδ, hmargin⟩ := exists_margin hF hp ha
  obtain ⟨η, hη, huni⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2) hF.continuousOn) δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (1 / η))
  have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNη : 1 / (N : ℝ) < η := by
    rw [div_lt_iff₀ (by linarith)]
    have := (div_lt_iff₀ hη).1 (lt_of_le_of_lt (le_max_right _ _) hN)
    linarith
  let cl : ℝ → ℝ := fun u => max 0 (min 1 u)
  have hcl : ∀ u, cl u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  let V : ℝ → ℤ → ℝ × ℝ := fun u n => F (cl u) ((n : ℝ) / N)
  have hV : ∀ n, Continuous fun u => V u n := fun n =>
    hF.comp (hclc.prodMk continuous_const)
  let S : ℝ → ℝ → ℝ × ℝ := fun u t => smoothInterp (V u) (N * t)
  have hSp : ∀ u t, S u (t + 1) = S u t + latticePoint p := fun u t => by
    have e : (N : ℝ) * (t + 1) = N * t + ((N : ℤ) : ℝ) := by push_cast; ring
    have eV : ∀ n : ℤ, V u (n + N) = V u n + latticePoint p := fun n => by
      simp only [V]
      push_cast
      rw [add_div, div_self (by linarith), hp _ (hcl u)]
    simp only [S, smoothInterp, e, Int.floor_add_intCast, Int.fract_add_intCast,
      add_right_comm _ (N : ℤ) 1, eV, add_sub_add_right_eq_sub]
    abel
  have hclose : ∀ u t, ∀ n : ℤ, |(n : ℝ) / N - t| ≤ 1 / N →
      dist (V u n) (F (cl u) t) < δ := fun u t n hn => by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, t - k ∈ Icc (0 : ℝ) 1 :=
      ⟨⌊t⌋, by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
    have hper : ∀ s, F (cl u) s = F (cl u) (s - k) + (k : ℝ) • latticePoint p := fun s => by
      rw [← PuncturedTorus.apply_add_intCast (hp _ (hcl u)), sub_add_cancel]
    simp only [V]
    rw [hper ((n : ℝ) / N), hper t, dist_add_right]
    have hN0 : 1 / (N : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hN1
    obtain ⟨a1, a2⟩ := abs_le.1 hn
    refine huni (cl u, (n : ℝ) / N - k) ⟨hcl u, by constructor <;> linarith [hk.1, hk.2]⟩
      (cl u, t - k) ⟨hcl u, by constructor <;> linarith [hk.1, hk.2]⟩ ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
      sub_sub_sub_cancel_right]
    exact lt_of_le_of_lt hn hNη
  have hball : ∀ u t, S u t ∈ Metric.ball (F (cl u) t) δ := fun u t => by
    have hn := Int.floor_le ((N : ℝ) * t)
    have hn' := Int.lt_floor_add_one ((N : ℝ) * t)
    have e : ∀ n : ℤ, |(n : ℝ) - N * t| ≤ 1 → |(n : ℝ) / N - t| ≤ 1 / N := fun n h => by
      rw [show (n : ℝ) / N - t = ((n : ℝ) - N * t) / N by field_simp, abs_div,
        abs_of_pos (show (0 : ℝ) < N by linarith)]
      gcongr
    refine (convex_ball _ _).add_smul_sub_mem ?_ ?_
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    · exact Metric.mem_ball.2 (hclose u t _ (e _ (abs_le.2 ⟨by linarith, by linarith⟩)))
    · exact Metric.mem_ball.2 (hclose u t _ (e _ (abs_le.2
        ⟨by push_cast; linarith, by push_cast; linarith⟩)))
  let a : ℝ → ℝ := fun u => cl (3 * u)
  let b : ℝ → ℝ := fun u => cl (3 * u - 2)
  let K : ℝ → ℝ → ℝ × ℝ := fun u t =>
    S (3 * u - 1) t + (1 - a u) • (F 0 t - S 0 t) + b u • (F 1 t - S 1 t)
  have hScont := fun {A : Type} [TopologicalSpace A] (f g : A → ℝ) (hf : Continuous f)
      (hg : Continuous g) => continuous_smoothInterp (V := fun x => V (f x))
        (fun n => (hV n).comp hf) (g := fun x => (N : ℝ) * g x) (continuous_const.mul hg)
  have hSd : ∀ u t, HasDerivAt (S u) ((N : ℝ) • deriv (smoothInterp (V u)) (N * t)) t :=
    fun u t => (((contDiff_smoothInterp (V u)).differentiable
      (by simp)).differentiableAt.hasDerivAt).scomp t
      (by simpa using (hasDerivAt_id t).const_mul (N : ℝ))
  refine ⟨K, ?_, ?_, fun u => ?_, fun u t => ?_, fun u t q => ?_, funext fun t => ?_,
    funext fun t => ?_⟩
  · have c1 := (hScont (fun x : ℝ × ℝ => 3 * x.1 - 1) Prod.snd (by fun_prop) continuous_snd).1
    have c2 := (hScont (fun _ : ℝ × ℝ => (0 : ℝ)) Prod.snd continuous_const continuous_snd).1
    have c3 := (hScont (fun _ : ℝ × ℝ => (1 : ℝ)) Prod.snd continuous_const continuous_snd).1
    have c4 := h0.continuous
    have c5 := h1.continuous
    exact (c1.add ((continuous_const.sub (hclc.comp (by fun_prop))).smul
      ((c4.comp continuous_snd).sub c2))).add
      ((hclc.comp (by fun_prop)).smul ((c5.comp continuous_snd).sub c3))
  · have hd : ∀ u t, deriv (K u) t = (N : ℝ) • deriv (smoothInterp (V (3 * u - 1))) (N * t) +
        (1 - a u) • (deriv (F 0) t - (N : ℝ) • deriv (smoothInterp (V 0)) (N * t)) +
        b u • (deriv (F 1) t - (N : ℝ) • deriv (smoothInterp (V 1)) (N * t)) := fun u t => by
      have e0 := (h0.differentiable (by simp)).differentiableAt (x := t) |>.hasDerivAt
      have e1 := (h1.differentiable (by simp)).differentiableAt (x := t) |>.hasDerivAt
      exact (((hSd _ t).add ((e0.sub (hSd 0 t)).const_smul (1 - a u))).add
        ((e1.sub (hSd 1 t)).const_smul (b u))).deriv
    simp only [hd]
    have d1 := (hScont (fun x : ℝ × ℝ => 3 * x.1 - 1) Prod.snd (by fun_prop) continuous_snd).2
    have d2 := (hScont (fun _ : ℝ × ℝ => (0 : ℝ)) Prod.snd continuous_const continuous_snd).2
    have d3 := (hScont (fun _ : ℝ × ℝ => (1 : ℝ)) Prod.snd continuous_const continuous_snd).2
    have c4 := h0.continuous_deriv (by simp)
    have c5 := h1.continuous_deriv (by simp)
    exact ((d1.const_smul (N : ℝ)).add ((continuous_const.sub (hclc.comp (by fun_prop))).smul
      ((c4.comp continuous_snd).sub (d2.const_smul (N : ℝ))))).add
      ((hclc.comp (by fun_prop)).smul ((c5.comp continuous_snd).sub (d3.const_smul (N : ℝ))))
  · have hs : ∀ u, ContDiff ℝ ∞ (S u) := fun u =>
      (contDiff_smoothInterp (V u)).comp (contDiff_const.mul contDiff_id)
    exact ((hs _).add ((h0.sub (hs 0)).const_smul (1 - a u))).add
      ((h1.sub (hs 1)).const_smul (b u))
  · simp only [K, hSp, hp 0 (left_mem_Icc.2 zero_le_one), hp 1 (right_mem_Icc.2 zero_le_one),
      add_sub_add_right_eq_sub]
    abel
  · suffices h : ∃ v ∈ Icc (0 : ℝ) 1, K u t ∈ Metric.ball (F v t) δ by
      obtain ⟨v, hv, hm⟩ := h
      intro e
      rw [e, Metric.mem_ball, dist_comm] at hm
      linarith [hmargin v hv t q]
    have hV0 : ∀ w, w ≤ 0 → S w t = S 0 t ∧ cl w = 0 := fun w hw => by
      have e : cl w = cl 0 := by
        simp only [cl]
        rw [min_eq_right (by linarith), min_eq_right zero_le_one, max_eq_left hw, max_self]
      exact ⟨by simp only [S, V, e], by rw [e]; simp [cl]⟩
    have hV1 : ∀ w, 1 ≤ w → S w t = S 1 t ∧ cl w = 1 := fun w hw => by
      have e : cl w = cl 1 := by simp only [cl]; rw [min_eq_left hw, min_self]
      exact ⟨by simp only [S, V, e], by rw [e]; simp [cl]⟩
    have hb0 : u ≤ 2 / 3 → b u = 0 := fun h => (hV0 _ (by linarith)).2
    have ha1 : 1 / 3 ≤ u → a u = 1 := fun h => (hV1 _ (by linarith)).2
    rcases le_total u (1 / 3) with h3 | h3
    · refine ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
      simp only [K, hb0 (by linarith), zero_smul, add_zero, (hV0 (3 * u - 1) (by linarith)).1]
      refine (convex_ball _ _).add_smul_sub_mem ?_ (Metric.mem_ball_self hδ)
        ⟨by linarith [(hcl (3 * u)).2], by linarith [(hcl (3 * u)).1]⟩
      simpa [cl] using hball 0 t
    rcases le_total u (2 / 3) with h4 | h4
    · refine ⟨cl (3 * u - 1), hcl _, ?_⟩
      simp only [K, hb0 h4, ha1 h3, sub_self, zero_smul, add_zero]
      exact hball _ t
    · refine ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
      simp only [K, ha1 h3, sub_self, zero_smul, add_zero, (hV1 (3 * u - 1) (by linarith)).1]
      refine (convex_ball _ _).add_smul_sub_mem ?_ (Metric.mem_ball_self hδ)
        ⟨(hcl _).1, (hcl _).2⟩
      simpa [cl] using hball 1 t
  · have e : S (3 * 0 - 1) t = S 0 t := by
      have : cl (3 * 0 - 1) = cl 0 := by simp [cl]
      simp only [S, V, this]
    simp [K, a, b, cl] at e ⊢
    rw [e]
    abel
  · have e : S (3 * 1 - 1) t = S 1 t := by
      have : cl (3 * 1 - 1) = cl 1 := by simp only [cl]; norm_num
      simp only [S, V, this]
    simp only [K, e, show a 1 = 1 by norm_num [a, cl], show b 1 = 1 by norm_num [b, cl],
      sub_self, zero_smul, add_zero, one_smul]
    abel

end BorderedFloer.RegularHomotopy
