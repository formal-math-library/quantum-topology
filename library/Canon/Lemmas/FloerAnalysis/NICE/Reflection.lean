/-
Schwarz reflection for a function with values in the disc whose modulus tends to one on a segment.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ConformalMap
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Schwarz reflection in the circle

A holomorphic function on an upper half disc with values in the unit disc whose modulus tends to
one on the real diameter continues to a holomorphic function near the origin.  The continuation is
`c exp (-H)`, where the real part of `H` solves the Dirichlet problem for the odd extension of
`-log ‖f‖`.
-/

open Complex InnerProductSpace Metric Topology Filter Set
open scoped Manifold ComplexConjugate

namespace FloerAnalysis

/-- A function harmonic on an open subset of the plane is harmonic in the charts of the plane. -/
theorem harmonicInCharts_of_harmonicOnNhd {h : ℂ → ℝ} {W : Set ℂ} (hh : HarmonicOnNhd h W) :
    HarmonicInCharts h W := fun x hx => by
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply]
  exact hh x hx

/-- **Reflection**: a holomorphic function on a half disc into the unit disc, of modulus tending to
one on the diameter, continues holomorphically across the origin; the continuation has modulus one
there, takes values in the open disc only above the axis, and is open at the origin. -/
theorem exists_reflection {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R ∩ {z | 0 < z.im}))
    (hlt : ∀ z ∈ ball (0 : ℂ) R, 0 < z.im → ‖f z‖ < 1)
    (hlim : ∀ z ∈ ball (0 : ℂ) R, z.im = 0 →
      Tendsto (fun w => ‖f w‖) (𝓝[ball 0 R ∩ {w | 0 < w.im}] z) (𝓝 1)) :
    ∃ (ρ : ℝ) (G : ℂ → ℂ), 0 < ρ ∧ ρ ≤ R ∧ AnalyticOnNhd ℂ G (ball 0 ρ) ∧ ‖G 0‖ = 1 ∧
      (∀ z ∈ ball (0 : ℂ) ρ, 0 < z.im → G z = f z) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, ‖G z‖ < 1 → 0 < z.im) ∧ 𝓝 (G 0) ≤ map G (𝓝 0) := by
  classical
  set A := ball (0 : ℂ) R ∩ {w | 0 < w.im}
  have hA : IsOpen A := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  obtain ⟨δ, hδ, hδf⟩ := Metric.mem_nhdsWithin_iff.1 ((hlim 0 (mem_ball_self hR) rfl).eventually
    (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))
  obtain ⟨ρ, hρ, hρR, hρδ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ρ < δ :=
    ⟨min δ R / 2, by positivity, by linarith [min_le_right δ R], by linarith [min_le_left δ R]⟩
  have hKR : closedBall (0 : ℂ) ρ ⊆ ball 0 R := closedBall_subset_ball hρR
  have hne0 : ∀ z ∈ closedBall (0 : ℂ) ρ, 0 < z.im → f z ≠ 0 := fun z hz him h => by
    have := hδf ⟨closedBall_subset_ball hρδ hz, hKR hz, him⟩
    simp only [mem_ofPred_eq, h, norm_zero] at this
    norm_num at this
  set Q : ℂ → ℝ := fun z => if 0 < z.im then -Real.log ‖f z‖ else 0
  have hQc : ContinuousOn Q (closedBall 0 ρ) := by
    intro z hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact ((continuousAt_const (y := (0 : ℝ))).congr (by
        filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h] with w hw
        exact (if_neg (not_lt.2 hw.le)).symm)).continuousWithinAt
    · have h0 : Q z = 0 := by simp [Q, h]
      rw [ContinuousWithinAt, h0]
      refine Tendsto.if ?_ tendsto_const_nhds
      have hle : 𝓝[closedBall 0 ρ] z ⊓ 𝓟 {w | 0 < w.im} ≤ 𝓝[A] z := by
        rw [nhdsWithin, inf_assoc, inf_principal]
        exact inf_le_inf_left _ (principal_mono.2 fun w hw => ⟨hKR hw.1, hw.2⟩)
      simpa using (((Real.continuousAt_log one_ne_zero).tendsto.comp (hlim z (hKR hz) h)).neg).mono_left
        hle
    · have hc : ContinuousAt (fun w => -Real.log ‖f w‖) z :=
        (((hf.continuousOn.continuousAt (hA.mem_nhds ⟨hKR hz, h⟩)).norm).log
          (norm_ne_zero_iff.2 (hne0 z hz h))).neg
      exact (hc.congr (by
        filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h] with w hw
        exact (if_pos hw).symm)).continuousWithinAt
  have hconj : ∀ z ∈ closedBall (0 : ℂ) ρ, conj z ∈ closedBall (0 : ℂ) ρ := fun z hz => by
    simpa [mem_closedBall_zero_iff] using hz
  set g : ℂ → ℝ := fun z => Q z - Q (conj z)
  have hgc : ContinuousOn g (closedBall 0 ρ) :=
    hQc.sub (hQc.comp continuous_conj.continuousOn hconj)
  obtain ⟨h, hhc, hhh, hhe⟩ :=
    exists_harmonicOnNhd_eqOn_sphere hρ (hgc.mono sphere_subset_closedBall)
  obtain ⟨H, hH, hHe⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hhh
  have hcl : closure (ball (0 : ℂ) ρ) = closedBall 0 ρ := closure_ball _ hρ.ne'
  have hneu : closedBall (0 : ℂ) ρ ≠ univ := fun e => by
    have : ((ρ + 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) ρ := e ▸ mem_univ _
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      at this
    linarith
  have hcb : ∀ z ∈ ball (0 : ℂ) ρ, conj z ∈ ball (0 : ℂ) ρ := fun z hz => by
    simpa [mem_ball_zero_iff] using hz
  have hhc' : HarmonicOnNhd (fun z => h (conj z)) (ball 0 ρ) := by
    intro z hz
    have hd : DifferentiableOn ℂ (fun w => conj (H (conj w))) (ball 0 ρ) := fun w hw =>
      (by simpa [Function.comp_def] using (hH _ (hcb w hw)).differentiableAt.conj_conj :
        DifferentiableAt ℂ (fun w => conj (H (conj w))) w).differentiableWithinAt
    refine (harmonicAt_congr_nhds ?_).1
      ((hd.analyticOnNhd isOpen_ball) z hz).harmonicAt_re
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simpa using hHe (hcb w hw)
  have hodd : ∀ z ∈ ball (0 : ℂ) ρ, h z + h (conj z) = 0 := by
    have hd : HarmonicInCharts (fun z => h z + h (conj z)) (ball (0 : ℂ) ρ) :=
      (harmonicInCharts_of_harmonicOnNhd hhh).add (harmonicInCharts_of_harmonicOnNhd hhc')
    have hdc : ContinuousOn (fun z => h z + h (conj z)) (closedBall (0 : ℂ) ρ) :=
      hhc.add (hhc.comp continuous_conj.continuousOn hconj)
    have hfr : ∀ z ∈ frontier (ball (0 : ℂ) ρ), h z + h (conj z) = 0 := by
      intro z hz
      rw [frontier_ball _ hρ.ne'] at hz
      rw [hhe hz, hhe (by simpa [mem_sphere_zero_iff_norm] using hz)]
      simp [g]
    have hcpt : IsCompact (closure (ball (0 : ℂ) ρ)) := hcl ▸ isCompact_closedBall _ _
    intro z hz
    have h1 := hd.nonpos_of_frontier isOpen_ball hcpt (hcl ▸ hneu) (hcl ▸ hdc)
      (fun w hw => (hfr w hw).le) z hz
    have h2 := (hd.const_mul (-1)).nonpos_of_frontier isOpen_ball hcpt (hcl ▸ hneu)
      (hcl ▸ continuousOn_const.mul hdc) (fun w hw => by simp [hfr w hw]) z hz
    linarith
  have hh0 : ∀ z ∈ closedBall (0 : ℂ) ρ, z.im = 0 → h z = 0 := by
    intro z hz him
    rcases eq_or_lt_of_le (mem_closedBall.1 hz) with h' | h'
    · rw [hhe h']; simp [g, Q, him]
    · have := hodd z h'
      rw [Complex.conj_eq_iff_im.2 him] at this
      linarith
  -- above the axis the solution is `-log ‖f‖`
  set B := ball (0 : ℂ) ρ ∩ {w | 0 < w.im}
  have hB : IsOpen B := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hBA : B ⊆ A := fun z hz => ⟨hKR (ball_subset_closedBall hz.1), hz.2⟩
  have hBcl : closure B ⊆ closedBall 0 ρ ∩ {w | 0 ≤ w.im} :=
    closure_minimal (fun z hz => ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩)
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_im))
  have hBcpt : IsCompact (closure B) :=
    (isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset isClosed_closure
      (hBcl.trans inter_subset_left)
  have hBne : closure B ≠ univ := fun e =>
    hneu (univ_subset_iff.1 (e ▸ hBcl.trans inter_subset_left))
  have hQB : HarmonicInCharts Q B := by
    refine ((harmonicInCharts_log_norm (mdifferentiableOn_iff_differentiableOn.2 (hf.mono hBA)) hB
      fun z hz => hne0 z (ball_subset_closedBall hz.1) hz.2).const_mul (-1)).congr fun z hz => ?_
    filter_upwards [hB.mem_nhds hz] with w hw
    rw [show Q w = -Real.log ‖f w‖ from if_pos hw.2]; ring
  have hd : HarmonicInCharts (fun z => h z - Q z) B :=
    (harmonicInCharts_of_harmonicOnNhd fun z hz => hhh z hz.1).sub hQB
  have hdc : ContinuousOn (fun z => h z - Q z) (closure B) :=
    (hhc.mono (hBcl.trans inter_subset_left)).sub (hQc.mono (hBcl.trans inter_subset_left))
  have hfr : ∀ z ∈ frontier B, h z - Q z = 0 := by
    intro z hz
    rw [hB.frontier_eq] at hz
    obtain ⟨hzK, him⟩ := hBcl hz.1
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ z.im from him) with h' | h'
    · rw [hh0 z hzK h'.symm]; simp [Q, h'.symm]
    · have hzs : z ∈ sphere (0 : ℂ) ρ := (eq_or_lt_of_le (mem_closedBall.1 hzK)).resolve_right
        fun hzb => hz.2 ⟨hzb, h'⟩
      rw [hhe hzs]
      simp [g, Q, not_lt.2 h'.le]
  have hhQ : ∀ z ∈ B, h z = Q z := fun z hz => le_antisymm
    (sub_nonpos.1 (hd.nonpos_of_frontier hB hBcpt hBne hdc (fun w hw => (hfr w hw).le) z hz))
    (by
      have := (hd.const_mul (-1)).nonpos_of_frontier hB hBcpt hBne (continuousOn_const.mul hdc)
        (fun w hw => by simp [hfr w hw]) z hz
      linarith)
  -- the continuation
  have hnorm : ∀ z ∈ B, ‖f z‖ = ‖Complex.exp (-H z)‖ := by
    intro z hz
    rw [Complex.norm_exp, neg_re, show (H z).re = h z from hHe hz.1, hhQ z hz,
      show Q z = -Real.log ‖f z‖ from if_pos hz.2, neg_neg,
      Real.exp_log (norm_pos_iff.2 (hne0 z (ball_subset_closedBall hz.1) hz.2))]
  set a : ℂ := ((ρ / 2 : ℝ) : ℂ) * I
  have haB : a ∈ B := ⟨by
    simp [a, abs_of_pos hρ, hρ], by simp [a, hρ]⟩
  have hexp : AnalyticOnNhd ℂ (fun z => Complex.exp (-H z)) (ball 0 ρ) := fun z hz =>
    (hH z hz).neg.cexp
  obtain ⟨c, hc, hce⟩ := exists_eqOn_const_mul hB
    ((convex_ball (0 : ℂ) ρ).inter (convex_halfSpace_im_gt 0)).isPreconnected
    (mdifferentiableOn_iff_differentiableOn.2 (hexp.differentiableOn.mono inter_subset_left))
    (mdifferentiableOn_iff_differentiableOn.2 (hf.mono hBA)) haB (Complex.exp_ne_zero _)
    (Filter.eventually_of_mem (hB.mem_nhds haB) hnorm)
  set G := fun z => c * Complex.exp (-H z)
  have hGn : ∀ z ∈ ball (0 : ℂ) ρ, ‖G z‖ = Real.exp (-h z) := fun z hz => by
    rw [norm_mul, hc, one_mul, Complex.norm_exp, neg_re, show (H z).re = h z from hHe hz]
  have hG : AnalyticOnNhd ℂ G (ball 0 ρ) := fun z hz => analyticAt_const.mul (hexp z hz)
  have hG0 : ‖G 0‖ = 1 := by
    rw [hGn 0 (mem_ball_self hρ), hh0 0 (mem_closedBall_self hρ.le) rfl]; simp
  refine ⟨ρ, G, hρ, hρR.le, hG, hG0, fun z hz him => (hce ⟨hz, him⟩).symm, fun z hz hlt' => ?_, ?_⟩
  · by_contra him
    rw [hGn z hz, Real.exp_lt_one_iff, neg_lt_zero] at hlt'
    rcases eq_or_lt_of_le (not_lt.1 him) with h' | h'
    · rw [hh0 z (ball_subset_closedBall hz) h'] at hlt'; exact lt_irrefl _ hlt'
    · have hzB : conj z ∈ B := ⟨hcb z hz, show 0 < (conj z).im by simpa using h'⟩
      have e1 := hodd z hz
      have e2 : 0 ≤ h (conj z) := by
        rw [hhQ _ hzB, show Q (conj z) = -Real.log ‖f (conj z)‖ from if_pos hzB.2, neg_nonneg]
        exact Real.log_nonpos (norm_nonneg _) (hlt _ (hBA hzB).1 hzB.2).le
      linarith
  · rcases (hG 0 (mem_ball_self hρ)).eventually_constant_or_nhds_le_map_nhds with hcst | hle
    · exfalso
      obtain ⟨ε, hε, hεG⟩ := Metric.eventually_nhds_iff.1 hcst
      set t := min ε ρ / 2 with ht
      have ht0 : 0 < t := by positivity
      have hp : (t : ℂ) * I ∈ B := ⟨by
        simp [abs_of_pos ht0]; linarith [min_le_right ε ρ], by simp [ht0]⟩
      have e := hεG (y := (t : ℂ) * I) (by simp [abs_of_pos ht0]; linarith [min_le_left ε ρ])
      have e2 : f ((t : ℂ) * I) = G 0 := (hce hp).trans e
      have := hlt _ (hBA hp).1 hp.2
      rw [e2, hG0] at this
      exact lt_irrefl _ this
    · exact hle

end FloerAnalysis
