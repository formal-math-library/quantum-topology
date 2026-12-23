import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Canon.Other.Proofs.Skein.LoopClass
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A loop detoured through a cut rectangle

Every smooth loop of a surface is homotopic to one through a point which it passes once, straight
in a chart there. A small rectangle round this point, cut along two opposite sides, carries a map
to the circle which winds once on the way from the first of the other sides to the second and is
constant outside. So the height `t` of the graph of the new loop is nowhere the value of that map,
and the graph lies in a copy of a thickened surface.

## Main results

* `Canon.exists_detouredLoop`: the loop through a point passed once.
* `Canon.exists_loop_avoiding_section`: the open set, the map to the circle and the loop.
-/

noncomputable section

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology Real

namespace Canon

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- A smooth map which agrees with a periodic one away from the integers is continued
periodically to a smooth map. -/
theorem contMDiff_comp_sub_round {f G : ℝ × ℝ → X} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f)
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ G) (hper : ∀ s, Periodic (fun t => G (s, t)) 1) {a : ℝ}
    (ha : a < 1 / 2) (h : ∀ s t, a ≤ |t| → f (s, t) = G (s, t)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun z : ℝ × ℝ => f (z.1, z.2 - round z.2) := by
  intro z
  have hc : Continuous fun w : ℝ × ℝ => w.2 := continuous_snd
  by_cases hz : |z.2 - round z.2| < 1 / 2
  · -- near `z` the nearest integer is constant
    have hev : ∀ᶠ w : ℝ × ℝ in 𝓝 z, round w.2 = round z.2 := by
      have h1 := abs_lt.1 hz
      filter_upwards [hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
        (show (round z.2 : ℝ) - 1 / 2 < z.2 by linarith)
        (show z.2 < (round z.2 : ℝ) + 1 / 2 by linarith))] with w hw
      exact round_eq_iff.2 ⟨hw.1.le, hw.2⟩
    refine ((hf.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff) z
      ).congr_of_eventuallyEq (f := fun w : ℝ × ℝ => f (w.1, w.2 - (round z.2 : ℝ))) ?_
    filter_upwards [hev] with w hw
    rw [hw]
  · -- near `z` the distance from the integers exceeds `a`
    have hz' : a < |z.2 - round z.2| := ha.trans_le (not_lt.1 hz)
    refine (hG z).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ w : ℝ × ℝ in 𝓝 z, a ≤ |w.2 - round w.2| := by
      have hd : Continuous fun w : ℝ × ℝ => min (Int.fract w.2) (1 - Int.fract w.2) :=
        (ContinuousOn.comp_fract'' (f := fun u : ℝ => min u (1 - u))
          (continuous_id.min (continuous_const.sub continuous_id)).continuousOn (by norm_num)).comp
            hc
      simp_rw [abs_sub_round_eq_min] at hz' ⊢
      exact (hd.continuousAt.eventually (eventually_gt_nhds hz')).mono fun w hw => hw.le
    filter_upwards [hev] with w hw
    rw [h _ _ hw]
    simpa using ((hper w.1).sub_int_mul_eq (round w.2) (x := w.2))

/-- A turn of the plane by a right angle. -/
def quarterTurn : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[-(y 1), y 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [neg_add_rev, add_comm]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

theorem quarterTurn_apply (y : EuclideanSpace ℝ (Fin 2)) :
    quarterTurn y = !₂[-(y 1), y 0] := rfl

theorem norm_quarterTurn (y : EuclideanSpace ℝ (Fin 2)) : ‖quarterTurn y‖ = ‖y‖ := by
  simp [quarterTurn_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two, add_comm]

/-- The square of the length of a nonzero vector of the plane does not vanish. -/
theorem mul_self_add_mul_self_ne_zero {d : EuclideanSpace ℝ (Fin 2)} (hd : d ≠ 0) :
    d 0 * d 0 + d 1 * d 1 ≠ 0 := fun h => hd <| by
  have h0 : d 0 = 0 := mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg (d 1)])
  have h1 : d 1 = 0 := mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg (d 0)])
  ext i
  fin_cases i <;> simp [h0, h1]

/-- A nonzero vector and its quarter turn are independent. -/
theorem eq_zero_of_smul_add_smul_quarterTurn {d : EuclideanSpace ℝ (Fin 2)} (hd : d ≠ 0)
    {a b : ℝ} (h : a • d + b • quarterTurn d = 0) : a = 0 ∧ b = 0 := by
  have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h
  have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) h
  simp [quarterTurn_apply] at h0 h1
  have hne := mul_self_add_mul_self_ne_zero hd
  exact ⟨(mul_eq_zero.1 (by linear_combination d 0 * h0 + d 1 * h1 :
      a * (d 0 * d 0 + d 1 * d 1) = 0)).resolve_right hne,
    (mul_eq_zero.1 (by linear_combination d 0 * h1 - d 1 * h0 :
      b * (d 0 * d 0 + d 1 * d 1) = 0)).resolve_right hne⟩

variable [IsManifold (𝓡 2) ∞ X]

omit [IsManifold (𝓡 2) ∞ X] in
/-- A smooth curve does not fill an open set of a chart. -/
theorem exists_notMem_range_of_isOpen [IsManifold (𝓡 2) ∞ X] {c : ℝ → X}
    (hc : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ c) (x : X) {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hne : U.Nonempty) (hUt : U ⊆ (chartAt (EuclideanSpace ℝ (Fin 2)) x).target) :
    ∃ y ∈ U, (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm y ∉ range c := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) x
  let S : Set ℝ := c ⁻¹' φ.source
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => φ (c t)
  have hdim : dimH (f '' S) < finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    refine lt_of_le_of_lt ?_
      (show (1 : ENNReal) < finrank ℝ (EuclideanSpace ℝ (Fin 2)) by simp)
    refine (dimH_image_le_of_locally_lipschitzOn fun t ht => ?_).trans
      ((dimH_mono (subset_univ _)).trans (Real.dimH_univ_eq_finrank ℝ).le) |>.trans (by simp)
    have hf : ContDiffAt ℝ 1 f t :=
      (contMDiffAt_iff_contDiffAt.1 ((contMDiffOn_chart.contMDiffAt
        (φ.open_source.mem_nhds ht)).comp t (hc t))).of_le (by simp)
    obtain ⟨C, u, hu, hC⟩ := hf.exists_lipschitzOnWith
    exact ⟨C, u, mem_nhdsWithin_of_mem_nhds hu, hC⟩
  obtain ⟨y, hy, hyU⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_mem_open hU hne
  refine ⟨y, hyU, fun ⟨t, e⟩ => hy ⟨t, ?_, ?_⟩⟩
  · change c t ∈ φ.source
    rw [e]; exact φ.map_target (hUt hyU)
  · change φ (c t) = y
    rw [e, φ.right_inv (hUt hyU)]

/-- **The detour.** A smooth loop is homotopic through loops to one which passes a point at the
integers only and runs straight through it in a chart. -/
theorem exists_detouredLoop {x₀ : X} {γ : FundamentalGroup X x₀} {c : ℝ → X}
    (hc : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ c) (hcp : Periodic c 1) (hcγ : LoopRepresents c γ) :
    ∃ (g : ℝ → X) (x : X) (p d : EuclideanSpace ℝ (Fin 2)) (η : ℝ),
      ContMDiff 𝓘(ℝ) (𝓡 2) ∞ g ∧ Periodic g 1 ∧ LoopRepresents g γ ∧ d ≠ 0 ∧ 0 < η ∧
      η < 1 / 2 ∧ p ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x).target ∧
      (∀ t, |t| ≤ η → p + t • quarterTurn d ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x).target ∧
        g t = (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm (p + t • quarterTurn d)) ∧
      ∀ t, g t = (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm p → ∃ k : ℤ, t = k := by
  -- first stay at the base point near the integers
  let B : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hμs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun z : ℝ × ℝ =>
      c (z.2 - Real.smoothTransition z.1 * ((z.2 - round z.2) * B (z.2 - round z.2))) := by
    have h := contMDiff_comp_sub_round (X := X)
      (f := fun z : ℝ × ℝ => c (z.2 - Real.smoothTransition z.1 * (z.2 * B z.2)))
      (G := fun z => c z.2) (a := 1 / 4)
      (hc.comp (contDiff_snd.sub ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (contDiff_snd.mul (B.contDiff.comp contDiff_snd)))).contMDiff)
      (hc.comp contDiff_snd.contMDiff) (fun _ => hcp) (by norm_num) fun s t ht => by
        rw [B.zero_of_le_dist (show (1 / 4 : ℝ) ≤ dist t 0 by simpa using ht), mul_zero, mul_zero,
          sub_zero]
    refine h.congr fun z => ?_
    simpa [sub_right_comm] using ((hcp.sub_int_mul_eq (round z.2) (x := z.2 -
      Real.smoothTransition z.1 * ((z.2 - round z.2) * B (z.2 - round z.2))))).symm
  set c₁ : ℝ → X := fun t => c (t - (t - round t) * B (t - round t)) with hc₁
  have hc₁s : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ c₁ := by
    refine (hμs.comp (contDiff_const.prodMk contDiff_id).contMDiff (f := fun t : ℝ => ((1 : ℝ), t))
      ).congr fun t => ?_
    simp [hc₁, Real.smoothTransition.one]
  have hc₁p : Periodic c₁ 1 := fun t => by
    simp only [hc₁, round_add_one, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]
    rw [show ∀ u : ℝ, t + 1 - u = t - u + 1 from fun u => by ring, hcp _]
  have hc₁γ : LoopRepresents c₁ γ := by
    let H : C(ℝ × ℝ, X) := ⟨_, hμs.continuous⟩
    have hH : ∀ s t, H (s, t + 1) = H (s, t) := fun s t => by
      simp only [H, ContinuousMap.coe_mk, round_add_one, Int.cast_add, Int.cast_one,
        add_sub_add_right_eq_sub]
      rw [show ∀ u : ℝ, t + 1 - u = t - u + 1 from fun u => by ring, hcp _]
    have h0 : (fun t => H (0, t)) = c := funext fun t => by
      simp [H, Real.smoothTransition.zero]
    have h1 : (fun t => H (1, t)) = c₁ := funext fun t => by
      simp [H, hc₁, Real.smoothTransition.one]
    exact h1 ▸ LoopRepresents.of_homotopy hH (h0.symm ▸ hcγ)
  have hrange : range c₁ ⊆ range c := by
    rintro _ ⟨t, rfl⟩
    exact mem_range_self _
  have hconst : ∀ t, |t| ≤ 1 / 8 → c₁ t = c 0 := fun t ht => by
    have hr : round t = 0 := round_eq_zero_iff.2
      ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
    simp [hc₁, hr, B.one_of_mem_closedBall (show t ∈ closedBall (0 : ℝ) (1 / 8) by simpa using ht)]
  -- a point off the loop in a chart at the base point
  set ψ := chartAt (EuclideanSpace ℝ (Fin 2)) (c 0)
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 ψ.open_target _
    (ψ.map_source (mem_chart_source _ (c 0)))
  obtain ⟨p, hp, hpc⟩ := exists_notMem_range_of_isOpen hc (c 0) isOpen_ball
    (nonempty_ball.2 (by linarith : (0 : ℝ) < R / 3))
    ((ball_subset_ball (by linarith)).trans hball)
  set q := ψ (c 0) with hq
  set d := p - q with hdef
  have hd : d ≠ 0 := sub_ne_zero.2 fun h =>
    hpc ⟨0, by rw [h, hq, ψ.left_inv (mem_chart_source _ _)]⟩
  have hdR : ‖d‖ < R / 3 := by rwa [← dist_eq_norm, ← mem_ball]
  -- the detour
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 64, 1 / 32, by norm_num, by norm_num⟩
  let a : ContDiffBump (0 : ℝ) := ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩
  set D : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => b t • d + (t * a t) • quarterTurn d with hD
  have hDs : ContDiff ℝ ∞ D :=
    (b.contDiff.smul contDiff_const).add ((contDiff_id.mul a.contDiff).smul contDiff_const)
  have hD0 : ∀ t, 1 / 16 ≤ |t| → D t = 0 := fun t ht => by
    rw [hD]
    simp [b.zero_of_le_dist (x := t) (show (1 / 32 : ℝ) ≤ dist t 0 by simp; linarith),
      a.zero_of_le_dist (x := t) (show (1 / 16 : ℝ) ≤ dist t 0 by simpa using ht)]
  have hmem : ∀ s t, q + Real.smoothTransition s • D t ∈ ball q R := fun s t => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg s)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one s)).trans_lt ?_
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, norm_quarterTurn, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg b.nonneg, abs_mul, abs_of_nonneg a.nonneg]
    have ha' : |t| * a t ≤ 1 := by
      rcases lt_or_ge |t| (1 / 16) with h | h
      · nlinarith [a.le_one (x := t), a.nonneg' t, abs_nonneg t]
      · rw [a.zero_of_le_dist (show (1 / 16 : ℝ) ≤ dist t 0 by simpa using h), mul_zero]
        exact zero_le_one
    nlinarith [b.le_one (x := t), norm_nonneg d]
  classical
  set f : ℝ × ℝ → X := fun z => if |z.2| < 1 / 8 then ψ.symm (q + Real.smoothTransition z.1 • D z.2)
    else c₁ z.2 with hfdef
  have hout : ∀ z : ℝ × ℝ, 1 / 16 ≤ |z.2| → f z = c₁ z.2 := fun z hz => by
    rw [hfdef]
    by_cases h : |z.2| < 1 / 8
    · simp only [if_pos h, hD0 _ hz, smul_zero, add_zero, hq,
        ψ.left_inv (mem_chart_source _ (c 0)), hconst _ h.le]
    · simp only [if_neg h]
  have hin : ∀ z : ℝ × ℝ, |z.2| < 1 / 8 →
      f z = ψ.symm (q + Real.smoothTransition z.1 • D z.2) := fun z hz => by
    rw [hfdef]; exact if_pos hz
  have hfs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f := by
    intro z
    have ha2 : Continuous fun w : ℝ × ℝ => |w.2| := continuous_snd.abs
    by_cases hz : |z.2| < 1 / 8
    · have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
          (fun w : ℝ × ℝ => q + Real.smoothTransition w.1 • D w.2) z :=
        (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
          (hDs.comp contDiff_snd))).contMDiff.contMDiffAt
      refine (((contMDiffOn_chart_symm (I := 𝓡 2) (x := c 0)).contMDiffAt
        (ψ.open_target.mem_nhds (hball (hmem _ _)))).comp z hs).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt ha2 continuous_const).mem_nhds hz] with w hw
      exact hin w hw
    · refine ((hc₁s.comp contDiff_snd.contMDiff) z).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const ha2).mem_nhds
        (show (1 / 16 : ℝ) < |z.2| by linarith [not_lt.1 hz])] with w hw
      exact hout w hw.le
  have hHs := contMDiff_comp_sub_round hfs (hc₁s.comp contDiff_snd.contMDiff)
    (fun _ => hc₁p) (a := 1 / 16) (by norm_num) fun s t ht => hout (s, t) ht
  set g : ℝ → X := fun t => f (1, t - round t) with hg
  have hrep : LoopRepresents g γ := by
    let H : C(ℝ × ℝ, X) := ⟨_, hHs.continuous⟩
    have hH : ∀ s t, H (s, t + 1) = H (s, t) := fun s t => by
      simp [H, round_add_one]
    have h0 : (fun t => H (0, t)) = c₁ := funext fun t => by
      change f (0, t - round t) = c₁ t
      have hper : c₁ (t - round t) = c₁ t := by simpa using hc₁p.sub_int_mul_eq (round t) (x := t)
      rcases lt_or_ge |t - round t| (1 / 8) with h | h
      · rw [hin _ h, Real.smoothTransition.zero, zero_smul, add_zero, hq,
          ψ.left_inv (mem_chart_source _ (c 0)), ← hper, hconst _ h.le]
      · rw [hout _ (by linarith), hper]
    exact LoopRepresents.of_homotopy hH (h0.symm ▸ hc₁γ)
  have hin1 : ∀ u, |u| < 1 / 8 → f (1, u) = ψ.symm (q + D u) := fun u hu => by
    rw [hin _ hu, Real.smoothTransition.one, one_smul]
  have htarget : ∀ u, q + D u ∈ ψ.target := fun u => hball (by simpa using hmem 1 u)
  refine ⟨g, c 0, p, d, 1 / 64, ?_, fun t => by simp [hg, round_add_one], hrep, hd, by norm_num,
    by norm_num, hball (ball_subset_ball (by linarith) hp), fun t ht => ?_, fun t ht => ?_⟩
  · exact hHs.comp (contDiff_const.prodMk contDiff_id).contMDiff
  · have hr : round t = 0 := round_eq_zero_iff.2
      ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
    have he : q + D t = p + t • quarterTurn d := by
      simp only [hD, b.one_of_mem_closedBall (show t ∈ closedBall (0 : ℝ) (1 / 64) by
        simpa using ht), a.one_of_mem_closedBall (show t ∈ closedBall (0 : ℝ) (1 / 32) by
        simp; linarith), one_smul, mul_one, hdef]
      abel
    refine ⟨he ▸ htarget t, ?_⟩
    rw [hg, ← he]
    simp only [hr, Int.cast_zero, sub_zero]
    exact hin1 t (by linarith)
  · set u := t - round t with hu
    refine ⟨round t, sub_eq_zero.1 ?_⟩
    rcases lt_or_ge |u| (1 / 16) with h | h
    · have h1 := ψ.symm.injOn (htarget u) (hball (ball_subset_ball (by linarith) hp))
        ((hin1 u (by linarith)).symm.trans ht)
      have h2 : (b u - 1) • d + (u * a u) • quarterTurn d = 0 := by
        have h3 : D u = d := by rw [hdef, ← h1, add_sub_cancel_left]
        rw [sub_smul, one_smul, sub_add_eq_add_sub]
        exact sub_eq_zero.2 h3
      obtain ⟨hb1, hua⟩ := eq_zero_of_smul_add_smul_quarterTurn hd h2
      have hub : |u| < 1 / 32 := by
        by_contra hn
        rw [b.zero_of_le_dist (show (1 / 32 : ℝ) ≤ dist u 0 by simpa using not_lt.1 hn)] at hb1
        norm_num at hb1
      rwa [a.one_of_mem_closedBall (show u ∈ closedBall (0 : ℝ) (1 / 32) by simpa using hub.le),
        mul_one] at hua
    · exact absurd (hrange ⟨u, rfl⟩) fun hu' => hpc (by
        rw [← ht]; change f (1, u) ∈ range c; rw [hout _ h]; exact hu')

/-- **The loop off a section.** A smooth loop is homotopic through loops to a loop `g` in an
open set carrying a map `φ` to the circle whose value at `g t` is never `exp (2πit)`. -/
theorem exists_loop_avoiding_section [T2Space X] {x₀ : X} {γ : FundamentalGroup X x₀}
    {c : ℝ → X} (hc : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ c) (hcp : Periodic c 1)
    (hcγ : LoopRepresents c γ) :
    ∃ (F : TopologicalSpace.Opens X) (φ : F → Circle) (g : ℝ → F),
      ContMDiff (𝓡 2) (𝓡 1) ∞ φ ∧ ContMDiff 𝓘(ℝ) (𝓡 2) ∞ g ∧ Periodic g 1 ∧
        LoopRepresents (fun t => (g t : X)) γ ∧
        ∀ t, φ (g t) ≠ Circle.exp (2 * π * t) := by
  classical
  obtain ⟨g, x, p, d, η, hgs, hgp, hgγ, hd, hη, hη2, hp, hline, honce⟩ :=
    exists_detouredLoop hc hcp hcγ
  set ψ := chartAt (EuclideanSpace ℝ (Fin 2)) x
  set L : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun z => p + z.1 • quarterTurn d + z.2 • d with hL
  set N : ℝ := d 0 * d 0 + d 1 * d 1
  set κ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun y =>
    ((d 0 * (y 1 - p 1) - d 1 * (y 0 - p 0)) / N, (d 0 * (y 0 - p 0) + d 1 * (y 1 - p 1)) / N)
    with hκ
  have hN : N ≠ 0 := mul_self_add_mul_self_ne_zero hd
  have hLκ : ∀ y, L (κ y) = y := fun y => by
    ext i
    fin_cases i <;>
      simp [hL, hκ, quarterTurn_apply] <;> field_simp <;> simp only [N] <;> ring
  have hκL : ∀ z, κ (L z) = z := fun z => by
    ext <;> simp [hL, hκ, quarterTurn_apply] <;> field_simp <;> simp only [N] <;> ring
  have hLc : Continuous L := by fun_prop
  -- a square round the point which the loop meets only near the integers
  have hM : IsCompact (g '' Icc η (1 - η)) := isCompact_Icc.image hgs.continuous
  have hne : ψ.symm p ∉ g '' Icc η (1 - η) := by
    rintro ⟨t, ht, he⟩
    obtain ⟨k, rfl⟩ := honce t he
    have h1 : (0 : ℝ) < k := hη.trans_le ht.1
    have h2 : (k : ℝ) < 1 := lt_of_le_of_lt ht.2 (by linarith)
    norm_cast at h1 h2
    omega
  have hU : IsOpen (ψ.target ∩ ψ.symm ⁻¹' (g '' Icc η (1 - η))ᶜ) :=
    ψ.symm.isOpen_inter_preimage hM.isClosed.isOpen_compl
  obtain ⟨r, hr, hsq⟩ := Metric.isOpen_iff.1 (hU.preimage hLc) (0, 0)
    (by simpa [hL] using And.intro hp hne)
  set σ := Real.smoothTransition (1 / 2)
  have hσ0 : 0 < σ := Real.smoothTransition.pos_of_pos (by norm_num)
  have hσ1 : σ < 1 := Real.smoothTransition.lt_one_of_lt_one (by norm_num)
  obtain ⟨ε, hε, hεr, hεη, hεσ, hεσ'⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ ε ≤ η ∧ ε ≤ σ ∧ ε ≤ 1 - σ :=
    ⟨min (min (r / 2) η) (min σ (1 - σ)),
      lt_min (lt_min (by linarith) hη) (lt_min hσ0 (by linarith)),
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  set e : ℝ × ℝ → X := fun z => ψ.symm (L z) with he
  set Box : Set X := e '' closedBall (0, 0) ε
  have hBtar : ∀ z ∈ closedBall ((0 : ℝ), (0 : ℝ)) ε,
      L z ∈ ψ.target ∧ e z ∉ g '' Icc η (1 - η) := fun z hz =>
    hsq (closedBall_subset_ball hεr hz)
  have hec : ContinuousOn e (closedBall (0, 0) ε) :=
    ψ.continuousOn_symm.comp hLc.continuousOn fun z hz => (hBtar z hz).1
  have hcoord : ∀ z ∈ closedBall ((0 : ℝ), (0 : ℝ)) ε, κ (ψ (e z)) = z := fun z hz => by
    rw [he, ψ.right_inv (hBtar z hz).1, hκL]
  have hBc : IsClosed Box := ((isCompact_closedBall _ _).image_of_continuousOn hec).isClosed
  have hsub : Icc (-ε) ε ×ˢ ({-ε, ε} : Set ℝ) ⊆ closedBall ((0 : ℝ), (0 : ℝ)) ε := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [mem_closedBall, dist_eq_norm, Prod.norm_def]
    rcases hb with hb | hb <;> simp at hb <;> subst hb <;>
      simp [Real.norm_eq_abs, abs_le.2 ha, abs_of_pos hε]
  have hK : IsClosed (e '' (Icc (-ε) ε ×ˢ ({-ε, ε} : Set ℝ))) :=
    ((isCompact_Icc.prod ((finite_singleton ε).insert (-ε)).isCompact).image_of_continuousOn
      (hec.mono hsub)).isClosed
  let F : TopologicalSpace.Opens X := ⟨_, hK.isOpen_compl⟩
  let ramp : X → Circle := fun y =>
    Circle.exp (2 * π * Real.smoothTransition (((κ (ψ y)).1 / ε + 1) / 2))
  let φ : F → Circle := fun y => if (y : X) ∈ Box then ramp y else 1
  have hκs : ContDiff ℝ ∞ κ := by fun_prop
  have hout1 : ∀ a : ℝ, ε ≤ |a| →
      Circle.exp (2 * π * Real.smoothTransition ((a / ε + 1) / 2)) = 1 := by
    intro a ha
    rcases le_abs.1 ha with h | h
    · have h1 : 1 ≤ a / ε := (one_le_div hε).2 h
      rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, Circle.exp_two_pi]
    · have h1 : a / ε ≤ -1 := (div_le_iff₀ hε).2 (by linarith)
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, Circle.exp_zero]
  have hφs : ContMDiff (𝓡 2) (𝓡 1) ∞ φ := by
    intro y
    by_cases hy : (y : X) ∈ Box
    · obtain ⟨z, hz, hzy⟩ := hy
      have hys : (y : X) ∈ ψ.source := hzy ▸ ψ.map_target (hBtar z hz).1
      have hz2 : |z.2| < ε := by
        rw [mem_closedBall, dist_eq_norm, Prod.norm_def] at hz
        simp only [Prod.mk_zero_zero, sub_zero, sup_le_iff, Real.norm_eq_abs] at hz
        refine lt_of_le_of_ne hz.2 fun h => y.2 ⟨z, ⟨abs_le.1 hz.1, ?_⟩, hzy⟩
        rcases (abs_eq hε.le).1 h with h | h <;> simp [h]
      -- nearby, outside the square the ramp is constant
      have hU : ∀ᶠ w : F in 𝓝 y, (w : X) ∈ ψ.source ∧ |(κ (ψ w)).2| < ε := by
        have hca : ContinuousAt (fun w : F => |(κ (ψ w)).2|) y :=
          (continuous_abs.comp (continuous_snd.comp hκs.continuous)).continuousAt.comp
            ((ψ.continuousAt hys).comp continuous_subtype_val.continuousAt)
        filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
          (ψ.open_source.mem_nhds hys), hca.eventually (eventually_lt_nhds
            (show |(κ (ψ (y : X))).2| < ε by rwa [← hzy, hcoord z hz]))] with w h1 h2 using ⟨h1, h2⟩
      have hrs : ContMDiffAt (𝓡 2) (𝓡 1) ∞ (fun w : F => ramp w) y := by
        refine (contMDiff_circleExp.contMDiffAt).comp y ?_
        exact ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
          ((((contDiff_fst.comp hκs).div_const ε).add contDiff_const).div_const 2))).contMDiff
            ).contMDiffAt.comp y (((contMDiffOn_chart (I := 𝓡 2) (x := x)).contMDiffAt
              (ψ.open_source.mem_nhds hys)).comp y contMDiff_subtype_val.contMDiffAt)
      refine hrs.congr_of_eventuallyEq ?_
      filter_upwards [hU] with w hw
      by_cases hwB : (w : X) ∈ Box
      · simp [φ, hwB]
      · simp only [φ, hwB, if_false, ramp]
        refine (hout1 _ ?_).symm
        by_contra h
        refine hwB ⟨κ (ψ w), ?_, by rw [he]; simp only [hLκ, ψ.left_inv hw.1]⟩
        rw [mem_closedBall, dist_eq_norm, Prod.norm_def]
        simp [Real.norm_eq_abs, (not_le.1 h).le, hw.2.le]
    · refine contMDiffAt_const.congr_of_eventuallyEq (f := fun _ => (1 : Circle)) ?_
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hBc.isOpen_compl.mem_nhds hy)] with w hw
      simp [φ, show (w : X) ∉ Box from hw]
  -- the loop near the integers and away from them
  have hsplit : ∀ t : ℝ, (|t - round t| ≤ η ∧
      g t = e (t - round t, 0)) ∨ g t ∈ g '' Icc η (1 - η) := fun t => by
    rcases le_or_gt |t - round t| η with h | h
    · refine Or.inl ⟨h, ?_⟩
      rw [← show g (t - round t) = g t by simpa using hgp.sub_int_mul_eq (round t) (x := t),
        (hline _ h).2, he]
      simp [hL]
    · refine Or.inr ⟨Int.fract t, ?_, ?_⟩
      · rw [abs_sub_round_eq_min] at h
        exact ⟨h.le.trans (min_le_left _ _),
          by linarith [min_le_right (Int.fract t) (1 - Int.fract t)]⟩
      · rw [Int.fract]; simpa using hgp.sub_int_mul_eq ⌊t⌋ (x := t)
  have hmemB : ∀ u, |u| ≤ η → e (u, 0) ∈ Box → |u| ≤ ε := fun u hu ⟨z, hz, hze⟩ => by
    have h1 : κ (ψ (e z)) = κ (ψ (e (u, 0))) := congrArg (fun y => κ (ψ y)) hze
    rw [hcoord z hz, he, ψ.right_inv (by simpa [hL] using (hline u hu).1), hκL] at h1
    subst h1
    rw [mem_closedBall, dist_eq_norm, Prod.norm_def] at hz
    simpa [Real.norm_eq_abs] using hz
  have hgF : ∀ t, g t ∈ F := fun t hm => by
    rcases hsplit t with ⟨hu, hgt⟩ | hgM
    · rw [hgt] at hm
      obtain ⟨z, hz, hze⟩ := hm
      have h1 : κ (ψ (e z)) = κ (ψ (e (t - round t, 0))) := congrArg (fun y => κ (ψ y)) hze
      rw [hcoord z (hsub hz), he, ψ.right_inv (by simpa [hL] using (hline _ hu).1), hκL] at h1
      subst h1
      rcases hz.2 with h | h <;> simp at h <;> linarith
    · obtain ⟨z, hz, hze⟩ := hm
      exact (hBtar z (hsub hz)).2 (hze ▸ hgM)
  refine ⟨F, φ, fun t => ⟨g t, hgF t⟩, hφs, (ContMDiff.subtypeVal_comp_iff F _).1 hgs,
    fun t => Subtype.ext (hgp t), hgγ, fun t h => ?_⟩
  have hexp : Circle.exp (2 * π * t) = Circle.exp (2 * π * (t - round t)) :=
    Circle.exp_eq_exp.2 ⟨round t, by ring⟩
  rw [hexp] at h
  by_cases hB : g t ∈ Box
  · rcases hsplit t with ⟨hu, hgt⟩ | hgM
    · set u := t - round t
      have huε := hmemB u hu (hgt ▸ hB)
      have hφv : φ ⟨g t, hgF t⟩ =
          Circle.exp (2 * π * Real.smoothTransition ((u / ε + 1) / 2)) := by
        simp only [φ, hB, if_true, ramp]
        rw [hgt, he, ψ.right_inv (by simpa [hL] using (hline u hu).1), hκL]
      rw [hφv] at h
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
      set S := Real.smoothTransition ((u / ε + 1) / 2)
      have hk' : S - u = k := by
        have : 2 * π * (S - u - k) = 0 := by linarith
        simpa [Real.pi_ne_zero, sub_eq_zero] using this
      have hS0 := Real.smoothTransition.nonneg ((u / ε + 1) / 2)
      have hS1 := Real.smoothTransition.le_one ((u / ε + 1) / 2)
      have hrange : 0 < S - u ∧ S - u < 1 := by
        rcases lt_trichotomy u 0 with hn | hn | hn
        · have hS : S ≤ σ := Real.smoothTransition.monotone
            (by linarith [div_neg_of_neg_of_pos hn hε])
          refine ⟨by linarith, ?_⟩
          rcases eq_or_lt_of_le (abs_le.1 huε).1 with he' | he'
          · have : S = 0 := Real.smoothTransition.zero_of_nonpos (by
              rw [← he', neg_div, div_self hε.ne']; norm_num)
            linarith
          · linarith
        · have : S = σ := by simp [S, σ, hn]
          constructor <;> linarith
        · have hS : σ ≤ S := Real.smoothTransition.monotone (by linarith [div_pos hn hε])
          refine ⟨?_, by linarith⟩
          rcases eq_or_lt_of_le (abs_le.1 huε).2 with he' | he'
          · have : S = 1 := Real.smoothTransition.one_of_one_le (by
              rw [he', div_self hε.ne']; norm_num)
            linarith
          · linarith
      have h1 : (0 : ℝ) < k := hk' ▸ hrange.1
      have h2 : (k : ℝ) < 1 := hk' ▸ hrange.2
      norm_cast at h1 h2
      omega
    · obtain ⟨z, hz, hze⟩ := hB
      exact (hBtar z hz).2 (hze ▸ hgM)
  · have hφ1 : φ ⟨g t, hgF t⟩ = 1 := by simp [φ, hB]
    rw [hφ1, ← Circle.exp_zero] at h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    have hk' : t - round t = (-k : ℤ) := by
      have : 2 * π * (t - round t + k) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (by positivity)
      push_cast; linarith
    refine hB ?_
    rcases hsplit t with ⟨-, hgt⟩ | hgM
    · have h2 := abs_sub_round t
      rw [hk'] at h2
      have : (-k : ℤ) = 0 := by
        rw [← abs_nonpos_iff]
        have : ((|(-k : ℤ)| : ℤ) : ℝ) < 1 := by push_cast at h2 ⊢; linarith
        norm_cast at this; omega
      rw [hgt, hk', this]
      exact ⟨(0, 0), by simp [hε.le], by simp⟩
    · exfalso
      obtain ⟨u, hu, hgu⟩ := hgM
      have h0 : g t = ψ.symm p := by
        rw [show t = ((round t + -k : ℤ) : ℝ) by push_cast at hk' ⊢; linarith]
        rw [show g (((round t + -k : ℤ)) : ℝ) = g 0 by simpa using hgp.int_mul_eq (round t + -k)]
        simpa using (hline 0 (by simpa using hη.le)).2
      exact hne ⟨u, hu, hgu.trans h0⟩

end Canon

end
