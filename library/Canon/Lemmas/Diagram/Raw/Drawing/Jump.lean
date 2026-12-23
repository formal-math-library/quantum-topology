/-
The winding sum of a flow jumps by the weight of an arc when the arc is crossed.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.Side
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The jump of the winding sum across an arc

Let `A` be a drawing of an oriented code and `z` a flow.  At an inner point of the arc that starts
at the dart `d`, the side value of the winding sum of `z` on the left of the arc exceeds the side
value on the right by `z d * 2πi`
(`Diagram.RawPD.ComplexDrawing.sideValue_sub_sideValue`).

The proof splits the winding sum into the integral over a short piece of the arc through the
point, which is a difference of logarithms on a slit plane, and a rest that is continuous at the
point.
-/

open Set ComplexCurve Filter

open scoped Topology

namespace Diagram

namespace RawPD

namespace ComplexDrawing

variable {P : RawPD} {o : P.Orientation} {k : ℕ} (A : P.ComplexDrawing o k)

/-- The integral of `dw / (w - q)` along a piece of a curve through the point `γ t₀`, for `q` next
to this point in a direction `w` such that the piece meets the line through `γ t₀` in the
direction `w` only at the parameter `t₀`, is a difference of principal logarithms. -/
theorem integral_offset_eq {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    {a b t₀ : ℝ} {w : ℂ} {ε : ℝ} (hε : 0 < ε) (hw : w ≠ 0)
    (hψ : ∀ t ∈ uIcc a b, t ≠ t₀ → cross w (γ t - γ t₀) ≠ 0) :
    ∫ t in a..b, γ' t / (γ t - (γ t₀ + ε * w)) =
      Complex.log (-(starRingEnd ℂ w) * (γ b - γ t₀) + ε * Complex.normSq w) -
        Complex.log (-(starRingEnd ℂ w) * (γ a - γ t₀) + ε * Complex.normSq w) := by
  have hform : ∀ t, -(starRingEnd ℂ w) * (γ t - (γ t₀ + ε * w)) =
      -(starRingEnd ℂ w) * (γ t - γ t₀) + ε * Complex.normSq w := by
    intro t
    rw [Complex.normSq_eq_conj_mul_self]
    ring
  rw [← hform b, ← hform a]
  refine LogIntegral.integral_eq_log_sub_log hγ hγ' fun t ht => ?_
  rw [hform t, Complex.mem_slitPlane_iff]
  by_cases h : t = t₀
  · left
    rw [h, sub_self, mul_zero, zero_add, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos hε (Complex.normSq_pos.2 hw)
  · right
    have h1 := hψ t ht h
    rw [cross_eq_im] at h1
    rw [← Complex.ofReal_mul, Complex.add_im, Complex.ofReal_im, add_zero, neg_mul, Complex.neg_im]
    exact neg_ne_zero.2 h1

/-- The principal logarithm of `-x` for `x` in the lower half plane. -/
theorem log_neg_of_im_neg {x : ℂ} (hx : x.im < 0) :
    Complex.log (-x) = Complex.log x + Real.pi * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hx]

/-- The principal logarithm of `-x` for `x` in the upper half plane. -/
theorem log_neg_of_im_pos {x : ℂ} (hx : 0 < x.im) :
    Complex.log (-x) = Complex.log x - Real.pi * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hx]

/-- A point strictly inside the arc of a dart lies on no other arc, and on this arc only at one
parameter. -/
theorem eq_of_curve_eq_of_mem {d d' : P.Dart} (hd : o.out d = true) (hd' : o.out d' = true)
    {t₀ s : ℝ} (ht : t₀ ∈ Ioo (A.par d) (A.par d + A.step d))
    (hs : s ∈ Icc (A.par d') (A.par d' + A.step d'))
    (heq : A.curve (A.comp d') s = A.curve (A.comp d) t₀) : d' = d ∧ s = t₀ := by
  have hsimple : A.IsSimple (A.comp d) t₀ := by
    have := A.isSimple_of_mem hd (θ := t₀ - A.par d) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [add_sub_cancel] at this
  have hsame : SameParam (A.comp d') (A.comp d) s t₀ := hsimple _ _ heq
  have hsimple' : A.IsSimple (A.comp d') s := hsimple.of_sameParam hsame
  obtain ⟨hcomp, m, hm⟩ := hsame
  -- the parameter `s` is not an end of the arc of `d'`
  have hs1 : s ≠ A.par d' := fun h => A.not_isSimple_par d' (h ▸ hsimple')
  have hs2 : s ≠ A.par d' + A.step d' := by
    intro h
    exact A.not_isSimple_par (P.edge d') ((h ▸ hsimple').of_sameParam (A.sameParam_edge d' hd'))
  have hs' : s ∈ Ioo (A.par d') (A.par d' + A.step d') :=
    ⟨lt_of_le_of_ne hs.1 (Ne.symm hs1), lt_of_le_of_ne hs.2 hs2⟩
  -- neither arc starts inside the other one
  have h1 : A.par d' ≤ A.par d + m * (2 * Real.pi) := by
    by_contra hlt
    rw [not_le] at hlt
    have hθ : A.par d' - m * (2 * Real.pi) - A.par d ∈ Ioo 0 (A.step d) :=
      ⟨by linarith, by linarith [hs'.1, ht.2]⟩
    refine A.not_isSimple_par d' ((A.isSimple_of_mem hd hθ).of_sameParam ⟨hcomp, m, ?_⟩)
    ring
  have h2 : A.par d + m * (2 * Real.pi) ≤ A.par d' := by
    by_contra hlt
    rw [not_le] at hlt
    have hθ : A.par d + m * (2 * Real.pi) - A.par d' ∈ Ioo 0 (A.step d') :=
      ⟨by linarith, by linarith [hs'.2, ht.1]⟩
    refine A.not_isSimple_par d ((A.isSimple_of_mem hd' hθ).of_sameParam ⟨hcomp.symm, -m, ?_⟩)
    push_cast
    ring
  have hpar : A.par d' = A.par d + m * (2 * Real.pi) := le_antisymm h1 h2
  have hdd : d = d' := A.eq_of_sameParam d d' hd hd' ⟨hcomp.symm, -m, by
    rw [hpar]
    push_cast
    ring⟩
  subst hdd
  have hm0 : (m : ℝ) * (2 * Real.pi) = 0 := by linarith
  exact ⟨rfl, by linarith⟩

/-- **The winding sum jumps by the weight of the arc.**  At an inner point of the arc that starts
at the dart `d`, let `w` be a direction pointing to the left of the arc.  Then the side value of
the winding sum of a flow `z` in the direction `w` exceeds the side value in the direction `-w` by
`z d * 2πi`. -/
theorem sideValue_sub_sideValue (z : P.Dart → ℤ) {d : P.Dart} (hd : o.out d = true) {t₀ : ℝ}
    (ht : t₀ ∈ Ioo (A.par d) (A.par d + A.step d)) {w : ℂ}
    (hw : 0 < cross (A.velocity (A.comp d) t₀) w) {vL vR : ℂ}
    (hL : A.HasSideValue z (A.curve (A.comp d) t₀) w vL)
    (hR : A.HasSideValue z (A.curve (A.comp d) t₀) (-w) vR) :
    vL - vR = z d * (2 * Real.pi * Complex.I) := by
  classical
  set i := A.comp d with hi
  set γ := A.curve i with hγdef
  set γ' := A.velocity i with hγ'def
  set p := γ t₀ with hp
  have hγ : ∀ t, HasDerivAt γ (γ' t) t := A.hasDerivAt i
  have hγ' : Continuous γ' := A.continuous_velocity i
  have hγc : Continuous γ := A.continuous_curve i
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [cross_zero_right] at hw
    exact lt_irrefl _ hw
  -- a short parameter interval about `t₀` on which `w` points to the left of the curve
  have hopen : IsOpen {s : ℝ | 0 < cross (γ' s) w} :=
    isOpen_lt continuous_const (continuous_cross.comp (hγ'.prodMk continuous_const))
  obtain ⟨η₁, hη₁, hball⟩ := Metric.isOpen_iff.1 hopen t₀ hw
  set η := min η₁ (min (t₀ - A.par d) (A.par d + A.step d - t₀)) / 2 with hη
  have hηpos : 0 < η := by
    have : 0 < min η₁ (min (t₀ - A.par d) (A.par d + A.step d - t₀)) :=
      lt_min hη₁ (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
    positivity
  have hη1 : η < η₁ := by
    have := min_le_left η₁ (min (t₀ - A.par d) (A.par d + A.step d - t₀))
    have h0 : 0 < min η₁ (min (t₀ - A.par d) (A.par d + A.step d - t₀)) :=
      lt_min hη₁ (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
    rw [hη]
    linarith
  have hη2 : A.par d < t₀ - η := by
    have h1 := min_le_right η₁ (min (t₀ - A.par d) (A.par d + A.step d - t₀))
    have h2 := min_le_left (t₀ - A.par d) (A.par d + A.step d - t₀)
    have h0 : 0 < min η₁ (min (t₀ - A.par d) (A.par d + A.step d - t₀)) :=
      lt_min hη₁ (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
    rw [hη]
    linarith
  have hη3 : t₀ + η < A.par d + A.step d := by
    have h1 := min_le_right η₁ (min (t₀ - A.par d) (A.par d + A.step d - t₀))
    have h2 := min_le_right (t₀ - A.par d) (A.par d + A.step d - t₀)
    have h0 : 0 < min η₁ (min (t₀ - A.par d) (A.par d + A.step d - t₀)) :=
      lt_min hη₁ (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
    rw [hη]
    linarith
  have hpos : ∀ s : ℝ, |s - t₀| ≤ η → 0 < cross (γ' s) w := fun s hs =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_le_of_lt hs hη1)
  -- the height of the curve over the line through `p` in the direction `w`
  set ψ : ℝ → ℝ := fun s => cross w (γ s - p) with hψdef
  have hψd : ∀ s, HasDerivAt ψ (cross w (γ' s)) s := fun s =>
    hasDerivAt_cross w ((hγ s).sub_const p)
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun s => (hψd s).continuousAt
  have hψ0 : ψ t₀ = 0 := by simp only [hψdef, hp, sub_self, cross_zero_right]
  have hψneg : ∀ s, t₀ < s → s ≤ t₀ + η → ψ s < 0 := by
    intro s hs1 hs2
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope ψ (fun s => cross w (γ' s)) hs1
      hψc.continuousOn (fun x _ => hψd x)
    have hcpos : 0 < cross (γ' c) w := hpos c (by
      rw [abs_le]
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩)
    rw [cross_swap, hψ0, sub_zero, eq_div_iff (by linarith : s - t₀ ≠ 0)] at hc'
    nlinarith
  have hψpos : ∀ s, t₀ - η ≤ s → s < t₀ → 0 < ψ s := by
    intro s hs1 hs2
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope ψ (fun s => cross w (γ' s)) hs2
      hψc.continuousOn (fun x _ => hψd x)
    have hcpos : 0 < cross (γ' c) w := hpos c (by
      rw [abs_le]
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩)
    rw [cross_swap, hψ0, zero_sub, eq_div_iff (by linarith : t₀ - s ≠ 0)] at hc'
    nlinarith
  have hψne : ∀ t ∈ uIcc (t₀ - η) (t₀ + η), t ≠ t₀ → cross w (γ t - γ t₀) ≠ 0 := by
    intro t ht' hne
    rw [uIcc_of_le (by linarith)] at ht'
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hψpos t ht'.1 h).ne'
    · exact (hψneg t h ht'.2).ne
  have hψne' : ∀ t ∈ uIcc (t₀ - η) (t₀ + η), t ≠ t₀ → cross (-w) (γ t - γ t₀) ≠ 0 := by
    intro t ht' hne
    rw [cross_neg_left]
    exact neg_ne_zero.2 (hψne t ht' hne)
  -- the integral over the short piece, and the rest of the winding sum
  set M : ℂ → ℂ := fun q => ∫ t in (t₀ - η)..(t₀ + η), γ' t / (γ t - q) with hM
  set I₁ : ℂ → ℂ := fun q => ∫ t in A.par d..(t₀ - η), γ' t / (γ t - q) with hI₁
  set I₂ : ℂ → ℂ := fun q => ∫ t in (t₀ + η)..(A.par d + A.step d), γ' t / (γ t - q) with hI₂
  set Rest : ℂ → ℂ := fun q =>
    (∑ d', if o.out d' = true ∧ d' ≠ d then (z d' : ℂ) * A.arcIntegral d' q else 0) +
      z d * (I₁ q + I₂ q) with hRest
  have hsplit : ∀ q, q ∉ A.support → A.windingSum z q = Rest q + z d * M q := by
    intro q hq
    have hint : ∀ a b : ℝ,
        IntervalIntegrable (fun t => γ' t / (γ t - q)) MeasureTheory.volume a b :=
      fun a b => LogIntegral.intervalIntegrable_integrand hγc hγ'
        fun t _ h => hq (h ▸ A.curve_mem_support i t)
    have harc : A.arcIntegral d q = I₁ q + M q + I₂ q := by
      simp only [hI₁, hM, hI₂]
      rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
        intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
      rfl
    have hsum : A.windingSum z q =
        (∑ d', if o.out d' = true ∧ d' ≠ d then (z d' : ℂ) * A.arcIntegral d' q else 0) +
          ∑ d', (if d' = d then (z d : ℂ) * A.arcIntegral d q else 0) := by
      unfold windingSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d' _ => ?_
      by_cases hdd : d' = d
      · subst hdd
        simp [hd]
      · simp [hdd]
    rw [hsum, Finset.sum_ite_eq' Finset.univ d, if_pos (Finset.mem_univ d), harc]
    simp only [hRest]
    ring
  -- the rest is continuous at `p`
  have hclosed : ∀ (j : Fin k) (a b : ℝ), IsClosed (A.curve j '' uIcc a b) := fun j a b =>
    (isCompact_uIcc.image (A.continuous_curve j)).isClosed
  have hcontInt : ∀ (j : Fin k) (a b : ℝ), p ∉ A.curve j '' uIcc a b →
      ContinuousAt (fun q => ∫ t in a..b, A.velocity j t / (A.curve j t - q)) p := fun j a b hpj =>
    (LogIntegral.continuousOn_integral (A.continuous_curve j) (A.continuous_velocity j) a
      b).continuousAt
      ((hclosed j a b).isOpen_compl.mem_nhds hpj)
  have hRestc : ContinuousAt Rest p := by
    refine ContinuousAt.add ?_ (continuousAt_const.mul (ContinuousAt.add ?_ ?_))
    · refine tendsto_finsetSum _ fun d' _ => ?_
      by_cases hdd : o.out d' = true ∧ d' ≠ d
      · simp only [if_pos hdd]
        have hc' : ContinuousAt (A.arcIntegral d') p := by
          refine hcontInt (A.comp d') (A.par d') (A.par d' + A.step d') ?_
          rintro ⟨s, hs, hsp⟩
          rw [uIcc_of_le (by linarith [A.step_pos d' hdd.1])] at hs
          exact hdd.2 (A.eq_of_curve_eq_of_mem hd hdd.1 ht hs hsp).1
        exact Tendsto.const_mul _ hc'
      · simp only [if_neg hdd]
        exact tendsto_const_nhds
    · refine hcontInt i _ _ ?_
      rintro ⟨s, hs, hsp⟩
      rw [uIcc_of_le hη2.le] at hs
      have := (A.eq_of_curve_eq_of_mem hd hd ht ⟨hs.1, by linarith [hs.2]⟩ hsp).2
      linarith [hs.2]
    · refine hcontInt i _ _ ?_
      rintro ⟨s, hs, hsp⟩
      rw [uIcc_of_le hη3.le] at hs
      have := (A.eq_of_curve_eq_of_mem hd hd ht ⟨by linarith [hs.1], hs.2⟩ hsp).2
      linarith [hs.1]
  -- the four logarithms
  set n : ℝ := Complex.normSq w with hn
  set cw : ℂ := starRingEnd ℂ w with hcw
  set ap : ℂ := cw * (γ (t₀ + η) - p) with hap
  set am : ℂ := cw * (γ (t₀ - η) - p) with ham
  have himp : ap.im < 0 := by
    have h1 : cross w (γ (t₀ + η) - p) < 0 := hψneg (t₀ + η) (by linarith) le_rfl
    rwa [cross_eq_im] at h1
  have himm : 0 < am.im := by
    have h1 : 0 < cross w (γ (t₀ - η) - p) := hψpos (t₀ - η) le_rfl (by linarith)
    rwa [cross_eq_im] at h1
  have hcomp : ∀ (G : ℂ → ℂ) (x u : ℂ), ContinuousAt G x →
      Tendsto (fun ε : ℝ => G (x + ε * u)) (𝓝[>] 0) (𝓝 (G x)) := by
    intro G x u hG
    have h1 : Tendsto (fun ε : ℝ => x + (ε : ℂ) * u) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun ε : ℝ => x + (ε : ℂ) * u) := by fun_prop
      simpa using hc.tendsto 0
    exact (hG.tendsto.comp h1).mono_left nhdsWithin_le_nhds
  have hslit : ∀ x : ℂ, x.im ≠ 0 → ContinuousAt Complex.log x := fun x hx =>
    continuousAt_clog (Complex.mem_slitPlane_iff.2 (Or.inr hx))
  have hlim : Tendsto (fun ε : ℝ => (Rest (p + ε * w) - Rest (p + ε * -w)) +
      z d * ((Complex.log (-ap + ε * n) - Complex.log (-am + ε * n)) -
        (Complex.log (ap + ε * n) - Complex.log (am + ε * n)))) (𝓝[>] 0)
      (𝓝 ((Rest p - Rest p) + z d * ((Complex.log (-ap) - Complex.log (-am)) -
        (Complex.log ap - Complex.log am)))) := by
    refine Tendsto.add ((hcomp Rest p w hRestc).sub (hcomp Rest p (-w) hRestc))
      (Tendsto.const_mul _ (Tendsto.sub (Tendsto.sub ?_ ?_) (Tendsto.sub ?_ ?_)))
    · exact hcomp Complex.log (-ap) n (hslit _ (by rw [Complex.neg_im]; linarith))
    · exact hcomp Complex.log (-am) n (hslit _ (by rw [Complex.neg_im]; linarith))
    · exact hcomp Complex.log ap n (hslit _ himp.ne)
    · exact hcomp Complex.log am n (hslit _ himm.ne')
  -- next to `p` the difference of the winding sums is given by this expression
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, vL - vR = (Rest (p + ε * w) - Rest (p + ε * -w)) +
      z d * ((Complex.log (-ap + ε * n) - Complex.log (-am + ε * n)) -
        (Complex.log (ap + ε * n) - Complex.log (am + ε * n))) := by
    filter_upwards [hL, hR, self_mem_nhdsWithin] with ε h1 h2 hε
    have hε' : 0 < ε := hε
    rw [← h1.2, ← h2.2, hsplit _ h1.1, hsplit _ h2.1]
    have hMp : M (p + ε * w) = Complex.log (-ap + ε * n) - Complex.log (-am + ε * n) := by
      have := integral_offset_eq hγ hγ' hε' hw0 hψne
      simp only [hM, hp, this, hap, ham, hcw, hn, neg_mul]
    have hMm : M (p + ε * -w) = Complex.log (ap + ε * n) - Complex.log (am + ε * n) := by
      have := integral_offset_eq hγ hγ' hε' (neg_ne_zero.2 hw0) hψne'
      simp only [hM, hp, this, hap, ham, hcw, hn, map_neg, neg_neg, Complex.normSq_neg]
    rw [hMp, hMm]
    ring
  have hfinal := tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim
  rw [hfinal, log_neg_of_im_neg himp, log_neg_of_im_pos himm]
  ring

end ComplexDrawing

end RawPD

end Diagram
