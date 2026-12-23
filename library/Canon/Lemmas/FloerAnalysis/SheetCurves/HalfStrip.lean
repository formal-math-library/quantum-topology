/-
Growth of holomorphic curves over a half strip.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.ExchangedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Curves over a half strip

A Phragmén-Lindelöf principle for the zeros of holomorphic functions of two variables: if the second
coordinate has a negative real part over the edges of a half strip, and its real part grows at most
linearly, then it is exponentially small at the end of the half strip.

## Main results

* `FloerAnalysis.exists_zero_re_lt`: a maximum principle for zeros.
* `FloerAnalysis.re_le_mul_exp`: curves over a half strip.
-/

open Complex Filter Metric Set Topology

noncomputable section

namespace FloerAnalysis

/-- **A maximum principle** for the zeros of a holomorphic function `g` of two variables: near a
zero there are others at which the real part of `V - β σ` is larger, or the same with a larger real
part of `σ`. -/
theorem exists_zero_re_lt {g : ℂ × ℂ → ℂ} {β : ℂ → ℂ} {σ V : ℂ} (hg : AnalyticAt ℂ g (σ, V))
    (h0 : g (σ, V) = 0) (hβ : AnalyticAt ℂ β σ) {U : Set (ℂ × ℂ)} (hU : U ∈ 𝓝 (σ, V)) :
    ∃ y ∈ U, g y = 0 ∧ ((V - β σ).re < (y.2 - β y.1).re ∨
      (V - β σ).re = (y.2 - β y.1).re ∧ σ.re < y.1.re) := by
  set v : ℂ := V - β σ with hv
  have hV : (σ, β σ + v) = (σ, V) := by rw [hv, add_sub_cancel]
  have h1 : AnalyticAt ℂ (fun x : ℂ × ℂ => (x.1, β x.1 + x.2)) (σ, v) :=
    analyticAt_fst.prod ((hβ.fun_comp_of_eq analyticAt_fst rfl).add analyticAt_snd)
  obtain ⟨O, hO, O', hO', hOU⟩ := mem_nhds_prod_iff.1 (h1.continuousAt (hV ▸ hU))
  have hpos (z : ℂ) : Tendsto (fun t : ℝ => z + t) (𝓝[>] 0) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _
      (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (ne_of_gt ht : t ≠ 0)
  have h2 : (∀ᶠ w in 𝓝[≠] v, ∃ ζ ∈ O, g (ζ, β ζ + w) = 0) ∨ ∀ᶠ ζ in 𝓝 σ, g (ζ, β ζ + v) = 0 := by
    by_cases hfr : ∃ᶠ x in 𝓝 (σ, v), g (x.1, β x.1 + x.2) ≠ 0
    · exact (eventually_exists_eq_zero_or (hg.comp_of_eq h1 hV) hfr hO).imp_right fun h =>
        h.2.resolve_right (not_not.2 ((congrArg g hV).trans h0))
    · exact .inr (((Continuous.prodMk_left v).tendsto σ).eventually
        ((not_frequently.1 hfr).mono fun _ => not_not.1))
  obtain h2 | h2 := h2
  · obtain ⟨t, ⟨⟨ζ, hζ, h3⟩, h4⟩, ht⟩ := (((hpos v).eventually
      (h2.and (mem_nhdsWithin_of_mem_nhds hO'))).and self_mem_nhdsWithin).exists
    exact ⟨(ζ, β ζ + (v + t)), hOU (mk_mem_prod hζ h4), h3, .inl (by simpa using ht)⟩
  · obtain ⟨t, ⟨h3, h4⟩, ht⟩ := (((hpos σ).eventually
      (mem_nhdsWithin_of_mem_nhds (h2.and hO))).and self_mem_nhdsWithin).exists
    exact ⟨(σ + t, β (σ + t) + v), hOU (mk_mem_prod h4 (mem_of_mem_nhds hO')), h3,
      .inr ⟨by simp, by simpa using ht⟩⟩

/-- **Curves over a half strip.** Near each pair `(σ, V)` with `0 ≤ re V` the set `Γ` is the set of
zeros of a holomorphic function, and it has the period `i` in `V`. Over the edges of the half strip
`re σ ≤ 0`, `|im σ| ≤ b` the real part of `V` is negative. If it grows at most linearly, then it is
exponentially small at the end of the half strip. -/
theorem re_le_mul_exp {Γ : Set (ℂ × ℂ)} {b C : ℝ} (hb : 0 < b) (hC : 0 < C)
    (hΓ : ∀ x : ℂ × ℂ, 0 ≤ x.2.re → ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g x ∧
      ∀ᶠ y in 𝓝 x, y ∈ Γ ↔ g y = 0)
    (hI : ∀ x ∈ Γ, ∀ n : ℤ, (x.1, x.2 + n * I) ∈ Γ)
    (hedge : ∀ x ∈ Γ, x.1.re ≤ 0 → |x.1.im| = b → x.2.re < 0)
    (hle : ∀ x ∈ Γ, x.1.re ≤ 0 → |x.1.im| ≤ b → x.2.re ≤ C * (1 - x.1.re))
    {x : ℂ × ℂ} (hx : x ∈ Γ) (hx0 : x.1.re ≤ 0) (hxb : |x.1.im| ≤ b) :
    x.2.re ≤ 2 * C * Real.exp (x.1.re / b) := by
  have hcl : IsClosed (Γ ∩ {x | 0 ≤ x.2.re}) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have h1 : 0 ≤ x.2.re := closure_minimal inter_subset_right
      (isClosed_le continuous_const (continuous_re.comp continuous_snd)) hx
    obtain ⟨g, hg, hgΓ⟩ := hΓ x h1
    refine ⟨hgΓ.self_of_nhds.2 ?_, h1⟩
    by_contra h2
    obtain ⟨y, h3, h4, h5⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually
      (hgΓ.and (hg.continuousAt.eventually_ne h2))).exists
    exact h5 (h4.1 h3.1)
  have hcos (t : ℝ) (ht : |t| ≤ b) : 1 / 2 ≤ Real.cos (t / b) := by
    have h1 : |t / b| ≤ 1 := by
      rw [abs_div, abs_of_pos hb]
      exact div_le_one_of_le₀ ht hb.le
    have h2 := Real.one_sub_sq_div_two_le_cos (x := t / b)
    have h3 := (sq_le_one_iff_abs_le_one _).2 h1
    linarith
  have key (δ : ℝ) (hδ : 0 < δ) :
      x.2.re ≤ 2 * C * Real.exp (x.1.re / b) + δ * Real.exp (-(x.1.re / b)) := by
    set β : ℂ → ℂ := fun σ => 2 * C * exp (σ / b) + δ * exp (-(σ / b)) with hβ
    have hβre (σ : ℂ) : (β σ).re =
        (2 * C * Real.exp (σ.re / b) + δ * Real.exp (-(σ.re / b))) * Real.cos (σ.im / b) := by
      rw [hβ, add_re, re_ofReal_mul, mul_assoc, ← ofReal_ofNat, re_ofReal_mul, re_ofReal_mul,
        exp_re, exp_re, neg_re, neg_im, Real.cos_neg, div_ofReal_re, div_ofReal_im]
      ring
    by_contra! hlt
    obtain ⟨S, hS⟩ : ∃ S : ℝ, ∀ s ≥ S, C * (1 + b * s) < δ / 2 * Real.exp s := by
      refine ⟨max 1 (4 * C * (1 + b) / δ), fun s hs => ?_⟩
      have h1 : 1 ≤ s := (le_max_left _ _).trans hs
      have h2 : 4 * C * (1 + b) ≤ s * δ := (div_le_iff₀ hδ).1 ((le_max_right _ _).trans hs)
      have h3 := Real.quadratic_le_exp_of_nonneg (zero_le_one.trans h1)
      nlinarith [mul_le_mul_of_nonneg_right h2 (zero_le_one.trans h1),
        mul_pos hδ (one_pos.trans_le h1), mul_le_mul_of_nonneg_left h3 hδ.le,
        mul_le_mul_of_nonneg_left h1 hC.le]
    set K : Set (ℂ × ℂ) := (Icc (-(b * S)) 0 ×ℂ Icc (-b) b) ×ˢ
      (Icc 0 (C * (1 + b * S)) ×ℂ Icc 0 1) with hK
    have hKc : IsCompact K := ((isCompact_Icc.reProdIm isCompact_Icc).prod
      (isCompact_Icc.reProdIm isCompact_Icc))
    have hQ : IsCompact (Γ ∩ K) := by
      have h1 : Γ ∩ K = Γ ∩ {x | 0 ≤ x.2.re} ∩ K :=
        ext fun y => ⟨fun h => ⟨⟨h.1, h.2.2.1.1⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      exact h1 ▸ hKc.inter_left hcl
    set p : ℂ × ℂ → ℝ := fun y => (y.2 - β y.1).re with hp
    have hpc : Continuous p := by
      rw [hp, hβ]
      fun_prop
    have hβ0 (σ : ℂ) (hσ : |σ.im| ≤ b) :
        C * Real.exp (σ.re / b) + δ / 2 * Real.exp (-(σ.re / b)) ≤ (β σ).re := by
      rw [hβre]
      refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (hcos _ hσ) (by positivity))
    have enter (y : ℂ × ℂ) (hy : y ∈ Γ) (hy0 : y.1.re ≤ 0) (hyb : |y.1.im| ≤ b) (hpy : 0 < p y) :
        ∃ y' ∈ Γ ∩ K, y'.1 = y.1 ∧ p y' = p y := by
      have h1 := hle y hy hy0 hyb
      have h2 := hβ0 y.1 hyb
      have h3 : (β y.1).re < y.2.re := by simpa [hp] using hpy
      have h4 : 0 < C * Real.exp (y.1.re / b) := by positivity
      have h5 : 0 < δ / 2 * Real.exp (-(y.1.re / b)) := by positivity
      have h6 : -(b * S) ≤ y.1.re := by
        by_contra! h6
        have h7 : S ≤ -(y.1.re / b) := by
          rw [← neg_div, le_div_iff₀ hb]
          linarith
        have h8 := hS _ h7
        rw [← neg_div, mul_div_cancel₀ _ hb.ne', neg_div] at h8
        linarith
      refine ⟨(y.1, y.2 + (-⌊y.2.im⌋ : ℤ) * I), ⟨hI y hy _, ⟨⟨h6, hy0⟩, abs_le.1 hyb⟩, ?_, ?_⟩, rfl,
        by simp [hp]⟩
      · have h7 : C * (1 - y.1.re) ≤ C * (1 + b * S) :=
          mul_le_mul_of_nonneg_left (by linarith) hC.le
        simpa using ⟨by linarith, by linarith⟩
      · have h7 := Int.fract_nonneg y.2.im
        have h8 := Int.fract_lt_one y.2.im
        rw [← Int.self_sub_floor] at h7 h8
        simpa using ⟨by linarith, by linarith⟩
    have hpx : 0 < p x := by
      have h1 : (β x.1).re ≤ 2 * C * Real.exp (x.1.re / b) + δ * Real.exp (-(x.1.re / b)) := by
        rw [hβre]
        exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
      simpa [hp] using h1.trans_lt hlt
    obtain ⟨x₁, hx₁, -, hpx₁⟩ := enter x hx hx0 hxb hpx
    obtain ⟨z₀, hz₀, hz₀m⟩ := hQ.exists_isMaxOn ⟨x₁, hx₁⟩ hpc.continuousOn
    obtain ⟨z, ⟨hz, hzp⟩, hzm⟩ := (hQ.inter_right (isClosed_le continuous_const hpc)).exists_isMaxOn
      (f := fun y => y.1.re) ⟨z₀, hz₀, le_refl (p z₀)⟩ (by fun_prop)
    have hz0 : 0 < p z := hpx.trans_le (hpx₁.ge.trans ((hz₀m hx₁).trans hzp))
    have hzr : z.1.re < 0 := by
      refine lt_of_le_of_ne hz.2.1.1.2 fun h1 => ?_
      have h2 := hle z hz.1 h1.le (abs_le.2 hz.2.1.2)
      have h3 := hβ0 z.1 (abs_le.2 hz.2.1.2)
      have h4 : (β z.1).re < z.2.re := by simpa [hp] using hz0
      rw [h1] at h2
      rw [h1, zero_div, neg_zero, Real.exp_zero] at h3
      linarith
    have hzi : |z.1.im| < b := lt_of_le_of_ne (abs_le.2 hz.2.1.2) fun h1 =>
      (hedge z hz.1 hzr.le h1).not_ge hz.2.2.1.1
    obtain ⟨g, hg, hgΓ⟩ := hΓ z hz.2.2.1.1
    have hU : IsOpen ({y : ℂ × ℂ | y.1.re < 0} ∩ {y | |y.1.im| < b}) :=
      (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
    obtain ⟨y, ⟨hy, hy1, hy2⟩, hy0, h⟩ := exists_zero_re_lt hg (hgΓ.self_of_nhds.1 hz.1) (β := β)
      (by fun_prop) (hgΓ.and (hU.mem_nhds ⟨hzr, hzi⟩))
    have h' : p z < p y ∨ p z = p y ∧ z.1.re < y.1.re := h
    obtain ⟨y', hy', hyy, hpy⟩ := enter y (hy.2 hy0) hy1.le hy2.le (by
      rcases h' with h' | h'
      exacts [hz0.trans h', hz0.trans_eq h'.1])
    have h1 : p y' ≤ p z₀ := hz₀m hy'
    rcases h' with h' | ⟨h', h2⟩
    · exact (h'.trans_le (hpy.ge.trans (h1.trans hzp))).false
    · have h3 : y'.1.re ≤ z.1.re := hzm ⟨hy', hzp.trans (h'.trans hpy.symm).le⟩
      rw [hyy] at h3
      exact h3.not_gt h2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := key (ε / Real.exp (-(x.1.re / b))) (by positivity)
  rwa [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at h1

end FloerAnalysis
