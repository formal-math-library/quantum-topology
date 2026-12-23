/-
A doubly periodic continuous function on the complex plane has no simple zeros.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Convex

/-!
# Doubly periodic functions have no simple zeros

A zero `z` of a function `f : ℂ → ℂ` is called *simple* here when `f p / (p - z)` has a non-zero
limit as `p` tends to `z`: the function is differentiable at `z` in the complex sense, with
non-zero derivative.  For a continuous function this forces the local index of the zero to be
`+1`, and the indices of the zeros of a doubly periodic function add up to zero over a period
square.  So a continuous function with periods `1` and `i` that has only simple zeros in the
closed unit square, none of them on the boundary, has no zero there at all.

## Main results

* `ContinuousLog.exists_prod_sub_mul_exp`: on a compact convex set, a continuous function whose
  zeros are simple and form a finite set `F` is `∏ z ∈ F, (p - z)` times an exponential.
* `ContinuousLog.eq_empty_of_periodic_of_simple_zeros`: the statement above.

The proof of the second compares the continuous logarithm given by the first at the four
corners of the square.
-/

open Set Filter Topology

namespace ContinuousLog

/-- **Dividing out simple zeros.** Let `f` be continuous on `ℂ`, and let `F` be a finite set of
zeros of `f`, each of them simple, containing all zeros of `f` in the compact convex set `K`.
Then `f p = (∏ z ∈ F, (p - z)) * exp (φ p)` on `K`, for a function `φ` continuous on `K`. -/
theorem exists_prod_sub_mul_exp {K : Set ℂ} (hK : IsCompact K) (hconv : Convex ℝ K)
    (F : Finset ℂ) : ∀ f : ℂ → ℂ, Continuous f → (∀ p ∈ K, f p = 0 → p ∈ F) →
    (∀ z ∈ F, f z = 0 ∧
      ∃ l : ℂ, l ≠ 0 ∧ Tendsto (fun p => f p / (p - z)) (𝓝[≠] z) (𝓝 l)) →
    ∃ φ : ℂ → ℂ, ContinuousOn φ K ∧
      ∀ p ∈ K, f p = (∏ z ∈ F, (p - z)) * Complex.exp (φ p) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro f hf hzero _
    obtain ⟨φ, hφ, hexp⟩ := hasLogOn_of_isCompact_convex hK hconv hf.continuousOn
      (fun p hp h0 => by simpa using hzero p hp h0)
    exact ⟨φ, hφ, fun p hp => by simp [hexp p hp]⟩
  | insert z₀ F hz₀ ih =>
    intro f hf hzero hsimple
    obtain ⟨hfz₀, l, hl, hlim⟩ := hsimple z₀ (Finset.mem_insert_self _ _)
    -- divide by `p - z₀` and fill in the limit at `z₀`
    set g : ℂ → ℂ := Function.update (fun p => f p / (p - z₀)) z₀ l with hg
    have hg_ne : ∀ p, p ≠ z₀ → g p = f p / (p - z₀) := fun p hp => by
      rw [hg, Function.update_of_ne hp]
    have hg_self : g z₀ = l := by rw [hg, Function.update_self]
    have hgc : Continuous g := by
      rw [continuous_iff_continuousAt]
      intro p
      by_cases hp : p = z₀
      · subst hp
        exact continuousAt_update_same.2 hlim
      · rw [hg, continuousAt_update_of_ne hp]
        exact hf.continuousAt.div (by fun_prop) (sub_ne_zero.2 hp)
    have hzero' : ∀ p ∈ K, g p = 0 → p ∈ F := by
      intro p hp h0
      by_cases hpz : p = z₀
      · subst hpz
        rw [hg_self] at h0
        exact absurd h0 hl
      · rw [hg_ne p hpz, div_eq_zero_iff] at h0
        rcases h0 with h0 | h0
        · exact (Finset.mem_insert.1 (hzero p hp h0)).resolve_left hpz
        · exact absurd (sub_eq_zero.1 h0) hpz
    have hsimple' : ∀ z ∈ F, g z = 0 ∧
        ∃ l : ℂ, l ≠ 0 ∧ Tendsto (fun p => g p / (p - z)) (𝓝[≠] z) (𝓝 l) := by
      intro z hz
      have hzz₀ : z ≠ z₀ := fun h => hz₀ (h ▸ hz)
      obtain ⟨hfz, l', hl', hlim'⟩ := hsimple z (Finset.mem_insert_of_mem hz)
      refine ⟨by rw [hg_ne z hzz₀, hfz, zero_div], l' * (z - z₀)⁻¹,
        mul_ne_zero hl' (inv_ne_zero (sub_ne_zero.2 hzz₀)), ?_⟩
      have h1 : Tendsto (fun p : ℂ => (p - z₀)⁻¹) (𝓝[≠] z) (𝓝 ((z - z₀)⁻¹)) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          ((continuous_id.sub continuous_const).continuousAt.inv₀ (sub_ne_zero.2 hzz₀))
      refine (hlim'.mul h1).congr' ?_
      have hev : ∀ᶠ p in 𝓝[≠] z, p ≠ z₀ :=
        eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.eventually_mem hzz₀)
      filter_upwards [hev] with p hp
      rw [hg_ne p hp]
      ring
    obtain ⟨φ, hφ, hfac⟩ := ih g hgc hzero' hsimple'
    refine ⟨φ, hφ, fun p hp => ?_⟩
    rw [Finset.prod_insert hz₀]
    by_cases hpz : p = z₀
    · subst hpz
      simp [hfz₀]
    · have h := hfac p hp
      rw [hg_ne p hpz] at h
      have hne : p - z₀ ≠ 0 := sub_ne_zero.2 hpz
      rw [mul_assoc, ← h, mul_div_cancel₀ (f p) hne]

/-- For a point `z` of the open upper half-plane, `log (-z) = log z - π i`. -/
theorem log_neg_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.log (-z) = Complex.log z - Real.pi * Complex.I := by
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]
  push_cast
  ring

/-- **A doubly periodic continuous function has no simple zeros.** Let `W` be continuous on `ℂ`
with periods `1` and `i`, and let `F` be a finite set of simple zeros of `W` in the open unit
square that contains all zeros of `W` in the closed unit square.  Then `F` is empty. -/
theorem eq_empty_of_periodic_of_simple_zeros {W : ℂ → ℂ} (hW : Continuous W)
    (h1 : ∀ p, W (p + 1) = W p) (hI : ∀ p, W (p + Complex.I) = W p) (F : Finset ℂ)
    (hF : ∀ z ∈ F, 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im < 1)
    (hzero : ∀ p : ℂ, p.re ∈ Icc (0 : ℝ) 1 → p.im ∈ Icc (0 : ℝ) 1 → W p = 0 → p ∈ F)
    (hsimple : ∀ z ∈ F, W z = 0 ∧
      ∃ l : ℂ, l ≠ 0 ∧ Tendsto (fun p => W p / (p - z)) (𝓝[≠] z) (𝓝 l)) :
    F = ∅ := by
  classical
  set K : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 with hKdef
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKconv : Convex ℝ K := ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
    ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)
  obtain ⟨φ, hφ, hfac⟩ := exists_prod_sub_mul_exp hKc hKconv F W hW
    (fun p hp h0 => hzero p hp.1 hp.2 h0) hsimple
  have hmemK : ∀ {p : ℂ}, p ∈ K ↔ p.re ∈ Icc (0 : ℝ) 1 ∧ p.im ∈ Icc (0 : ℝ) 1 := Iff.rfl
  -- the four edges, parametrised by `t ∈ [0, 1]`
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ∈ K := fun t ht => hmemK.2 ⟨by simpa using ht, by simp⟩
  have ht' : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) + Complex.I ∈ K := fun t ht =>
    hmemK.2 ⟨by simpa using ht, by simp⟩
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * Complex.I ∈ K := fun t ht =>
    hmemK.2 ⟨by simp, by simpa using ht⟩
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * Complex.I + 1 ∈ K := fun t ht =>
    hmemK.2 ⟨by simp, by simpa using ht⟩
  -- a point of an edge is no zero
  have hprod_ne : ∀ p ∈ K, (∀ z ∈ F, p ≠ z) → (∏ z ∈ F, (p - z)) * Complex.exp (φ p) ≠ 0 :=
    fun p _ hne => mul_ne_zero (Finset.prod_ne_zero_iff.2 fun z hz => sub_ne_zero.2 (hne z hz))
      (Complex.exp_ne_zero _)
  -- a continuous function on `[0, 1]` whose exponential is `1` takes equal values at the ends
  have hconst : ∀ A : ℝ → ℂ, ContinuousOn A (Icc (0 : ℝ) 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (A t) = 1) → A 1 = A 0 := by
    intro A hA hexp
    obtain ⟨n, hn⟩ := exists_int_of_exp_eq (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) hA
      (continuousOn_const (c := (0 : ℂ))) (fun t ht => by rw [hexp t ht, Complex.exp_zero])
      (x₀ := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩
    rw [hn 1 ⟨zero_le_one, le_rfl⟩, hn 0 ⟨le_rfl, zero_le_one⟩]
  -- bottom and top edges
  set A : ℝ → ℂ := fun t => ∑ z ∈ F, (Complex.log ((t : ℂ) + Complex.I - z) -
    Complex.log ((t : ℂ) - z)) + φ ((t : ℂ) + Complex.I) - φ (t : ℂ) with hAdef
  have hAc : ContinuousOn A (Icc (0 : ℝ) 1) := by
    refine ((continuousOn_finsetSum F fun z hz => ?_).add ?_).sub ?_
    · obtain ⟨-, -, hz3, hz4⟩ := hF z hz
      refine (Continuous.sub ?_ ?_).continuousOn
      · refine Continuous.clog (by fun_prop) fun t => ?_
        rw [Complex.mem_slitPlane_iff]
        right
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.I_im]
        linarith
      · refine Continuous.clog (by fun_prop) fun t => ?_
        rw [Complex.mem_slitPlane_iff]
        right
        simp only [Complex.sub_im, Complex.ofReal_im]
        linarith
    · exact hφ.comp (by fun_prop) ht'
    · exact hφ.comp (by fun_prop) hb
  have hAexp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (A t) = 1 := by
    intro t ht
    have hne1 : ∀ z ∈ F, (t : ℂ) + Complex.I ≠ z := fun z hz h => by
      have := (hF z hz).2.2.2
      rw [← h] at this
      simp at this
    have hne0 : ∀ z ∈ F, (t : ℂ) ≠ z := fun z hz h => by
      have := (hF z hz).2.2.1
      rw [← h] at this
      simp at this
    have e1 := hfac _ (ht' t ht)
    have e0 := hfac _ (hb t ht)
    have hper := hI (t : ℂ)
    rw [e1, e0] at hper
    rw [hAdef]
    simp only
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_sum]
    have hterm : ∀ z ∈ F, Complex.exp (Complex.log ((t : ℂ) + Complex.I - z) -
        Complex.log ((t : ℂ) - z)) = ((t : ℂ) + Complex.I - z) / ((t : ℂ) - z) := fun z hz => by
      rw [Complex.exp_sub, Complex.exp_log (sub_ne_zero.2 (hne1 z hz)),
        Complex.exp_log (sub_ne_zero.2 (hne0 z hz))]
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    have hd0 := hprod_ne _ (hb t ht) hne0
    rw [div_mul_eq_mul_div, div_div, div_eq_one_iff_eq hd0]
    exact hper
  have hA := hconst A hAc hAexp
  -- left and right edges
  set B : ℝ → ℂ := fun t => ∑ z ∈ F, (Complex.log ((t : ℂ) * Complex.I + 1 - z) -
    Complex.log (z - (t : ℂ) * Complex.I) - Real.pi * Complex.I) +
    φ ((t : ℂ) * Complex.I + 1) - φ ((t : ℂ) * Complex.I) with hBdef
  have hBc : ContinuousOn B (Icc (0 : ℝ) 1) := by
    refine ((continuousOn_finsetSum F fun z hz => ?_).add ?_).sub ?_
    · obtain ⟨hz1, hz2, -, -⟩ := hF z hz
      refine ((Continuous.sub ?_ ?_).sub continuous_const).continuousOn
      · refine Continuous.clog (by fun_prop) fun t => ?_
        rw [Complex.mem_slitPlane_iff]
        left
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.one_re]
        linarith
      · refine Continuous.clog (by fun_prop) fun t => ?_
        rw [Complex.mem_slitPlane_iff]
        left
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, Complex.ofReal_im, Complex.I_im]
        linarith
    · exact hφ.comp (by fun_prop) hr
    · exact hφ.comp (by fun_prop) hl
  have hBexp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (B t) = 1 := by
    intro t ht
    have hne1 : ∀ z ∈ F, (t : ℂ) * Complex.I + 1 ≠ z := fun z hz h => by
      have := (hF z hz).2.1
      rw [← h] at this
      simp at this
    have hne0 : ∀ z ∈ F, (t : ℂ) * Complex.I ≠ z := fun z hz h => by
      have := (hF z hz).1
      rw [← h] at this
      simp at this
    have e1 := hfac _ (hr t ht)
    have e0 := hfac _ (hl t ht)
    have hper := h1 ((t : ℂ) * Complex.I)
    rw [e1, e0] at hper
    rw [hBdef]
    simp only
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_sum]
    have hterm : ∀ z ∈ F, Complex.exp (Complex.log ((t : ℂ) * Complex.I + 1 - z) -
        Complex.log (z - (t : ℂ) * Complex.I) - Real.pi * Complex.I) =
        ((t : ℂ) * Complex.I + 1 - z) / ((t : ℂ) * Complex.I - z) := fun z hz => by
      rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log (sub_ne_zero.2 (hne1 z hz)),
        Complex.exp_log (sub_ne_zero.2 (hne0 z hz).symm), Complex.exp_pi_mul_I]
      have hne : (t : ℂ) * Complex.I - z ≠ 0 := sub_ne_zero.2 (hne0 z hz)
      have hne' : z - (t : ℂ) * Complex.I ≠ 0 := sub_ne_zero.2 (hne0 z hz).symm
      field_simp
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    have hd0 := hprod_ne _ (hl t ht) hne0
    rw [div_mul_eq_mul_div, div_div, div_eq_one_iff_eq hd0]
    exact hper
  have hB := hconst B hBc hBexp
  -- compare the corners
  have hcorner : ∀ z ∈ F, Complex.log (Complex.I - z) - Complex.log (-z) -
      (Complex.log (z - Complex.I) - Complex.log z) = 2 * Real.pi * Complex.I := by
    intro z hz
    obtain ⟨-, -, hz3, hz4⟩ := hF z hz
    have e1 : Complex.log (-z) = Complex.log z - Real.pi * Complex.I := log_neg_of_im_pos hz3
    have e2 : Complex.log (z - Complex.I) = Complex.log (Complex.I - z) - Real.pi * Complex.I := by
      have h := log_neg_of_im_pos (z := Complex.I - z) (by simp; linarith)
      rwa [neg_sub] at h
    rw [e1, e2]
    ring
  have hsum : ∑ z ∈ F, (2 * Real.pi * Complex.I : ℂ) = 0 := by
    rw [← Finset.sum_congr rfl hcorner]
    have hA' : A 1 - A 0 = 0 := sub_eq_zero.2 hA
    have hB' : B 1 - B 0 = 0 := sub_eq_zero.2 hB
    simp only [hAdef, hBdef, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, zero_add,
      zero_sub, sub_zero] at hA' hB'
    rw [Finset.sum_sub_distrib] at hA' hB' ⊢
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hB'
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at ⊢
    simp only [Finset.sum_sub_distrib] at hA' hB'
    rw [add_comm Complex.I 1] at hB'
    linear_combination hB' - hA'
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcard : (F.card : ℂ) = 0 := (mul_eq_zero.1 hsum).resolve_right h2pi
  exact Finset.card_eq_zero.1 (by exact_mod_cast hcard)

end ContinuousLog
