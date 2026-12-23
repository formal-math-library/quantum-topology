/-
The Morse lemma in one variable, in a global form on an interval: normal form of a function at
its nondegenerate maximum, and the change of parameter between two such functions.
-/
import Canon.Lemmas.Analysis.SmoothDivision
import Canon.Lemmas.Tangle.Reparam
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Reparametrisation at a nondegenerate maximum

A smooth function of one real variable that increases up to a nondegenerate maximum at `t₀` and
decreases after it is, on the interval in question, `f t₀ - a t ^ 2` for an increasing
diffeomorphism `a` of the line vanishing at `t₀`.  Hence two such functions with the same maximal
value and the same values at the ends of their intervals differ by an increasing diffeomorphism
of the line carrying one interval to the other.

## Main results

* `MorseReparam.exists_contDiff_sq_mul`: Hadamard's lemma to second order at a critical point.
* `MorseReparam.exists_isIncrDiffeo_sq_of_max`, `MorseReparam.exists_isIncrDiffeo_sq_of_min`: the
  normal forms `f t = f t₀ - a t ^ 2` and `f t = f t₀ + a t ^ 2`.
* `MorseReparam.exists_isIncrDiffeo_comp_eq_of_deriv_pos`,
  `MorseReparam.exists_isIncrDiffeo_comp_eq_of_deriv_neg`: the change of parameter between two
  monotone functions.
* `MorseReparam.exists_isIncrDiffeo_comp_eq_of_max`,
  `MorseReparam.exists_isIncrDiffeo_comp_eq_of_min`: the change of parameter between two functions
  with one nondegenerate maximum, respectively minimum.
-/

open Set Filter
open scoped ContDiff Topology

namespace MorseReparam

/-- **Hadamard's lemma to second order.**  A smooth function `f` with a critical point at `t₀` is
`f t₀ + (t - t₀) ^ 2 * k t` for a smooth function `k`, and `k t₀` is half of the second derivative
of `f` at `t₀`. -/
theorem exists_contDiff_sq_mul {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {t₀ : ℝ}
    (hc : deriv f t₀ = 0) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ t, f t - f t₀ = (t - t₀) ^ 2 * k t) ∧
      deriv (deriv f) t₀ = 2 * k t₀ := by
  have hh : ContDiff ℝ ∞ (SmoothDivision.hadamard f t₀) := SmoothDivision.contDiff_hadamard hf t₀
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ → ℝ, k = SmoothDivision.hadamard (SmoothDivision.hadamard f t₀) t₀ :=
    ⟨_, rfl⟩
  have hk : ContDiff ℝ ∞ k := hkdef ▸ SmoothDivision.contDiff_hadamard hh t₀
  have e1 : ∀ t, (t - t₀) * SmoothDivision.hadamard f t₀ t = f t - f t₀ :=
    SmoothDivision.sub_mul_hadamard hf t₀
  have e2 : ∀ t, (t - t₀) * k t = SmoothDivision.hadamard f t₀ t := by
    intro t
    have h := SmoothDivision.sub_mul_hadamard hh t₀ t
    rw [SmoothDivision.hadamard_self, hc, sub_zero] at h
    rw [hkdef]
    exact h
  have e3 : ∀ t, f t - f t₀ = (t - t₀) ^ 2 * k t := by
    intro t
    rw [← e1, ← e2]
    ring
  refine ⟨k, hk, e3, ?_⟩
  have hk' : ContDiff ℝ ∞ (deriv k) := (contDiff_infty_iff_deriv.1 hk).2
  have hkd : ∀ t, HasDerivAt k (deriv k t) t := fun t =>
    (hk.differentiable (by simp) t).hasDerivAt
  have hk'd : ∀ t, HasDerivAt (deriv k) (deriv (deriv k) t) t := fun t =>
    (hk'.differentiable (by simp) t).hasDerivAt
  have hid : ∀ t, HasDerivAt (fun s : ℝ => s - t₀) 1 t := fun t =>
    (hasDerivAt_id t).sub_const t₀
  have hfd : ∀ t, HasDerivAt f (2 * (t - t₀) * k t + (t - t₀) ^ 2 * deriv k t) t := by
    intro t
    have h1 : HasDerivAt (fun s => (s - t₀) ^ 2 * k s + f t₀)
        (2 * (t - t₀) * k t + (t - t₀) ^ 2 * deriv k t) t := by
      have h : HasDerivAt (fun s => (s - t₀) ^ 2 * k s + f t₀) _ t :=
        (((hid t).pow 2).mul (hkd t)).add_const (f t₀)
      refine h.congr_deriv ?_
      simp
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      have := e3 s
      simp only
      linarith)
  have hderiv : deriv f = fun t => 2 * (t - t₀) * k t + (t - t₀) ^ 2 * deriv k t :=
    funext fun t => (hfd t).deriv
  have h2 : HasDerivAt (fun t => 2 * (t - t₀) * k t + (t - t₀) ^ 2 * deriv k t)
      (2 * k t₀) t₀ := by
    have h : HasDerivAt (fun t => 2 * (t - t₀) * k t + (t - t₀) ^ 2 * deriv k t) _ t₀ :=
      (((hid t₀).const_mul 2).mul (hkd t₀)).add (((hid t₀).pow 2).mul (hk'd t₀))
    refine h.congr_deriv ?_
    simp
  rw [hderiv]
  exact h2.deriv

/-- **The Morse lemma in one variable, on an interval.**  Let the smooth function `f` have
positive derivative on `[p, t₀)`, negative derivative on `(t₀, q]` and negative second derivative
at its critical point `t₀`.  Then `f t = f t₀ - a t ^ 2` on `[p, q]` for an increasing
diffeomorphism `a` of the line that vanishes at `t₀`. -/
theorem exists_isIncrDiffeo_sq_of_max {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {p q t₀ : ℝ}
    (hp : p < t₀) (hq : t₀ < q) (hc : deriv f t₀ = 0) (h2 : deriv (deriv f) t₀ < 0)
    (hl : ∀ t ∈ Ico p t₀, 0 < deriv f t) (hr : ∀ t ∈ Ioc t₀ q, deriv f t < 0) :
    ∃ a : ℝ → ℝ, TangleB.IsIncrDiffeo a ∧ a t₀ = 0 ∧ ∀ t ∈ Icc p q, f t = f t₀ - a t ^ 2 := by
  obtain ⟨k, hk, e, hk0⟩ := exists_contDiff_sq_mul hf hc
  have hfd : ∀ t, HasDerivAt f (deriv f t) t := fun t =>
    (hf.differentiable (by simp) t).hasDerivAt
  -- the values of `f` on the interval are below the maximal value
  have hmonoL : StrictMonoOn f (Icc p t₀) :=
    strictMonoOn_of_deriv_pos (convex_Icc p t₀) hf.continuous.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact hl t ⟨ht.1.le, ht.2⟩
  have hmonoR : StrictAntiOn f (Icc t₀ q) :=
    strictAntiOn_of_deriv_neg (convex_Icc t₀ q) hf.continuous.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact hr t ⟨ht.1, ht.2.le⟩
  have hlt : ∀ t ∈ Icc p q, t ≠ t₀ → f t < f t₀ := by
    intro t ht hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hmonoL ⟨ht.1, h.le⟩ (right_mem_Icc.2 hp.le) h
    · exact hmonoR (left_mem_Icc.2 hq.le) ⟨h.le, ht.2⟩ h
  have hkneg : ∀ t ∈ Icc p q, k t < 0 := by
    intro t ht
    by_cases hne : t = t₀
    · rw [hne]
      linarith
    · have h1 : (t - t₀) ^ 2 * k t < 0 := by
        rw [← e t]
        linarith [hlt t ht hne]
      have h3 : 0 < (t - t₀) ^ 2 := by
        have : t - t₀ ≠ 0 := sub_ne_zero.2 hne
        positivity
      by_contra hcon
      exact absurd h1 (not_lt.2 (mul_nonneg h3.le (not_lt.1 hcon)))
  -- the square root of the quotient, on the open set where the quotient is negative
  have hUo : IsOpen (k ⁻¹' Iio 0) := hk.continuous.isOpen_preimage _ isOpen_Iio
  have hIU : Icc p q ⊆ k ⁻¹' Iio 0 := fun t ht => hkneg t ht
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ → ℝ, a₀ = fun t => (t - t₀) * Real.sqrt (-k t) := ⟨_, rfl⟩
  have hsmoothAt : ∀ t ∈ k ⁻¹' Iio 0, ContDiffAt ℝ ∞ a₀ t := by
    intro t ht
    have h1 : ContDiffAt ℝ ∞ (fun t => Real.sqrt (-k t)) t :=
      (Real.contDiffAt_sqrt (ne_of_gt (neg_pos.2 ht))).comp t hk.neg.contDiffAt
    rw [ha₀]
    exact (contDiffAt_id.sub contDiffAt_const).mul h1
  have hsmooth : ContDiffOn ℝ ∞ a₀ (k ⁻¹' Iio 0) := fun t ht =>
    (hsmoothAt t ht).contDiffWithinAt
  have hsq : ∀ t ∈ k ⁻¹' Iio 0, a₀ t ^ 2 = f t₀ - f t := by
    intro t ht
    have h1 : Real.sqrt (-k t) ^ 2 = -k t := Real.sq_sqrt (neg_pos.2 ht).le
    rw [ha₀]
    simp only
    rw [mul_pow, h1]
    linarith [e t]
  have hda : ∀ t ∈ k ⁻¹' Iio 0, HasDerivAt a₀ (deriv a₀ t) t := fun t ht =>
    ((hsmoothAt t ht).differentiableAt (by simp)).hasDerivAt
  have hprod : ∀ t ∈ k ⁻¹' Iio 0, 2 * a₀ t * deriv a₀ t = -deriv f t := by
    intro t ht
    have h1 : HasDerivAt (fun s => a₀ s ^ 2) (2 * a₀ t * deriv a₀ t) t := by
      have h : HasDerivAt (fun s => a₀ s ^ 2) _ t := (hda t ht).pow 2
      refine h.congr_deriv ?_
      simp
    have h3 : HasDerivAt (fun s => f t₀ - f s) (-deriv f t) t := by
      have h : HasDerivAt (fun s => f t₀ - f s) _ t := (hfd t).const_sub (f t₀)
      exact h
    have h4 : (fun s => a₀ s ^ 2) =ᶠ[𝓝 t] fun s => f t₀ - f s := by
      filter_upwards [hUo.mem_nhds ht] with s hs using hsq s hs
    exact h1.unique (h3.congr_of_eventuallyEq h4)
  have hsqrt_pos : ∀ t ∈ k ⁻¹' Iio 0, 0 < Real.sqrt (-k t) := fun t ht =>
    Real.sqrt_pos.2 (neg_pos.2 ht)
  have hd : ∀ t ∈ Icc p q, 0 < deriv a₀ t := by
    intro t ht
    have htU : t ∈ k ⁻¹' Iio 0 := hIU ht
    rcases lt_trichotomy t t₀ with h | h | h
    · have h1 : a₀ t < 0 := by
        rw [ha₀]
        exact mul_neg_of_neg_of_pos (by linarith) (hsqrt_pos t htU)
      have h3 := hprod t htU
      have h4 := hl t ⟨ht.1, h⟩
      by_contra hcon
      have h5 : 0 ≤ a₀ t * deriv a₀ t := mul_nonneg_of_nonpos_of_nonpos h1.le (not_lt.1 hcon)
      linarith
    · subst h
      have h1 : HasDerivAt a₀ (Real.sqrt (-k t)) t := by
        have hs : HasDerivAt (fun t => Real.sqrt (-k t))
            (deriv (fun t => Real.sqrt (-k t)) t) t := by
          have h5 : ContDiffAt ℝ ∞ (fun t => Real.sqrt (-k t)) t :=
            (Real.contDiffAt_sqrt (ne_of_gt (neg_pos.2 htU))).comp t hk.neg.contDiffAt
          exact (h5.differentiableAt (by simp)).hasDerivAt
        have h : HasDerivAt (fun s => (s - t) * Real.sqrt (-k s)) _ t :=
          ((hasDerivAt_id t).sub_const t).mul hs
        rw [ha₀]
        refine h.congr_deriv ?_
        simp
      rw [h1.deriv]
      exact hsqrt_pos t htU
    · have h1 : 0 < a₀ t := by
        rw [ha₀]
        exact mul_pos (by linarith) (hsqrt_pos t htU)
      have h3 := hprod t htU
      have h4 := hr t ⟨h, ht.2⟩
      by_contra hcon
      have h5 : a₀ t * deriv a₀ t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le (not_lt.1 hcon)
      linarith
  obtain ⟨a, ha, haeq⟩ := TangleB.IsIncrDiffeo.exists_extension (hp.le.trans hq.le) hUo hIU
    hsmooth hd
  refine ⟨a, ha, ?_, fun t ht => ?_⟩
  · rw [haeq ⟨hp.le, hq.le⟩, ha₀]
    simp
  · rw [haeq ht, hsq t (hIU ht)]
    ring

/-- **The Morse lemma in one variable at a minimum, on an interval.**  Let the smooth function
`f` have negative derivative on `[p, t₀)`, positive derivative on `(t₀, q]` and positive second
derivative at its critical point `t₀`.  Then `f t = f t₀ + a t ^ 2` on `[p, q]` for an increasing
diffeomorphism `a` of the line that vanishes at `t₀`. -/
theorem exists_isIncrDiffeo_sq_of_min {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {p q t₀ : ℝ}
    (hp : p < t₀) (hq : t₀ < q) (hc : deriv f t₀ = 0) (h2 : 0 < deriv (deriv f) t₀)
    (hl : ∀ t ∈ Ico p t₀, deriv f t < 0) (hr : ∀ t ∈ Ioc t₀ q, 0 < deriv f t) :
    ∃ a : ℝ → ℝ, TangleB.IsIncrDiffeo a ∧ a t₀ = 0 ∧ ∀ t ∈ Icc p q, f t = f t₀ + a t ^ 2 := by
  have hdf : deriv (fun t => -f t) = fun t => -deriv f t := funext fun t => deriv.neg
  have hddf : deriv (deriv fun t => -f t) t₀ = -deriv (deriv f) t₀ := by
    rw [hdf]
    exact deriv.neg
  obtain ⟨a, ha, ha0, h⟩ := exists_isIncrDiffeo_sq_of_max (f := fun t => -f t) hf.neg hp hq
    (by rw [hdf]; simp [hc]) (by rw [hddf]; linarith) (fun t ht => by rw [hdf]; linarith [hl t ht])
    (fun t ht => by rw [hdf]; linarith [hr t ht])
  exact ⟨a, ha, ha0, fun t ht => by linarith [h t ht]⟩

/-- **Change of parameter of an increasing function.**  Two smooth functions with positive
derivative on `[p, q]` and on `[p', q']` and with the same values at the left ends and at the
right ends satisfy `f = g ∘ φ` on `[p, q]` for an increasing diffeomorphism `φ` of the line that
carries `p` to `p'` and `q` to `q'`. -/
theorem exists_isIncrDiffeo_comp_eq_of_deriv_pos {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {p q p' q' : ℝ} (hpq : p ≤ q) (hpq' : p' ≤ q')
    (hf' : ∀ t ∈ Icc p q, 0 < deriv f t) (hg' : ∀ t ∈ Icc p' q', 0 < deriv g t)
    (h0 : f p = g p') (h1 : f q = g q') :
    ∃ φ : ℝ → ℝ, TangleB.IsIncrDiffeo φ ∧ φ p = p' ∧ φ q = q' ∧ ∀ t ∈ Icc p q, f t = g (φ t) := by
  obtain ⟨F, hF, hFf⟩ := TangleB.IsIncrDiffeo.exists_extension hpq isOpen_univ (subset_univ _)
    hf.contDiffOn hf'
  obtain ⟨G, hG, hGg⟩ := TangleB.IsIncrDiffeo.exists_extension hpq' isOpen_univ (subset_univ _)
    hg.contDiffOn hg'
  have hφ : TangleB.IsIncrDiffeo fun t => Function.invFun G (F t) := hG.invFun.comp hF
  have e0 : Function.invFun G (F p) = p' := by
    rw [hFf (left_mem_Icc.2 hpq), h0, ← hGg (left_mem_Icc.2 hpq'), hG.invFun_apply]
  have e1 : Function.invFun G (F q) = q' := by
    rw [hFf (right_mem_Icc.2 hpq), h1, ← hGg (right_mem_Icc.2 hpq'), hG.invFun_apply]
  refine ⟨_, hφ, e0, e1, fun t ht => ?_⟩
  have hmem : Function.invFun G (F t) ∈ Icc p' q' :=
    ⟨e0 ▸ hφ.strictMono.monotone ht.1, e1 ▸ hφ.strictMono.monotone ht.2⟩
  rw [← hGg hmem, hG.apply_invFun, hFf ht]

/-- **Change of parameter of a decreasing function.**  Two smooth functions with negative
derivative on `[p, q]` and on `[p', q']` and with the same values at the left ends and at the
right ends satisfy `f = g ∘ φ` on `[p, q]` for an increasing diffeomorphism `φ` of the line that
carries `p` to `p'` and `q` to `q'`. -/
theorem exists_isIncrDiffeo_comp_eq_of_deriv_neg {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {p q p' q' : ℝ} (hpq : p ≤ q) (hpq' : p' ≤ q')
    (hf' : ∀ t ∈ Icc p q, deriv f t < 0) (hg' : ∀ t ∈ Icc p' q', deriv g t < 0)
    (h0 : f p = g p') (h1 : f q = g q') :
    ∃ φ : ℝ → ℝ, TangleB.IsIncrDiffeo φ ∧ φ p = p' ∧ φ q = q' ∧ ∀ t ∈ Icc p q, f t = g (φ t) := by
  have hdf : deriv (fun t => -f t) = fun t => -deriv f t := funext fun t => deriv.neg
  have hdg : deriv (fun t => -g t) = fun t => -deriv g t := funext fun t => deriv.neg
  obtain ⟨φ, hφ, e0, e1, h⟩ := exists_isIncrDiffeo_comp_eq_of_deriv_pos (f := fun t => -f t)
    (g := fun t => -g t) hf.neg hg.neg hpq hpq' (fun t ht => by rw [hdf]; linarith [hf' t ht])
    (fun t ht => by rw [hdg]; linarith [hg' t ht]) (by simp [h0]) (by simp [h1])
  exact ⟨φ, hφ, e0, e1, fun t ht => neg_injective (h t ht)⟩

/-- **Change of parameter at a nondegenerate maximum.**  Let `f` on `[p, q]` and `g` on
`[p', q']` be smooth functions, each increasing up to a nondegenerate maximum, at `t₀` and at
`s₀`, and decreasing after it.  If the maximal values agree and the values at the two left ends
and at the two right ends agree, then `f = g ∘ φ` on `[p, q]` for an increasing diffeomorphism
`φ` of the line that carries `p`, `t₀`, `q` to `p'`, `s₀`, `q'`. -/
theorem exists_isIncrDiffeo_comp_eq_of_max {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {p q t₀ p' q' s₀ : ℝ} (hp : p < t₀) (hq : t₀ < q) (hp' : p' < s₀)
    (hq' : s₀ < q') (hfc : deriv f t₀ = 0) (hf2 : deriv (deriv f) t₀ < 0)
    (hfl : ∀ t ∈ Ico p t₀, 0 < deriv f t) (hfr : ∀ t ∈ Ioc t₀ q, deriv f t < 0)
    (hgc : deriv g s₀ = 0) (hg2 : deriv (deriv g) s₀ < 0)
    (hgl : ∀ s ∈ Ico p' s₀, 0 < deriv g s) (hgr : ∀ s ∈ Ioc s₀ q', deriv g s < 0)
    (hm : f t₀ = g s₀) (h0 : f p = g p') (h1 : f q = g q') :
    ∃ φ : ℝ → ℝ, TangleB.IsIncrDiffeo φ ∧ φ p = p' ∧ φ t₀ = s₀ ∧ φ q = q' ∧
      ∀ t ∈ Icc p q, f t = g (φ t) := by
  obtain ⟨a, ha, ha0, hfa⟩ := exists_isIncrDiffeo_sq_of_max hf hp hq hfc hf2 hfl hfr
  obtain ⟨b, hb, hb0, hgb⟩ := exists_isIncrDiffeo_sq_of_max hg hp' hq' hgc hg2 hgl hgr
  have hφ : TangleB.IsIncrDiffeo fun t => Function.invFun b (a t) := hb.invFun.comp ha
  have hap : a p = b p' := by
    have h3 : a p < 0 := ha0 ▸ ha.strictMono hp
    have h4 : b p' < 0 := hb0 ▸ hb.strictMono hp'
    have h5 := hfa p (left_mem_Icc.2 (hp.le.trans hq.le))
    have h6 := hgb p' (left_mem_Icc.2 (hp'.le.trans hq'.le))
    have h7 : (a p - b p') * (a p + b p') = 0 := by
      ring_nf
      linarith
    rcases mul_eq_zero.1 h7 with h | h
    · linarith
    · linarith
  have haq : a q = b q' := by
    have h3 : 0 < a q := ha0 ▸ ha.strictMono hq
    have h4 : 0 < b q' := hb0 ▸ hb.strictMono hq'
    have h5 := hfa q (right_mem_Icc.2 (hp.le.trans hq.le))
    have h6 := hgb q' (right_mem_Icc.2 (hp'.le.trans hq'.le))
    have h7 : (a q - b q') * (a q + b q') = 0 := by
      ring_nf
      linarith
    rcases mul_eq_zero.1 h7 with h | h
    · linarith
    · linarith
  have e0 : Function.invFun b (a p) = p' := by rw [hap, hb.invFun_apply]
  have e1 : Function.invFun b (a q) = q' := by rw [haq, hb.invFun_apply]
  refine ⟨_, hφ, e0, ?_, e1, fun t ht => ?_⟩
  · rw [ha0, ← hb0, hb.invFun_apply]
  · have hmem : Function.invFun b (a t) ∈ Icc p' q' :=
      ⟨e0 ▸ hφ.strictMono.monotone ht.1, e1 ▸ hφ.strictMono.monotone ht.2⟩
    rw [hgb _ hmem, hb.apply_invFun, hfa t ht, hm]

/-- **Change of parameter at a nondegenerate minimum.**  Let `f` on `[p, q]` and `g` on
`[p', q']` be smooth functions, each decreasing down to a nondegenerate minimum, at `t₀` and at
`s₀`, and increasing after it.  If the minimal values agree and the values at the two left ends
and at the two right ends agree, then `f = g ∘ φ` on `[p, q]` for an increasing diffeomorphism
`φ` of the line that carries `p`, `t₀`, `q` to `p'`, `s₀`, `q'`. -/
theorem exists_isIncrDiffeo_comp_eq_of_min {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {p q t₀ p' q' s₀ : ℝ} (hp : p < t₀) (hq : t₀ < q) (hp' : p' < s₀)
    (hq' : s₀ < q') (hfc : deriv f t₀ = 0) (hf2 : 0 < deriv (deriv f) t₀)
    (hfl : ∀ t ∈ Ico p t₀, deriv f t < 0) (hfr : ∀ t ∈ Ioc t₀ q, 0 < deriv f t)
    (hgc : deriv g s₀ = 0) (hg2 : 0 < deriv (deriv g) s₀)
    (hgl : ∀ s ∈ Ico p' s₀, deriv g s < 0) (hgr : ∀ s ∈ Ioc s₀ q', 0 < deriv g s)
    (hm : f t₀ = g s₀) (h0 : f p = g p') (h1 : f q = g q') :
    ∃ φ : ℝ → ℝ, TangleB.IsIncrDiffeo φ ∧ φ p = p' ∧ φ t₀ = s₀ ∧ φ q = q' ∧
      ∀ t ∈ Icc p q, f t = g (φ t) := by
  have hdf : deriv (fun t => -f t) = fun t => -deriv f t := funext fun t => deriv.neg
  have hdg : deriv (fun t => -g t) = fun t => -deriv g t := funext fun t => deriv.neg
  have hddf : deriv (deriv fun t => -f t) t₀ = -deriv (deriv f) t₀ := by
    rw [hdf]
    exact deriv.neg
  have hddg : deriv (deriv fun t => -g t) s₀ = -deriv (deriv g) s₀ := by
    rw [hdg]
    exact deriv.neg
  obtain ⟨φ, hφ, e0, e, e1, h⟩ := exists_isIncrDiffeo_comp_eq_of_max (f := fun t => -f t)
    (g := fun t => -g t) hf.neg hg.neg hp hq hp' hq' (by rw [hdf]; simp [hfc])
    (by rw [hddf]; linarith) (fun t ht => by rw [hdf]; linarith [hfl t ht])
    (fun t ht => by rw [hdf]; linarith [hfr t ht]) (by rw [hdg]; simp [hgc])
    (by rw [hddg]; linarith) (fun t ht => by rw [hdg]; linarith [hgl t ht])
    (fun t ht => by rw [hdg]; linarith [hgr t ht]) (by simp [hm]) (by simp [h0]) (by simp [h1])
  exact ⟨φ, hφ, e0, e, e1, fun t ht => neg_injective (h t ht)⟩

end MorseReparam
