/-
Extending increasing maps of a segment to supported diffeomorphisms of the line.
-/
import Canon.Lemmas.Port.Analysis.IncreasingSqueeze
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Extension of increasing maps with prescribed support

A smooth function with positive derivative on `[a, b]` that is the identity near `b` agrees on
`[a, b]` with a diffeomorphism of the line that is the identity up to any given `c` below `a` and
below the value at `a`, and beyond `b`.  Two such functions therefore differ on their images by a
diffeomorphism with the same support.

## Main results

* `FieldTheoryResults.ConformalNets.exists_supported_extension`: the extension.
* `FieldTheoryResults.ConformalNets.exists_line_inverse`: inverses of diffeomorphisms of the line.
* `FieldTheoryResults.ConformalNets.exists_supported_transition`, `exists_supported_transition_right`: the
  diffeomorphism between two functions, supported on either side.
-/

open Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

/-- The smooth transition does not decrease. -/
theorem deriv_smoothTransition_affine_nonneg (u v : ℝ) (hu : 0 ≤ u) (t : ℝ) :
    0 ≤ deriv (fun s => smoothTransition (u * s + v)) t :=
  (smoothTransition.monotone.comp
    ((monotone_id.const_mul hu).add_const v)).deriv_nonneg

/-- The derivative of a blend `λ F + (1 - λ) L`. -/
theorem deriv_blend {l F L : ℝ → ℝ} (hl : Differentiable ℝ l) (hF : Differentiable ℝ F)
    (hL : Differentiable ℝ L) (t : ℝ) :
    deriv (fun s => l s * F s + (1 - l s) * L s) t =
      l t * deriv F t + (1 - l t) * deriv L t + deriv l t * (F t - L t) := by
  have h := ((hl t).hasDerivAt.mul (hF t).hasDerivAt).add
    (((hl t).hasDerivAt.const_sub 1).mul (hL t).hasDerivAt)
  refine h.deriv.trans ?_
  ring

/-- A convex combination of two positive numbers is positive. -/
theorem blend_pos {l x y : ℝ} (h₀ : 0 ≤ l) (h₁ : l ≤ 1) (hx : 0 < l → 0 < x)
    (hy : l < 1 → 0 < y) : 0 < l * x + (1 - l) * y := by
  rcases h₀.eq_or_lt with rfl | h
  · simpa using hy one_pos
  rcases h₁.eq_or_lt with rfl | h'
  · simpa using hx one_pos
  exact add_pos (mul_pos h (hx h)) (mul_pos (sub_pos.2 h') (hy h'))

/-- **Supported extension.** A smooth function with positive derivative on `[a, b]` that is the
identity near `b` agrees on `[a, b]` with one with positive derivative everywhere that is the
identity up to `c` and from `b` on, for any `c` below `a` and below the value at `a`. -/
theorem exists_supported_extension {F : ℝ → ℝ} {a b c : ℝ} (hF : ContDiff ℝ ∞ F) (hab : a < b)
    (hd : ∀ t ∈ Icc a b, 0 < deriv F t)
    (hb : ∃ ε > (0 : ℝ), ∀ t ∈ Icc (b - ε) b, F t = t) (hca : c < a) (hcF : c < F a) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ t, 0 < deriv Φ t) ∧ (∀ t ∈ Icc a b, Φ t = F t) ∧
      (∀ t ≤ c, Φ t = t) ∧ ∀ t, b ≤ t → Φ t = t := by
  obtain ⟨ε, hε, hfix⟩ := hb
  set η : ℝ := min ε (b - a) / 2 with hη
  have hη0 : 0 < η := half_pos (lt_min hε (sub_pos.2 hab))
  have hηε : η ≤ ε := by linarith [min_le_left ε (b - a)]
  have hηab : a ≤ b - η := by linarith [min_le_right ε (b - a)]
  -- first the identity from `b` on
  let μ : ℝ → ℝ := fun s => smoothTransition (η⁻¹ * s + (1 - η⁻¹ * b))
  have hμ : ContDiff ℝ ∞ μ :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hμ1 : ∀ t, b ≤ t → μ t = 1 := fun t ht => smoothTransition.one_of_one_le (by
    nlinarith [mul_le_mul_of_nonneg_left ht (inv_nonneg.2 hη0.le)])
  have hμ0 : ∀ t, t ≤ b - η → μ t = 0 := fun t ht => smoothTransition.zero_of_nonpos (by
    have := mul_le_mul_of_nonneg_left ht (inv_nonneg.2 hη0.le)
    rw [mul_sub, inv_mul_cancel₀ hη0.ne'] at this
    linarith)
  let F₁ : ℝ → ℝ := fun s => μ s * s + (1 - μ s) * F s
  have hF₁ : ContDiff ℝ ∞ F₁ := (hμ.mul contDiff_id).add ((contDiff_const.sub hμ).mul hF)
  have hF₁eq : ∀ t, t ≤ b → F₁ t = F t := fun t ht => by
    rcases le_or_gt t (b - η) with h | h
    · simp [F₁, hμ0 t h]
    · show μ t * t + (1 - μ t) * F t = F t
      rw [hfix t ⟨by linarith, ht⟩]
      ring
  have hF₁id : ∀ t, b ≤ t → F₁ t = t := fun t ht => by simp [F₁, hμ1 t ht]
  have hd₁ : ∀ t, a ≤ t → 0 < deriv F₁ t := fun t ht => by
    rw [show deriv F₁ t = _ from deriv_blend (hμ.differentiable (by simp)) differentiable_id
      (hF.differentiable (by simp)) t, deriv_id']
    have hzero : deriv μ t * (id t - F t) = 0 := by
      rcases lt_or_ge t (b - η) with h | h
      · have he : μ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [eventually_lt_nhds h] with s hs using hμ0 s hs.le
        simp [he.deriv_eq]
      rcases le_or_gt t b with h' | h'
      · simp [hfix t ⟨by linarith, h'⟩]
      · have he : μ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [eventually_gt_nhds h'] with s hs using hμ1 s hs.le
        simp [he.deriv_eq]
    refine lt_of_lt_of_eq (blend_pos (x := (1 : ℝ)) (y := deriv F t) (smoothTransition.nonneg _)
      (smoothTransition.le_one _) (fun _ => one_pos) fun h => hd t ⟨ht, ?_⟩) (by rw [hzero]; ring)
    by_contra hlt
    exact h.ne (hμ1 t (not_le.1 hlt).le)
  -- then a small room below `a` in which the derivative stays positive
  have hopen : IsOpen {t | 0 < deriv F₁ t ∧ c < F₁ t} :=
    (isOpen_lt continuous_const (hF₁.continuous_deriv (by simp))).inter
      (isOpen_lt continuous_const hF₁.continuous)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen a
    ⟨hd₁ a le_rfl, (hF₁eq a hab.le).symm ▸ hcF⟩
  set δ : ℝ := min (r / 2) (a - c) with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hr) (sub_pos.2 hca)
  have hnear : ∀ t ∈ Icc (a - δ) a, 0 < deriv F₁ t ∧ c < F₁ t := fun t ht => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left (r / 2) (a - c)])
  have hd₂ : ∀ t, a - δ ≤ t → 0 < deriv F₁ t := fun t ht =>
    (le_or_gt t a).elim (fun h => (hnear t ⟨ht, h⟩).1) fun h => hd₁ t h.le
  obtain ⟨L, hL, hLd, hLfix, hLlt⟩ :=
    Port.exists_bounded_squeeze (hnear (a - δ) ⟨le_rfl, by linarith⟩).2
  let l : ℝ → ℝ := fun s => smoothTransition (δ⁻¹ * s + (1 - δ⁻¹ * a))
  have hl : ContDiff ℝ ∞ l :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hl1 : ∀ t, a ≤ t → l t = 1 := fun t ht => smoothTransition.one_of_one_le (by
    nlinarith [mul_le_mul_of_nonneg_left ht (inv_nonneg.2 hδ0.le)])
  have hl0 : ∀ t, t ≤ a - δ → l t = 0 := fun t ht => smoothTransition.zero_of_nonpos (by
    have := mul_le_mul_of_nonneg_left ht (inv_nonneg.2 hδ0.le)
    rw [mul_sub, inv_mul_cancel₀ hδ0.ne'] at this
    linarith)
  refine ⟨fun s => l s * F₁ s + (1 - l s) * L s,
    (hl.mul hF₁).add ((contDiff_const.sub hl).mul hL), fun t => ?_,
    fun t ht => by simp [hl1 t ht.1, hF₁eq t ht.2],
    fun t ht => ?_, fun t ht => by simp [hl1 t (hab.le.trans ht), hF₁id t ht]⟩
  · rw [deriv_blend (hl.differentiable (by simp)) (hF₁.differentiable (by simp))
      (hL.differentiable (by simp))]
    have hpos : 0 < l t * deriv F₁ t + (1 - l t) * deriv L t :=
      blend_pos (smoothTransition.nonneg _) (smoothTransition.le_one _)
        (fun h => hd₂ t (not_lt.1 fun hlt => h.ne' (hl0 t hlt.le))) fun _ => hLd t
    refine add_pos_of_pos_of_nonneg hpos ?_
    rcases lt_or_ge t (a - δ) with h | h
    · have he : l =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds h] with s hs using hl0 s hs.le
      simp [he.deriv_eq]
    · refine mul_nonneg (deriv_smoothTransition_affine_nonneg _ _ (inv_nonneg.2 hδ0.le) t)
        (sub_nonneg.2 ((hLlt t).le.trans ?_))
      exact (strictMonoOn_of_deriv_pos (convex_Ici (a - δ)) hF₁.continuous.continuousOn
        (fun s hs => hd₂ s (interior_subset hs))).monotoneOn self_mem_Ici h h
  · simp [hl0 t (by linarith [min_le_right (r / 2) (a - c)]), hLfix t ht]

/-- **Inverses.** A function with positive derivative that is the identity outside `[c, b]` has a
smooth inverse of the same kind. -/
theorem exists_line_inverse {Φ : ℝ → ℝ} {b c : ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hd : ∀ t, 0 < deriv Φ t) (hc : ∀ t ≤ c, Φ t = t) (hb : ∀ t, b ≤ t → Φ t = t) :
    ∃ Ψ : ℝ → ℝ, ContDiff ℝ ∞ Ψ ∧ (∀ t, 0 < deriv Ψ t) ∧ (∀ t ≤ c, Ψ t = t) ∧
      (∀ t, b ≤ t → Ψ t = t) ∧ (∀ t, Ψ (Φ t) = t) ∧ ∀ t, Φ (Ψ t) = t := by
  have hmono : StrictMono Φ := strictMono_of_deriv_pos hd
  have hsurj : Function.Surjective Φ := fun y => by
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (le_trans (min_le_right c y) (le_max_right b y))
      hΦ.continuous.continuousOn (show y ∈ Icc (Φ (min c y)) (Φ (max b y)) from
        ⟨(hc _ (min_le_left _ _)).trans_le (min_le_right _ _),
          (le_max_right _ _).trans (hb _ (le_max_left _ _)).ge⟩)
    exact ⟨t, ht⟩
  let e : ℝ ≃ₜ ℝ := (hmono.orderIsoOfSurjective Φ hsurj).toHomeomorph
  have he : ∀ t, e t = Φ t := fun _ => rfl
  have hl : ∀ t, e.symm (Φ t) = t := fun t => by rw [← he, e.symm_apply_apply]
  have hr : ∀ t, Φ (e.symm t) = t := fun t => by rw [← he, e.apply_symm_apply]
  have hder : ∀ t, HasDerivAt Φ (deriv Φ t) t := fun t =>
    ((hΦ.differentiable (by simp)) t).hasDerivAt
  have hs : ContDiff ℝ ∞ e.symm := e.contDiff_symm_deriv (fun t => (hd t).ne') hder hΦ
  refine ⟨e.symm, hs, fun t => ?_, fun t ht => ?_, fun t ht => ?_, hl, hr⟩
  · have h := (hder (e.symm t)).comp t ((hs.differentiable (by simp)) t).hasDerivAt
    rw [show Φ ∘ e.symm = id from funext hr] at h
    have := h.unique (hasDerivAt_id t)
    nlinarith [hd (e.symm t)]
  · conv_lhs => rw [← hc t ht, hl]
  · conv_lhs => rw [← hb t ht, hl]

/-- **Transition.** Two functions with positive derivative on `[a, b]` that are the identity near
`b` and stay above `c` differ there by a diffeomorphism that is the identity outside `(c, b')`
for some `b' < b`. -/
theorem exists_supported_transition {F G : ℝ → ℝ} {a b c : ℝ} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (hab : a < b) (hFd : ∀ t ∈ Icc a b, 0 < deriv F t)
    (hGd : ∀ t ∈ Icc a b, 0 < deriv G t)
    (hFb : ∃ ε > (0 : ℝ), ∀ t ∈ Icc (b - ε) b, F t = t)
    (hGb : ∃ ε > (0 : ℝ), ∀ t ∈ Icc (b - ε) b, G t = t) (hcF : c < F a) (hcG : c < G a) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ t, 0 < deriv Φ t) ∧ (∀ t ∈ Icc a b, Φ (F t) = G t) ∧
      (∀ t ≤ c, Φ t = t) ∧ ∃ ε > (0 : ℝ), ∀ t, b - ε ≤ t → Φ t = t := by
  obtain ⟨ε, hε, hFε⟩ := hFb
  obtain ⟨ε', hε', hGε⟩ := hGb
  set e : ℝ := min (min ε ε') (b - a) / 2 with he
  have he0 : 0 < e := half_pos (lt_min (lt_min hε hε') (sub_pos.2 hab))
  have hea : a < b - e := by linarith [min_le_right (min ε ε') (b - a)]
  have heε : e < ε := by linarith [min_le_left (min ε ε') (b - a), min_le_left ε ε']
  have heε' : e < ε' := by linarith [min_le_left (min ε ε') (b - a), min_le_right ε ε']
  have hsub : ∀ t ∈ Icc a (b - e), t ∈ Icc a b := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨P, hP, hPd, hPF, hPc, hPb⟩ := exists_supported_extension (b := b - e)
    (c := min (c - 1) (a - 1)) hF hea
    (fun t ht => hFd t (hsub t ht))
    ⟨ε - e, sub_pos.2 heε, fun t ht => hFε t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    (by linarith [min_le_right (c - 1) (a - 1)]) (by linarith [min_le_left (c - 1) (a - 1)])
  obtain ⟨Q, hQ, hQd, -, hQb, hQP, hPQ⟩ := exists_line_inverse hP hPd hPc hPb
  have hPid : ∀ t, b - e ≤ t → P t = t := hPb
  have hPmono : StrictMono P := strictMono_of_deriv_pos hPd
  have hPab : ∀ t ∈ Icc a b, P t = F t := fun t ht => by
    rcases le_or_gt t (b - e) with h | h
    · exact hPF t ⟨ht.1, h⟩
    · rw [hPid t h.le, hFε t ⟨by linarith, ht.2⟩]
  have hQmem : ∀ t ∈ Icc (F a) b, Q t ∈ Icc a b := fun t ht => by
    rw [← hPab a (left_mem_Icc.2 hab.le)] at ht
    refine ⟨?_, ?_⟩
    · simpa [hQP] using (strictMono_of_deriv_pos hQd).monotone ht.1
    · simpa [hQb b (by linarith)] using (strictMono_of_deriv_pos hQd).monotone ht.2
  have hFa : F a < b - e := by
    rw [← hPab a (left_mem_Icc.2 hab.le), ← hPid (b - e) le_rfl]
    exact hPmono hea
  obtain ⟨Φ, hΦ, hΦd, hΦG, hΦc, hΦb⟩ := exists_supported_extension (F := G ∘ Q) (a := F a)
    (b := b - e) (c := c) (hG.comp hQ) hFa
    (fun t ht => by
      rw [deriv_comp _ ((hG.differentiable (by simp)) _) ((hQ.differentiable (by simp)) _)]
      exact mul_pos (hGd _ (hQmem t ⟨ht.1, by linarith [ht.2]⟩)) (hQd t))
    ⟨min (min (ε - e) (ε' - e)) ((b - e) - a),
      lt_min (lt_min (sub_pos.2 heε) (sub_pos.2 heε')) (sub_pos.2 hea), fun t ht => by
      obtain ⟨h₁, h₂⟩ := ht
      have m₁ := min_le_left (min (ε - e) (ε' - e)) ((b - e) - a)
      have m₂ := min_le_right (min (ε - e) (ε' - e)) ((b - e) - a)
      have htab : t ∈ Icc a b := ⟨by linarith, by linarith⟩
      have hQt : Q t = t := by
        conv_lhs => rw [← hFε t ⟨by linarith [min_le_left (ε - e) (ε' - e)], htab.2⟩,
          ← hPab t htab, hQP]
      show G (Q t) = t
      rw [hQt]
      exact hGε t ⟨by linarith [min_le_right (ε - e) (ε' - e)], htab.2⟩⟩
    hcF (by
      show c < G (Q (F a))
      rwa [← hPab a (left_mem_Icc.2 hab.le), hQP])
  refine ⟨Φ, hΦ, hΦd, fun t ht => ?_, hΦc, e, he0, hΦb⟩
  rw [← hPab t ht]
  rcases le_or_gt t (b - e) with h | h
  · rw [hΦG _ ⟨(hPab a (left_mem_Icc.2 hab.le)) ▸ hPmono.monotone ht.1,
      (hPid (b - e) le_rfl) ▸ hPmono.monotone h⟩, Function.comp_apply, hQP]
  · rw [hPid t h.le, hΦb t h.le, hGε t ⟨by linarith, ht.2⟩]

/-- **Transition, mirrored.** Two functions with positive derivative on `[a, b]` that are the
identity near `a` and stay below `c` differ there by a diffeomorphism that is the identity up to
some `a' > a` and from `c` on. -/
theorem exists_supported_transition_right {F G : ℝ → ℝ} {a b c : ℝ} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (hab : a < b) (hFd : ∀ t ∈ Icc a b, 0 < deriv F t)
    (hGd : ∀ t ∈ Icc a b, 0 < deriv G t)
    (hFa : ∃ ε > (0 : ℝ), ∀ t ∈ Icc a (a + ε), F t = t)
    (hGa : ∃ ε > (0 : ℝ), ∀ t ∈ Icc a (a + ε), G t = t) (hcF : F b < c) (hcG : G b < c) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ t, 0 < deriv Φ t) ∧ (∀ t ∈ Icc a b, Φ (F t) = G t) ∧
      (∀ t, c ≤ t → Φ t = t) ∧ ∃ ε > (0 : ℝ), ∀ t ≤ a + ε, Φ t = t := by
  have hn : ∀ {F : ℝ → ℝ}, ContDiff ℝ ∞ F → ∀ t, deriv (fun s => -F (-s)) t = deriv F (-t) :=
    fun {F} h t => by
      have h' : HasDerivAt (fun s => -F (-s)) (deriv F (-t)) t := by
        simpa using (((h.differentiable (by simp)) (-t)).hasDerivAt.comp t
          (hasDerivAt_neg t)).fun_neg
      exact h'.deriv
  have hmem : ∀ t ∈ Icc (-b) (-a), -t ∈ Icc a b := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨Ψ, hΨ, hΨd, hΨG, hΨc, ε, hε, hΨa⟩ := exists_supported_transition
    (F := fun s => -F (-s)) (G := fun s => -G (-s)) (a := -b) (b := -a) (c := -c)
    (hF.comp contDiff_neg).neg (hG.comp contDiff_neg).neg (neg_lt_neg hab)
    (fun t ht => (hn hF t).symm ▸ hFd _ (hmem t ht))
    (fun t ht => (hn hG t).symm ▸ hGd _ (hmem t ht))
    (let ⟨ε, hε, h⟩ := hFa
     ⟨ε, hε, fun t ht => by
      show -F (-t) = t
      rw [h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, neg_neg]⟩)
    (let ⟨ε, hε, h⟩ := hGa
     ⟨ε, hε, fun t ht => by
      show -G (-t) = t
      rw [h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, neg_neg]⟩)
    (by rw [neg_neg]; exact neg_lt_neg hcF) (by rw [neg_neg]; exact neg_lt_neg hcG)
  refine ⟨fun s => -Ψ (-s), (hΨ.comp contDiff_neg).neg, fun t => (hn hΨ t).symm ▸ hΨd _,
    fun t ht => ?_, fun t ht => ?_, ε, hε, fun t ht => ?_⟩
  · have h := hΨG (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
    simp only [neg_neg] at h
    show -Ψ (-F t) = G t
    rw [h, neg_neg]
  · show -Ψ (-t) = t
    rw [hΨc (-t) (neg_le_neg ht), neg_neg]
  · show -Ψ (-t) = t
    rw [hΨa (-t) (by linarith), neg_neg]

end FieldTheoryResults.ConformalNets
