/-
Parameters of a curve which are affine along a window.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Skein.RelKauffman.ArcFunction
import Mathlib.Analysis.Calculus.Darboux

/-!
# Parameters which straighten a coordinate

Let a coordinate `g` of a curve have nowhere zero derivative on an interval and vanish at a point
`τ` of it.  There is a change of the parameter, the identity outside the interval, after which the
coordinate is affine about `τ` on a prescribed range of values.  On a closed curve the change can
be taken to commute with the translation by one period.

## Main results

* `Skein.MarkedBridge.exists_straight_parameter`: the change of parameter on the line.
* `Skein.MarkedBridge.exists_periodic_straight_parameter`: the periodic change of parameter.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Skein.MarkedBridge

/-- An increasing coordinate is made affine about a zero by an increasing change of parameter. -/
theorem exists_straight_parameter_of_deriv_pos {g : ℝ → ℝ} {p q τ A a : ℝ} (hτ : τ ∈ Ioo p q)
    (hg : ContDiffOn ℝ ∞ g (Ioo p q)) (hpos : ∀ t ∈ Ioo p q, 0 < deriv g t) (h0 : g τ = 0)
    (ha : 0 < a) (haA : a < A) (hsurj : ∀ X ∈ Icc (-A) A, ∃ t ∈ Ioo p q, g t = X) :
    ∃ (θ : ℝ → ℝ) (v p' q' : ℝ), 0 < v ∧ p < p' ∧ p' < q' ∧ q' < q ∧ ContDiff ℝ ∞ θ ∧
      (∀ t, 0 < deriv θ t) ∧ (∀ t, t ≤ p' ∨ q' ≤ t → θ t = t) ∧
      ∀ X ∈ Icc (-a) a,
        τ + v * X ∈ Ioo p' q' ∧ θ (τ + v * X) ∈ Ioo p' q' ∧ g (θ (τ + v * X)) = X := by
  have hmono : StrictMonoOn g (Ioo p q) := strictMonoOn_of_deriv_pos (convex_Ioo p q)
    hg.continuousOn (by simpa using hpos)
  obtain ⟨p₁, hp₁, gp₁⟩ := hsurj (-A) ⟨le_rfl, by linarith⟩
  obtain ⟨q₁, hq₁, gq₁⟩ := hsurj A ⟨by linarith, le_rfl⟩
  obtain ⟨p₂, hp₂, gp₂⟩ := hsurj (-a) ⟨by linarith, by linarith⟩
  obtain ⟨q₂, hq₂, gq₂⟩ := hsurj a ⟨by linarith, by linarith⟩
  have hlt₁ : p₁ < p₂ := (hmono.lt_iff_lt hp₁ hp₂).1 (by linarith)
  have hlt₂ : p₂ < τ := (hmono.lt_iff_lt hp₂ hτ).1 (by linarith)
  have hlt₃ : τ < q₂ := (hmono.lt_iff_lt hτ hq₂).1 (by linarith)
  have hlt₄ : q₂ < q₁ := (hmono.lt_iff_lt hq₂ hq₁).1 (by linarith)
  have hp₁p : p < p₁ := hp₁.1
  have hq₁q : q₁ < q := hq₁.2
  have hA : 0 < A := ha.trans haA
  have hIcc : Icc p₁ q₁ ⊆ Ioo p q := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgA : ∀ t ∈ Icc p₁ q₁, |g t| ≤ A := fun t ht => abs_le.2
    ⟨gp₁ ▸ hmono.monotoneOn hp₁ (hIcc ht) ht.1, gq₁ ▸ hmono.monotoneOn (hIcc ht) hq₁ ht.2⟩
  obtain ⟨v, hv, hv₁, hv₂⟩ : ∃ v : ℝ, 0 < v ∧ v * A ≤ τ - p₂ ∧ v * A ≤ q₂ - τ := by
    refine ⟨min (τ - p₂) (q₂ - τ) / A, div_pos (lt_min (by linarith) (by linarith)) hA, ?_, ?_⟩ <;>
      rw [div_mul_cancel₀ _ hA.ne']
    exacts [min_le_left _ _, min_le_right _ _]
  -- the cut-off
  set s₁ := SmoothReparam.step p₁ p₂
  set s₂ := SmoothReparam.step q₂ q₁
  let χ : ℝ → ℝ := fun t => s₁ t * (1 - s₂ t)
  have hχ : ContDiff ℝ ∞ χ := (SmoothReparam.contDiff_step _ _).mul
    (contDiff_const.sub (SmoothReparam.contDiff_step _ _))
  have hχ01 : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1 := fun t => by
    have a1 := SmoothReparam.step_nonneg p₁ p₂ t
    have a2 := SmoothReparam.step_le_one p₁ p₂ t
    have a3 := SmoothReparam.step_nonneg q₂ q₁ t
    have a4 := SmoothReparam.step_le_one q₂ q₁ t
    exact ⟨mul_nonneg a1 (sub_nonneg.2 a4),
      mul_le_one₀ a2 (sub_nonneg.2 a4) (sub_le_self 1 a3)⟩
  have hχ0 : ∀ t, t ∉ Ioo p₁ q₁ → χ t = 0 := fun t ht => by
    rcases not_and_or.1 ht with h | h
    · simp [χ, s₁, SmoothReparam.step_of_le hlt₁ (not_lt.1 h)]
    · simp [χ, s₂, SmoothReparam.step_of_ge hlt₄ (not_lt.1 h)]
  have hχ1 : ∀ t ∈ Icc p₂ q₂, χ t = 1 := fun t ht => by
    simp [χ, s₁, s₂, SmoothReparam.step_of_ge hlt₁ ht.1, SmoothReparam.step_of_le hlt₄ ht.2]
  let w : ℝ → ℝ := fun t => t + χ t * (τ + v * g t - t)
  have hev : ∀ t, t ∉ Icc p₁ q₁ → w =ᶠ[𝓝 t] id := fun t ht => by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
    simp [w, hχ0 s fun h => hs (Ioo_subset_Icc_self h)]
  have hgd : ∀ t ∈ Icc p₁ q₁, HasDerivAt g (deriv g t) t := fun t ht =>
    ((hg.contDiffAt (isOpen_Ioo.mem_nhds (hIcc ht))).differentiableAt (by simp)).hasDerivAt
  have hw : ContDiff ℝ ∞ w := contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : t ∈ Icc p₁ q₁
    · exact contDiffAt_id.add (hχ.contDiffAt.mul ((contDiffAt_const.add
        (contDiffAt_const.mul (hg.contDiffAt (isOpen_Ioo.mem_nhds (hIcc ht))))).sub contDiffAt_id))
    · exact contDiffAt_id.congr_of_eventuallyEq (hev t ht)
  have hwd : ∀ t, 0 < deriv w t := fun t => by
    by_cases ht : t ∈ Icc p₁ q₁
    swap
    · rw [(hev t ht).deriv_eq, deriv_id]
      exact one_pos
    have hd : HasDerivAt w (1 + ((deriv s₁ t * (1 - s₂ t) + s₁ t * (0 - deriv s₂ t)) *
        (τ + v * g t - t) + χ t * (v * deriv g t - 1))) t :=
      (hasDerivAt_id t).add (((SmoothReparam.hasDerivAt_step _ _ t).mul
        ((hasDerivAt_const t (1 : ℝ)).sub (SmoothReparam.hasDerivAt_step _ _ t))).mul
        ((((hgd t ht).const_mul v).const_add τ).sub (hasDerivAt_id t)))
    rw [hd.deriv]
    have hgt := abs_le.1 (hgA t ht)
    have hg1 : v * g t ≤ v * A := mul_le_mul_of_nonneg_left hgt.2 hv.le
    have hg2 : -(v * A) ≤ v * g t := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hgt.1 hv.le
    have a1 := SmoothReparam.step_nonneg p₁ p₂ t
    have a4 := SmoothReparam.step_le_one q₂ q₁ t
    have d1 := SmoothReparam.deriv_step_nonneg hlt₁ t
    have d2 := SmoothReparam.deriv_step_nonneg hlt₄ t
    have k1 : 0 ≤ deriv s₁ t * (1 - s₂ t) * (τ + v * g t - t) := by
      rcases le_or_gt p₂ t with h | h
      · simp [s₁, SmoothReparam.deriv_step_of_ge hlt₁ h]
      · exact mul_nonneg (mul_nonneg d1 (sub_nonneg.2 a4)) (by linarith)
    have k2 : 0 ≤ s₁ t * (0 - deriv s₂ t) * (τ + v * g t - t) := by
      rcases le_or_gt t q₂ with h | h
      · simp [s₂, SmoothReparam.deriv_step_of_le hlt₄ h]
      · exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos a1 (by simpa using d2)) (by linarith)
    have k3 : 0 < 1 + χ t * (v * deriv g t - 1) := by
      have hvg := mul_pos hv (hpos t (hIcc ht))
      rcases (hχ01 t).2.eq_or_lt with h | h
      · rw [h]; linarith
      · nlinarith [(hχ01 t).1]
    linarith [add_mul (deriv s₁ t * (1 - s₂ t)) (s₁ t * (0 - deriv s₂ t)) (τ + v * g t - t)]
  have hid : ∀ t, t ≤ p₁ ∨ q₁ ≤ t → w t = t := fun t ht => by
    have : t ∉ Ioo p₁ q₁ := fun h => by rcases ht with h' | h' <;> linarith [h.1, h.2]
    simp [w, hχ0 t this]
  have htop := SmoothReparam.tendsto_atTop_of_eq_affine (φ := w) (b := q₁) one_pos (β := 0)
    fun t ht => by rw [hid t (Or.inr ht)]; ring
  have hbot := SmoothReparam.tendsto_atBot_of_eq_affine (φ := w) (a := p₁) one_pos (β := 0)
    fun t ht => by rw [hid t (Or.inl ht)]; ring
  set e := SmoothReparam.homeomorph w hw hwd htop hbot
  have hew : ∀ t, e t = w t := SmoothReparam.homeomorph_apply hw hwd htop hbot
  have hes := SmoothReparam.contDiff_homeomorph_symm hw hwd htop hbot
  refine ⟨e.symm, v, p₁, q₁, hv, hp₁p, by linarith, hq₁q, hes, fun t => ?_, fun t ht => ?_,
    fun X hX => ?_⟩
  · have h1 : HasDerivAt e.symm (deriv e.symm t) t :=
      ((hes.differentiable (by simp)) t).hasDerivAt
    have h2 := ((hw.differentiable (by simp)) (e.symm t)).hasDerivAt.comp t h1
    have he : w ∘ e.symm = id := funext fun s => by
      rw [comp_apply, ← hew, e.apply_symm_apply, id]
    rw [he] at h2
    have h3 := h2.unique (hasDerivAt_id t)
    by_contra hneg
    nlinarith [hwd (e.symm t), not_lt.1 hneg]
  · rw [e.symm_apply_eq, hew, hid t ht]
  · obtain ⟨t, ht, gt⟩ := hsurj X ⟨by linarith [hX.1], by linarith [hX.2]⟩
    have htI : t ∈ Icc p₂ q₂ := ⟨(hmono.le_iff_le hp₂ ht).1 (by linarith [hX.1]),
      (hmono.le_iff_le ht hq₂).1 (by linarith [hX.2])⟩
    have hwt : w t = τ + v * X := by
      simp only [w, hχ1 t htI, gt]
      ring
    have hθ : e.symm (τ + v * X) = t := by rw [e.symm_apply_eq, hew, hwt]
    rw [hθ]
    refine ⟨⟨?_, ?_⟩, ⟨by linarith [htI.1], by linarith [htI.2]⟩, gt⟩
    · have : -(v * A) ≤ v * X := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith [hX.1]) hv.le
      linarith
    · have : v * X ≤ v * A := mul_le_mul_of_nonneg_left (by linarith [hX.2]) hv.le
      linarith

/-- A coordinate with nowhere zero derivative is made affine about a zero. -/
theorem exists_straight_parameter {g : ℝ → ℝ} {p q τ A a : ℝ} (hτ : τ ∈ Ioo p q)
    (hg : ContDiffOn ℝ ∞ g (Ioo p q)) (hne : ∀ t ∈ Ioo p q, deriv g t ≠ 0) (h0 : g τ = 0)
    (ha : 0 < a) (haA : a < A) (hsurj : ∀ X ∈ Icc (-A) A, ∃ t ∈ Ioo p q, g t = X) :
    ∃ (θ : ℝ → ℝ) (v p' q' : ℝ), v ≠ 0 ∧ p < p' ∧ p' < q' ∧ q' < q ∧ ContDiff ℝ ∞ θ ∧
      (∀ t, 0 < deriv θ t) ∧ (∀ t, t ≤ p' ∨ q' ≤ t → θ t = t) ∧
      ∀ X ∈ Icc (-a) a,
        τ + v * X ∈ Ioo p' q' ∧ θ (τ + v * X) ∈ Ioo p' q' ∧ g (θ (τ + v * X)) = X := by
  have hgd : ∀ t ∈ Ioo p q, HasDerivWithinAt g (deriv g t) (Ioo p q) t := fun t ht =>
    ((hg.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
      (by simp)).hasDerivAt.hasDerivWithinAt
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo p q) hgd hne with h | h
  · obtain ⟨θ, v, p', q', hv, h1, h2, h3, h4, h5, h6, h7⟩ :=
      exists_straight_parameter_of_deriv_pos (g := fun t => -g t) hτ hg.neg
        (fun t ht => by rw [deriv.fun_neg]; exact neg_pos.2 (h t ht)) (by simp [h0]) ha haA
        fun X hX => by
          obtain ⟨t, ht, e⟩ := hsurj (-X) ⟨by linarith [hX.2], by linarith [hX.1]⟩
          exact ⟨t, ht, by rw [e, neg_neg]⟩
    refine ⟨θ, -v, p', q', neg_ne_zero.2 hv.ne', h1, h2, h3, h4, h5, h6, fun X hX => ?_⟩
    obtain ⟨k1, k2, k3⟩ := h7 (-X) ⟨by linarith [hX.2], by linarith [hX.1]⟩
    rw [show -v * X = v * -X by ring]
    exact ⟨k1, k2, by linarith⟩
  · obtain ⟨θ, v, p', q', hv, h'⟩ :=
      exists_straight_parameter_of_deriv_pos hτ hg h h0 ha haA hsurj
    exact ⟨θ, v, p', q', hv.ne', h'⟩

/-- On a closed curve the change of parameter commutes with the period. -/
theorem exists_periodic_straight_parameter {g : ℝ → ℝ} {p q τ A a : ℝ} (hτ : τ ∈ Ioo p q)
    (hpq : q - p ≤ 1)
    (hg : ContDiffOn ℝ ∞ g (Ioo p q)) (hne : ∀ t ∈ Ioo p q, deriv g t ≠ 0) (h0 : g τ = 0)
    (ha : 0 < a) (haA : a < A) (hsurj : ∀ X ∈ Icc (-A) A, ∃ t ∈ Ioo p q, g t = X) :
    ∃ (θ : ℝ → ℝ) (v : ℝ), v ≠ 0 ∧ ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
      (∀ t, θ (t + 1) = θ t + 1) ∧ (∀ t : ℝ, (∀ k : ℤ, t + k ∉ Ioo p q) → θ t = t) ∧
      ∀ X ∈ Icc (-a) a,
        τ + v * X ∈ Ioo p q ∧ θ (τ + v * X) ∈ Ioo p q ∧ g (θ (τ + v * X)) = X := by
  obtain ⟨θ, v, p', q', hv, hp', hlt, hq', hθ, hd, hid, hX⟩ :=
    exists_straight_parameter hτ hg hne h0 ha haA hsurj
  obtain ⟨μ, hμ, hper, heq, hzero⟩ := RelKauffmanCylinder.exists_periodic_eq_of_eq_zero
    (f := fun t => θ t - t) (a := p) (L := q - p) (hθ.sub contDiff_id) hpq (by
      rintro s (hs | hs)
      · simp [hid s (Or.inl (by linarith))]
      · simp [hid s (Or.inr (by linarith))])
  have hin : ∀ t (k : ℤ), p ≤ t + k → t + k ≤ q → t + μ t = θ (t + k) - k := fun t k h1 h2 => by
    rw [heq t k h1 (by linarith)]
    ring
  have hout : ∀ t : ℝ, (∀ k : ℤ, t + k ∉ Icc p' q') → t + μ t = t := fun t ht => by
    by_cases h : ∃ k : ℤ, p ≤ t + k ∧ t + k ≤ q
    · obtain ⟨k, h1, h2⟩ := h
      rw [hin t k h1 h2, hid _ (by
        rcases not_and_or.1 (ht k) with h | h
        exacts [Or.inl (not_le.1 h).le, Or.inr (not_le.1 h).le])]
      ring
    · rw [hzero t fun k h1 h2 => h ⟨k, h1.le, by linarith⟩, add_zero]
  refine ⟨fun t => t + μ t, v, hv, contDiff_id.add hμ, fun t => ?_, fun t => ?_, fun t ht => ?_,
    fun X hXa => ?_⟩
  · obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, p' ≤ t + k ∧ t + k < p' + 1 := by
      refine ⟨-⌊t - p'⌋, ?_, ?_⟩ <;> push_cast <;>
        linarith [Int.floor_le (t - p'), Int.lt_floor_add_one (t - p')]
    rcases le_or_gt (t + k) q' with h | h
    · have he : (fun s => s + μ s) =ᶠ[𝓝 t] fun s => θ (s + k) - k := by
        filter_upwards [(continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
          (Ioo_mem_nhds (show p < id t + (k : ℝ) by simp; linarith)
            (show id t + (k : ℝ) < q by simp; linarith))] with s hs
        exact hin s k hs.1.le hs.2.le
      rw [he.deriv_eq, ((((hθ.differentiable (by simp)) (t + k)).hasDerivAt.comp_add_const t
        (k : ℝ)).sub_const _).deriv]
      exact hd _
    · have he : (fun s => s + μ s) =ᶠ[𝓝 t] id := by
        filter_upwards [(continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
          (Ioo_mem_nhds (show q' < id t + (k : ℝ) by simpa using h)
            (show id t + (k : ℝ) < p' + 1 by simpa using hk2))] with s hs
        refine hout s fun m hm => ?_
        have h1 : ((m : ℝ) < k) := by linarith [hm.2, (show q' < s + k from hs.1)]
        have h2 : ((k : ℝ) - 1 < m) := by linarith [hm.1, (show s + k < p' + 1 from hs.2)]
        have h1' : m < k := by exact_mod_cast h1
        have h2' : k - 1 < m := by exact_mod_cast h2
        omega
      rw [he.deriv_eq, deriv_id]
      exact one_pos
  · simp only [hper]; ring
  · exact hout t fun k hk => ht k ⟨by linarith [hk.1], by linarith [hk.2]⟩
  · obtain ⟨k1, k2, k3⟩ := hX X hXa
    have e : τ + v * X + μ (τ + v * X) = θ (τ + v * X) := by
      simpa using hin (τ + v * X) 0 (by simp; linarith [k1.1]) (by simp; linarith [k1.2])
    simp only [e]
    exact ⟨⟨by linarith [k1.1], by linarith [k1.2]⟩, ⟨by linarith [k2.1], by linarith [k2.2]⟩, k3⟩

end Skein.MarkedBridge
