/-
A band over a U closes to a smooth loop.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Slots
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.UCurve
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Loop

/-!
# The curves along a loop are smooth loops

An arc that leaves the square of a vertex straight at `w` on the top edge and comes back straight
at `-w` closes, along the level of a gauge in the square, to a smooth embedded loop of the plane.
So the outer and the inner curve of each loop of a planar spine are smooth loops.

## Main results

* `Standardisation.exists_isLoop_of_arc`.
* `Standardisation.PlanarSpine.exists_isLoop_outerCurve`, `exists_isLoop_innerCurve`.
-/

noncomputable section

open Set Filter Complex
open scoped ContDiff Topology Manifold

namespace Standardisation

variable {w r : ℝ}

/-- The level lies in the domain of the gauge. -/
theorem mem_gaugeDomain_of_uGauge_eq_one {z : ℂ} (h : uGauge w r z = 1) : z ∈ gaugeDomain := by
  by_contra hn
  simp only [gaugeDomain, mem_ofPred_eq, not_or, not_not, not_lt] at hn
  rw [uGauge_of_im_nonneg hn.2, hn.1] at h
  simp at h

/-- Below the axis the level stays in a square of half side `max w r`. -/
theorem level_bound (hw : 0 < w) (hr : 0 < r) {z : ℂ} (h : uGauge w r z = 1) (him : z.im < 0) :
    |z.re| ≤ max w r ∧ -z.im ≤ max w r := by
  have hz0 := ne_zero_of_mem_gaugeDomain (mem_gaugeDomain_of_uGauge_eq_one h)
  obtain ⟨hs0, hs1⟩ := sideWeight_mem z
  obtain ⟨hf0, hf1⟩ := flatWeight_mem z
  have hM : 0 < max w r := lt_max_of_lt_left hw
  have hre := Complex.abs_re_le_norm z
  have him' := Complex.abs_im_le_norm z
  rw [abs_of_neg him] at him'
  simp only [uGauge] at h
  set f := flatWeight z
  set χ := sideWeight z
  have hL : -z.im ≤ f * -z.im + (1 - f) * ‖z‖ := by nlinarith
  rcases hs0.lt_or_eq with hχ | hχ
  · -- the side weight is seen
    have hhalf : -z.im ≤ ‖z‖ / 2 := by
      by_contra hn
      rw [not_le] at hn
      have hz : sideWeight z = 0 := sideWeight_eq_zero hz0 (by linarith)
      exact hχ.ne' hz
    have hf : f = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have : -40 * z.im / ‖z‖ ≤ 20 := by
        rw [div_le_iff₀ hpos]
        linarith
      linarith
    rw [hf] at h
    simp only [zero_mul, sub_zero, one_mul, zero_add] at h
    have h1 : |z.re| / max w r ≤ |z.re| / w :=
      div_le_div_of_nonneg_left (abs_nonneg _) hw (le_max_left _ _)
    have h2 : |z.re| / max w r ≤ ‖z‖ / r :=
      (div_le_div_of_nonneg_right hre hM.le).trans
        (div_le_div_of_nonneg_left (norm_nonneg _) hr (le_max_right _ _))
    have h3 : |z.re| / max w r ≤ 1 := by
      rw [← h]
      nlinarith
    rw [div_le_one hM] at h3
    refine ⟨h3, ?_⟩
    have hsq : (-z.im) ^ 2 ≤ z.re ^ 2 := by
      have := Complex.sq_norm z
      rw [Complex.normSq_apply] at this
      nlinarith
    have := sq_le_sq.1 hsq
    rw [abs_of_nonneg (show (0 : ℝ) ≤ -z.im by linarith)] at this
    linarith
  · rw [← hχ] at h
    simp only [zero_mul, sub_zero, one_mul, zero_add] at h
    rw [div_eq_one_iff_eq hr.ne'] at h
    have hle : r ≤ max w r := le_max_right _ _
    refine ⟨?_, by linarith⟩
    rcases hf0.lt_or_eq with hfp | hfp
    · have hd : |z.re| ≤ -z.im := by
        have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
        have hlt : 191 / 200 * ‖z‖ < -z.im := by
          by_contra hn
          rw [not_lt] at hn
          have h0 : f = 0 := by
            refine Real.smoothTransition.zero_of_nonpos ?_
            have : -40 * z.im / ‖z‖ ≤ 191 / 5 := by
              rw [div_le_iff₀ hpos]
              linarith
            linarith
          exact hfp.ne' h0
        have hsq : z.re ^ 2 ≤ (-z.im) ^ 2 := by
          have := Complex.sq_norm z
          rw [Complex.normSq_apply] at this
          nlinarith
        have := sq_le_sq.1 hsq
        rwa [abs_of_nonneg (show (0 : ℝ) ≤ -z.im by linarith)] at this
      linarith
    · rw [← hfp] at h
      simp at h
      linarith

/-- **An arc over a U closes to a loop.**  The arc `B` leaves the image of the square straight at
`w` on its top edge and comes back straight at `-w`; the level of the gauge, moved up by `y₀`,
closes it in the square. -/
theorem exists_isLoop_of_arc {y₀ : ℝ} (hw : 0 < w) (hr : 0 < r) (hwr : max w r ≤ 1)
    (hy : y₀ < 1) (hy' : max w r - 1 ≤ y₀) (χ : ℂ ≃ₘ[ℝ] ℂ) {B : ℝ → ℂ} {J : Set ℝ}
    (hJ : IsOpen J) (hIJ : Icc 0 1 ⊆ J) (hB : ContDiffOn ℝ ∞ B J) (hBi : InjOn B (Icc 0 1))
    (hBd : ∀ t ∈ Icc (0 : ℝ) 1, deriv B t ≠ 0)
    (hB0 : B =ᶠ[𝓝 0] fun t => χ ⟨w, 1 + t⟩) (hB1 : B =ᶠ[𝓝 1] fun t => χ ⟨-w, 2 - t⟩)
    (hsep : ∀ t ∈ Ioo (0 : ℝ) 1, B t ∉ χ '' stdSquare) :
    ∃ c, Canon.PlaneCurves.IsLoop c ∧ range c =
      B '' Icc 0 1 ∪ χ '' {z | z.im ≤ 1 ∧ uGauge w r (z - (y₀ : ℂ) * I) = 1} := by
  classical
  obtain ⟨U, hU, hUd, hUi, hUg, hUr, hUl, hUs⟩ := exists_uCurve hw hr
  obtain ⟨P, hP⟩ : ∃ P, P = 2 - y₀ := ⟨_, rfl⟩
  have hP1 : 1 < P := by linarith
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * P + 1 := ⟨_, rfl⟩
  have hT0 : 0 < T := by linarith
  set A : ℝ → ℂ := fun p => χ (U p + (y₀ : ℂ) * I) with hA
  set B' : ℝ → ℂ := fun p => B (p - P) with hB'
  set γ : ℝ → ℂ := fun p => if toIcoMod hT0 (-P) p ≤ P then A (toIcoMod hT0 (-P) p)
    else B' (toIcoMod hT0 (-P) p) with hγ
  have hper : ∀ p, γ (p + T) = γ p := fun p => by simp only [hγ, toIcoMod_add_right]
  have hperz : ∀ p (m : ℤ), γ (p + m • T) = γ p := fun p m => by
    simp only [hγ, toIcoMod_add_zsmul]
  have hbase : ∀ p ∈ Ico (-P) (P + 1), γ p = if p ≤ P then A p else B' p := fun p hp => by
    have hmod : toIcoMod hT0 (-P) p = p :=
      (toIcoMod_eq_self hT0).2 (show p ∈ Ico (-P) (-P + T) by
        rwa [show -P + T = P + 1 by linarith])
    simp only [hγ, hmod]
  -- the points of the level in the square
  have hsq : ∀ p ∈ Icc (-P) P, U p + (y₀ : ℂ) * I ∈ stdSquare ∧ (U p).im ≤ 1 - y₀ := by
    intro p hp
    obtain ⟨hd, hg⟩ := hUg p
    rcases lt_or_ge (U p).im 0 with him | him
    · obtain ⟨h1, h2⟩ := level_bound hw hr hg him
      refine ⟨?_, by linarith⟩
      rw [stdSquare, mem_reProdIm]
      simp only [add_re, mul_re, ofReal_re, I_re, ofReal_im, I_im, mul_zero, mul_one, sub_self,
        add_zero, add_im, mul_im]
      constructor <;> constructor <;> linarith [abs_le.1 h1]
    · rw [uGauge_of_im_nonneg him, div_eq_one_iff_eq hw.ne'] at hg
      have hcase : U p = U (1 + (U p).im) ∨ U p = U (-1 - (U p).im) := by
        rcases (abs_eq hw.le).1 hg with h | h
        · exact Or.inl ((hUr _ (le_add_of_nonneg_right him)).symm ▸
            Complex.ext h (by simp))
        · exact Or.inr ((hUl (-1 - (U p).im) (by linarith)).symm ▸ Complex.ext h (by simp))
      have hb : (U p).im ≤ 1 - y₀ := by
        rcases hcase with h | h <;> have := hUi h <;> linarith [hp.1, hp.2]
      refine ⟨?_, hb⟩
      rw [stdSquare, mem_reProdIm]
      simp only [add_re, mul_re, ofReal_re, I_re, ofReal_im, I_im, mul_zero, mul_one, sub_self,
        add_zero, add_im, mul_im]
      have hw1 : w ≤ 1 := (le_max_left _ _).trans hwr
      have hM : w ≤ max w r := le_max_left _ _
      constructor <;> constructor <;> linarith [abs_le.1 hg.le]
  -- the two pieces fit at the joints
  have hjoin : (fun p => B' p) =ᶠ[𝓝 P] A := by
    have h0 : Tendsto (fun p => p - P) (𝓝 P) (𝓝 0) := by
      have h : Continuous fun p : ℝ => p - P := by fun_prop
      simpa using h.tendsto P
    filter_upwards [h0.eventually hB0, Ioi_mem_nhds hP1] with p hp hp'
    show B (p - P) = χ (U p + (y₀ : ℂ) * I)
    rw [hp, hUr p (le_of_lt hp')]
    congr 1
    apply Complex.ext <;> simp
    linarith
  have hjoin' : (fun p => B' p) =ᶠ[𝓝 (P + 1)] fun p => A (p - T) := by
    have h0 : Tendsto (fun p => p - P) (𝓝 (P + 1)) (𝓝 1) := by
      have h : Continuous fun p : ℝ => p - P := by fun_prop
      simpa using h.tendsto (P + 1)
    filter_upwards [h0.eventually hB1, Iio_mem_nhds (show P + 1 < T - 1 by linarith)] with p hp hp'
    show B (p - P) = χ (U (p - T) + (y₀ : ℂ) * I)
    rw [hp, hUl _ (by linarith [show p < T - 1 from hp'])]
    congr 1
    apply Complex.ext <;> simp
    linarith
  have hloc : ∀ p ∈ Ico (-P) (P + 1),
      (p ≤ P ∧ γ =ᶠ[𝓝 p] A) ∨ (P < p ∧ γ =ᶠ[𝓝 p] B') := by
    intro p hp
    rcases lt_trichotomy p P with h | h | h
    · refine Or.inl ⟨h.le, ?_⟩
      rcases hp.1.lt_or_eq with h1 | h1
      · filter_upwards [Ioo_mem_nhds h1 h] with q hq
        rw [hbase q ⟨hq.1.le, by linarith [hq.2]⟩, if_pos hq.2.le]
      · subst h1
        have hc : Tendsto (fun q : ℝ => q + T) (𝓝 (-P)) (𝓝 (P + 1)) := by
          have hcont : Continuous fun q : ℝ => q + T := by fun_prop
          have h1 := hcont.tendsto (-P)
          rwa [show -P + T = P + 1 by linarith] at h1
        filter_upwards [hc.eventually hjoin', hc.eventually (Ioi_mem_nhds
          (show P < P + 1 by linarith)), Iio_mem_nhds h] with q hq hq1 hq2
        by_cases hq' : -P ≤ q
        · rw [hbase q ⟨hq', by linarith [show q < P from hq2]⟩,
            if_pos (le_of_lt (show q < P from hq2))]
        · rw [← hper q, hbase (q + T) ⟨by linarith [show P < q + T from hq1], by linarith⟩,
            if_neg (not_le.2 (show P < q + T from hq1))]
          simpa using hq
    · refine Or.inl ⟨h.le, ?_⟩
      subst h
      filter_upwards [hjoin, Ioo_mem_nhds (show -p < p by linarith) (show p < p + 1 by linarith)]
        with q hq hq'
      rw [hbase q ⟨hq'.1.le, hq'.2⟩]
      split_ifs
      · rfl
      · exact hq
    · refine Or.inr ⟨h, ?_⟩
      filter_upwards [Ioo_mem_nhds h hp.2] with q hq
      rw [hbase q ⟨by linarith [hq.1], hq.2⟩, if_neg (not_le.2 hq.1)]
  have hred : ∀ p, ∃ q ∈ Ico (-P) (P + 1), ∃ m : ℤ, p = q + m • T := fun p => by
    refine ⟨toIcoMod hT0 (-P) p, ?_, toIcoDiv hT0 (-P) p, ?_⟩
    · have := toIcoMod_mem_Ico hT0 (-P) p
      rwa [show -P + T = P + 1 by linarith] at this
    · rw [toIcoMod_add_toIcoDiv_zsmul]
  have hAs : ContDiff ℝ ∞ A := χ.contDiff.comp (hU.add contDiff_const)
  have hAd : ∀ p, deriv A p ≠ 0 := fun p h0 => by
    have h1 : HasDerivAt A (fderiv ℝ χ (U p + (y₀ : ℂ) * I) (deriv U p)) p :=
      ((χ.contDiff.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt p
        (((hU.differentiable (by simp)) p).hasDerivAt.add_const _)
    have h2 := (h1.deriv).symm.trans h0
    refine hUd p ?_
    have hinv : HasFDerivAt (χ.symm ∘ χ)
        ((fderiv ℝ χ.symm (χ (U p + (y₀ : ℂ) * I))).comp (fderiv ℝ χ (U p + (y₀ : ℂ) * I)))
        (U p + (y₀ : ℂ) * I) :=
      ((χ.symm.contDiff.differentiable (by simp)) _).hasFDerivAt.comp _
        ((χ.contDiff.differentiable (by simp)) _).hasFDerivAt
    rw [show (χ.symm ∘ χ : ℂ → ℂ) = id from funext χ.symm_apply_apply] at hinv
    have h3 := DFunLike.congr_fun (hinv.unique (hasFDerivAt_id _)) (deriv U p)
    simpa [h2] using h3.symm
  have hmem : ∀ q ∈ Ioo P (P + 1), q - P ∈ Ioo (0 : ℝ) 1 := fun q hq =>
    ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hsmooth : ∀ p, ContDiffAt ℝ ∞ γ p ∧ deriv γ p ≠ 0 := by
    intro p
    obtain ⟨q, hq, m, rfl⟩ := hred p
    have hcore : ContDiffAt ℝ ∞ γ q ∧ deriv γ q ≠ 0 := by
      rcases hloc q hq with ⟨-, h⟩ | ⟨hlt, h⟩
      · exact ⟨hAs.contDiffAt.congr_of_eventuallyEq h, h.deriv_eq ▸ hAd q⟩
      · have hI := hmem q ⟨hlt, hq.2⟩
        have hc : ContDiffAt ℝ ∞ B' q :=
          (hB.contDiffAt (hJ.mem_nhds (hIJ (Ioo_subset_Icc_self hI)))).comp q
            (contDiffAt_id.sub contDiffAt_const)
        refine ⟨hc.congr_of_eventuallyEq h, h.deriv_eq ▸ ?_⟩
        rw [hB', deriv_comp_sub_const]
        exact hBd _ (Ioo_subset_Icc_self hI)
    have heq : γ = fun x => γ (x - m • T) := funext fun x => by
      conv_lhs => rw [show x = x - m • T + m • T by ring, hperz]
    have hq' : q + m • T - m • T = q := by ring
    constructor
    · rw [heq]
      exact ContDiffAt.comp (g := γ) (q + m • T) (by rw [hq']; exact hcore.1)
        (contDiffAt_id.sub contDiffAt_const)
    · rw [heq, deriv_comp_sub_const, hq']
      exact hcore.2
  have hval : ∀ q ∈ Ico (-P) (P + 1),
      (q ≤ P ∧ γ q = A q) ∨ (q - P ∈ Ioo (0 : ℝ) 1 ∧ γ q = B (q - P)) := fun q hq => by
    rw [hbase q hq]
    by_cases h : q ≤ P
    · exact Or.inl ⟨h, if_pos h⟩
    · exact Or.inr ⟨hmem q ⟨not_le.1 h, hq.2⟩, if_neg h⟩
  have hinj : ∀ q ∈ Ico (-P) (P + 1), ∀ q' ∈ Ico (-P) (P + 1), γ q = γ q' → q = q' := by
    intro q hq q' hq' he
    rcases hval q hq with ⟨h, hv⟩ | ⟨h, hv⟩ <;> rcases hval q' hq' with ⟨h', hv'⟩ | ⟨h', hv'⟩ <;>
      rw [hv, hv'] at he
    · exact hUi (add_right_cancel (χ.injective he))
    · exact absurd ⟨_, (hsq q ⟨hq.1, h⟩).1, he⟩ (hsep _ h')
    · exact absurd ⟨_, (hsq q' ⟨hq'.1, h'⟩).1, he.symm⟩ (hsep _ h)
    · have := hBi (Ioo_subset_Icc_self h) (Ioo_subset_Icc_self h') he
      linarith
  refine ⟨fun τ => γ (T * τ), ⟨?_, fun τ => ?_, fun s t he => ?_, fun τ => ?_⟩, ?_⟩
  · exact (contDiff_iff_contDiffAt.2 fun p => (hsmooth p).1).comp (contDiff_const.mul contDiff_id)
  · show γ (T * (τ + 1)) = γ (T * τ)
    rw [mul_add, mul_one, hper]
  · obtain ⟨q, hq, m, hm⟩ := hred (T * s)
    obtain ⟨q', hq', m', hm'⟩ := hred (T * t)
    replace he : γ q = γ q' := by simpa only [hm, hm', hperz] using he
    have hqq := hinj q hq q' hq' he
    refine ⟨m' - m, ?_⟩
    simp only [zsmul_eq_mul] at hm hm'
    push_cast
    have : T * t = T * (s + ((m' : ℝ) - m)) := by
      rw [mul_add, hm, hm', hqq]
      ring
    exact mul_left_cancel₀ hT0.ne' this
  · have hd : HasDerivAt (fun τ => γ (T * τ)) (T • deriv γ (T * τ)) τ := by
      have h1 : HasDerivAt γ (deriv γ (T * τ)) (T * τ) :=
        ((hsmooth _).1.differentiableAt (by simp)).hasDerivAt
      simpa [Function.comp_def] using h1.scomp τ ((hasDerivAt_id' τ).const_mul T)
    rw [hd.deriv]
    exact smul_ne_zero hT0.ne' (hsmooth _).2
  · ext x
    constructor
    · rintro ⟨τ, rfl⟩
      obtain ⟨q, hq, m, hm⟩ := hred (T * τ)
      simp only [hm, hperz]
      rcases hval q hq with ⟨h, hv⟩ | ⟨h, hv⟩ <;> rw [hv]
      · refine Or.inr ⟨_, ⟨?_, ?_⟩, rfl⟩
        · simpa using (le_sub_iff_add_le.1 (hsq q ⟨hq.1, h⟩).2)
        · simpa using (hUg q).2
      · exact Or.inl ⟨_, Ioo_subset_Icc_self h, rfl⟩
    · have hsurj : ∀ q, ∃ τ, T * τ = q := fun q => ⟨q / T, by field_simp⟩
      rintro (⟨t, ht, rfl⟩ | ⟨z, ⟨hz1, hz2⟩, rfl⟩)
      · rcases ht.1.lt_or_eq with h0 | h0
        · rcases ht.2.lt_or_eq with h1 | h1
          · obtain ⟨τ, hτ⟩ := hsurj (P + t)
            refine ⟨τ, ?_⟩
            simp only [hτ]
            rcases hval (P + t) ⟨by linarith, by linarith⟩ with ⟨h, -⟩ | ⟨-, hv⟩
            · exact absurd h (by linarith)
            · rw [hv]
              simp
          · subst h1
            obtain ⟨τ, hτ⟩ := hsurj (-P)
            refine ⟨τ, ?_⟩
            simp only [hτ]
            rw [hbase _ ⟨le_rfl, by linarith⟩, if_pos (by linarith)]
            have := hjoin'.eq_of_nhds
            simp only [hB', show P + 1 - T = -P by linarith] at this
            simpa using this.symm
        · subst h0
          obtain ⟨τ, hτ⟩ := hsurj P
          refine ⟨τ, ?_⟩
          simp only [hτ]
          rw [hbase _ ⟨by linarith, by linarith⟩, if_pos le_rfl]
          have := hjoin.eq_of_nhds
          simp only [hB', sub_self] at this
          exact this.symm
      · obtain ⟨p, hp⟩ := hUs _ (mem_gaugeDomain_of_uGauge_eq_one hz2) hz2
        have him : (U p).im ≤ 1 - y₀ := by
          rw [hp]
          simpa using hz1
        have hpP : p ∈ Icc (-P) P := by
          constructor
          · by_contra hn
            rw [hUl p (by linarith)] at him
            simp at him
            linarith
          · by_contra hn
            rw [hUr p (by linarith)] at him
            simp at him
            linarith
        obtain ⟨τ, hτ⟩ := hsurj p
        refine ⟨τ, ?_⟩
        simp only [hτ]
        rw [hbase _ ⟨hpP.1, by linarith [hpP.2]⟩, if_pos hpP.2]
        simp [hA, hp]

variable {nV nE g : ℕ}

namespace PlanarSpine

variable (S : PlanarSpine nV nE g)

/-- A line along a loop at `s` closes with a gauge level to a smooth loop. -/
theorem exists_isLoop_band (i : Fin g) {y₀ : ℝ} (hw : 0 < w) (hr : 0 < r) (hwr : max w r ≤ 1)
    (hy : y₀ < 1) (hy' : max w r - 1 ≤ y₀) {s : ℝ} (hs : s ∈ Icc (-2 : ℝ) 2)
    (hws : s = if S.slot (S.loop i) false = 1 then 5 - 10 * w else 10 * w - 5) :
    ∃ c, Canon.PlaneCurves.IsLoop c ∧ range c =
      S.band (S.loop i) '' (Icc (0 : ℝ) 1 ×ℂ {s}) ∪
        S.chart (S.leaf i) '' {z | z.im ≤ 1 ∧ uGauge w r (z - (y₀ : ℂ) * I) = 1} := by
  classical
  set e := S.loop i
  obtain ⟨O, hO, hRO, hb, hbi, hbd⟩ := S.band_embedded e
  -- the parameter along the line, from the slot `1` to the slot `2`
  obtain ⟨σ, c, hσc⟩ : ∃ σ c : ℝ,
      (σ = 1 ∧ c = 0 ∧ S.slot e false = 1 ∧ S.slot e true = 2) ∨
        σ = -1 ∧ c = 1 ∧ S.slot e false = 2 ∧ S.slot e true = 1 := by
    rcases S.slot_loop_cases i with h | h
    · exact ⟨1, 0, Or.inl ⟨rfl, rfl, h⟩⟩
    · exact ⟨-1, 1, Or.inr ⟨rfl, rfl, h⟩⟩
  have hσ : σ = 1 ∨ σ = -1 := hσc.imp And.left And.left
  set L : ℝ → ℂ := fun t => ⟨c + σ * t, s⟩ with hL
  have hLs : ContDiff ℝ ∞ L := by
    have : L = fun t => ((c + σ * t : ℝ) : ℂ) + (s : ℂ) * I := funext fun t => by
      apply Complex.ext <;> simp [hL]
    rw [this]
    exact (ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).add
      contDiff_const
  have hLd : ∀ t, HasDerivAt L (σ : ℂ) t := fun t => by
    have : L = fun t => ((c + σ * t : ℝ) : ℂ) + (s : ℂ) * I := funext fun t => by
      apply Complex.ext <;> simp [hL]
    rw [this]
    have h := ((((hasDerivAt_id' t).const_mul σ).const_add c).ofReal_comp).add_const ((s : ℂ) * I)
    rwa [mul_one] at h
  have hLm : ∀ t ∈ Icc (0 : ℝ) 1, L t ∈ bandRect := fun t ht => by
    rw [bandRect, mem_reProdIm]
    refine ⟨?_, hs⟩
    rcases hσc with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · simpa [hL] using ht
    · simp only [hL, mem_Icc]
      constructor <;> linarith [ht.1, ht.2]
  have hends : S.ends e true = S.leaf i ∧ S.ends e false = S.leaf i := ⟨S.ends_loop i, rfl⟩
  have hnear : ∀ (b : Bool) (t₀ : ℝ), t₀ ∈ Icc (0 : ℝ) 1 → (L t₀).re = (if b then 1 else 0) →
      (fun t => S.band e (L t)) =ᶠ[𝓝 t₀] fun t => S.chart (S.leaf i) (arm (S.slot e b) b (L t)) :=
    fun b t₀ ht hb' => by
      have hv : S.ends e b = S.leaf i := by cases b <;> simp [hends]
      have := S.band_eq e b (L t₀) (hLm t₀ ht) hb'
      rw [hv] at this
      exact hLs.continuous.continuousAt.eventually this
  have h0 : (fun t => S.band e (L t)) =ᶠ[𝓝 0] fun t => S.chart (S.leaf i) ⟨w, 1 + t⟩ := by
    rcases hσc with ⟨rfl, rfl, hf, ht⟩ | ⟨rfl, rfl, hf, ht⟩
    · refine (hnear false 0 ⟨le_rfl, zero_le_one⟩ (by simp [hL])).trans
        (Eventually.of_forall fun t => congrArg (S.chart (S.leaf i)) ?_)
      rw [hf]
      apply Complex.ext <;> simp [arm, hL, slotX, slotSign, hws, hf]
      ring
    · refine (hnear true 0 ⟨le_rfl, zero_le_one⟩ (by simp [hL])).trans
        (Eventually.of_forall fun t => congrArg (S.chart (S.leaf i)) ?_)
      rw [ht]
      apply Complex.ext <;> simp [arm, hL, slotX, slotSign, hws, hf]
      ring
  have h1 : (fun t => S.band e (L t)) =ᶠ[𝓝 1] fun t => S.chart (S.leaf i) ⟨-w, 2 - t⟩ := by
    rcases hσc with ⟨rfl, rfl, hf, ht⟩ | ⟨rfl, rfl, hf, ht⟩
    · refine (hnear true 1 ⟨zero_le_one, le_rfl⟩ (by simp [hL])).trans
        (Eventually.of_forall fun t => congrArg (S.chart (S.leaf i)) ?_)
      rw [ht]
      apply Complex.ext <;> simp [arm, hL, slotX, slotSign, hws, hf] <;> ring
    · refine (hnear false 1 ⟨zero_le_one, le_rfl⟩ (by simp [hL])).trans
        (Eventually.of_forall fun t => congrArg (S.chart (S.leaf i)) ?_)
      rw [hf]
      apply Complex.ext <;> simp [arm, hL, slotX, slotSign, hws, hf] <;> ring
  obtain ⟨γ, hγ, hγr⟩ := exists_isLoop_of_arc (B := fun t => S.band e (L t)) hw hr hwr hy hy'
    (S.chart (S.leaf i)) (hO.preimage hLs.continuous) (fun t ht => hRO (hLm t ht))
    (hb.comp hLs.contDiffOn fun t ht => ht)
    (fun t ht t' ht' he => by
      have := congrArg Complex.re (hbi (hRO (hLm t ht)) (hRO (hLm t' ht')) he)
      simp only [hL] at this
      rcases hσ with h | h <;> subst h <;> linarith)
    (fun t ht => by
      have hat := (hb.contDiffAt (hO.mem_nhds (hRO (hLm t ht)))).differentiableAt (by simp)
      have hd : HasDerivAt (fun t => S.band e (L t)) _ t :=
        hat.hasFDerivAt.comp_hasDerivAt t (hLd t)
      rw [hd.deriv]
      intro h0'
      have hne : (σ : ℂ) ≠ 0 := by rcases hσ with h | h <;> subst h <;> norm_num
      have hdet : (fderiv ℝ (S.band e) (L t)).det ≠ 0 := (hbd _ (hRO (hLm t ht))).ne'
      exact hne (((fderiv ℝ (S.band e) (L t)).toContinuousLinearEquivOfDetNeZero hdet).injective
        (by simpa using h0')))
    h0 h1
    (fun t ht hmem => by
      obtain ⟨b, -, hb'⟩ := S.band_inter_square e (S.leaf i) (L t)
        (hLm t (Ioo_subset_Icc_self ht)) hmem
      simp only [hL] at hb'
      rcases hσc with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> cases b <;> simp at hb' <;>
        linarith [ht.1, ht.2])
  refine ⟨γ, hγ, hγr.trans (congrArg (· ∪ _) ?_)⟩
  rw [← image_image (S.band e) L]
  congr 1
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    have := hLm t ht
    rw [bandRect, mem_reProdIm] at this
    exact mem_reProdIm.2 ⟨this.1, rfl⟩
  · intro hz
    rw [mem_reProdIm, mem_singleton_iff] at hz
    rcases hσc with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact ⟨z.re, hz.1, Complex.ext (by simp [hL]) hz.2.symm⟩
    · exact ⟨1 - z.re, ⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩,
        Complex.ext (by simp [hL]) hz.2.symm⟩

/-- **The outer curve of a loop is a smooth loop.** -/
theorem exists_isLoop_outerCurve (i : Fin g) :
    ∃ c, Canon.PlaneCurves.IsLoop c ∧ range c = S.outerCurve i := by
  have h : outerSide (S.slot (S.loop i) false) =
      if S.slot (S.loop i) false = 1 then 5 - 10 * (13 / 20 : ℝ) else 10 * (13 / 20) - 5 := by
    rw [outerSide]
    split_ifs <;> norm_num
  obtain ⟨c, hc, hr⟩ := S.exists_isLoop_band i (w := 13 / 20) (r := 4 / 5) (y₀ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (s := outerSide (S.slot (S.loop i) false))
    (by rw [outerSide]; split_ifs <;> norm_num) h
  exact ⟨c, hc, by rw [hr]; simp [outerCurve, outerArc, outerGauge]⟩

/-- **The inner curve of a loop is a smooth loop.** -/
theorem exists_isLoop_innerCurve (i : Fin g) :
    ∃ c, Canon.PlaneCurves.IsLoop c ∧ range c = S.innerCurve i := by
  have h : -outerSide (S.slot (S.loop i) false) =
      if S.slot (S.loop i) false = 1 then 5 - 10 * (7 / 20 : ℝ) else 10 * (7 / 20) - 5 := by
    rw [outerSide]
    split_ifs <;> norm_num
  obtain ⟨c, hc, hr⟩ := S.exists_isLoop_band i (w := 7 / 20) (r := 1 / 4) (y₀ := 4 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (s := -outerSide (S.slot (S.loop i) false))
    (by rw [outerSide]; split_ifs <;> norm_num) h
  exact ⟨c, hc, hr⟩

end PlanarSpine

end Standardisation
