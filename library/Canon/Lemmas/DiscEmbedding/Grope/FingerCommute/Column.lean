/-
The end of a finger: a translation in a thin column which does not sweep over the finger.
-/
import Canon.Lemmas.DiscEmbedding.TranslationFlow
import Canon.Lemmas.Manifold.DenseComplImage
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The end of a finger

In coordinates `(u, v)` of `ℂ × ℂ` about a point of the plane `v = 0` an arc ends at `(0, 1)`.
After the centre is moved in the plane the vertical segment below the end meets the arc nowhere
else, and the arc does not end tangentially to it.  A translation along `Re v` by
`β W * (1 + ℓ W)`, where `W = (u, Im v)`, with `ℓ` making the arc come from above, then carries
the plane through the end without sweeping over the rest of the arc.

## Main results

* `DiscEmbedding.exists_centre`.
* `DiscEmbedding.eventually_above`.
* `DiscEmbedding.exists_columnFlow`.
-/

open Set Metric Filter Topology Module
open scoped ContDiff Manifold

noncomputable section

namespace DiscEmbedding

/-- The coordinates of a point other than its height. -/
def sidewise : ℂ × ℂ →L[ℝ] ℂ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).prod (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem sidewise_apply (p : ℂ × ℂ) : sidewise p = (p.1, p.2.im) := rfl

/-- A centre near `0` in the plane from which the segment to `(0, 1)` meets an arc nowhere short
of its end and is not tangent to a given vector. -/
theorem exists_centre {O : Set ℝ} (hO : IsOpen O) {γ : ℝ → ℂ × ℂ} (hγ : ContDiffOn ℝ ∞ γ O)
    {d : ℂ × ℂ} (hd : d ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : ℂ, ‖u₀‖ < ε ∧ (∀ t ∈ O, ∀ s ∈ Ico (0 : ℝ) 1, γ t ≠ ((1 - s) • u₀, (s : ℂ))) ∧
      sidewise (d.1 + d.2.re • u₀, d.2) ≠ 0 := by
  set O' := O ∩ {t | (γ t).2.re ≠ 1}
  have hre : ContinuousOn (fun t => (γ t).2.re) O :=
    Complex.continuous_re.comp_continuousOn (continuous_snd.comp_continuousOn hγ.continuousOn)
  have hO' : IsOpen O' := hre.isOpen_inter_preimage hO isOpen_ne
  set f : ℝ → ℂ := fun t => (1 - (γ t).2.re)⁻¹ • (γ t).1
  have hf : ContDiffOn ℝ 1 f O' := by
    have h2 : ContDiffOn ℝ 1 (fun t => (γ t).2.re) O' := (Complex.reCLM.contDiff.comp_contDiffOn
      (contDiff_snd.comp_contDiffOn (hγ.mono inter_subset_left))).of_le (by simp)
    exact ((contDiffOn_const.sub h2).inv fun t ht => sub_ne_zero.2 (Ne.symm ht.2)).smul
      ((contDiff_fst.comp_contDiffOn (hγ.mono inter_subset_left)).of_le (by simp))
  have hdense : Dense (f '' O')ᶜ := Manifold.dense_compl_image_of_contMDiffOn hO'
    (contMDiffOn_iff_contDiffOn.2 hf) (by simp [Complex.finrank_real_complex])
  -- the one centre for which the segment is tangent to `d`
  set bad : ℂ := -(d.2.re⁻¹ • d.1)
  obtain ⟨u₀, ⟨hu₀, hbad⟩, huS⟩ : ((ball (0 : ℂ) ε \ {bad}) ∩ (f '' O')ᶜ).Nonempty :=
    hdense.inter_open_nonempty _ (isOpen_ball.sdiff isClosed_singleton)
      (nonempty_iff_ne_empty.2 fun h => by
        have hsub : ball (0 : ℂ) ε ⊆ {bad} := sdiff_eq_empty.1 h
        have h0 := hsub (mem_ball_self hε)
        have h1 := hsub (show ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
          linarith)
        rw [mem_singleton_iff] at h0 h1
        have := congrArg Complex.re (h1.trans h0.symm)
        simp at this
        linarith)
  refine ⟨u₀, by simpa using hu₀, fun t ht s hs he => huS ⟨t, ⟨ht, ?_⟩, ?_⟩, fun hW => ?_⟩
  · simp only [mem_ofPred_eq, he]
    simpa using hs.2.ne
  · simp only [f, he, Complex.ofReal_re, smul_smul]
    rw [inv_mul_cancel₀ (by linarith [hs.2]), one_smul]
  · simp only [sidewise_apply, Prod.mk_eq_zero] at hW
    by_cases hc : d.2.re = 0
    · rw [hc, zero_smul, add_zero] at hW
      exact hd (Prod.ext hW.1 (Complex.ext hc hW.2))
    · refine hbad (mem_singleton_iff.2 ?_)
      simp only [bad]
      rw [eq_neg_of_add_eq_zero_left hW.1, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hc,
        one_smul]

/-- For an arc ending at `(0, 1)` not tangentially to the segment below, a functional of the other
coordinates for which the arc comes from above, transversally. -/
theorem eventually_above {γ : ℝ → ℂ × ℂ} {d : ℂ × ℂ} (h : HasDerivAt γ d 1) (h1 : γ 1 = (0, 1))
    (hd : sidewise d ≠ 0) : ∃ ℓ : ℂ × ℝ →L[ℝ] ℝ, ℓ (sidewise d) ≠ d.2.re ∧
      ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 + ℓ (sidewise (γ t)) < (γ t).2.re := by
  obtain ⟨g, hg⟩ := exists_dual_vector'' ℝ (sidewise d)
  have hn : ‖sidewise d‖ ≠ 0 := norm_ne_zero_iff.2 hd
  let ℓ : ℂ × ℝ →L[ℝ] ℝ := ((d.2.re + 1) / ‖sidewise d‖) • g
  have hℓd : ℓ (sidewise d) = d.2.re + 1 := by
    simp only [ℓ, smul_apply, hg.2, RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul]
    field_simp
  refine ⟨ℓ, by rw [hℓd]; linarith, ?_⟩
  set f : ℝ → ℝ := fun t => (γ t).2.re - 1 - ℓ (sidewise (γ t))
  have hf : HasDerivAt f (-1) 1 := by
    have h2 := ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt 1
      h).sub_const 1 |>.sub ((ℓ.comp sidewise).hasFDerivAt.comp_hasDerivAt 1 h)
    refine h2.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Complex.reCLM_apply,
      hℓd]
    ring
  have h0 : f 1 = 0 := by simp [f, h1, sidewise_apply, show ((0 : ℂ), (0 : ℝ)) = 0 from rfl]
  have hs := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono (1 : ℝ) (fun t (ht : t < 1) => ht.ne))
  filter_upwards [hs.eventually (gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)),
    self_mem_nhdsWithin] with t ht ht1
  rw [slope_def_field, h0, sub_zero, div_neg_iff] at ht
  rcases ht with ⟨hp, -⟩ | ⟨-, hp⟩
  · simp only [f] at hp
    linarith
  · exact absurd hp (not_lt.2 (sub_nonpos.2 (le_of_lt ht1)))

/-- **The column.**  A flow in the ball of radius `3` which moves the plane vertically, carries
its origin to `(0, 1)`, never sweeps it over the rest of a closed set which meets the segment
below only there and comes from above, and near that point is run backwards above the plane. -/
theorem exists_columnFlow {Γ : Set (ℂ × ℂ)} (hΓ : IsClosed Γ) (hplane : ∀ q ∈ Γ, q.2 ≠ 0)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, ((0 : ℂ), (s : ℂ)) ∈ Γ → s = 1) {ℓ : ℂ × ℝ →L[ℝ] ℝ}
    (habove : ∀ᶠ q in 𝓝[Γ] ((0 : ℂ), (1 : ℂ)),
      q ≠ ((0 : ℂ), (1 : ℂ)) → 1 + ℓ (sidewise q) < q.2.re) :
    ∃ (C : Set (ℂ × ℂ)) (Θ : ℝ → ℂ × ℂ → ℂ × ℂ), IsCompact C ∧ C ⊆ ball 0 3 ∧
      ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧ (∀ t, ∀ x ∉ C, Θ t x = x) ∧
      (∀ᶠ u in 𝓝 (0 : ℂ), Θ 1 (u, 0) = (u, ((1 + ℓ (u, 0) : ℝ) : ℂ))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℂ, ∀ q ∈ Γ, q ≠ ((0 : ℂ), (1 : ℂ)) → Θ t (u, 0) ≠ q) ∧
      ∀ᶠ q in 𝓝[Γ] ((0 : ℂ), (1 : ℂ)), q ≠ ((0 : ℂ), (1 : ℂ)) →
        ∀ t ∈ Icc (0 : ℝ) 1, 0 < (Θ (-t) q).2.re := by
  obtain ⟨O, hOsub, hO, hO1⟩ :=
    _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 habove)
  -- the points of `Γ` which could be swept
  set F : Set (ℂ × ℂ) := {q | q ∈ Γ ∧ q ∉ O ∧ ‖sidewise q‖ ≤ 1 ∧ 0 ≤ q.2.re ∧
    q.2.re ≤ 1 + ℓ (sidewise q)}
  have hFc : IsClosed F := by
    have hre : Continuous fun q : ℂ × ℂ => q.2.re := by fun_prop
    exact hΓ.inter (hO.isClosed_compl.inter ((isClosed_le sidewise.continuous.norm
      continuous_const).inter ((isClosed_le continuous_const hre).inter
        (isClosed_le hre (continuous_const.add (ℓ.continuous.comp sidewise.continuous))))))
  have hF : IsCompact F := by
    refine (isCompact_closedBall (0 : ℂ × ℂ) (2 + ‖ℓ‖)).of_isClosed_subset hFc ?_
    rintro q ⟨-, -, hW, h0, h1⟩
    have hu : ‖q.1‖ ≤ 1 := (norm_fst_le (sidewise q)).trans hW
    have him : |q.2.im| ≤ 1 := (Real.norm_eq_abs _).symm.le.trans
      ((norm_snd_le (sidewise q)).trans hW)
    have hℓ : |ℓ (sidewise q)| ≤ ‖ℓ‖ := by
      rw [← Real.norm_eq_abs]
      exact ℓ.le_of_opNorm_le_of_le le_rfl hW |>.trans_eq (mul_one _)
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le (by linarith [norm_nonneg ℓ]) ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
    rw [abs_of_nonneg h0]
    linarith [le_abs_self (ℓ (sidewise q))]
  have hF0 : ∀ q ∈ F, 0 < ‖sidewise q‖ := by
    rintro q ⟨hq, hqO, -, h0, h1⟩
    refine norm_pos_iff.2 fun hW => hqO ?_
    simp only [hW, map_zero, add_zero] at h1
    simp only [sidewise_apply, Prod.mk_eq_zero] at hW
    have hqe : q = ((0 : ℂ), (q.2.re : ℂ)) := Prod.ext hW.1 (Complex.ext rfl hW.2)
    have h := hseg _ ⟨h0, h1⟩ (hqe ▸ hq)
    rw [hqe, h, Complex.ofReal_one]
    exact hO1
  obtain ⟨ρ₀, hρ₀, hρF⟩ : ∃ ρ > 0, ∀ q ∈ F, ρ < ‖sidewise q‖ := by
    rcases F.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨q₀, hq₀, hmin⟩ := hF.exists_isMinOn h (sidewise.continuous.norm).continuousOn
    exact ⟨‖sidewise q₀‖ / 2, half_pos (hF0 q₀ hq₀), fun q hq => by
      linarith [isMinOn_iff.1 hmin q hq, hF0 q₀ hq₀]⟩
  set ρ := min (ρ₀ / 2) (1 / (4 * (‖ℓ‖ + 1)))
  have hρ : 0 < ρ := lt_min (half_pos hρ₀) (by positivity)
  have hρℓ : ρ * (‖ℓ‖ + 1) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  have hρ4 : ρ ≤ 1 / 4 := le_trans (le_mul_of_one_le_right hρ.le
    (by linarith [norm_nonneg ℓ])) hρℓ
  have hℓW : ∀ W : ℂ × ℝ, ‖W‖ ≤ ρ → |ℓ W| ≤ 1 / 4 := fun W hW => by
    rw [← Real.norm_eq_abs]
    refine (ℓ.le_of_opNorm_le_of_le le_rfl hW).trans (le_trans ?_ hρℓ)
    nlinarith [norm_nonneg ℓ]
  let β : ContDiffBump (0 : ℂ × ℝ) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  set w : ℂ × ℂ → ℂ × ℂ := fun p =>
    ((0 : ℂ), ((β (sidewise p) * (1 + ℓ (sidewise p)) : ℝ) : ℂ)) with hw
  have hws : ContDiff ℝ ∞ w := contDiff_const.prodMk (Complex.ofRealCLM.contDiff.comp
    ((β.contDiff.comp sidewise.contDiff).mul
      (contDiff_const.add (ℓ.contDiff.comp sidewise.contDiff))))
  set P : Set (ℂ × ℂ) := {p | ‖sidewise p‖ ≤ ρ ∧ |p.2.re| ≤ 1}
  have hPb : ∀ p ∈ P, ‖p.1‖ ≤ ρ ∧ |p.2.im| ≤ ρ := fun p hp =>
    ⟨(norm_fst_le (sidewise p)).trans hp.1,
      (Real.norm_eq_abs _).symm.le.trans ((norm_snd_le (sidewise p)).trans hp.1)⟩
  have hP : IsCompact P := by
    refine (isCompact_closedBall (0 : ℂ × ℂ) 2).of_isClosed_subset
      ((isClosed_le sidewise.continuous.norm continuous_const).inter
        (isClosed_le (continuous_abs.comp (Complex.continuous_re.comp continuous_snd))
          continuous_const)) fun p hp => ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (by linarith [(hPb p hp).1]) ((Complex.norm_le_abs_re_add_abs_im _).trans
      (by linarith [(hPb p hp).2, hp.2]))
  have hwW : ∀ (p : ℂ × ℂ) (r : ℝ), sidewise (p + r • w p) = sidewise p := fun p r => by
    simp [hw, sidewise_apply]
  have hwre : ∀ (p : ℂ × ℂ) (r : ℝ),
      (p + r • w p).2.re = p.2.re + r * (β (sidewise p) * (1 + ℓ (sidewise p))) := fun p r => by
    simp [hw]
  obtain ⟨C, Θ, hC, hCU, hΘ, h0, hadd, hfix, hmove, hzero⟩ := exists_translationFlow hws hP
    (U := ball 0 3) isOpen_ball (fun p hp r hr => by
      rw [mem_ball_zero_iff, Prod.norm_def]
      have h1 := abs_le.1 (hℓW _ hp.1)
      have h2 : 0 ≤ r * (β (sidewise p) * (1 + ℓ (sidewise p))) :=
        mul_nonneg hr.1 (mul_nonneg β.nonneg (by linarith))
      have h3 : r * (β (sidewise p) * (1 + ℓ (sidewise p))) ≤ 5 / 4 := by
        refine (mul_le_of_le_one_left (mul_nonneg β.nonneg (by linarith)) hr.2).trans ?_
        exact (mul_le_of_le_one_left (by linarith) β.le_one).trans (by linarith)
      have hp2 := abs_le.1 hp.2
      refine max_lt (by simpa [hw] using lt_of_le_of_lt (hPb p hp).1 (by linarith))
        ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_)
      rw [hwre p r, show (p + r • w p).2.im = p.2.im by simp [hw]]
      have : |p.2.re + r * (β (sidewise p) * (1 + ℓ (sidewise p)))| ≤ 9 / 4 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      linarith [(hPb p hp).2])
    fun p _ r _ => by simp only [hw]; rw [show sidewise _ = sidewise p from hwW p r]
  have hβ0 : ∀ W : ℂ × ℝ, ρ ≤ ‖W‖ → β W = 0 := fun W hW =>
    β.zero_of_le_dist (by rwa [dist_zero_right])
  refine ⟨C, Θ, hC, hCU, hΘ, h0, hadd, hfix, ?_, fun t ht u q hq hne he => ?_, ?_⟩
  · filter_upwards [closedBall_mem_nhds (0 : ℂ) (half_pos hρ)] with u hu
    rw [mem_closedBall_zero_iff] at hu
    have hW : ‖sidewise (u, 0)‖ ≤ ρ / 2 := by
      simpa [sidewise_apply, Prod.norm_def] using hu
    have h1 : β (sidewise (u, 0)) = 1 := β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hW)
    rw [hmove _ ⟨hW.trans (half_le_self hρ.le), by simp⟩ 1 (right_mem_Icc.2 zero_le_one)]
    simp [hw, h1]
    rfl
  · by_cases hw0 : w (u, 0) = 0
    · rw [hzero t _ hw0] at he
      exact hplane q hq (he ▸ rfl)
    have hWρ : ‖sidewise (u, 0)‖ < ρ := by
      by_contra! hc
      exact hw0 (by simp only [hw, hβ0 _ hc, zero_mul, Complex.ofReal_zero, Prod.mk_zero_zero])
    rw [hmove _ ⟨hWρ.le, by simp⟩ t ht] at he
    have hqW : sidewise q = sidewise (u, 0) := by rw [← he, hwW]
    have hℓb := abs_le.1 (hℓW _ hWρ.le)
    have hre := hwre (u, 0) t
    rw [he] at hre
    simp only [Complex.zero_re, zero_add] at hre
    have hq0 : 0 ≤ q.2.re := by
      rw [hre]; exact mul_nonneg ht.1 (mul_nonneg β.nonneg (by linarith))
    have hq1 : q.2.re ≤ 1 + ℓ (sidewise q) := by
      rw [hre, hqW]
      exact (mul_le_of_le_one_left (mul_nonneg β.nonneg (by linarith)) ht.2).trans
        (mul_le_of_le_one_left (by linarith) β.le_one)
    by_cases hqO : q ∈ O
    · linarith [hOsub q hqO hq hne]
    · have := hρF q ⟨hq, hqO, by rw [hqW]; linarith, hq0, hq1⟩
      rw [hqW] at this
      linarith [min_le_left (ρ₀ / 2) (1 / (4 * (‖ℓ‖ + 1)))]
  · have hre : Continuous fun q : ℂ × ℂ => q.2.re := by fun_prop
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [hO.mem_nhds hO1,
      (isOpen_lt sidewise.continuous.norm continuous_const).mem_nhds
        (x := ((0 : ℂ), (1 : ℂ))) (show ‖sidewise ((0 : ℂ), (1 : ℂ))‖ < ρ / 2 by
          simpa [sidewise_apply, Prod.norm_def] using half_pos hρ),
      (isOpen_lt hre continuous_const).mem_nhds (x := ((0 : ℂ), (1 : ℂ)))
        (show (((0 : ℂ), (1 : ℂ)) : ℂ × ℂ).2.re < 3 / 2 by norm_num)] with q hqO hqW hq2 hq hne t ht
    have hℓb := abs_le.1 (hℓW _ (hqW.le.trans (half_le_self hρ.le)))
    have hβ : β (sidewise q) = 1 := β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hqW.le)
    have habv := hOsub q hqO hq hne
    set q' : ℂ × ℂ := q - w q
    have hq'W : sidewise q' = sidewise q := by simp [q', hw, sidewise_apply]
    have hwq : w q' = w q := by simp [hw, hq'W]
    have hqre : q'.2.re = q.2.re - (1 + ℓ (sidewise q)) := by simp [q', hw, hβ]
    have hq'P : q' ∈ P :=
      ⟨by rw [hq'W]; linarith, abs_le.2 ⟨by rw [hqre]; linarith, by
        rw [hqre]; linarith⟩⟩
    have h1 : Θ 1 q' = q := by
      rw [hmove q' hq'P 1 (right_mem_Icc.2 zero_le_one), one_smul, hwq, sub_add_cancel]
    rw [← h1, ← hadd, show -t + 1 = 1 - t by ring,
      hmove q' hq'P (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, hwre, hqre, hq'W, hβ,
      one_mul]
    nlinarith [ht.2]

end DiscEmbedding
