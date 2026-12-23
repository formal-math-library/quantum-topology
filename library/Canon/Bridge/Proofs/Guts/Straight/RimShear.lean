/-
Motions of the plane that turn finitely many moving points of the circle back.
-/
import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.Small
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Canon.Lemmas.KhovanovRozansky.IsotopyCalculus
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Shearing along the rim

In the punctured plane, read as a cylinder by the direction and the logarithm of the norm, finitely
many disjoint curves that cross every level near zero once are turned into rays by a motion with
compact support near that level, away from finitely many given directions. A motion with compact
support has a motion undoing it stage by stage.

## Main results

* `SkeinStructure.Guts.exists_homeomorph_undoing`: the motion undoing a motion.
* `SkeinStructure.Guts.exists_motion_shear`: the shear.
-/

open Set Filter Topology Metric Function
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- A motion of the plane is undone stage by stage by homeomorphisms, the identity outside a
compact subset of its domain. -/
theorem exists_homeomorph_undoing {V : Set ℂ} {τ : I → ℂ → ℂ} (hτ : Canon.IsPlaneMotion V τ) :
    ∃ k : I → ℂ ≃ₜ ℂ, Continuous (fun p : I × ℂ => k p.1 p.2) ∧ k 0 = Homeomorph.refl ℂ ∧
      (∀ t u, k t (τ t u) = u) ∧ ∃ C ⊆ V, IsCompact C ∧ ∀ t, ∀ u ∉ C, k t u = u := by
  obtain ⟨S, hS, hSV, hSe⟩ := hτ.exists_support
  have hc : ∀ t, Continuous (τ t) := fun t =>
    hτ.continuous.comp (continuous_const.prodMk continuous_id)
  have hcl : ∀ t, IsClosedMap (τ t) := fun t => by
    refine IsProperMap.isClosedMap (isProperMap_iff_tendsto_cocompact.2 ⟨hc t, ?_⟩)
    refine tendsto_id.congr' (mem_of_superset hS.compl_mem_cocompact fun u hu => ?_)
    exact (hSe t u hu).symm
  let e : I → ℂ ≃ₜ ℂ := fun t =>
    (Equiv.ofBijective _ (hτ.bijective t)).toHomeomorphOfContinuousClosed (hc t) (hcl t)
  have he : ∀ t u, e t u = τ t u := fun t u => rfl
  obtain ⟨R, hR⟩ := hS.isBounded.subset_ball 0
  have hinv : Continuous fun p : I × ℂ => (e p.1).symm p.2 :=
    KhovanovRozansky.IsotopyCalculus.continuous_symm_of_fixes e hτ.continuous (U := ball 0 R)
      (B := closedBall 0 R) isOpen_ball (isCompact_closedBall 0 R) ball_subset_closedBall
      fun t q hq => hSe t q fun h => hq (hR h)
  refine ⟨fun t => (e t).symm, hinv, Homeomorph.ext fun u => ?_,
    fun t u => (e t).symm_apply_apply u, S, hSV, hS, fun t u hu => ?_⟩
  · exact (e 0).injective (by rw [(e 0).apply_symm_apply, Homeomorph.refl_apply, he, hτ.zero]; rfl)
  · exact (e t).injective (by rw [(e t).apply_symm_apply, he, hSe t u hu])

/-- A turn of the directions near `p` by an amount depending on the level. -/
private theorem exists_motion_twist {p : ℂ} (hp : ‖p‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) {A : ℝ → ℝ}
    (hA : Continuous A) (hAρ : ∀ t, |A t| ≤ ρ / 2) {δ : ℝ} (hAδ : ∀ t, δ < |t| → A t = 0) :
    ∃ ν, Canon.IsPlaneMotion {u | u ≠ 0 ∧ |Real.log ‖u‖| ≤ δ ∧ ‖u / (‖u‖ : ℂ) - p‖ ≤ ρ} ν ∧
      (∀ t : ℝ, ν 1 (p * Real.exp t) = p * Complex.exp (A t * Complex.I) * Real.exp t) ∧
      (∀ s u, ‖ν s u‖ = ‖u‖) ∧
      ∀ (s : I) (u : ℂ), ρ ≤ ‖u / (‖u‖ : ℂ) - p‖ → ν s u = u := by
  set μ : ℂ → ℝ := fun w => max 0 (1 - ‖w - p‖ / ρ) with hμd
  have hμc : Continuous μ := by fun_prop
  have hμ0 : ∀ w, ρ ≤ ‖w - p‖ → μ w = 0 := fun w hw =>
    max_eq_left (sub_nonpos.2 ((one_le_div hρ).2 hw))
  have hμ1 : ∀ w, |μ w| ≤ 1 := fun w => abs_le.2
    ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (le_max_left _ _),
      max_le zero_le_one (sub_le_self _ (by positivity))⟩
  have hμL : ∀ v w, |μ v - μ w| ≤ ‖v - w‖ / ρ := fun v w => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
    rw [sub_sub_sub_cancel_left, div_sub_div_same, abs_div, abs_of_pos hρ]
    refine div_le_div_of_nonneg_right ?_ hρ.le
    rw [norm_sub_rev v w]
    exact (abs_norm_sub_norm_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right])
  set a : I → ℂ → ℝ := fun s u => (s : ℝ) * A (Real.log ‖u‖) * μ (u / (‖u‖ : ℂ)) with had
  have haρ : ∀ s u, |a s u| ≤ ρ / 2 := fun s u => by
    rw [had, abs_mul, abs_mul, abs_of_nonneg s.2.1]
    calc (s : ℝ) * |A _| * |μ _| ≤ 1 * (ρ / 2) * 1 := by
          gcongr
          exacts [s.2.2, hAρ _, hμ1 _]
      _ = ρ / 2 := by ring
  set ν : I → ℂ → ℂ := fun s u => u * Complex.exp (a s u * Complex.I) with hνd
  have hnorm : ∀ s u, ‖ν s u‖ = ‖u‖ := fun s u => by
    rw [hνd, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hfix : ∀ s u, a s u = 0 → ν s u = u := fun s u h => by simp [hνd, h]
  have hdir : ∀ u : ℂ, ∀ θ : ℝ, (u * Complex.exp (θ * Complex.I)) /
      (‖u * Complex.exp (θ * Complex.I)‖ : ℂ) = u / (‖u‖ : ℂ) * Complex.exp (θ * Complex.I) :=
    fun u θ => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_div_right_comm]
  refine ⟨ν, ⟨?_, fun s => ⟨fun u v huv => ?_, fun v => ?_⟩, fun u => hfix 0 u (by simp [had]),
    ?_⟩, fun t => ?_, hnorm, fun s u hu => hfix s u (by simp [had, hμ0 _ hu])⟩
  · refine continuous_iff_continuousAt.2 fun ⟨s, u⟩ => ?_
    rcases eq_or_ne u 0 with rfl | hu
    · rw [ContinuousAt, show ν s 0 = 0 by simp [hνd]]
      exact squeeze_zero_norm (fun q => (hnorm q.1 q.2).le)
        (continuous_snd.norm.tendsto' (s, (0 : ℂ)) 0 norm_zero)
    · have hn : ContinuousAt (fun q : I × ℂ => ‖q.2‖) (s, u) := continuous_snd.norm.continuousAt
      have h1 : ContinuousAt (fun q : I × ℂ => A (Real.log ‖q.2‖)) (s, u) :=
        hA.continuousAt.comp (hn.log (norm_ne_zero_iff.2 hu))
      have h2 : ContinuousAt (fun q : I × ℂ => μ (q.2 / (‖q.2‖ : ℂ))) (s, u) :=
        hμc.continuousAt.comp (continuous_snd.continuousAt.div
          (Complex.continuous_ofReal.continuousAt.comp hn) (by simpa using hu))
      have h3 : ContinuousAt (fun q : I × ℂ => a q.1 q.2) (s, u) :=
        (((continuous_subtype_val.comp continuous_fst).continuousAt.mul h1).mul h2)
      exact continuous_snd.continuousAt.mul (Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp h3).mul continuousAt_const))
  · have hn : ‖u‖ = ‖v‖ := by rw [← hnorm s u, huv, hnorm]
    rcases eq_or_ne u 0 with rfl | hu
    · exact (norm_eq_zero.1 (by rw [← hn, norm_zero])).symm
    set δ₁ : ℝ := a s u - a s v
    have hv : v = u * Complex.exp (δ₁ * Complex.I) := by
      simp only [δ₁, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      rw [mul_div_assoc', eq_div_iff (Complex.exp_ne_zero _)]
      exact huv.symm
    have hb : |δ₁| ≤ |δ₁| / 2 := by
      have h1 : δ₁ = (s : ℝ) * A (Real.log ‖u‖) *
          (μ (u / (‖u‖ : ℂ)) - μ (v / (‖v‖ : ℂ))) := by
        simp only [δ₁, had, ← hn, mul_sub]
      have h2 : ‖u / (‖u‖ : ℂ) - v / (‖v‖ : ℂ)‖ ≤ |δ₁| := by
        rw [← hn, ← sub_div, norm_div, Complex.norm_real, norm_norm, hv, norm_sub_rev,
          show u * Complex.exp (δ₁ * Complex.I) - u = u * (Complex.exp (Complex.I * δ₁) - 1) by
            ring_nf,
          norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hu)]
        exact Real.norm_exp_I_mul_ofReal_sub_one_le
      calc |δ₁| = |(s : ℝ)| * |A (Real.log ‖u‖)| * |μ (u / (‖u‖ : ℂ)) - μ (v / (‖v‖ : ℂ))| := by
            rw [h1, abs_mul, abs_mul]
        _ ≤ 1 * (ρ / 2) * (|δ₁| / ρ) := by
            gcongr
            · rw [abs_of_nonneg s.2.1]
              exact s.2.2
            · exact hAρ _
            · exact (hμL _ _).trans (div_le_div_of_nonneg_right h2 hρ.le)
        _ = |δ₁| / 2 := by field_simp
    rw [hv, abs_nonpos_iff.1 (by linarith : |δ₁| ≤ 0)]
    simp
  · set f : ℝ → ℝ := fun θ =>
      θ + (s : ℝ) * A (Real.log ‖v‖) * μ (v / (‖v‖ : ℂ) * Complex.exp (θ * Complex.I))
    have hf : Continuous f := by fun_prop
    have hbd : ∀ θ, |f θ - θ| ≤ ρ / 2 := fun θ => by
      have := haρ s (v * Complex.exp (θ * Complex.I))
      simp only [had] at this
      rw [hdir, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at this
      simpa [f] using this
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc (by linarith : -ρ ≤ ρ) hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f (-ρ)) (f ρ) from
        ⟨by linarith [abs_le.1 (hbd (-ρ))], by linarith [abs_le.1 (hbd ρ)]⟩)
    refine ⟨v * Complex.exp (θ * Complex.I), ?_⟩
    show v * _ * Complex.exp (a s _ * Complex.I) = v
    have : a s (v * Complex.exp (θ * Complex.I)) = -θ := by
      simp only [had]
      rw [hdir, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      simp only [f] at hθ
      linarith
    rw [this, mul_assoc, ← Complex.exp_add]
    simp
  · refine ⟨(fun q : ℝ × ℂ => (q.1 : ℂ) * q.2) '' (Icc (Real.exp (-δ)) (Real.exp δ) ×ˢ
      (sphere 0 1 ∩ closedBall p ρ)), (isCompact_Icc.prod ((isCompact_sphere 0 1).inter_right
        isClosed_closedBall)).image (by fun_prop), ?_, fun s u hu => ?_⟩
    · rintro _ ⟨⟨r, w⟩, ⟨hr, hw, hwp⟩, rfl⟩
      have hr0 : 0 < r := (Real.exp_pos _).trans_le hr.1
      have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      have hn : ‖(r : ℂ) * w‖ = r := by simp [hw1, hr0.le]
      refine ⟨norm_ne_zero_iff.1 (hn.symm ▸ hr0.ne'), ?_, ?_⟩
      · rw [hn]
        exact abs_le.2 ⟨(Real.le_log_iff_exp_le hr0).2 hr.1, (Real.log_le_iff_le_exp hr0).2 hr.2⟩
      · rw [hn, mul_div_cancel_left₀ _ (by exact_mod_cast hr0.ne'), ← dist_eq_norm]
        exact hwp
    · rcases eq_or_ne u 0 with rfl | hu0
      · simp [hνd]
      refine hfix s u ?_
      by_contra h
      simp only [had, mul_eq_zero, not_or] at h
      have h1 : |Real.log ‖u‖| ≤ δ := le_of_not_gt fun h' => h.1.2 (hAδ _ h')
      have h2 : ‖u / (‖u‖ : ℂ) - p‖ ≤ ρ := le_of_not_ge fun h' => h.2 (hμ0 _ h')
      have hn0 : 0 < ‖u‖ := norm_pos_iff.2 hu0
      refine hu ⟨(‖u‖, u / (‖u‖ : ℂ)), ⟨⟨?_, ?_⟩, mem_sphere_zero_iff_norm.2 ?_, ?_⟩, ?_⟩
      · exact (Real.le_log_iff_exp_le hn0).1 (abs_le.1 h1).1
      · exact (Real.log_le_iff_le_exp hn0).1 (abs_le.1 h1).2
      · rw [norm_div, Complex.norm_real, norm_norm, div_self hn0.ne']
      · rw [mem_closedBall, dist_eq_norm]
        exact h2
      · exact mul_div_cancel₀ _ (by exact_mod_cast hn0.ne')
  · have hn : ‖p * (Real.exp t : ℂ)‖ = Real.exp t := by simp [hp]
    have : a 1 (p * (Real.exp t : ℂ)) = A t := by
      simp only [had, hn, Real.log_exp,
        mul_div_cancel_right₀ p (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne')]
      simp [hμd]
    show p * (Real.exp t : ℂ) * Complex.exp (a 1 _ * Complex.I) = _
    rw [this]
    ring

/-- **The shear.** Finitely many disjoint curves over the levels near zero are turned into rays
by a motion near that level off the given directions. -/
theorem exists_motion_shear {S : Finset ℂ} {φ : ℂ → ℝ → ℂ}
    (hφ : ∀ p ∈ S, φ p 0 = p ∧ ∀ᶠ t in 𝓝 0, ContinuousAt (φ p) t ∧ ‖φ p t‖ = 1)
    {E : Set ℂ} (hE : E.Finite) (hSE : ∀ p ∈ S, p ∉ E) {d : ℝ} (hd : 0 < d) :
    ∃ τ, Canon.IsPlaneMotion {u | u ≠ 0 ∧ u / (‖u‖ : ℂ) ∉ E ∧ |Real.log ‖u‖| < d} τ ∧
      (∀ u, ‖τ 1 u‖ = ‖u‖) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ S, τ 1 (p * Real.exp t) = φ p t * Real.exp t := by
  classical
  have hunit : ∀ p ∈ S, ‖p‖ = 1 := fun p hp => by
    simpa [(hφ p hp).1] using (hφ p hp).2.self_of_nhds.2
  obtain ⟨ρ, hρ, hsep⟩ : ∃ ρ > 0, ∀ p ∈ S, ∀ q ∈ (↑S ∪ E : Set ℂ), q ≠ p → ρ < ‖q - p‖ := by
    have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p ∈ S, ∀ q ∈ (↑S ∪ E : Set ℂ), q ≠ p → ρ < ‖q - p‖ := by
      refine S.eventually_all.2 fun p _ =>
        ((S.finite_toSet.union hE).eventually_all).2 fun q _ => ?_
      by_cases hq : q = p
      · exact Eventually.of_forall fun _ h => absurd hq h
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 hq)))]
          with ρ hρ _ using hρ
    obtain ⟨ρ, h, hρ⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ρ, hρ, h⟩
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ S, ContinuousAt (fun t => (φ p t / p).arg) t ∧
      |(φ p t / p).arg| ≤ ρ / 2 ∧ ‖φ p t‖ = 1 ∧ ∀ q ∈ S, q ≠ p → ρ < ‖φ p t - q‖ := by
    refine S.eventually_all.2 fun p hp => ?_
    have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hunit p hp]; exact one_ne_zero)
    have hc0 : ContinuousAt (φ p) 0 := (hφ p hp).2.self_of_nhds.1
    have hd0 : Tendsto (fun t => φ p t / p) (𝓝 0) (𝓝 1) := by
      have := (hc0.div_const p).tendsto
      rwa [(hφ p hp).1, div_self hp0] at this
    have ha : Tendsto (fun t => (φ p t / p).arg) (𝓝 0) (𝓝 0) := by
      have := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hd0
      rwa [Complex.arg_one] at this
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q ∈ S, q ≠ p → ρ < ‖φ p t - q‖ := by
      refine S.eventually_all.2 fun q hq => ?_
      by_cases hne : q = p
      · exact Eventually.of_forall fun _ h => absurd hne h
      · have h : ρ < ‖φ p 0 - q‖ := by
          rw [(hφ p hp).1, norm_sub_rev]
          exact hsep p hp q (.inl hq) hne
        filter_upwards [(hc0.sub continuousAt_const).norm.eventually (eventually_gt_nhds h)]
          with t ht _ using ht
    filter_upwards [(hφ p hp).2, hd0 (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane),
      ha (closedBall_mem_nhds 0 (half_pos hρ)), hnear] with t ht hsl hab hfar
    exact ⟨ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hsl)
      (ht.1.div_const p), by simpa using hab, ht.2, hfar⟩
  obtain ⟨δ, hδ, hδS⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨ε, hε, hεd, hεδ⟩ : ∃ ε > 0, 2 * ε < d ∧ 2 * ε < δ :=
    ⟨min d δ / 4, by positivity, by linarith [min_le_left d δ, lt_min hd hδ],
      by linarith [min_le_right d δ, lt_min hd hδ]⟩
  set A : ℂ → ℝ → ℝ := fun p t =>
    (φ p (max (-ε) (min ε t)) / p).arg * max 0 (min 1 (2 - |t| / ε)) with hAd
  have hclamp : ∀ t, dist (max (-ε) (min ε t)) 0 < δ := fun t => by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) (min_lt_of_left_lt (by linarith))⟩
  suffices h : ∀ S' ⊆ S, ∃ τ,
      Canon.IsPlaneMotion {u | u ≠ 0 ∧ u / (‖u‖ : ℂ) ∉ E ∧ |Real.log ‖u‖| < d} τ ∧
      (∀ p ∈ S', ∀ t : ℝ, |t| ≤ ε → τ 1 (p * Real.exp t) = φ p t * Real.exp t) ∧
      (∀ u, ‖τ 1 u‖ = ‖u‖) ∧ ∀ u : ℂ, (∀ p ∈ S', ρ ≤ ‖u / (‖u‖ : ℂ) - p‖) → τ 1 u = u by
    obtain ⟨τ, hτ, hτp, hτn, -⟩ := h S subset_rfl
    refine ⟨τ, hτ, hτn, ?_⟩
    filter_upwards [closedBall_mem_nhds (0 : ℝ) hε] with t ht p hp
    exact hτp p hp t (by simpa using ht)
  intro S'
  induction S' using Finset.induction_on with
  | empty => exact fun _ => ⟨_, .id _, by simp, fun _ => rfl, fun _ _ => rfl⟩
  | insert p S' hpS' ih =>
    intro hsub
    rw [Finset.insert_subset_iff] at hsub
    obtain ⟨τ, hτ, hτp, hτn, hτf⟩ := ih hsub.2
    have hp := hsub.1
    have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hunit p hp]; exact one_ne_zero)
    have hAc : Continuous (A p) := by
      refine Continuous.mul (continuous_iff_continuousAt.2 fun t => ?_) (by fun_prop)
      exact ContinuousAt.comp (g := fun t => (φ p t / p).arg) ((hδS (hclamp t) p hp).1)
        (by fun_prop)
    have hχ : ∀ t : ℝ, |max 0 (min 1 (2 - |t| / ε))| ≤ 1 := fun t => by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
    obtain ⟨ν, hν, hνp, hνn, hνf⟩ := exists_motion_twist (hunit p hp) hρ hAc (fun t => by
        rw [hAd, abs_mul]
        exact (mul_le_mul (hδS (hclamp t) p hp).2.1 (hχ t) (abs_nonneg _) (by positivity)).trans_eq
          (mul_one _))
      (δ := 2 * ε) fun t ht => by
        simp only [hAd]
        rw [max_eq_left (b := min 1 (2 - |t| / ε)) (min_le_of_right_le ?_), mul_zero]
        rw [sub_nonpos, le_div_iff₀ hε]
        exact ht.le
    refine ⟨fun s u => τ s (ν s u), hτ.comp (hν.mono ?_), fun q hq t ht => ?_,
      fun u => (hτn _).trans (hνn 1 u), fun u hu => ?_⟩
    · rintro u ⟨hu, hul, hud⟩
      refine ⟨hu, fun hE' => ?_, hul.trans_lt hεd⟩
      exact (hsep p hp _ (.inr hE') fun h => hSE p hp (h ▸ hE')).not_ge hud
    · dsimp only
      have hdir : ∀ w : ℂ, ‖w‖ = 1 →
          w * (Real.exp t : ℂ) / (‖w * (Real.exp t : ℂ)‖ : ℂ) = w := fun w hw => by
        rw [norm_mul, hw, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le,
          mul_div_cancel_right₀ w (by exact_mod_cast (Real.exp_pos t).ne')]
      rcases Finset.mem_insert.1 hq with rfl | hq
      · have ht2 : max (-ε) (min ε t) = t := by
          rw [min_eq_right (abs_le.1 ht).2, max_eq_right (abs_le.1 ht).1]
        have hA1 : A q t = (φ q t / q).arg := by
          simp only [hAd, ht2]
          rw [min_eq_left, max_eq_right zero_le_one, mul_one]
          have : |t| / ε ≤ 1 := (div_le_one hε).2 ht
          linarith
        obtain ⟨-, -, h1, hfar⟩ := hδS (ht2 ▸ hclamp t) q hp
        have hval : q * Complex.exp (A q t * Complex.I) = φ q t := by
          have := Complex.norm_mul_exp_arg_mul_I (φ q t / q)
          rw [norm_div, h1, hunit q hp, div_one, Complex.ofReal_one, one_mul] at this
          rw [hA1, this, mul_div_cancel₀ _ hp0]
        rw [hνp, hval]
        refine hτf _ fun l hl => ?_
        rw [hdir _ h1]
        exact (hfar l (hsub.2 hl) fun h => hpS' (h ▸ hl)).le
      · rw [hνf 1 _ (by
          rw [hdir _ (hunit q (hsub.2 hq))]
          exact (hsep p hp q (.inl (hsub.2 hq)) fun h => hpS' (h ▸ hq)).le), hτp q hq t ht]
    · dsimp only
      rw [hνf 1 u (hu p (Finset.mem_insert_self p S')),
        hτf u fun q hq => hu q (Finset.mem_insert_of_mem hq)]

end SkeinStructure.Guts

end
