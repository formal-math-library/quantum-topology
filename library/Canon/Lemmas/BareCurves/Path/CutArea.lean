/-
The area form of the line, cut off near the shifted conormal of a knot.
-/
import Canon.Lemmas.BareCurves.ConifoldPath
import Canon.Lemmas.Manifold.SolidAngle

/-!
# Cutting off the area form of the line

A point of the resolved conifold has a direction, that of its line.  The area form of the line is
the solid angle of this map.  On the shifted conormal of a knot the directions over one point of the
knot lie in a half space, so there the map is homotopic to a constant one.  If it is replaced by the
constant near the conormal, then its solid angle vanishes there.

## Main results

* `BareCurves.isConicalOn_pullbackTwoForm`: the pullback of a closed form by a map that does not
  change along the radial flow is conical near infinity.
* `BareCurves.exists_isCutArea`: the area form of the line, cut off near a shifted conormal.
-/

open ConifoldTransition Filter Metric Set SkeinCount Topology
open ConifoldTransition.ResolvedConifoldTest (areaForm_apply)
open Manifold (solidAngleForm spaceVolume)
open Module (finrank)
open scoped ContDiff Manifold Pointwise RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- A vector field along a closed curve has a smooth one near it that points to the same side. -/
private theorem exists_contDiff_inner_pos {Q V : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {γ : ℝ → Q} {ν : ℝ → V}
    {p : ℝ} (hγ : Continuous γ) (hp : 0 < p) (hγp : γ.Periodic p) (hν : Continuous ν)
    (hν0 : ∀ t, ν t ≠ 0) (h : ∀ t t', γ t = γ t' → ν t = ν t') :
    ∃ N : Q → V, ContDiff ℝ ∞ N ∧ ∀ t, 0 < ⟪N (γ t), ν t⟫ := by
  obtain ⟨N, hN⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) 𝓘(ℝ, Q)
    (t := fun q => {y : V | ∀ t, γ t = q → 0 < ⟪y, ν t⟫}) (fun q => by
      simp only [ofPred_forall]
      refine convex_iInter₂ fun t _ => convex_halfSpace_gt ⟨fun x y => inner_add_left x y _,
        fun c x => real_inner_smul_left x _ c⟩ 0) fun q => by
      obtain ⟨c, hc⟩ : ∃ c : V, q ∉ γ '' {t | t ∈ Icc 0 p ∧ ⟪c, ν t⟫ ≤ 0} := by
        by_cases hq : q ∈ range γ
        · obtain ⟨t, rfl⟩ := hq
          refine ⟨ν t, ?_⟩
          rintro ⟨t', ⟨-, h1⟩, h2⟩
          rw [h t' t h2] at h1
          exact absurd (real_inner_self_pos.2 (hν0 t)) h1.not_gt
        · exact ⟨0, fun ⟨t, _, ht⟩ => hq ⟨t, ht⟩⟩
      have hK : IsCompact {t | t ∈ Icc 0 p ∧ ⟪c, ν t⟫ ≤ 0} :=
        isCompact_Icc.inter_right
          (isClosed_le (continuous_const.inner (𝕜 := ℝ) hν) continuous_const)
      refine ⟨c, ?_⟩
      filter_upwards [(hK.image hγ).isClosed.isOpen_compl.mem_nhds hc] with q' hq' t ht
      by_contra! hn
      obtain ⟨t', ht', htt⟩ := hγp.exists_mem_Ico₀ hp t
      exact hq' ⟨t', ⟨Ico_subset_Icc_self ht', h t t' htt ▸ hn⟩, htt ▸ ht⟩
  exact ⟨N, N.contMDiff.contDiff, fun t => hN (γ t) t rfl⟩

/-- The directions, moved until they are constant near the half spheres along a closed curve. -/
private theorem exists_deformation {Q V : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : 2 < finrank ℝ V) {γ : ℝ → Q} {ν : ℝ → V} {p : ℝ} (hγ : ContDiff ℝ 1 γ) (hp : 0 < p)
    (hγp : γ.Periodic p) (hν : Continuous ν) (hν0 : ∀ t, ν t ≠ 0)
    (h : ∀ t t', γ t = γ t' → ν t = ν t') : ∃ (G : ℝ × Q × V → V) (c : V), ContDiff ℝ ∞ G ∧
      (∀ z, G (0, z) = z.2) ∧ (∀ u ∈ Icc (0 : ℝ) 1, ∀ z, ‖z.2‖ = 1 → G (u, z) ≠ 0) ∧
      ∃ δ > 0, ∀ t n, ‖n‖ = 1 → 0 ≤ ⟪n, ν t⟫ → ∀ z, dist z (γ t, n) < δ → G (1, z) = c := by
  obtain ⟨N, hN, hNν⟩ := exists_contDiff_inner_pos hγ.continuous hp hγp hν hν0 h
  -- a vector that is not parallel to those of the field
  obtain ⟨c, hc⟩ : ∃ c, ∀ r t : ℝ, r • N (γ t) ≠ c := by
    have h1 : ContDiff ℝ 1 fun q : ℝ × ℝ => q.1 • N (γ q.2) :=
      contDiff_fst.smul ((hN.of_le (by simp)).comp (hγ.comp contDiff_snd))
    obtain ⟨c, hc⟩ := (h1.dense_compl_range_of_finrank_lt_finrank (by simpa)).nonempty
    exact ⟨c, fun r t hrt => hc ⟨(r, t), hrt⟩⟩
  -- from the direction to the field, and from there to the vector
  let g : ℝ → ℝ := Real.smoothTransition
  let P (y : ℝ × Q × V) : V :=
    (1 - g y.1) • y.2.2 + (g y.1 - g (y.1 - 1)) • N y.2.1 + g (y.1 - 1) • c
  have hP : ContDiff ℝ ∞ P := by
    have h1 : ContDiff ℝ ∞ fun y : ℝ × Q × V => g (y.1 - 1) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    have h2 : ContDiff ℝ ∞ fun y : ℝ × Q × V => g y.1 :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact (((contDiff_const.sub h2).smul (by fun_prop)).add ((h2.sub h1).smul
      (hN.comp (by fun_prop)))).add (h1.smul contDiff_const)
  let O : Set (Q × V) := {z | ∀ u ∈ Icc (0 : ℝ) 2, P (u, z) ≠ 0}
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun z hz =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      (hP.continuous.comp continuous_swap).continuousAt.eventually_ne (hz u hu)
  let A : Set (Q × V) := (fun q : ℝ × V => (γ q.1, q.2)) ''
    (Icc 0 p ×ˢ sphere 0 1 ∩ {q | 0 ≤ ⟪q.2, ν q.1⟫})
  have hA : IsCompact A := by
    have := hγ.continuous
    exact ((isCompact_Icc.prod (isCompact_sphere _ _)).inter_right (isClosed_le continuous_const
      (continuous_snd.inner (hν.comp continuous_fst)))).image (by fun_prop)
  have hAO : A ⊆ O := by
    rintro _ ⟨⟨t, n⟩, ⟨⟨-, hn⟩, hnν⟩, rfl⟩ u hu h0
    have h0' : (1 - g u) • n + (g u - g (u - 1)) • N (γ t) + g (u - 1) • c = 0 := h0
    rcases le_total u 1 with hu1 | hu1
    · have h1 : g (u - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have h2 := congrArg (fun y => ⟪y, ν t⟫) h0'
      simp only [h1, sub_zero, zero_smul, add_zero, inner_add_left, real_inner_smul_left,
        inner_zero_left] at h2
      have h3 : 0 ≤ g u := Real.smoothTransition.nonneg u
      have h4 : g u = 0 := by
        by_contra h4
        have h5 := mul_pos (lt_of_le_of_ne h3 (Ne.symm h4)) (hNν t)
        nlinarith [mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one u)) hnν]
      exact ne_zero_of_mem_unit_sphere ⟨n, hn⟩ (by simpa [h1, h4] using h0')
    · have h1 : g u = 1 := Real.smoothTransition.one_of_one_le hu1
      rw [h1, sub_self, zero_smul, zero_add] at h0'
      by_cases h2 : g (u - 1) = 0
      · have h3 : N (γ t) = 0 := by simpa [h2] using h0'
        simpa [h3] using hNν t
      · refine hc (-((g (u - 1))⁻¹ * (1 - g (u - 1)))) t ?_
        have h3 := congrArg (fun y => (g (u - 1))⁻¹ • y) h0'
        simp only [smul_add, smul_smul, inv_mul_cancel₀ h2, one_smul, smul_zero] at h3
        rw [neg_smul, neg_eq_iff_add_eq_zero]
        exact h3
  obtain ⟨δ, hδ, hδO⟩ := hA.exists_cthickening_subset_open hO hAO
  obtain ⟨χ, hχ, hχI, hχO, hχ1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤)
    𝓘(ℝ, Q × V) hO isClosed_cthickening hδO
  refine ⟨fun y => P (2 * y.1 * χ y.2, y.2), c, ?_, fun z => ?_, fun u hu z hz h0 => ?_, δ, hδ,
    fun t n hn hnν z hz => ?_⟩
  · exact hP.comp (((contDiff_const.mul contDiff_fst).mul (hχ.contDiff.comp contDiff_snd)).prodMk
      contDiff_snd)
  · simp [P, g, Real.smoothTransition.zero_of_nonpos]
  · by_cases h1 : χ z = 0
    · simp [P, g, h1, Real.smoothTransition.zero_of_nonpos] at h0
      simp [h0] at hz
    · have h2 : z ∈ O := hχO ▸ h1
      have h3 := hχI (mem_range_self z)
      refine h2 _ ⟨mul_nonneg (mul_nonneg zero_le_two hu.1) h3.1, ?_⟩ h0
      have := mul_le_mul hu.2 h3.2 h3.1 zero_le_one
      linarith
  · obtain ⟨t', ht', htt⟩ := hγp.exists_mem_Ico₀ hp t
    have h1 : (γ t, n) ∈ A := ⟨(t', n), ⟨⟨Ico_subset_Icc_self ht', mem_sphere_zero_iff_norm.2 hn⟩,
      show 0 ≤ ⟪n, ν t'⟫ from h t t' htt ▸ hnν⟩, by simp [htt]⟩
    have h2 : χ z = 1 := (hχ1 z).1 (mem_cthickening_of_dist_le z _ δ A h1 hz.le)
    have h3 : g 2 = 1 := Real.smoothTransition.one_of_one_le one_le_two
    have h4 : g (2 - 1) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp [P, h2, h3, h4]

/-- A form pulled back by a map that does not change under a scaling. -/
private theorem pullbackTwoForm_smul {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {f : V → V'} (η : V' → V' [⋀^Fin 2]→L[ℝ] ℝ)
    {r : ℝ} (hr : r ≠ 0) {a : V} (h : (fun b => f (r • b)) =ᶠ[𝓝 a] f) :
    pullbackTwoForm f η (r • a) = r⁻¹ ^ 2 • pullbackTwoForm f η a := by
  have h1 : fderiv ℝ f (r • a) = r⁻¹ • fderiv ℝ f a := by
    rw [← h.fderiv_eq, fderiv_comp_smul, inv_smul_smul₀ hr]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullbackTwoForm, pullbackTwoForm, h1, h.eq_of_nhds]
  refine ((η (f a)).map_smul_univ (fun _ => r⁻¹) fun i => fderiv ℝ f a (v i)).trans ?_
  rw [Fin.prod_const]
  rfl

/-- Smooth and closed forms have smooth and closed pullbacks. -/
private theorem contDiffAt_and_extDeriv_pullback {V V' : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {f : V → V'}
    {η : V' → V' [⋀^Fin 2]→L[ℝ] ℝ} {a : V} (hf : ContDiffAt ℝ ∞ f a)
    (hη : ContDiffAt ℝ ∞ η (f a) ∧ _root_.extDeriv η (f a) = 0) :
    ContDiffAt ℝ ∞ (pullbackTwoForm f η) a ∧ _root_.extDeriv (pullbackTwoForm f η) a = 0 := by
  refine ⟨contDiffAt_pullbackTwoForm hη.1 hf, ?_⟩
  refine (extDeriv_pullback (hη.1.differentiableAt (by simp)) hf minSmoothness_two_le).trans ?_
  rw [hη.2]
  rfl

set_option maxSynthPendingDepth 3 in
/-- A closed form, pulled back by a map that does not change along the radial flow far out, is
conical near infinity. -/
theorem isConicalOn_pullbackTwoForm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η : V → V [⋀^Fin 2]→L[ℝ] ℝ} {g : Coord → V}
    (hg : ∀ x ∈ resolvedConifold, ContDiffAt ℝ ∞ g x ∧ ContDiffAt ℝ ∞ η (g x) ∧
      _root_.extDeriv η (g x) = 0) {l : ℝ}
    (h : ∀ x, l ≤ level x → ∀ s ≥ 0, g (conifoldFlow s x) = g x) :
    IsConicalOn (fun _ => pullbackTwoForm g η) univ := by
  let r (W : Fin 2 → Fin 2 → ℂ) : Coord := conifoldMap (conifoldInverse (0, W))
  have hr' {W : Fin 2 → Fin 2 → ℂ} (hW : W ∈ nearCone) : r W = conifoldMap (coneCovector W) :=
    (conifoldMap_conifoldInverse_eventuallyEq hW).eq_of_nhds
  have hr {W : Fin 2 → Fin 2 → ℂ} (hW : W ∈ nearCone) : r W ∈ resolvedConifold :=
    hr' hW ▸ (conifoldMap_mem (coneCovector_mem hW) hW.2).1
  have hrc {W : Fin 2 → Fin 2 → ℂ} (hW : W ∈ nearCone) : ContDiffAt ℝ ∞ r W :=
    contDiffAt_conifoldMap_conifoldInverse hW
  have hrs (s : ℝ) (W : Fin 2 → Fin 2 → ℂ) : r (Real.exp (s / 2) • W) = conifoldFlow s (r W) := by
    simp only [r, conifoldInverse_smul, conifoldMap_liouvilleFlow]
  let β := endForm (pullbackTwoForm g η)
  have hβ {W : Fin 2 → Fin 2 → ℂ} (hW : W ∈ nearCone) :
      β W = pullbackTwoForm (g ∘ r) η W := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullbackTwoForm, fderiv_comp W ((hg _ (hr hW)).1.differentiableAt (by simp))
      ((hrc hW).differentiableAt (by simp))]
    rfl
  have hβc {W : Fin 2 → Fin 2 → ℂ} (hW : W ∈ nearCone) :
      ContDiffAt ℝ ∞ β W ∧ _root_.extDeriv β W = 0 :=
    contDiffAt_and_extDeriv_pullback (hrc hW)
      (contDiffAt_and_extDeriv_pullback (hg _ (hr hW)).1 (hg _ (hr hW)).2)
  obtain ⟨ρ, hρ, hρc⟩ := isCompact_unitCone.exists_cthickening_subset_open isOpen_nearCone
    unitCone_subset
  have hK := isCompact_unitCone.cthickening (r := ρ)
  -- a part of the end where the map does not change along the flow
  obtain ⟨s₁, hs₁, hs⟩ : ∃ s ≥ 0, ∀ W ∈ cthickening ρ unitCone,
      l < level (r (Real.exp (s / 2) • W)) := by
    have hc : ContinuousOn (fun W => level (r W)) (cthickening ρ unitCone) := fun W hW =>
      (contDiff_level.continuous.continuousAt.comp (hrc (hρc hW)).continuousAt).continuousWithinAt
    obtain ⟨a, ha, hKa⟩ := hK.exists_forall_le' (a := 0) hc fun W hW => by
      rw [hr' (hρc hW), level, sum_normSq_conifoldMap (coneCovector_mem (hρc hW)) (hρc hW).2]
      have := norm_pos_iff.2 (hρc hW).2
      positivity
    refine ⟨|l| / a, by positivity, fun W hW => ?_⟩
    rw [hrs, level_flow]
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (|l| / a)) ha.le
    rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (hKa W hW) (Real.exp_pos (|l| / a)).le
    linarith [le_abs_self l]
  let c := Real.exp (s₁ / 2)
  have hcK {W : Fin 2 → Fin 2 → ℂ} (hW : W ∈ cthickening ρ unitCone) : c • W ∈ nearCone :=
    smul_mem_nearCone s₁ (hρc hW)
  have hK₁ : ∀ W ∈ c • cthickening ρ unitCone, ContDiffAt ℝ ∞ β W := by
    rintro _ ⟨W, hW, rfl⟩
    exact (hβc (hcK hW)).1
  obtain ⟨B, hB⟩ := (hK.smul c).exists_bound_of_continuousOn (f := β)
    fun W hW => (hK₁ W hW).continuousAt.continuousWithinAt
  obtain ⟨B', hB'⟩ := (hK.smul c).exists_bound_of_continuousOn (f := fderiv ℝ β)
    fun W hW => ((hK₁ W hW).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  refine ⟨ρ, hρ, max B (B' * c), c, by positivity, fun _ _ x hx hxc W hW => ?_⟩
  have hx0 : 0 < ‖x.2‖ := (Real.exp_pos _).trans_le hxc
  have hxu : ‖x.2‖⁻¹ • x.2 ∈ unitCone := by
    refine ⟨?_, by simp [norm_smul, hx0.ne']⟩
    have h1 := det_eq_zero (n := x.1) (W := x.2) hx
    simp
    linear_combination (‖x.2‖⁻¹ : ℂ) ^ 2 * h1
  have hWK : ‖x.2‖⁻¹ • W ∈ cthickening ρ unitCone := by
    refine mem_cthickening_of_dist_le _ _ ρ unitCone hxu ?_
    rw [dist_smul₀, norm_inv, norm_norm, inv_mul_le_iff₀ hx0, mul_comm]
    exact (mem_ball.1 hW).le
  -- the matrix is a multiple of one in a compact part
  obtain ⟨t, ht, htx⟩ : ∃ t ≥ 0, Real.exp (t / 2) * c = ‖x.2‖ := by
    refine ⟨2 * Real.log (‖x.2‖ / c), ?_, ?_⟩
    · have := Real.log_nonneg ((one_le_div (by positivity)).2 hxc)
      positivity
    · rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (by positivity),
        div_mul_cancel₀ _ (by positivity)]
  have ht1 : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by positivity)
  set a := Real.exp (t / 2)
  have hWa : a • c • ‖x.2‖⁻¹ • W = W := by rw [smul_smul, htx, smul_inv_smul₀ hx0.ne']
  generalize ‖x.2‖⁻¹ • W = W₀ at hWK hWa
  have hW₀ := hcK hWK
  have h1 : ∀ᶠ W' in 𝓝 (c • W₀), β (a • W') = a⁻¹ ^ 2 • β W' := by
    have h1 : ∀ᶠ W' in 𝓝 (c • W₀), W' ∈ nearCone ∧ l ≤ level (r W') :=
      (isOpen_nearCone.eventually_mem hW₀).and ((contDiff_level.continuous.continuousAt.comp
        (hrc hW₀).continuousAt).eventually_const_le (hs W₀ hWK))
    filter_upwards [h1.eventually_nhds] with W' hW'
    obtain ⟨h2, h3⟩ := hW'.self_of_nhds
    rw [hβ h2, hβ (smul_mem_nearCone t h2)]
    refine pullbackTwoForm_smul _ (by positivity) (hW'.mono fun W'' hW'' => ?_)
    exact (congrArg g (hrs t W'')).trans (h _ hW''.2 t ht)
  have h2 : fderiv ℝ β (a • c • W₀) = a⁻¹ ^ 3 • fderiv ℝ β (c • W₀) := by
    have h2 := EventuallyEq.fderiv_eq (𝕜 := ℝ) h1
    rw [fderiv_comp_smul, fderiv_fun_const_smul ((hβc hW₀).1.differentiableAt (by simp))] at h2
    rw [← inv_smul_smul₀ (show a ≠ 0 by positivity) (fderiv ℝ β (a • c • W₀)), h2, smul_smul,
      ← pow_succ']
  have h3 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
  have h4 := smul_mem_smul_set hWK (a := c)
  rw [← hWa]
  refine ⟨(hβc (smul_mem_nearCone t hW₀)).1, (hβc (smul_mem_nearCone t hW₀)).2, ?_, ?_⟩
  · change ‖β (a • c • W₀)‖ ≤ _
    rw [h1.self_of_nhds, norm_smul, norm_pow, norm_inv, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) h3)).trans
      ((hB _ h4).trans (le_max_left _ _))
  · change ‖fderiv ℝ β (a • c • W₀)‖ * _ ≤ _
    rw [h2, norm_smul, norm_pow, norm_inv, Real.norm_of_nonneg (by positivity), ← htx]
    refine le_trans ?_ (le_max_right _ _)
    calc a⁻¹ ^ 3 * ‖fderiv ℝ β (c • W₀)‖ * (a * c) = a⁻¹ ^ 2 * (‖fderiv ℝ β (c • W₀)‖ * c) := by
          field_simp
      _ ≤ ‖fderiv ℝ β (c • W₀)‖ * c :=
        mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) h3)
      _ ≤ B' * c := by
        gcongr
        exact hB' _ h4

/-- The vector of `ℝ³` that belongs to a covector of the three-sphere. -/
private def lineVector (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[a.1 0 * a.2 3 - a.1 3 * a.2 0 + (a.1 1 * a.2 2 - a.1 2 * a.2 1),
    a.1 0 * a.2 2 - a.1 2 * a.2 0 - (a.1 1 * a.2 3 - a.1 3 * a.2 1),
    a.1 0 * a.2 1 - a.1 1 * a.2 0 + (a.1 2 * a.2 3 - a.1 3 * a.2 2)]

/-- Over one point of the three-sphere, angles are kept. -/
private theorem inner_lineVector (q p p' : EuclideanSpace ℝ (Fin 4)) :
    ⟪lineVector (q, p), lineVector (q, p')⟫ = ‖q‖ ^ 2 * ⟪p, p'⟫ - ⟪q, p⟫ * ⟪q, p'⟫ := by
  simp [lineVector, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_four,
    EuclideanSpace.real_norm_sq_eq]
  ring

/-- The line of a point of the resolved conifold has the direction of this vector. -/
private theorem toLp_fst_conifoldMap {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) :
    WithLp.toLp 2 (conifoldMap a).1 = ‖a.2‖⁻¹ • lineVector a := by
  have h1 := sum_normSq_coneLift ha hp
  have hg : ‖a.2‖ = √‖a.2‖ ^ 2 := (Real.sq_sqrt (norm_nonneg _)).symm
  have hg0 : √‖a.2‖ ≠ 0 := by positivity
  rw [conifoldMap_eq ha hp]
  rw [coneLift] at h1 ⊢
  ext i
  simp only [columnLine, h1]
  rw [hg]
  fin_cases i <;>
    simp [quadricMatrix, conePoint, lineVector, Fin.sum_univ_two, Complex.normSq_apply] <;>
    generalize √‖a.2‖ = g at hg0 <;> field_simp <;> ring

/-- **The area form of the line can be cut off** near the shifted conormal of a knot.

The form is the solid angle of a map to `ℝ³`, which near the zero section is the direction of the
line, and near the conormal a constant. -/
theorem exists_isCutArea {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (h : IsShiftedConormal γ F) (hF : IsProperSolidTorus F) : ∃ τ, IsCutArea τ F := by
  obtain ⟨hγc, hγp, hγi, -, -, s, hs, h⟩ := h
  choose T N N' ho _ _ hFT using h
  have hTF (t : ℝ) : T t = s⁻¹ • (F (t, 0)).2 := by simp [hFT, hs.ne']
  have hc : ContDiff ℝ ∞ fun t : ℝ => F (t, 0) := hF.1.comp (by fun_prop)
  have hTc : Continuous T := by
    rw [funext hTF]
    exact (continuous_snd.comp hc.continuous).const_smul s⁻¹
  have hTp : T.Periodic (2 * Real.pi) := fun t => by rw [hTF, hTF, hF.2.1]
  have hγ1 (t : ℝ) : ‖γ t‖ = 1 := (ho t).1 0
  have hT1 (t : ℝ) : ‖T t‖ = 1 := (ho t).1 1
  have hγT (t : ℝ) : ⟪γ t, T t⟫ = 0 := (ho t).2 (i := 0) (j := 1) (by decide)
  let ν (t : ℝ) : EuclideanSpace ℝ (Fin 3) := lineVector (γ t, T t)
  have hν0 (t : ℝ) : ν t ≠ 0 := fun h0 => by
    have h1 := inner_lineVector (γ t) (T t) (T t)
    rw [show lineVector (γ t, T t) = 0 from h0, inner_zero_left, real_inner_self_eq_norm_sq, hγ1,
      hT1, hγT] at h1
    norm_num at h1
  have hνc : Continuous ν := by
    have := hγc.continuous
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hγν (t t' : ℝ) (h : γ t = γ t') : ν t = ν t' := by
    obtain ⟨n, hn⟩ := hγi t t' h
    have h1 : T t = T t' := by
      rw [← hTp.int_mul n t', ← hn, add_sub_cancel]
    simp only [ν, h, h1]
  obtain ⟨G, c, hG, hG0, hG1, δ, hδ, hGc⟩ := exists_deformation (V := EuclideanSpace ℝ (Fin 3))
    (by simp) (hγc.of_le (by simp)) Real.two_pi_pos hγp hνc hν0 hγν
  -- the covectors of the torus
  have hFm (p : ℝ × ℂ) :
      F p ∈ cotangentSphere ∧ s ≤ ‖(F p).2‖ ∧ 0 ≤ ⟪lineVector (F p), ν p.1⟫ := by
    obtain ⟨t, v⟩ := p
    have h1 : ⟪γ t, N t⟫ = 0 := (ho t).2 (i := 0) (j := 2) (by decide)
    have h2 : ⟪γ t, N' t⟫ = 0 := (ho t).2 (i := 0) (j := 3) (by decide)
    have h3 : ⟪N t, T t⟫ = 0 := (ho t).2 (i := 2) (j := 1) (by decide)
    have h4 : ⟪N' t, T t⟫ = 0 := (ho t).2 (i := 3) (j := 1) (by decide)
    have h5 : ⟪(F (t, v)).2, T t⟫ = s := by
      simp [hFT, inner_add_left, real_inner_smul_left, h3, h4, hT1]
    refine ⟨⟨by rw [hFT]; exact hγ1 t, ?_⟩, ?_, ?_⟩
    · simp [hFT, inner_add_right, real_inner_smul_right, h1, h2, hγT]
    · have h6 := real_inner_le_norm (F (t, v)).2 (T t)
      rwa [h5, hT1, mul_one] at h6
    · rw [show F (t, v) = (γ t, (F (t, v)).2) by simp [hFT], inner_lineVector, hγT, mul_zero,
        sub_zero, h5]
      positivity
  -- the map
  let b (x : Coord) : ℝ := Real.smoothTransition (2 * (level x / s - 1))
  have hb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((contDiff_level.div_const s).sub contDiff_const))
  have hb1 {x : Coord} (hx : 3 / 2 * s ≤ level x) : b x = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have := (le_div_iff₀ hs).2 hx
    linarith
  let g (x : Coord) : EuclideanSpace ℝ (Fin 3) :=
    G (b x, (conifoldInverse x).1, WithLp.toLp 2 x.1)
  let L : Coord →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm : _ →L[ℝ] _).comp
      (ContinuousLinearMap.fst ℝ _ _)
  have hg0 {x : Coord} (hx : level x < s) : g =ᶠ[𝓝 x] L := by
    filter_upwards [contDiff_level.continuous.continuousAt.eventually_lt_const hx] with y hy
    have h1 : b y = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      have := (div_lt_one hs).2 hy
      linarith
    simp only [g, h1, hG0]
    rfl
  have hx1 {x : Coord} (hx : x ∈ resolvedConifold) : ‖WithLp.toLp 2 x.1‖ = 1 := by
    have h1 := hx.1
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    simpa [dotProduct, sq] using h1
  let η : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ :=
    (4 * Real.pi) • solidAngleForm
  have hη {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
      ContDiffAt ℝ ∞ η y ∧ _root_.extDeriv η y = 0 := by
    refine ⟨?_, by rw [extDeriv_smul, Manifold.SolidAngle.extDeriv_eq_zero y hy, smul_zero]⟩
    have h1 : 4 * Real.pi * ‖y‖ ^ 3 ≠ 0 := by positivity
    exact (((contDiffAt_const.mul ((contDiffAt_id.norm ℝ hy).pow 3)).inv h1).smul
      spaceVolume.curryLeft.contDiff.contDiffAt).const_smul (4 * Real.pi)
  have hgc {x : Coord} (hx : x ∈ resolvedConifold) :
      ContDiffAt ℝ ∞ g x ∧ ContDiffAt ℝ ∞ η (g x) ∧ _root_.extDeriv η (g x) = 0 := by
    refine ⟨?_, hη (hG1 _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ _
      (hx1 hx))⟩
    by_cases h0 : x.2 = 0
    · exact L.contDiff.contDiffAt.congr_of_eventuallyEq (hg0 (by simpa [level, h0] using hs))
    · exact hG.contDiffAt.comp x (hb.contDiffAt.prodMk
        ((contDiffAt_fst.comp x (contDiffAt_conifoldInverse h0)).prodMk L.contDiff.contDiffAt))
  have hcone : IsConicalOn (fun _ => pullbackTwoForm g η) univ := by
    refine isConicalOn_pullbackTwoForm (fun x hx => hgc hx) (l := 3 / 2 * s) fun x hx t ht => ?_
    have h1 : 3 / 2 * s ≤ level (conifoldFlow t x) := by
      rw [level_flow]
      nlinarith [Real.one_le_exp ht]
    have h2 : (conifoldInverse (conifoldFlow t x)).1 = (conifoldInverse x).1 := by
      have h2 := congrArg Prod.fst (conifoldInverse_smul t x.2)
      exact h2
    simp only [g, hb1 hx, hb1 h1, h2]
    rfl
  have hτ {x : Coord} (hx : x ∈ resolvedConifold) :=
    contDiffAt_and_extDeriv_pullback (hgc hx).1 (hgc hx).2
  refine ⟨pullbackTwoForm g η, fun x hx => (hτ hx).1, fun x hx u _ v _ w _ => ?_,
    ⟨s, hs, fun x hx hxs u hu v hv => ?_⟩, ?_, ?_, hcone⟩
  · rw [(hτ hx).2]
    rfl
  · rw [pullbackTwoForm_apply, (L.hasFDerivAt.congr_of_eventuallyEq (hg0 hxs)).fderiv,
      (hg0 hxs).eq_of_nhds]
    change 4 * Real.pi * solidAngleForm (WithLp.toLp 2 x.1)
      ![WithLp.toLp 2 u.1, WithLp.toLp 2 v.1] = _
    rw [Manifold.SolidAngle.apply_eq_det, hx1 hx, areaForm_apply]
    have := Real.pi_ne_zero
    simp [Matrix.det_fin_three]
    field_simp
    ring
  · -- everything near the torus goes to one point
    let r (W : Fin 2 → Fin 2 → ℂ) : Coord := conifoldMap (conifoldInverse (0, W))
    have hr' {W : Fin 2 → Fin 2 → ℂ} (hW : W ∈ nearCone) : r W = conifoldMap (coneCovector W) :=
      (conifoldMap_conifoldInverse_eventuallyEq hW).eq_of_nhds
    have hrs (t : ℝ) (W : Fin 2 → Fin 2 → ℂ) :
        r (Real.exp (t / 2) • W) = conifoldFlow t (r W) := by
      simp only [r, conifoldInverse_smul, conifoldMap_liouvilleFlow]
    let f (W : Fin 2 → Fin 2 → ℂ) := (level (r W), (conifoldInverse (0, W)).1, L (r W))
    have hf : ∀ W ∈ unitCone, ContinuousAt f W := fun W hW => by
      have h1 := (contDiffAt_conifoldMap_conifoldInverse (unitCone_subset hW)).continuousAt
      have h2 := (contDiffAt_conifoldInverse_mk
        (ne_zero_of_mem_nearCone (unitCone_subset hW))).continuousAt
      exact (contDiff_level.continuous.continuousAt.comp h1).prodMk
        ((continuousAt_fst.comp h2).prodMk (L.continuous.continuousAt.comp h1))
    obtain ⟨κ, hκ, hκr⟩ := isCompact_unitCone.exists_forall_le' (a := 0) (f := fun W => (f W).1)
      (fun W hW => (continuousAt_fst.comp (hf W hW)).continuousWithinAt) fun W hW => by
        have h1 := unitCone_subset hW
        have h2 := norm_pos_iff.2 h1.2
        change 0 < level (r W)
        rw [hr' h1, level, sum_normSq_conifoldMap (coneCovector_mem h1) h1.2]
        positivity
    obtain ⟨ε, hε, hεf⟩ := mem_uniformity_dist.1
      (isCompact_unitCone.uniformContinuousAt_of_continuousAt f hf
        (dist_mem_uniformity (lt_min hδ (show 0 < κ / 4 by positivity))))
    refine ⟨min ε 1, by positivity, fun p x hx hxp u _ v _ => ?_⟩
    obtain ⟨ha, has, hap⟩ := hFm p
    have ha0 : (F p).2 ≠ 0 := norm_pos_iff.1 (hs.trans_le has)
    have hy := conifoldMap_mem ha ha0
    have hya := conifoldInverse_conifoldMap ha ha0
    have hyl : level (conifoldMap (F p)) = 2 * ‖(F p).2‖ := by
      rw [level, sum_normSq_conifoldMap ha ha0]
      ring
    have hy1 := toLp_fst_conifoldMap ha ha0
    generalize conifoldMap (F p) = y at hxp hy hya hyl hy1
    have hy0 : y.2 ≠ 0 := fun h => hy.2 ⟨hy.1, h⟩
    have hm := norm_pos_iff.2 hy0
    have hx0 : x.2 ≠ 0 := fun h => by
      rw [h, zero_sub, norm_neg] at hxp
      nlinarith [min_le_right ε 1]
    obtain ⟨t, ht⟩ : ∃ t : ℝ, Real.exp (t / 2) = ‖y.2‖⁻¹ := ⟨2 * Real.log ‖y.2‖⁻¹, by
      rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (by positivity)]⟩
    have hfx {x : Coord} (hx : x ∈ resolvedConifold) (h0 : x.2 ≠ 0) :
        f (‖y.2‖⁻¹ • x.2) = (Real.exp t * level x, (conifoldInverse x).1, L x) := by
      have h1 : r x.2 = x := (conifoldMap_conifoldInverse ⟨hx, fun h => h0 h.2⟩).2.2
      simp only [f, ← ht, hrs, h1, level_flow, conifoldInverse_smul]
      rfl
    have hyu : ‖y.2‖⁻¹ • y.2 ∈ unitCone := by
      refine ⟨?_, by simp [norm_smul, hm.ne']⟩
      have h1 := det_eq_zero (n := y.1) (W := y.2) hy.1
      simp
      linear_combination (‖y.2‖⁻¹ : ℂ) ^ 2 * h1
    have h1 := hεf (a := ‖y.2‖⁻¹ • y.2) (b := ‖y.2‖⁻¹ • x.2) (by
      rw [dist_smul₀, norm_inv, norm_norm, inv_mul_lt_iff₀ hm, dist_comm, dist_eq_norm, mul_comm]
      exact hxp.trans_le (by gcongr; exact min_le_left _ _)) hyu
    have h2 := hκr _ hyu
    rw [hfx hy.1 hy0] at h1 h2
    rw [hfx hx hx0] at h1
    obtain ⟨h3, h4⟩ := lt_min_iff.1 (mem_ofPred.1 h1)
    have h5 := (max_lt_iff.1 h3).2
    have h6 := (abs_lt.1 (max_lt_iff.1 h4).1).2
    have hxl : 3 / 2 * s < level x := by
      have h7 : Real.exp t * (3 / 4 * level y) < Real.exp t * level x := by linarith
      linarith [lt_of_mul_lt_mul_left h7 (Real.exp_pos t).le]
    have hgx : g =ᶠ[𝓝 x] fun _ => c := by
      have h7 : ContinuousAt (fun x => ((conifoldInverse x).1, L x)) x :=
        (continuousAt_fst.comp (contDiffAt_conifoldInverse hx0).continuousAt).prodMk
          L.continuous.continuousAt
      filter_upwards [contDiff_level.continuous.continuousAt.eventually_const_lt hxl,
        h7.eventually (isOpen_ball.mem_nhds (mem_ball'.2 h5))] with x' h8 h9
      simp only [g, hb1 h8.le]
      refine hGc p.1 (WithLp.toLp 2 y.1) (hx1 hy.1) ?_ _ ?_
      · rw [hy1, real_inner_smul_left]
        positivity
      · have h10 : (conifoldInverse y).1 = γ p.1 := by
          rw [hya]
          exact congrArg Prod.fst (hFT p.1 p.2)
        exact h10 ▸ mem_ball.1 h9
    rw [pullbackTwoForm_apply, hgx.fderiv_eq, fderiv_fun_const]
    exact (η (g x)).map_coord_zero 0 rfl
  · obtain ⟨r, hr, B, R, hR, h⟩ := hcone
    have hX : IsClosed resolvedConifold := by
      have h : resolvedConifold = {x | x.1 0 * x.1 0 + x.1 1 * x.1 1 + x.1 2 * x.1 2 = 1} ∩ ⋂ j,
          {x | ((x.1 0 : ℂ) - x.1 1 * Complex.I) * x.2 1 j = (1 - x.1 2) * x.2 0 j} ∩
            {x | ((x.1 0 : ℂ) + x.1 1 * Complex.I) * x.2 0 j = (1 + x.1 2) * x.2 1 j} := by
        ext ⟨n, W⟩
        rw [mem_resolvedConifold_iff]
        simp
      rw [h]
      exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_iInter fun j =>
        (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
    obtain ⟨B', hB'⟩ := ((isCompact_closedBall (0 : Coord) (max 1 R)).inter_left
      hX).exists_bound_of_continuousOn (f := pullbackTwoForm g η) fun x hx =>
        (hτ hx.1).1.continuousAt.continuousWithinAt
    have hle {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {α : V [⋀^Fin 2]→L[ℝ] ℝ} {b : ℝ}
        (h : ‖α‖ ≤ b) (u v : V) : |α ![u, v]| ≤ b * ‖u‖ * ‖v‖ := by
      have h1 := α.le_of_opNorm_le h ![u, v]
      rwa [Fin.prod_univ_two, ← mul_assoc] at h1
    refine ⟨max B B', fun x hx u hu v hv => ?_⟩
    rcases le_total R ‖x.2‖ with hxR | hxR
    · have hx0 : 0 < ‖x.2‖ := hR.trans_le hxR
      have h1 := (h 0 trivial x hx hxR x.2 (mem_ball_self (by positivity))).2.2.1
      have h2 := (norm_nonneg _).trans h1
      rw [← endForm_apply hx (norm_pos_iff.1 hx0) hu hv]
      refine (hle h1 u.2 v.2).trans ?_
      gcongr
      exacts [le_max_left _ _, norm_snd_le u, norm_snd_le v]
    · have h1 := hB' x ⟨hx, mem_closedBall_zero_iff.2 (max_le_max (norm_fst_le_one hx) hxR)⟩
      exact hle (h1.trans (le_max_right _ _)) u v

end BareCurves
