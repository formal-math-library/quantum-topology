/-
A Morse function made linear in a chart about a point of a splitting cut.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Node
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthInsertion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Functions linear near a point of a cut

If near a point the cut of a splitting is the function less a constant, and in a chart centred
there its negative side is that of the first coordinate, then the function is changed near the
point to a multiple of that coordinate plus the constant, keeping the field, the negative side of
the cut and the genus.

## Main results

* `Bridge.Stable.exists_blend`: the change in Euclidean space;
* `Bridge.Stable.exists_isSplitting_eq_coord`: the change on a manifold.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace Bridge.Stable

open Canon Canon.BirthModel

/-- A function with the sign of the first coordinate is changed to a multiple of it near the
origin, keeping the sign and increasing along a field along which it increases at the origin. -/
theorem exists_blend {F : Space → ℝ} {O : Set Space} (hO : IsOpen O) (h0 : (0 : Space) ∈ O)
    (hF : ContDiffOn ℝ ∞ F O) (hsign : ∀ y ∈ O, F y < 0 ↔ y 0 < 0) {W : Space → Space}
    (hW : ContinuousAt W 0) (hpos : 0 < fderiv ℝ F 0 (W 0)) :
    ∃ (a r : ℝ) (E : Space → ℝ) (K : Set Space), 0 < a ∧ 0 < r ∧ IsCompact K ∧ K ⊆ O ∧
      ball 0 r ⊆ K ∧ ContDiff ℝ ∞ E ∧ (∀ y ∉ K, E y = 0) ∧
      (∀ y ∈ ball (0 : Space) r, F y + E y = a * y 0) ∧
      (∀ y ∈ O, F y + E y < 0 ↔ F y < 0) ∧
      ∀ y ∈ K, 0 < fderiv ℝ F y (W y) + fderiv ℝ E y (W y) := by
  have hdiff : ∀ y ∈ O, DifferentiableAt ℝ F y := fun y hy =>
    (hF.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hy)
  set v₀ : Space := EuclideanSpace.single 0 1
  have hv₀ : v₀ 0 = 1 := by simp [v₀]
  -- the function vanishes on the plane
  have hzero : ∀ y ∈ O, y 0 = 0 → F y = 0 := fun y hy hy0 => by
    refine le_antisymm ?_ (not_lt.1 fun h => ((hsign y hy).1 h).ne hy0)
    have hc : Tendsto (fun t : ℝ => y + t • v₀) (𝓝[<] 0) (𝓝 y) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun t : ℝ => y + t • v₀).tendsto' 0 y (by simp))
    refine le_of_tendsto ((hdiff y hy).continuousAt.tendsto.comp hc) ?_
    filter_upwards [hc (hO.mem_nhds hy), self_mem_nhdsWithin] with t ht (ht0 : t < 0)
    exact ((hsign _ ht).2 (by simpa [hy0, hv₀] using ht0)).le
  set L := fderiv ℝ F 0
  have hline : ∀ v : Space, HasDerivAt (fun t : ℝ => F (t • v)) (L v) 0 := fun v =>
    (hdiff 0 h0).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v) (by simp)
  have hLker : ∀ v : Space, v 0 = 0 → L v = 0 := fun v hv => by
    refine (hline v).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [((by fun_prop : Continuous fun t : ℝ => t • v).tendsto' 0 (0 : Space)
      (by simp)) (hO.mem_nhds h0)] with t ht
    exact hzero _ ht (by simp [hv])
  set a := L v₀ with ha_def
  have hL : ∀ v, L v = a * v 0 := fun v => by
    have := hLker (v - v 0 • v₀) (by simp [hv₀])
    rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at this
    rw [this]; ring
  have hF0 : F 0 = 0 := hzero 0 h0 rfl
  have ha : 0 < a := by
    refine lt_of_le_of_ne ?_ fun h => hpos.ne' (by rw [hL (W 0), ← h, zero_mul])
    have hs := ((hasDerivAt_iff_tendsto_slope.1 (hline v₀)).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Iio 0) fun t (ht : t < 0) => (ht.ne : t ≠ 0)))
    refine ge_of_tendsto hs ?_
    filter_upwards [(tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun t : ℝ => t • v₀).tendsto' 0 (0 : Space) (by simp)))
      (hO.mem_nhds h0), self_mem_nhdsWithin] with t ht (ht0 : t < 0)
    have := (hsign _ ht).2 (by simpa [hv₀] using ht0)
    rw [slope_def_field]
    simp only [zero_smul, hF0, sub_zero]
    exact (div_pos_of_neg_of_neg this ht0).le
  -- the cut-off
  let b : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (b.contDiff.continuous_fderiv (n := 1) one_ne_zero)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set B := ‖W 0‖ + 1
  have hB : 0 < B := by positivity
  set m := L (W 0)
  have hm : 0 < m := hpos
  set ε := m / (4 * (1 + 2 * C) * B) with hε
  have hε0 : 0 < ε := by positivity
  have hdF : ContinuousAt (fderiv ℝ F) 0 :=
    (hF.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds h0)
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1
    ((hO.eventually_mem h0).and
      ((hdF.eventually (closedBall_mem_nhds L hε0)).and
        ((hW.norm.eventually (eventually_le_nhds (show ‖W 0‖ < B by simp [B]))).and
          ((L.continuous.continuousAt.comp hW).eventually
            (eventually_gt_nhds (show m / 2 < L (W 0) by linarith))))))
  set r := δ / 4
  have hr : 0 < r := by positivity
  have hest : ∀ y ∈ ball (0 : Space) δ, |F y - L y| ≤ ε * ‖y‖ := fun y hy => by
    have := (convex_ball (0 : Space) δ).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (fun z hz => hdiff z (hδs z hz).1)
      (fun z hz => by simpa [dist_eq_norm] using (hδs z hz).2.1) (mem_ball_self hδ) hy
    simpa [hF0, Real.norm_eq_abs] using this
  have hKδ : closedBall (0 : Space) (2 * r) ⊆ ball 0 δ :=
    closedBall_subset_ball (by simp only [r]; linarith)
  set β : Space → ℝ := fun y => b (r⁻¹ • y) with hβ
  have hβ' : ContDiff ℝ ∞ β := b.contDiff.comp (contDiff_const_smul _)
  have hβ0 : ∀ y ∉ closedBall (0 : Space) (2 * r), β y = 0 := fun y hy => by
    rw [mem_closedBall_zero_iff, not_le] at hy
    refine b.zero_of_le_dist ?_
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← div_eq_inv_mul,
      le_div_iff₀ hr]
    exact hy.le
  set E : Space → ℝ := fun y => β y * (L y - F y) with hE
  have hE' : ContDiff ℝ ∞ E := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ ball (0 : Space) δ
    · exact hβ'.contDiffAt.mul (L.contDiff.contDiffAt.sub
        ((hF.contDiffAt (hO.mem_nhds (hδs y hy).1))))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds fun h => hy (hKδ h)] with z hz
      simp [hE, hβ0 z hz]
  refine ⟨a, r, E, closedBall 0 (2 * r), ha, hr, isCompact_closedBall _ _,
    fun y hy => (hδs y (hKδ hy)).1, ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith)), hE', fun y hy => by simp [hE, hβ0 y hy], fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · have : β y = 1 := b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← div_eq_inv_mul, div_le_iff₀ hr]
      simpa [b] using (mem_ball_zero_iff.1 hy).le))
    simp [hE, this, hL]
  · have e : F y + E y = (1 - β y) * F y + β y * (a * y 0) := by
      simp only [hE, hL]; ring
    have h1 : 0 ≤ β y := b.nonneg
    have h2 : β y ≤ 1 := b.le_one
    rw [e]
    by_cases hy0 : F y < 0
    · refine iff_of_true ?_ hy0
      have h3 : a * y 0 < 0 := mul_neg_of_pos_of_neg ha ((hsign y hy).1 hy0)
      rcases h1.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith
    · refine iff_of_false (not_lt.2 ?_) hy0
      have h3 : 0 ≤ a * y 0 := mul_nonneg ha.le (not_lt.1 fun h => hy0 ((hsign y hy).2 h))
      push Not at hy0
      exact add_nonneg (mul_nonneg (by linarith) hy0) (mul_nonneg h1 h3)
  · obtain ⟨hyO, hdy, hWy, hLy⟩ := hδs y (hKδ hy)
    have hWy' : ‖W y‖ ≤ B := hWy
    have hdist : ‖fderiv ℝ F y - L‖ ≤ ε := by simpa [dist_eq_norm] using hdy
    have hby := (b.contDiff (n := 1)).differentiable one_ne_zero (r⁻¹ • y)
    have hβd : HasFDerivAt β
        ((fderiv ℝ b (r⁻¹ • y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ Space)) y :=
      hby.hasFDerivAt.comp y (r⁻¹ • ContinuousLinearMap.id ℝ Space).hasFDerivAt
    have hEd := (hβd.mul (L.hasFDerivAt.sub (hdiff y hyO).hasFDerivAt)).fderiv
    have he : fderiv ℝ F y (W y) + fderiv ℝ E y (W y) = L (W y) +
        ((1 - β y) * (fderiv ℝ F y - L) (W y) +
          (L y - F y) * (r⁻¹ * fderiv ℝ b (r⁻¹ • y) (W y))) := by
      rw [show E = β * (⇑L - F) from rfl, hEd]
      simp
      ring
    have h1 : |(fderiv ℝ F y - L) (W y)| ≤ ε * B :=
      ((fderiv ℝ F y - L).le_opNorm (W y)).trans
        (mul_le_mul hdist hWy' (norm_nonneg _) hε0.le)
    have h2 : |fderiv ℝ b (r⁻¹ • y) (W y)| ≤ C * B :=
      ((fderiv ℝ b (r⁻¹ • y)).le_opNorm (W y)).trans
        (mul_le_mul (hC _) hWy' (norm_nonneg _) hC0)
    have h3 : |L y - F y| ≤ ε * (2 * r) := by
      rw [abs_sub_comm]
      exact (hest y (hKδ hy)).trans (mul_le_mul_of_nonneg_left
        (mem_closedBall_zero_iff.1 hy) hε0.le)
    have h4 : |(1 - β y) * (fderiv ℝ F y - L) (W y)| ≤ ε * B := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans h1
      rw [abs_le]
      exact ⟨by linarith [b.le_one (x := r⁻¹ • y)], by linarith [b.nonneg (x := r⁻¹ • y)]⟩
    have h5 : |(L y - F y) * (r⁻¹ * fderiv ℝ b (r⁻¹ • y) (W y))| ≤ 2 * ε * C * B := by
      rw [abs_mul, abs_mul, abs_inv, abs_of_pos hr]
      refine (mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
        (by positivity)).trans_eq ?_
      field_simp
    have h6 : ε * B * (1 + 2 * C) = m / 4 := by
      rw [hε]; field_simp
    rw [he]
    have h7 : ε * B + 2 * ε * C * B = m / 4 := by rw [← h6]; ring
    have h8 : m / 2 < L (W y) := hLy
    linarith [(abs_le.1 h4).1, (abs_le.1 h5).1]

variable {M : ClosedOrientedManifold 3}

/-- A smooth function of coordinates with support in a compact part of the chart, extended by
zero, is smooth. -/
theorem contMDiff_indicator_comp_chart {e : OpenPartialHomeomorph M.carrier Space}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier) {E : Space → ℝ} (hE : ContDiff ℝ ∞ E)
    {K : Set Space} (hK : IsCompact K) (hKe : K ⊆ e.target) (h0 : ∀ y ∉ K, E y = 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (e.source.indicator fun x => E (e x)) :=
  contMDiff_of_tsupport fun x hx => by
    have hxe : x ∈ e.source := by
      obtain ⟨y, hy, rfl⟩ := closure_minimal (t := e.symm '' K) (fun z hz => by
        have hze := mem_of_indicator_ne_zero hz
        exact ⟨e z, by_contra fun h => hz (by rw [indicator_of_mem hze, h0 _ h]), e.left_inv hze⟩)
        (hK.image_of_continuousOn (e.continuousOn_symm.mono hKe)).isClosed hx
      exact e.map_target (hKe hy)
    exact (hE.contMDiff.contMDiffAt.comp x
      (contMDiffAt_of_mem_maximalAtlas he hxe)).congr_of_eventuallyEq
        (eventually_of_mem (e.open_source.mem_nhds hxe) fun y hy => indicator_of_mem hy _)

/-- Near a point of the cut of a splitting at which the cut is the function less a constant, the
function becomes a multiple of the coordinate which cuts out the same side, with the same field,
side and genus. -/
theorem exists_isSplitting_eq_coord {f h : M.carrier → ℝ}
    {X : M.carrier → EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hs : IsSplitting f X h)
    (hf : IsMorseFunction (𝓡 3) f) {e : OpenPartialHomeomorph M.carrier Space}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier) {x : M.carrier} (hx : x ∈ e.source)
    (hex : e x = 0) (hside : ∀ y ∈ e.source, h y < 0 ↔ e y 0 < 0)
    (hlevel : h =ᶠ[𝓝 x] fun y => f y - c) :
    ∃ (G k : M.carrier → ℝ) (a : ℝ) (N : Set M.carrier), IsMorseFunction (𝓡 3) G ∧
      IsSplitting G X k ∧ {y | k y < 0} = {y | h y < 0} ∧
      splittingGenus G = splittingGenus f ∧ 0 < a ∧ N ∈ 𝓝 x ∧ N ⊆ e.source ∧
      ∀ y ∈ N, k y = G y - c ∧ k y = a * e y 0 := by
  classical
  -- the chart in which the cut is the function less the constant
  obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.1 (inter_mem (e.open_source.mem_nhds hx) hlevel)
  set e₁ := e.restrOpen U hU
  have he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    e₁.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).mono inter_subset_left)
      ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left)
  have hx₁ : x ∈ e₁.source := ⟨hx, hxU⟩
  have hlev : ∀ y ∈ e₁.source, h y = f y - c := fun y hy => (hUs hy.2).2
  have h0 : (0 : Space) ∈ e₁.target := hex ▸ e₁.map_source hx₁
  have hsymm0 : e₁.symm 0 = x := by rw [← hex]; exact e₁.left_inv hx₁
  set F : Space → ℝ := fun z => h (e₁.symm z)
  have hF : ContDiffOn ℝ ∞ F e₁.target := contMDiffOn_iff_contDiffOn.1
    (hs.cut.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he₁))
  have hsign : ∀ z ∈ e₁.target, F z < 0 ↔ z 0 < 0 := fun z hz => by
    refine (hside _ (e₁.map_target hz).1).trans ?_
    rw [show e (e₁.symm z) = z from e₁.right_inv hz]
  set W : Space → Space := fun z => differential (𝓡 3) (𝓡 3) e₁ (e₁.symm z) (X (e₁.symm z))
  have hWc : ContinuousOn W e₁.target := by
    have h1 := ((contMDiffOn_of_mem_maximalAtlas he₁).continuousOn_tangentMapWithin
      (by simp) e₁.open_source.uniqueMDiffOn).comp
        hs.pseudoGradient.contMDiff_field.continuous.continuousOn fun y hy => hy
    have h2 := (contMDiff_snd_tangentBundle_modelSpace Space (𝓡 3)
      (n := ∞)).continuous.comp_continuousOn h1
    refine (h2.comp e₁.continuousOn_symm fun z hz => e₁.map_target hz).congr fun z hz => ?_
    show _ = mfderivWithin (𝓡 3) (𝓡 3) e₁ e₁.source (e₁.symm z) (X (e₁.symm z))
    rw [mfderivWithin_of_isOpen e₁.open_source (e₁.map_target hz)]
    rfl
  have hdiffF : ∀ z ∈ e₁.target, DifferentiableAt ℝ F z := fun z hz =>
    (hF.differentiableOn (by simp)).differentiableAt (e₁.open_target.mem_nhds hz)
  have hW : ∀ y ∈ e₁.source, W (e₁ y) = differential (𝓡 3) (𝓡 3) e₁ y (X y) := fun y hy => by
    simp only [W, e₁.left_inv hy]
  have hh0 : h x = 0 := by
    refine le_antisymm ?_ (not_lt.1 fun hlt => ((hside x hx).1 hlt).ne (by simp [hex]))
    by_contra! hlt
    have hc : Tendsto (fun t : ℝ => e₁.symm (t • EuclideanSpace.single (0 : Fin 3) 1))
        (𝓝[<] 0) (𝓝 x) := by
      have h1 : Tendsto (fun t : ℝ => t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          (𝓝[<] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun t : ℝ =>
          t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).tendsto' 0 0 (by simp))
      exact hsymm0 ▸ (e₁.symm.continuousAt h0).tendsto.comp h1
    obtain ⟨t, ⟨ht, htt⟩, ht0⟩ :=
      (((hc.eventually ((hs.cut.contMDiff.continuous.tendsto x).eventually
      (eventually_gt_nhds hlt))).and ((tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun t : ℝ =>
          t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).tendsto' 0 0 (by simp)))
        (e₁.open_target.mem_nhds h0))).and self_mem_nhdsWithin).exists
    have := (hsign _ htt).2 (by simpa using ht0)
    exact absurd ht (not_lt.2 this.le)
  obtain ⟨a, r, E, K, ha, hr, hK, hKO, hrK, hE, hEK, hEr, hEs, hEd⟩ := exists_blend
    e₁.open_target h0 hF hsign (hWc.continuousAt (e₁.open_target.mem_nhds h0)) (by
      have := hs.cut.pos x hh0
      rw [MorseDynamics.differential_apply_of_eq_comp he₁ hx₁
        (hex ▸ hdiffF 0 h0 : DifferentiableAt ℝ F (e₁ x))
        (fun y hy => by simp only [F, e₁.left_inv hy]), ← hW x hx₁,
        show e₁ x = 0 from hex] at this
      exact this)
  set D : M.carrier → ℝ := e₁.source.indicator fun y => E (e₁ y)
  have hD : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D := contMDiff_indicator_comp_chart he₁ hE hK hKO hEK
  set G : M.carrier → ℝ := fun y => f y + D y
  set k : M.carrier → ℝ := fun y => h y + D y
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := hf.1.add hD
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := hs.cut.contMDiff.add hD
  set K' := e₁.symm '' K
  have hK' : IsClosed K' := (hK.image_of_continuousOn (e₁.continuousOn_symm.mono hKO)).isClosed
  have hKs : K' ⊆ e₁.source := image_subset_iff.2 fun z hz => e₁.map_target (hKO hz)
  have hDK : ∀ y ∉ K', D y = 0 := fun y hy => by
    by_cases hys : y ∈ e₁.source
    · rw [show D y = E (e₁ y) from indicator_of_mem hys _]
      exact hEK _ fun h => hy ⟨_, h, e₁.left_inv hys⟩
    · exact indicator_of_notMem hys _
  have hGev : ∀ y ∉ K', G =ᶠ[𝓝 y] f := fun y hy => by
    filter_upwards [hK'.isOpen_compl.mem_nhds hy] with z hz
    simp [G, hDK z hz]
  have hkev : ∀ y ∉ K', k =ᶠ[𝓝 y] h := fun y hy => by
    filter_upwards [hK'.isOpen_compl.mem_nhds hy] with z hz
    simp [k, hDK z hz]
  have hkeq : ∀ y ∈ e₁.source, k y = F (e₁ y) + E (e₁ y) := fun y hy => by
    simp only [k, F, D, indicator_of_mem hy, e₁.left_inv hy]
  have hkG : ∀ y ∈ e₁.source, k y = G y - c := fun y hy => by
    simp only [k, G, hlev y hy]; ring
  have hrate : ∀ y ∈ K', 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) G y (X y) ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k y (X y) := fun y hy => by
    have hys := hKs hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hd : DifferentiableAt ℝ F z := hdiffF z (hKO hz)
    have hd' : DifferentiableAt ℝ E z := hE.differentiable (by simp) z
    have hez : e₁ (e₁.symm z) = z := e₁.right_inv (hKO hz)
    constructor
    · rw [MorseDynamics.differential_apply_of_eq_comp he₁ hys (g := fun w => F w + E w + c)
        (by rw [hez]; exact (hd.add hd').add_const c)
        (fun w hw => by rw [← hkeq w hw, hkG w hw]; ring), ← hW _ hys, hez,
        fderiv_add_const, fderiv_fun_add hd hd']
      exact hEd z hz
    · rw [MorseDynamics.differential_apply_of_eq_comp he₁ hys (g := fun w => F w + E w)
        (by rw [hez]; exact hd.add hd') hkeq, ← hW _ hys, hez, fderiv_fun_add hd hd']
      exact hEd z hz
  have hnc : ∀ y ∈ K', ¬IsCriticalPoint (𝓡 3) G y := fun y hy hc =>
    (hrate y hy).1.ne' (DFunLike.congr_fun hc.2 (X y))
  have hncf : ∀ y ∈ K', ¬IsCriticalPoint (𝓡 3) f y := fun y hy hc => by
    refine (hrate y hy).1.ne' ?_
    rw [hs.pseudoGradient.eq_zero y hc]
    exact map_zero _
  have hcrit : ∀ y, IsCriticalPoint (𝓡 3) G y ↔ IsCriticalPoint (𝓡 3) f y := fun y => by
    by_cases hy : y ∈ K'
    · exact iff_of_false (hnc y hy) (hncf y hy)
    · exact isCriticalPoint_iff_of_eventuallyEq (hGev y hy)
  have hmorse : IsMorseFunction (𝓡 3) G := by
    refine ⟨hG, fun y hy => ?_⟩
    have hyK : y ∉ K' := fun h => hnc y h hy
    exact (hf.2 y ((hcrit y).1 hy)).congr_of_eventuallyEq (hGev y hyK)
  have hhess : ∀ y, IsCriticalPoint (𝓡 3) f y →
      chartHessian (𝓡 3) G y = chartHessian (𝓡 3) f y :=
    fun y hy => chartHessian_congr (hGev y fun h => hncf y h hy)
  have hsets : ∀ P : (Space →L[ℝ] Space →L[ℝ] ℝ) → Prop,
      {y | IsCriticalPoint (𝓡 3) G y ∧ P (chartHessian (𝓡 3) G y)} =
        {y | IsCriticalPoint (𝓡 3) f y ∧ P (chartHessian (𝓡 3) f y)} := fun P => by
    ext y
    simp only [mem_ofPred_eq, hcrit y]
    exact and_congr_right fun hy => by rw [hhess y hy]
  have hlow : ∀ y, IsLowCritical G y ↔ IsLowCritical f y := fun y =>
    Set.ext_iff.1 (hsets fun H => ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Space,
      ∀ v, v ≠ 0 → 0 < H (L v) (L v)) y
  have hneg : ∀ y, k y < 0 ↔ h y < 0 := fun y => by
    by_cases hy : y ∈ e₁.source
    · rw [hkeq y hy, hEs _ (e₁.map_source hy)]
      simp only [F, e₁.left_inv hy]
    · simp only [k, D, indicator_of_notMem hy, add_zero]
  refine ⟨G, k, a, e₁.source ∩ e₁ ⁻¹' ball 0 r, hmorse,
    ⟨⟨hs.pseudoGradient.contMDiff_field, fun y hy =>
      hs.pseudoGradient.eq_zero y ((hcrit y).1 hy), fun y hy => ?_⟩, ⟨hk, fun y hy => ?_⟩,
      fun y hy => ?_⟩, Set.ext hneg, ?_, ha,
    (e₁.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hx₁, ?_⟩, fun y hy => hy.1.1,
    fun y hy => ⟨hkG y hy.1, ?_⟩⟩
  · by_cases hyK : y ∈ K'
    · exact (hrate y hyK).1
    · rw [Canon.differential_congr (hGev y hyK)]
      exact hs.pseudoGradient.pos y fun hc => hy ((hcrit y).2 hc)
  · by_cases hyK : y ∈ K'
    · exact (hrate y hyK).2
    · rw [Canon.differential_congr (hkev y hyK)]
      exact hs.cut.pos y ((hkev y hyK).self_of_nhds ▸ hy)
  · rw [hneg, hlow]
    exact hs.neg_iff y ((hcrit y).1 hy)
  · simp only [splittingGenus]
    rw [show {p | IsLowCritical G p} = {p | IsLowCritical f p} from Set.ext hlow,
      hsets fun H => ∀ v : Space, v ≠ 0 → 0 < H v v]
  · show e x ∈ ball (0 : Space) r
    rw [hex]
    exact mem_ball_self hr
  · rw [hkeq y hy.1]
    exact hEr _ hy.2

end Bridge.Stable

end
