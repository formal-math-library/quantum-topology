/-
A compact set above the middle level pushed below it along the trajectories.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Swept.Along
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Manifold.SmoothFlow

/-!
# Pushing below the level

The flow of a field `-ρ • w`, with `ρ` non-negative and of compact support in the interior away
from the zeros, moves points along the field and downwards.  When `ρ` is positive along the
trajectories from a compact set above the level down to the level, a time of the flow moves that
set below the level.

## Main results

* `Sutured.Nice.exists_movesAlong_slowDown`: the flow of such a field.
* `Sutured.Nice.IsLevel.exists_pushBelow`: the compact set is pushed below the level.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Filter Function

noncomputable section

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ}

omit [T2Space M] in
/-- The time along a height flow by which a point goes back with the speed `ρ`. -/
theorem exists_slowTime {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Θ : ℝ → M → M}
    (hΘ : IsHeightFlow v f Θ) {ρ : M → ℝ} (hρ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ ρ) (z : M) :
    ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ ∀ u, HasDerivAt τ (-ρ (Θ (τ u) z)) u := by
  set a : ℝ → ℝ := fun r => -ρ (Θ r z)
  set R : M → ℝ := fun q => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) ρ q (v q) with hR
  have hRc : Continuous R :=
    ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp
      ((hρ.contMDiff_tangentMap (m := ∞) (by simp)).comp hΘ.contMDiff_field)).continuous
  obtain ⟨B, hB⟩ := (isCompact_range hRc).isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := (isCompact_range hρ.continuous).isBounded.exists_norm_le
  have hd : ∀ r, HasDerivAt a (-R (Θ r z)) r := fun r =>
    (Manifold.hasDerivAt_comp_of_hasMFDerivAt ((hρ _).mdifferentiableAt (by simp))
      (hΘ.isMIntegralCurve z r)).neg
  have ha : LipschitzWith B.toNNReal a :=
    lipschitzWith_of_nnnorm_deriv_le (fun r => (hd r).differentiableAt) fun r => by
      rw [(hd r).deriv, ← NNReal.coe_le_coe, coe_nnnorm, norm_neg]
      exact (hB _ ⟨_, rfl⟩).trans (Real.le_coe_toNNReal B)
  obtain ⟨τ, hτ0, hτ⟩ := SmoothFlow.exists_flow ha (C := C.toNNReal) fun r => by
    rw [norm_neg]
    exact (hC _ ⟨_, rfl⟩).trans (Real.le_coe_toNNReal C)
  exact ⟨fun u => τ u 0, hτ0 0, hτ 0⟩

omit [CompactSpace M] [T2Space M] in
/-- A diffeomorphism that takes a field to non-negative multiples of itself at points arbitrarily
near a point does so at that point. -/
theorem exists_smul_of_frequently (g : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M) (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) {z : M} (hz0 : w (g z) ≠ 0)
    (hfr : ∃ᶠ y in 𝓝 z, ∃ r : ℝ, 0 ≤ r ∧ mfderiv (𝓡∂ 3) (𝓡∂ 3) g y (w y) = r • w (g y)) :
    ∃ r : ℝ, 0 ≤ r ∧ mfderiv (𝓡∂ 3) (𝓡∂ 3) g z (w z) = r • w (g z) := by
  set e := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡∂ 3)) (g z)
  have hAc : Continuous fun y => (⟨g y, mfderiv (𝓡∂ 3) (𝓡∂ 3) g y (w y)⟩ :
      TangentBundle (𝓡∂ 3) M) :=
    ((g.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hw).continuous
  have hBc : Continuous fun y => (⟨g y, w (g y)⟩ : TangentBundle (𝓡∂ 3) M) :=
    hw.continuous.comp g.continuous
  set A : M → EuclideanSpace ℝ (Fin 3) := fun y =>
    (e ⟨g y, mfderiv (𝓡∂ 3) (𝓡∂ 3) g y (w y)⟩).2
  set B : M → EuclideanSpace ℝ (Fin 3) := fun y => (e ⟨g y, w (g y)⟩).2
  have hmem : ∀ᶠ y in 𝓝 z, g y ∈ e.baseSet := g.continuous.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (g z)))
  have hsrc : ∀ v : TangentSpace (𝓡∂ 3) (g z), (⟨g z, v⟩ : TangentBundle (𝓡∂ 3) M) ∈ e.source :=
    fun v => e.mem_source.2 (FiberBundle.mem_baseSet_trivializationAt' (g z))
  have hA : ContinuousAt A z :=
    continuous_snd.continuousAt.comp (ContinuousAt.comp
      (f := fun y => (⟨g y, mfderiv (𝓡∂ 3) (𝓡∂ 3) g y (w y)⟩ : TangentBundle (𝓡∂ 3) M))
      (e.continuousAt (hsrc _)) hAc.continuousAt)
  have hB : ContinuousAt B z :=
    continuous_snd.continuousAt.comp (ContinuousAt.comp
      (f := fun y => (⟨g y, w (g y)⟩ : TangentBundle (𝓡∂ 3) M))
      (e.continuousAt (hsrc _)) hBc.continuousAt)
  have hlin : ∀ y, g y ∈ e.baseSet → ∀ (r : ℝ) (v : TangentSpace (𝓡∂ 3) (g y)),
      (e ⟨g y, r • v⟩).2 = r • (e ⟨g y, v⟩).2 := fun y hy r v => (e.linear ℝ hy).map_smul r v
  have hz : g z ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (g z)
  have hB0 : B z ≠ 0 := by
    intro h0
    refine hz0 ?_
    have h1 : e.continuousLinearEquivAt ℝ (g z) hz (w (g z)) = 0 := h0
    exact (map_eq_zero_iff _ (ContinuousLinearEquiv.injective _)).1 h1
  set r := inner ℝ (A z) (B z) / inner ℝ (B z) (B z)
  have hquot : ∀ y (s : ℝ), A y = s • B y → B y ≠ 0 →
      inner ℝ (A y) (B y) / inner ℝ (B y) (B y) = s := fun y s hs hy => by
    rw [hs, real_inner_smul_left, mul_div_assoc, div_self (by simpa using hy), mul_one]
  have hq : ContinuousAt (fun y => inner ℝ (A y) (B y) / inner ℝ (B y) (B y)) z :=
    (hA.inner hB).div (hB.inner hB) (by simpa using hB0)
  have hfr' : ∃ᶠ y in 𝓝 z, 0 ≤ inner ℝ (A y) (B y) / inner ℝ (B y) (B y) ∧
      A y - (inner ℝ (A y) (B y) / inner ℝ (B y) (B y)) • B y = 0 :=
    (hfr.and_eventually (hmem.and (hB.eventually_ne hB0))).mono
      fun y ⟨⟨s, hs, he⟩, hy, hy0⟩ => by
        have hs' : A y = s • B y := by
          show (e ⟨g y, _⟩).2 = s • (e ⟨g y, _⟩).2
          rw [he]
          exact hlin y hy s _
        rw [hquot y s hs' hy0]
        exact ⟨hs, sub_eq_zero.2 hs'⟩
  have hr : 0 ≤ r := ge_of_tendsto_of_frequently hq (hfr'.mono fun y hy => hy.1)
  have heq : A z - r • B z ∈ ({0} : Set (EuclideanSpace ℝ (Fin 3))) :=
    isClosed_singleton.mem_of_frequently_of_tendsto (hfr'.mono fun y hy => hy.2)
      (hA.sub (hq.smul hB))
  refine ⟨r, hr, ?_⟩
  apply (e.continuousLinearEquivAt ℝ (g z) hz).injective
  rw [map_smul]
  exact sub_eq_zero.1 heq

/-- **The flow of `-ρ • w` moves along the field.** -/
theorem exists_movesAlong_slowDown (h : IsHeightField w f) {s : ℝ}
    {ρ : M → ℝ} (hρ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ ρ) (hρ0 : ∀ z, 0 ≤ ρ z) {K : Set M}
    (hK : IsCompact K) (hKi : K ⊆ (𝓡∂ 3).interior M) (hρK : support ρ ⊆ K)
    (hKs : ∀ z ∈ K, |f z| ≤ s) (hKw : ∀ z ∈ K, w z ≠ 0) {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Θ : ℝ → M → M}
    (hΘ : IsHeightFlow v f Θ) (hv : ∀ q, |f q| ≤ s → v q = w q) :
    ∃ G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => G a.1 a.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => (G a.1).symm a.2) ∧
      (∀ z, G 0 z = z) ∧ (∀ u, MovesAlong w (G u)) ∧
      ∀ z, ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ (∀ u, HasDerivAt τ (-ρ (Θ (τ u) z)) u) ∧
        ∀ u, G u z = Θ (τ u) z := by
  classical
  set X : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => (-ρ q) • w q with hX
  have hXs : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      fun q => (⟨q, X q⟩ : TangentBundle (𝓡∂ 3) M) := hρ.neg.smul_section h.contMDiff_field
  have hX0 : ∀ q, ρ q = 0 → X q = 0 := fun q hq => by simp [hX, hq]
  obtain ⟨Γ, hΓs, hΓ0, hΓc, hΓadd, -, -, hΓu⟩ := Manifold.exists_contMDiff_flow hXs hK
    (fun x hx => hKi hx) fun x hx => hX0 x (by by_contra hne; exact hx (hρK hne))
  have hneg : ∀ u z, Γ (-u) (Γ u z) = z := fun u z => by
    rw [← hΓadd, neg_add_cancel, hΓ0]
  have hneg' : ∀ u z, Γ u (Γ (-u) z) = z := fun u z => by
    rw [← hΓadd, add_neg_cancel, hΓ0]
  let G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M := fun u =>
    { toFun := Γ u
      invFun := Γ (-u)
      left_inv := hneg u
      right_inv := hneg' u
      contMDiff_toFun := hΓs.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hΓs.comp (contMDiff_const.prodMk contMDiff_id) }
  -- each point goes along its orbit
  have horb : ∀ z, ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ (∀ u, HasDerivAt τ (-ρ (Θ (τ u) z)) u) ∧
      ∀ u, G u z = Θ (τ u) z := fun z => by
    obtain ⟨τ, hτ0, hτ⟩ := exists_slowTime hΘ hρ z
    refine ⟨τ, hτ0, hτ, fun u => ?_⟩
    have hc : IsMIntegralCurve (fun u => Θ (τ u) z) X := fun u => by
      have h1 := (hΘ.isMIntegralCurve z (τ u)).comp u (hτ u).hasFDerivAt.hasMFDerivAt
      refine h1.congr_mfderiv ?_
      refine ContinuousLinearMap.ext_ring ?_
      show ((1 : ℝ) • -ρ (Θ (τ u) z)) • v (Θ (τ u) z) = (1 : ℝ) • X (Θ (τ u) z)
      rw [one_smul, one_smul, hX]
      by_cases h0 : ρ (Θ (τ u) z) = 0
      · simp [h0]
      · rw [hv _ (hKs _ (hρK h0))]
    have h2 := hΓu (fun u => Θ (τ u) z) (-(|u| + 1)) (|u| + 1)
      ⟨by linarith [abs_nonneg u], by linarith [abs_nonneg u]⟩ (hc.isMIntegralCurveOn _) u
      (abs_lt.1 (lt_add_one _))
    simp only [hτ0, hΘ.map_zero] at h2
    exact h2.symm
  have hfix : ∀ z, ρ z = 0 → ∀ u, G u z = z := fun z hz u => by
    have h2 := hΓu (fun _ => z) (-(|u| + 1)) (|u| + 1)
      ⟨by linarith [abs_nonneg u], by linarith [abs_nonneg u]⟩
      ((isMIntegralCurve_const (hX0 z hz)).isMIntegralCurveOn _) u (abs_lt.1 (lt_add_one _))
    exact h2.symm
  have hne : ∀ z, ρ z ≠ 0 → ∀ u, ρ (G u z) ≠ 0 := fun z hz u h0 => by
    have h2 := hfix _ h0 (-u)
    rw [show G (-u) (G u z) = z from hneg u z] at h2
    exact hz (h2 ▸ h0)
  have hρb : ∀ z ∈ (𝓡∂ 3).boundary M, ρ z = 0 := fun z hz => by
    by_contra hne
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint z).1 (hKi (hρK hne)) hz
  refine ⟨G, hΓs, hΓs.comp (contMDiff_fst.neg.prodMk contMDiff_snd), hΓ0, fun u => ⟨fun z hz =>
    hfix z (hρb z hz) u, fun z => ?_, fun z hz => ?_⟩, horb⟩
  · -- the segment is a curve of the field
    by_cases hz : ρ z = 0
    · exact ⟨0, fun _ => z, by
        rw [uIcc_self]; exact Manifold.isMIntegralCurveOn_singleton _ _ _, rfl, (hfix z hz u).symm⟩
    obtain ⟨τ, hτ0, hτ, he⟩ := horb z
    refine ⟨τ u, fun r => Θ r z, fun r hr => ?_, hΘ.map_zero z, (he u).symm⟩
    have hτc : Continuous τ := continuous_iff_continuousAt.2 fun x => (hτ x).continuousAt
    obtain ⟨x, -, rfl⟩ := intermediate_value_uIcc (a := 0) (b := u) hτc.continuousOn
      (by rwa [hτ0])
    have := (hΘ.isMIntegralCurve z (τ x)).hasMFDerivWithinAt (s := uIcc 0 (τ u))
    rwa [hv _ (hKs _ (hρK (show ρ (Θ (τ x) z) ≠ 0 by rw [← he]; exact hne z hz x)))] at this
  · by_cases hw0 : w z = 0
    · have hρz : ρ z = 0 := by
        by_contra hρz
        exact hKw z (hρK hρz) hw0
      exact ⟨1, one_pos, by rw [hw0, map_zero, hfix z hρz u, hw0, smul_zero]⟩
    have hw' : w (G u z) ≠ 0 := by
      by_cases hz0 : ρ z = 0
      · rw [hfix z hz0 u]; exact hw0
      · exact hKw _ (hρK (hne z hz0 u))
    have hcurve : ∀ y, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r => Γ r y) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X y)) := fun y => by
      have h2 := hΓc y 0
      refine h2.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      show (1 : ℝ) • (show EuclideanSpace ℝ (Fin 3) from X (Γ 0 y)) =
        (1 : ℝ) • (show EuclideanSpace ℝ (Fin 3) from X y)
      rw [hΓ0]
    have hgroup : ∀ y, mfderiv (𝓡∂ 3) (𝓡∂ 3) (G u) y (X y) = X (G u y) := fun y => by
      have hd := ((G u).mdifferentiable (by simp) y).hasMFDerivAt
      have h1 := HasMFDerivAt.comp (f := fun r => Γ r y) (g := G u) (0 : ℝ)
        (g' := mfderiv (𝓡∂ 3) (𝓡∂ 3) (G u) y) (by rw [hΓ0]; exact hd) (hcurve y)
      rw [show ((G u : M → M) ∘ fun r => Γ r y) = fun r => Γ r (G u y) from funext fun r => by
        show Γ u (Γ r y) = Γ r (Γ u y)
        rw [← hΓadd, ← hΓadd, add_comm]] at h1
      have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 (hcurve (G u y))) (1 : ℝ)
      change mfderiv (𝓡∂ 3) (𝓡∂ 3) (G u) y ((1 : ℝ) • X y) = (1 : ℝ) • X (G u y) at h3
      rwa [one_smul, one_smul] at h3
    have hpos : ∀ y, ρ y ≠ 0 → ∃ r : ℝ, 0 < r ∧
        mfderiv (𝓡∂ 3) (𝓡∂ 3) (G u) y (w y) = r • w (G u y) := fun y hy => by
      refine ⟨ρ (G u y) / ρ y, div_pos ((hρ0 _).lt_of_ne' (hne y hy u))
        ((hρ0 y).lt_of_ne' hy), ?_⟩
      have h1 := hgroup y
      simp only [hX, map_smul] at h1
      have h2 := congrArg (fun x => (-ρ y)⁻¹ • x) h1
      simp only [smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 hy), one_smul] at h2
      rw [h2]
      congr 1
      field_simp
    by_cases hcl : z ∈ closure (support ρ)
    · obtain ⟨r, hr, he⟩ := exists_smul_of_frequently (G u) h.contMDiff_field hw'
        ((mem_closure_iff_frequently.1 hcl).mono fun y hy =>
          (hpos y hy).imp fun r hr => ⟨hr.1.le, hr.2⟩)
      refine ⟨r, hr.lt_of_ne fun h0 => hw0 ?_, he⟩
      rw [← h0, zero_smul] at he
      exact (((G u).isLocalDiffeomorph z).mfderivToContinuousLinearEquiv
        (by simp)).injective (he.trans (map_zero _).symm)
    · refine ⟨1, one_pos, ?_⟩
      have hev : (G u : M → M) =ᶠ[𝓝 z] id := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with y hy
        exact hfix y (by by_contra h0; exact hy (subset_closure h0)) u
      rw [hev.mfderiv_eq, mfderiv_id, one_smul]
      show w z = _
      rw [hev.eq_of_nhds]
      rfl

/-- **A compact set above the level is pushed below it.** -/
theorem IsLevel.exists_pushBelow {X : Type*} [TopologicalSpace X] {ι : X → M}
    (hι : IsLevel ι f) (h : IsHeightField w f) {Q : Set M} (hQ : IsCompact Q)
    (hQi : Q ⊆ (𝓡∂ 3).interior M)
    (hQp : ∀ q ∈ Q, 0 ≤ f q ∧ ∃ t p, (t, q) ∈ path w ι p) :
    ∃ G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => G a.1 a.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => (G a.1).symm a.2) ∧
      (∀ z, G 0 z = z) ∧ (∀ u, MovesAlong w (G u)) ∧
      ∀ q, q ∈ Q ∨ f q < 0 → f (G 1 q) < 0 := by
  -- a level above the set and a bound for the times
  obtain ⟨s₁, hs₁, hs11, hQs⟩ : ∃ s₁, 0 ≤ s₁ ∧ s₁ < 1 ∧ ∀ q ∈ Q, f q ≤ s₁ := by
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, one_pos, by simp⟩
    · obtain ⟨q₀, hq₀, hmax⟩ := hQ.exists_isMaxOn hne h.contMDiff_height.continuous.continuousOn
      exact ⟨f q₀, (hQp q₀ hq₀).1, (abs_lt.1 (h.abs_lt_one (hQi hq₀))).2, fun q hq => hmax hq⟩
  obtain ⟨s, hs, hs1⟩ := exists_between hs11
  have hs0 : 0 ≤ s := hs₁.trans hs.le
  obtain ⟨v, Θ, hΘ, hv, -⟩ := h.exists_flow s hs0 hs1
  have hQabs : ∀ q ∈ Q, |f q| ≤ s := fun q hq => by
    rw [abs_of_nonneg (hQp q hq).1]
    exact (hQs q hq).trans hs.le
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ q ∈ Q, ∀ t p, (t, q) ∈ path w ι p → t ≤ T := by
    refine hQ.induction_on (p := fun A => ∃ T : ℝ, ∀ q ∈ A, ∀ t p, (t, q) ∈ path w ι p → t ≤ T)
      ⟨0, by simp⟩ (fun A B hAB ⟨T, hT⟩ => ⟨T, fun q hq => hT q (hAB hq)⟩) ?_ ?_
    · rintro A B ⟨T, hT⟩ ⟨T', hT'⟩
      exact ⟨max T T', fun q hq t p hp => hq.elim (fun h1 => (hT q h1 t p hp).trans (le_max_left ..))
        fun h1 => (hT' q h1 t p hp).trans (le_max_right ..)⟩
    · intro q hq
      obtain ⟨-, t, p, hp⟩ := hQp q hq
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (hι.eventually_mem_of_path h hp (h.abs_lt_one (hQi hq))
        univ_mem one_pos), t + 1, fun y hy t' p' hp' => by
          linarith [(abs_lt.1 (hy t' p' hp').2).2]⟩
  -- the speed
  set K₁ := (fun a : ℝ × M => Θ a.1 a.2) '' (Icc (-T) 0 ×ˢ Q) ∩ f ⁻¹' Icc 0 s₁
  have hK₁ : IsCompact K₁ :=
    ((isCompact_Icc.prod hQ).image hΘ.continuous_flow).inter_right
      (isClosed_Icc.preimage h.contMDiff_height.continuous)
  set Ω := {y | y ∈ (𝓡∂ 3).interior M ∧ |f y| < s ∧ v y ≠ 0}
  have hΩo : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    filter_upwards [(Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds hy.1,
      (continuous_abs.comp h.contMDiff_height.continuous).continuousAt.eventually
        (eventually_lt_nhds hy.2.1), hΘ.eventually_field_ne_zero hy.2.2] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hK₁Ω : K₁ ⊆ Ω := by
    rintro _ ⟨⟨⟨r, q⟩, ⟨-, hq⟩, rfl⟩, hr⟩
    obtain ⟨-, t, p, hp⟩ := hQp q hq
    have h0 : f (ι p) = 0 := hι.height_eq p
    refine ⟨(hΘ.mem_interior_iff r q).2 (hQi hq), ?_, hΘ.field_flow_ne_zero ?_ r⟩
    · rw [abs_of_nonneg hr.1]
      exact hr.2.trans_lt hs
    · rw [← (hι.mem_path_iff h hΘ hv (hQabs q hq)).1 hp]
      refine hΘ.field_flow_ne_zero ?_ t
      rw [hv _ (by rw [h0, abs_zero]; exact hs0)]
      exact h.ne_zero _ h0
  obtain ⟨U, hUo, hK₁U, hUΩ, hUc⟩ :=
    exists_open_between_and_isCompact_closure hK₁ hΩo hK₁Ω
  obtain ⟨ρ, hρU, hρs, hρ0⟩ := hUo.exists_contMDiff_support_eq (I := 𝓡∂ 3) (n := ⊤)
  obtain ⟨G, hGs, hGs', hG0, hGa, horb⟩ := exists_movesAlong_slowDown h hρs hρ0 hUc
    (fun y hy => (hUΩ hy).1) (hρU.le.trans subset_closure) (fun y hy => (hUΩ hy).2.1.le)
    (fun y hy => by rw [← hv y (hUΩ hy).2.1.le]; exact (hUΩ hy).2.2) hΘ hv
  have hanti : ∀ z, Antitone fun u => f (G u z) := fun z => by
    obtain ⟨τ, -, hτ, he⟩ := horb z
    have h1 : Antitone τ := antitone_of_hasDerivAt_nonpos hτ fun u => neg_nonpos.2 (hρ0 _)
    simp only [he]
    exact (hΘ.monotone_height z).comp_antitone h1
  -- each point of the set gets below
  have hdown : ∀ q ∈ Q, ∃ u, 0 ≤ u ∧ f (G u q) < 0 := fun q hq => by
    by_contra hcon
    push Not at hcon
    obtain ⟨τ, hτ0, hτ, he⟩ := horb q
    obtain ⟨h0q, t, p, hp⟩ := hQp q hq
    have hpq := (hι.mem_path_iff h hΘ hv (hQabs q hq)).1 hp
    have hτa : Antitone τ := antitone_of_hasDerivAt_nonpos hτ fun u => neg_nonpos.2 (hρ0 _)
    have hback : Θ (-t) q = ι p := by rw [← hpq, hΘ.flow_neg_flow]
    have ht0 : 0 ≤ t := not_lt.1 fun ht => h0q.not_gt (hι.height_neg h hp ht)
    have hvq : v q ≠ 0 :=
      (hK₁Ω ⟨⟨(0, q), ⟨⟨by linarith [hT q hq t p hp], le_rfl⟩, hq⟩, hΘ.map_zero q⟩,
        h0q, hQs q hq⟩).2.2
    have hin : ∀ u, 0 ≤ u → τ u ∈ Icc (-t) 0 := fun u hu => by
      refine ⟨le_of_not_gt fun hlt => ?_, hτ0 ▸ hτa hu⟩
      have := hΘ.strictMono_height hvq hlt
      simp only [hback, hι.height_eq, ← he] at this
      linarith [hcon u hu]
    obtain ⟨c, hc, hcρ⟩ : ∃ c > 0, ∀ r ∈ Icc (-t) 0, c ≤ ρ (Θ r q) := by
      rcases (Icc (-t) 0).eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, by simp [he]⟩
      obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne
        (hρs.continuous.comp (hΘ.continuous_orbit q)).continuousOn
      refine ⟨_, (hρ0 _).lt_of_ne' ?_, fun r hr => hmin hr⟩
      refine (hρU.symm.subset (hK₁U ⟨⟨(r₀, q), ⟨⟨?_, hr₀.2⟩, hq⟩, rfl⟩, ?_, ?_⟩) :
        Θ r₀ q ∈ support ρ)
      · linarith [hr₀.1, hT q hq t p hp]
      · have := hΘ.monotone_height q hr₀.1
        simp only [hback, hι.height_eq] at this
        exact this
      · have := hΘ.monotone_height q hr₀.2
        simp only [hΘ.map_zero] at this
        exact this.trans (hQs q hq)
    set u₀ := t / c + 1
    have hu₀ : 0 ≤ u₀ := by
      have := (hin 0 le_rfl).1
      rw [hτ0] at this
      have : 0 ≤ t / c := div_nonneg (by linarith) hc.le
      positivity
    have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 u₀) (C := -c)
      (continuous_iff_continuousAt.2 fun x => (hτ x).continuousAt).continuousOn
      (fun x _ => (hτ x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hτ x).deriv]
        exact neg_le_neg (hcρ _ (hin x hx.1.le)))
      0 (left_mem_Icc.2 hu₀) u₀ (right_mem_Icc.2 hu₀) hu₀
    have h2 := (hin u₀ hu₀).1
    rw [hτ0, sub_zero, sub_zero] at hmvt
    have : c * u₀ = t + c := by simp only [u₀]; field_simp
    nlinarith
  choose! u hu hdu using hdown
  obtain ⟨F, hFQ, hF⟩ := hQ.elim_nhds_subcover (fun q => {y | f (G (u q) y) < 0}) fun q hq =>
    (isOpen_lt (h.contMDiff_height.continuous.comp (G (u q)).continuous) continuous_const).mem_nhds
      (hdu q hq)
  obtain ⟨N, hN⟩ := (F.image u).exists_le
  set N' := max N 0
  refine ⟨fun r => G (r * N'), hGs.comp ((contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd),
    hGs'.comp ((contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd),
    fun z => by simp [hG0], fun r => hGa _, fun q hq => ?_⟩
  show f (G (1 * N') q) < 0
  rw [one_mul]
  rcases hq with hq | hq
  · obtain ⟨q', hq', hlt⟩ := mem_iUnion₂.1 (hF hq)
    exact lt_of_le_of_lt (hanti q ((hN _ (Finset.mem_image_of_mem u hq')).trans
      (le_max_left _ _))) hlt
  · have := hanti q (le_max_right N 0)
    simp only [hG0] at this
    exact lt_of_le_of_lt this hq

end Sutured.Nice
