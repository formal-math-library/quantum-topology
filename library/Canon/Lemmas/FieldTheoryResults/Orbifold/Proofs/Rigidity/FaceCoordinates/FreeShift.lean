/-
The coordinates at a free end shifted to a collar.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.AxisChart
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FreeChange

/-!
# Coordinates shifted at a free end

A germ `Φ` of coordinates on half space that fixes the plane to first order is extended by a
homeomorphism `Ψ`.  Arbitrarily small changes `K` with `K = Φ` near the origin leave the
composites `Ψ⁻¹ ∘ K` advancing along the axis: these are the coordinates of the straightened end.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_freeEnd_shift`
-/

open Set Filter Metric Function RibbonGraphB
open scoped Topology ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

/-- A homeomorphism is inverted once differentiably where it is once differentiable with bijective
differential. -/
theorem contDiffAt_homeomorph_symm (K : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ) {x : ℝ × ℝ × ℝ}
    (hK : ContDiffAt ℝ 1 K x) (hb : Bijective (fderiv ℝ K x)) :
    ContDiffAt ℝ 1 K.symm (K x) ∧
      fderiv ℝ K.symm (K x) = ContinuousLinearMap.inverse (fderiv ℝ K x) ∧
      Bijective (fderiv ℝ K.symm (K x)) := by
  set A : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
    (LinearEquiv.ofBijective (fderiv ℝ K x).toLinearMap hb).toContinuousLinearEquiv
  have hA : (A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) = fderiv ℝ K x := ContinuousLinearMap.ext fun _ => rfl
  have hd : HasFDerivAt K (A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) x :=
    hA ▸ (hK.differentiableAt one_ne_zero).hasFDerivAt
  have hx : K.toOpenPartialHomeomorph.symm (K x) = x := K.symm_apply_apply x
  have hc : ContDiffAt ℝ 1 K.symm (K x) :=
    K.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ _) (by rw [hx]; exact hd)
      (by rw [hx]; exact hK)
  have hs : HasFDerivAt K.symm (A.symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (K x) :=
    K.toOpenPartialHomeomorph.hasFDerivAt_symm (mem_univ _) (by rw [hx]; exact hd)
  refine ⟨hc, ?_, ?_⟩
  · rw [hs.fderiv, ← hA, ContinuousLinearMap.inverse_equiv]
  · rw [hs.fderiv]
    exact A.symm.bijective

/-- The open half space above the plane is where its closed one is a neighbourhood. -/
theorem halfSpace_mem_nhds {x : ℝ × ℝ × ℝ} (hx : 0 < x.2.2) :
    {y : ℝ × ℝ × ℝ | 0 ≤ y.2.2} ∈ 𝓝 x :=
  mem_of_superset ((isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).mem_nhds
    hx)
    fun y (hy : 0 < y.2.2) => hy.le

/-- **Advancing beside a segment.**  Between the identity and a map that fixes the plane and goes
up the maps have an open neighbourhood which, followed by inverses near that of the end, carries
the axis and the first direction to advancing pairs. -/
theorem exists_advancing_segment {D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ}
    (hfix : ∀ a b, D (a, b, 0) = (a, b, 0)) (hpos : 0 < (D (0, 0, 1)).2.2) :
    ∃ U V : Set ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ), IsOpen U ∧ V ∈ 𝓝 D ∧
      (∀ c ∈ Icc (0 : ℝ) 1, (1 - c) • ContinuousLinearMap.id ℝ _ + c • D ∈ U) ∧
      (∀ A ∈ U, Bijective A) ∧ (∀ B ∈ V, Bijective B) ∧
      ∀ A ∈ U, ∀ B ∈ V, IsAdvancing (ContinuousLinearMap.inverse B (A (0, 0, 1)))
        (ContinuousLinearMap.inverse B (A (1, 0, 0))) := by
  have hbij : ∀ A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ, A.det ≠ 0 → Bijective A := fun A hA => by
    have hi : Injective (A : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) := LinearMap.ker_eq_bot.1 (by
      by_contra h
      exact hA (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h))
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  set seg : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := fun c =>
    (1 - c) • ContinuousLinearMap.id ℝ _ + c • D with hseg
  have hsfix : ∀ c a b, seg c (a, b, 0) = (a, b, 0) := fun c a b => by
    simp [hseg, hfix]
    constructor <;> ring
  have hspos : ∀ c ∈ Icc (0 : ℝ) 1, 0 < (seg c (0, 0, 1)).2.2 := fun c hc => by
    have e : (seg c (0, 0, 1)).2.2 = (1 - c) + c * (D (0, 0, 1)).2.2 := by simp [hseg]
    rw [e]
    rcases hc.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · nlinarith [hc.2]
  have hdec : ∀ (A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (x : ℝ × ℝ × ℝ),
      (∀ a b, A (a, b, 0) = (a, b, 0)) → A x = (x.1, x.2.1, 0) + x.2.2 • A (0, 0, 1) := by
    intro A x hA
    conv_lhs => rw [show x = (x.1, x.2.1, 0) + x.2.2 • (0, 0, 1) by ext <;> simp]
    rw [map_add, map_smul, hA]
  have hdet : ∀ c ∈ Icc (0 : ℝ) 1, (seg c).det ≠ 0 := fun c hc h0 => by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero
        (f := (seg c : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)) h0).ne'
    have hAx : seg c x = 0 := hx
    rw [hdec _ x (hsfix c)] at hAx
    have h3 : x.2.2 = 0 := by
      simpa [(hspos c hc).ne'] using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hAx
    rw [h3, zero_smul, add_zero] at hAx
    exact hx0 (Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) hAx :)
      (Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hAx :) h3))
  have hD1 : seg 1 = D := by simp [hseg]
  have hDbij : Bijective D := hD1 ▸ hbij _ (hdet 1 (right_mem_Icc.2 zero_le_one))
  set Di := ContinuousLinearMap.inverse D
  let E : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
    (LinearEquiv.ofBijective D.toLinearMap hDbij).toContinuousLinearEquiv
  have hE : (E : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) = D := ContinuousLinearMap.ext fun _ => rfl
  have hDi : Di = E.symm := by
    rw [← ContinuousLinearMap.inverse_equiv E, hE]
  let Ω : Set (((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)) :=
    {x | x.1.det ≠ 0 ∧ IsAdvancing (x.2 (x.1 (0, 0, 1))) (x.2 (x.1 (1, 0, 0)))}
  have hΩ : IsOpen Ω := (isOpen_ne_fun (ContinuousLinearMap.continuous_det.comp continuous_fst)
    continuous_const).inter (isOpen_advancing.preimage
      (((continuous_snd.clm_apply (continuous_fst.clm_apply continuous_const))).prodMk
        (continuous_snd.clm_apply (continuous_fst.clm_apply continuous_const))))
  have hsub : (seg '' Icc 0 1) ×ˢ {Di} ⊆ Ω := by
    rintro ⟨A, B⟩ ⟨⟨c, hc, rfl⟩, rfl : B = Di⟩
    refine ⟨hdet c hc, ?_⟩
    have hinv : ∀ y, D (Di y) = y := fun y => by
      rw [hDi, ← hE]
      exact E.apply_symm_apply y
    have h1 : Di (seg c (1, 0, 0)) = (1, 0, 0) := hDbij.1 (by rw [hinv, hsfix, hfix])
    have h3 : 0 < (Di (seg c (0, 0, 1))).2.2 := by
      have h := hinv (seg c (0, 0, 1))
      rw [hdec D _ hfix] at h
      replace h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, zero_add] at h
      nlinarith [hspos c hc, h]
    refine ⟨h3, ?_⟩
    rw [h1, det3_sheetDir_e1]
    linarith
  obtain ⟨U, N, hU, hN, hKU, hDN, hUN⟩ := generalized_tube_lemma
    (isCompact_Icc.image (f := seg) (by fun_prop)) isCompact_singleton hΩ hsub
  refine ⟨U, {B | B.det ≠ 0 ∧ ContinuousLinearMap.inverse B ∈ N}, hU, ?_,
    fun c hc => hKU ⟨c, hc, rfl⟩, fun A hA => hbij A (hUN (mk_mem_prod hA (hDN rfl))).1,
    fun B hB => hbij B hB.1, fun A hA B hB => (hUN (mk_mem_prod hA hB.2)).2⟩
  refine (ContinuousLinearMap.continuous_det.continuousAt.eventually_ne
    (hD1 ▸ hdet 1 (right_mem_Icc.2 zero_le_one))).and ?_
  have hc : ContinuousAt ContinuousLinearMap.inverse D :=
    hE ▸ (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) E).continuousAt
  exact hc.eventually_mem (hN.mem_nhds (hDN rfl))

/-- **The coordinates shifted at a free end.** -/
theorem exists_freeEnd_shift {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hΦ : ContDiffOn ℝ 1 Φ (ball 0 R ∩ {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2})) (h0 : Φ 0 = 0)
    (hplane : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R, x.2.2 = 0 → (Φ x).2.2 = 0)
    {D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} (hD : HasFDerivWithinAt Φ D {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2} 0)
    (hfix : ∀ a b, D (a, b, 0) = (a, b, 0)) (hpos : 0 < (D (0, 0, 1)).2.2) :
    ∃ (Ψ : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ) (R₁ R₂ : ℝ), 0 < R₁ ∧ R₁ ≤ R ∧ 0 < R₂ ∧
      (∀ x, 0 < x.2.2 ↔ 0 < (Ψ x).2.2) ∧
      (∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R₁, 0 ≤ x.2.2 → Ψ x = Φ x) ∧
      (∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R₂, Ψ.symm p ∈ ball (0 : ℝ × ℝ × ℝ) R₁) ∧
      ∀ ρ, 0 < ρ → ρ < R₂ → ∃ (K : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ) (b : ℝ × ℝ → ℝ × ℝ),
        (∀ x, ρ < ‖x‖ → K x = x) ∧ (∀ x, 0 < x.2.2 ↔ 0 < (K x).2.2) ∧
        (∀ x, x.2.2 = 0 → K x = (x.1 + (b (x.1, x.2.1)).1, x.2.1 + (b (x.1, x.2.1)).2, 0)) ∧
        (∀ᶠ x in 𝓝 (0 : ℝ × ℝ × ℝ), 0 ≤ x.2.2 → K x = Φ x) ∧
        (∀ p : ℝ × ℝ × ℝ, 0 < p.2.2 → ContDiffAt ℝ 1 K p ∧ Bijective (fderiv ℝ K p)) ∧
        (∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R₂, 0 < p.2.2 →
          ContDiffAt ℝ 1 (Ψ.symm ∘ K) p ∧
          IsAdvancing (fderiv ℝ (Ψ.symm ∘ K) p (0, 0, 1))
            (fderiv ℝ (Ψ.symm ∘ K) p (1, 0, 0))) ∧
        ContDiff ℝ 1 b ∧ b 0 = 0 ∧ fderiv ℝ b 0 = 0 ∧ (∀ u, ρ < ‖u‖ → b u = 0) ∧
        ∀ u, ‖fderiv ℝ b u‖ ≤ 1 / 2 := by
  obtain ⟨U, V, hU, hV, hseg, hUbij, hVbij, hadv⟩ := exists_advancing_segment hfix hpos
  set H : Set (ℝ × ℝ × ℝ) := {x | 0 ≤ x.2.2}
  obtain ⟨Ψ, b₀, -, hΨpos, hΨplane, hΨΦ, -, -, -, hb0, -, -, -⟩ :=
    exists_freeEnd_change hR hΦ h0 hplane hD hfix hpos hU hseg one_pos
  have hΨ0 : Ψ 0 = 0 := by
    rw [hΨplane 0 rfl]
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.mk_zero_zero, hb0, add_zero]
  -- derivatives near the end
  have hud : UniqueDiffOn ℝ (ball (0 : ℝ × ℝ × ℝ) R ∩ H) :=
    inter_comm H (ball 0 R) ▸ (uniqueDiffOn_convex
      (convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
      ⟨(0, 0, 1), mem_interior_iff_mem_nhds.2 (halfSpace_mem_nhds (by norm_num))⟩).inter isOpen_ball
  have h0R : (0 : ℝ × ℝ × ℝ) ∈ ball 0 R ∩ H := ⟨mem_ball_self hR, le_refl (0 : ℝ)⟩
  have hDd : fderivWithin ℝ Φ (ball 0 R ∩ H) 0 = D :=
    (hD.mono inter_subset_right).fderivWithin (hud 0 h0R)
  have hnear : ∀ᶠ x in 𝓝[ball (0 : ℝ × ℝ × ℝ) R ∩ H] 0,
      fderivWithin ℝ Φ (ball 0 R ∩ H) x ∈ V :=
    ((hΦ.continuousOn_fderivWithin hud le_rfl) 0 h0R).tendsto.eventually_mem (hDd ▸ hV)
  rw [eventually_nhdsWithin_iff] at hnear
  obtain ⟨R₁, hR₁, hR₁R⟩ : ∃ R₁ > (0 : ℝ), R₁ ≤ R ∧ ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R₁, 0 ≤ x.2.2 →
      Ψ x = Φ x ∧ fderivWithin ℝ Φ (ball 0 R ∩ H) x ∈ V := by
    obtain ⟨R₁, hR₁, h⟩ := Metric.eventually_nhds_iff_ball.1
      ((hΨΦ.and hnear).and (eventually_mem_set.2 (ball_mem_nhds (0 : ℝ × ℝ × ℝ) hR)))
    exact ⟨min R₁ R, lt_min hR₁ hR, min_le_right _ _, fun x hx hx0 => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := h x (ball_subset_ball (min_le_left _ _) hx)
      exact ⟨h1 hx0, h2 ⟨h3, hx0⟩⟩⟩
  obtain ⟨hR₁R, hR₁Φ⟩ := hR₁R
  obtain ⟨R₂, hR₂, hsmall⟩ : ∃ R₂ > (0 : ℝ), ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R₂,
      Ψ.symm p ∈ ball (0 : ℝ × ℝ × ℝ) R₁ :=
    Metric.eventually_nhds_iff_ball.1 ((Ψ.symm.continuous.tendsto' 0 0 (by
      conv_lhs => rw [← hΨ0, Homeomorph.symm_apply_apply])).eventually_mem
        (ball_mem_nhds 0 hR₁))
  have hinvd : ∀ q ∈ ball (0 : ℝ × ℝ × ℝ) R₂, 0 < q.2.2 → ContDiffAt ℝ 1 Ψ.symm q ∧
      ∃ B ∈ V, fderiv ℝ Ψ.symm q = ContinuousLinearMap.inverse B := fun q hq hq0 => by
    set x := Ψ.symm q
    have hx : x ∈ ball (0 : ℝ × ℝ × ℝ) R₁ := hsmall q hq
    have hx0 : 0 < x.2.2 := (hΨpos x).2 (by rwa [Ψ.apply_symm_apply])
    have hxR : x ∈ ball (0 : ℝ × ℝ × ℝ) R := ball_subset_ball hR₁R hx
    have hs : ball (0 : ℝ × ℝ × ℝ) R ∩ H ∈ 𝓝 x :=
      inter_mem (isOpen_ball.mem_nhds hxR) (halfSpace_mem_nhds hx0)
    have hev : ⇑Ψ =ᶠ[𝓝 x] Φ := by
      filter_upwards [isOpen_ball.mem_nhds hx, halfSpace_mem_nhds hx0] with y hy hy0
      exact (hR₁Φ y hy hy0).1
    have hB : fderiv ℝ Ψ x ∈ V := by
      rw [hev.fderiv_eq, ← fderivWithin_of_mem_nhds hs]
      exact (hR₁Φ x hx hx0.le).2
    obtain ⟨hc, hd, -⟩ := contDiffAt_homeomorph_symm Ψ
      ((hΦ.contDiffAt hs).congr_of_eventuallyEq hev) (hVbij _ hB)
    rw [Ψ.apply_symm_apply] at hc hd
    exact ⟨hc, _, hB, hd⟩
  refine ⟨Ψ, R₁, R₂, hR₁, hR₁R, hR₂, hΨpos, fun x hx hx0 => (hR₁Φ x hx hx0).1, hsmall,
    fun ρ hρ hρR => ?_⟩
  obtain ⟨K, b, hKfix, hKpos, hKplane, hKΦ, hKc, hKU, hb, hb0, hdb, hbs, hbd⟩ :=
    exists_freeEnd_change hR hΦ h0 hplane hD hfix hpos hU hseg hρ
  have hK : ∀ p : ℝ × ℝ × ℝ, 0 < p.2.2 → ContDiffAt ℝ 1 K p ∧ fderiv ℝ K p ∈ U := fun p hp =>
    ⟨hKc.contDiffAt (halfSpace_mem_nhds hp), by
      rw [← fderivWithin_of_mem_nhds (halfSpace_mem_nhds hp)]
      exact hKU p hp.le⟩
  refine ⟨K, b, hKfix, hKpos, hKplane, hKΦ, fun p hp => ⟨(hK p hp).1, hUbij _ (hK p hp).2⟩,
    fun p hp hp0 => ?_, hb, hb0, hdb, hbs, hbd⟩
  have hKp : K p ∈ ball (0 : ℝ × ℝ × ℝ) R₂ := by
    rcases lt_or_ge ρ ‖p‖ with h | h
    · rwa [hKfix p h]
    · rw [mem_ball_zero_iff]
      by_contra h'
      have h1 : ρ < ‖K p‖ := hρR.trans_le (not_lt.1 h')
      exact (h.trans_lt h1).ne (congrArg _ (K.injective (hKfix _ h1)).symm)
  obtain ⟨hc, B, hB, hd⟩ := hinvd _ hKp ((hKpos p).1 hp0)
  refine ⟨hc.comp p (hK p hp0).1, ?_⟩
  rw [fderiv_comp p (hc.differentiableAt one_ne_zero) ((hK p hp0).1.differentiableAt one_ne_zero),
    hd]
  exact hadv _ (hK p hp0).2 _ hB

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
