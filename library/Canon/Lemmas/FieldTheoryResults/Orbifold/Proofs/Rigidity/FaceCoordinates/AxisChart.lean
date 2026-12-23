/-
Charts of space along a curve and open conditions on linear maps at its point on a plane.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.PointSmoothing
import Canon.RibbonGraph.Boundary

/-!
# Charts along a curve through a plane

A smooth curve is, near one of its points, the axis of a diffeomorphism of space with given
columns across it.  At a point where a curve crosses a plane transversally the conditions on its
velocity and framing, that the first goes up and that with the direction of the middle sheet they
have positive determinant, are open and hold along the segment from the identity to a linear map
that fixes the plane and makes the velocity vertical.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.sheetDir`: the middle sheet at a face.
* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.IsAdvancing`: a velocity and a framing that go up,
  framed by the sheets.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_axis_chart`
* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_advancing_nhds`
-/

open Set Filter Function Metric RibbonGraphB
open scoped Topology ContDiff Manifold NNReal

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

/-- The direction of the middle sheet at a face, in the coordinates `(u, v, depth)`. -/
def sheetDir : ℝ × ℝ × ℝ :=
  (1, -2, 0)

/-- A velocity and a framing which go up and are framed by the sheets. -/
def IsAdvancing (δ v : ℝ × ℝ × ℝ) : Prop :=
  0 < δ.2.2 ∧ 0 < det3 δ sheetDir v

/-- Advancing is open. -/
theorem isOpen_advancing : IsOpen {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | IsAdvancing p.1 p.2} := by
  have h1 : Continuous fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => p.1.2.2 := continuous_fst.snd.snd
  have h2 : Continuous fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => det3 p.1 sheetDir p.2 := by
    simp only [det3, sheetDir]
    fun_prop
  exact (isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2)

theorem det3_sheetDir_add_smul (δ v : ℝ × ℝ × ℝ) (c : ℝ) :
    det3 δ sheetDir (v + c • δ) = det3 δ sheetDir v := by
  simp [det3, sheetDir]
  ring

theorem det3_sheetDir_combination (δ v w : ℝ × ℝ × ℝ) (a b : ℝ) :
    det3 δ sheetDir (a • v + b • w) = a * det3 δ sheetDir v + b * det3 δ sheetDir w := by
  simp [det3, sheetDir]
  ring

/-- The first direction of the plane frames an ascending velocity positively. -/
theorem det3_sheetDir_e1 (δ : ℝ × ℝ × ℝ) : det3 δ sheetDir (1, 0, 0) = 2 * δ.2.2 := by
  simp [det3, sheetDir]
  ring

/-- **Advancing along a segment.**  A linear map that fixes the plane, makes the velocity `δ`
vertical and the framing `v` the first direction up to the velocity has open neighbourhoods of
the segment to it from the identity and of `(δ, v)` on which all maps are bijective and the pairs
are carried to advancing ones. -/
theorem exists_advancing_nhds {D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ}
    (hD : ∀ a b, D (a, b, 0) = (a, b, 0)) {δ v : ℝ × ℝ × ℝ} (hδ : 0 < δ.2.2)
    (hDδ : D δ = (0, 0, 1)) {c : ℝ} (hv : v = (1, 0, 0) + c • δ) :
    ∃ U : Set ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ), IsOpen U ∧
      (∀ a ∈ Icc (0 : ℝ) 1, (1 - a) • ContinuousLinearMap.id ℝ _ + a • D ∈ U) ∧
      (∀ A ∈ U, Bijective A) ∧
      ∀ᶠ p in 𝓝 (δ, v), ∀ A ∈ U, IsAdvancing (A p.1) (A p.2) := by
  set seg : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := fun a =>
    (1 - a) • ContinuousLinearMap.id ℝ _ + a • D with hseg
  have hK : IsCompact (seg '' Icc 0 1) := isCompact_Icc.image (by fun_prop)
  let Ω : Set (((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :=
    {x | x.1.det ≠ 0 ∧ IsAdvancing (x.1 x.2.1) (x.1 x.2.2)}
  have hΩ : IsOpen Ω := (isOpen_ne_fun (ContinuousLinearMap.continuous_det.comp continuous_fst)
    continuous_const).inter (isOpen_advancing.preimage
      (((continuous_fst.clm_apply continuous_snd.fst)).prodMk
        (continuous_fst.clm_apply continuous_snd.snd)))
  have hbij : ∀ A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ, A.det ≠ 0 → Bijective A := fun A hA => by
    have hi : Injective (A : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) := LinearMap.ker_eq_bot.1 (by
      by_contra h
      exact hA (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h))
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  have hsub : (seg '' Icc 0 1) ×ˢ {(δ, v)} ⊆ Ω := by
    rintro ⟨A, p⟩ ⟨⟨a, ha, rfl⟩, rfl : p = (δ, v)⟩
    set A := seg a
    have hfix : ∀ x y, A (x, y, 0) = (x, y, 0) := fun x y => by
      simp [A, hseg, hD]
      constructor <;> ring
    have h3 : 0 < (A δ).2.2 := by
      have e : (A δ).2.2 = (1 - a) * δ.2.2 + a := by simp [A, hseg, hDδ]
      rw [e]
      rcases ha.1.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [ha.2]
    refine ⟨fun h0 => ?_, h3, ?_⟩
    · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (LinearMap.bot_lt_ker_of_det_eq_zero (f := (A : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)) h0).ne'
      have e : x = ((x - (x.2.2 / δ.2.2) • δ).1, (x - (x.2.2 / δ.2.2) • δ).2.1, 0) +
          (x.2.2 / δ.2.2) • δ := by
        ext <;> simp
        field_simp
      have hAx : A x = 0 := hx
      rw [e, map_add, map_smul, hfix] at hAx
      have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hAx
      simp [h3.ne'] at h1
      rcases h1 with h1 | h1
      · have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hAx
        have h4 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hAx
        simp [h1] at h2 h4
        exact hx0 (Prod.ext h2 (Prod.ext h4 h1))
      · exact hδ.ne' h1
    · show 0 < det3 (A δ) sheetDir (A v)
      rw [hv, map_add, map_smul, hfix, det3_sheetDir_add_smul, det3_sheetDir_e1]
      positivity
  obtain ⟨U, V, hU, hV, hKU, hvV, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hΩ hsub
  refine ⟨U, hU, fun a ha => hKU ⟨a, ha, rfl⟩,
    fun A hA => hbij A (hUV (mk_mem_prod hA (hvV rfl))).1, ?_⟩
  filter_upwards [hV.mem_nhds (hvV rfl)] with p hp A hA
  exact (hUV (mk_mem_prod hA hp)).2

/-- **A chart along a curve.** -/
theorem exists_axis_chart {S : ℝ → ℝ × ℝ × ℝ} (hS : ContDiff ℝ ∞ S) (a b : ℝ × ℝ × ℝ)
    (hbij : Bijective fun x : ℝ × ℝ × ℝ => x.1 • a + x.2.1 • b + x.2.2 • deriv S 0) :
    ∃ (c : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)) (r : ℝ), 0 < r ∧
      (∀ t, |t| < r → c (0, 0, t) = S t) ∧
      ∀ t, |t| < r → ∀ x, fderiv ℝ c (0, 0, t) x = x.1 • a + x.2.1 • b + x.2.2 • deriv S t := by
  let L₀ : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ :=
    { toFun := fun x => x.1 • a + x.2.1 • b + x.2.2 • deriv S 0
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun c x => by simp [smul_add, smul_smul] }
  let L : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
    (LinearEquiv.ofBijective L₀ hbij).toContinuousLinearEquiv
  have hL : ∀ x, L x = x.1 • a + x.2.1 • b + x.2.2 • deriv S 0 := fun x => rfl
  let d : ℝ → ℝ × ℝ × ℝ := fun t => L.symm (S t - S 0 - t • deriv S 0)
  have hd : ContDiff ℝ ∞ d :=
    L.symm.contDiff.comp ((hS.sub contDiff_const).sub (contDiff_id.smul contDiff_const))
  have hd0 : d 0 = 0 := by simp [d]
  have hdd : fderiv ℝ d 0 = 0 := by
    have h := ((hS.differentiable (by simp) 0).hasDerivAt.sub_const (S 0)).fun_sub
      ((hasDerivAt_id (0 : ℝ)).smul_const (deriv S 0))
    simp only [id_eq, one_smul, sub_self] at h
    have h' : HasDerivAt d (L.symm 0) 0 := L.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
    rw [map_zero] at h'
    rw [h'.hasFDerivAt.fderiv]
    ext
    · simp
    · simp
    · simp
  obtain ⟨C, hC0, hcut⟩ := exists_scaled_cutoff (E := ℝ)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hd.continuous_fderiv (by simp)).continuousAt.norm.eventually
      (Iio_mem_nhds (show ‖fderiv ℝ d 0‖ < 1 / (2 * (C + 1)) by rw [hdd, norm_zero]; positivity)))
  obtain ⟨β, hβ, hβ01, hβ1, hβs, hβd⟩ := hcut (r₀ / 2) (by linarith)
  let u : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => β x.2.2 • d x.2.2
  have hu : ContDiff ℝ ∞ u := (hβ.comp contDiff_snd.snd).smul (hd.comp contDiff_snd.snd)
  have hsmall : ∀ x, ‖fderiv ℝ u x‖₊ ≤ 1 / 2 := fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    push_cast
    have hp : ‖fderiv ℝ (fun s => β s • d s) x.2.2‖ ≤ 1 / 2 := by
      rw [fderiv_fun_smul (hβ.differentiable (by simp) _) (hd.differentiable (by simp) _)]
      by_cases hx : x.2.2 ∈ tsupport β
      · have hb : x.2.2 ∈ closedBall (0 : ℝ) (r₀ / 2) := hβs hx
        have hb' : closedBall (0 : ℝ) (r₀ / 2) ⊆ ball 0 r₀ :=
          closedBall_subset_ball (by linarith)
        have hval : ‖d x.2.2‖ ≤ 1 / (2 * (C + 1)) * (r₀ / 2) := by
          have h := (convex_closedBall (0 : ℝ) (r₀ / 2)).norm_image_sub_le_of_norm_fderiv_le
            (fun y _ => hd.differentiable (by simp) y) (fun y hy => (hball y (hb' hy)).le)
            (mem_closedBall_self (by linarith)) hb
          rw [hd0, sub_zero, sub_zero] at h
          exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hb) (by positivity))
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply,
          Real.norm_of_nonneg (hβ01 _).1]
        calc β x.2.2 * ‖fderiv ℝ d x.2.2‖ + ‖fderiv ℝ β x.2.2‖ * ‖d x.2.2‖
            ≤ 1 * (1 / (2 * (C + 1))) + C / (r₀ / 2) * (1 / (2 * (C + 1)) * (r₀ / 2)) := by
              gcongr
              · exact (hβ01 _).2
              · exact (hball _ (hb' hb)).le
              · exact hβd _
          _ = 1 / 2 := by field_simp; ring
      · have h := notMem_tsupport_iff_eventuallyEq.1 hx
        rw [h.eq_of_nhds, h.fderiv_eq]
        simp
    have h1 : HasFDerivAt u ((fderiv ℝ (fun s => β s • d s) x.2.2).comp
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) x :=
      HasFDerivAt.comp (g := fun s => β s • d s) (f := fun x : ℝ × ℝ × ℝ => x.2.2) x
        ((hβ.smul hd).differentiable (by simp) _).hasFDerivAt
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    rw [h1.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ (1 / 2 : ℝ) * 1 := by
          refine mul_le_mul hp (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_)
            (norm_nonneg _) (by norm_num)
          rw [one_mul]
          exact (norm_snd_le v.2).trans (norm_snd_le v)
      _ = 1 / 2 := mul_one _
  obtain ⟨Ki, hKi, hl, hr⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (by simp) hu
    (c := 1 / 2) (by rw [← NNReal.coe_lt_coe]; norm_num) hsmall
  let c : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    { toFun := fun x => S 0 + L (x + u x)
      invFun := fun y => Ki (L.symm (y - S 0))
      left_inv := fun x => by simpa using hl x
      right_inv := fun y => by
        show S 0 + L (_ + u _) = y
        rw [show Ki (L.symm (y - S 0)) + u (Ki (L.symm (y - S 0))) = L.symm (y - S 0) from hr _]
        simp
      contMDiff_toFun := (contDiff_const.add (L.contDiff.comp (contDiff_id.add hu))).contMDiff
      contMDiff_invFun :=
        (hKi.comp (L.symm.contDiff.comp (contDiff_id.sub contDiff_const))).contMDiff }
  obtain ⟨r, hr0, hr1⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_eventually_nhds.2 hβ1)
  have hc : ∀ t, |t| < r → ∀ᶠ y in 𝓝 ((0, 0, t) : ℝ × ℝ × ℝ),
      c y = y.1 • a + y.2.1 • b + S y.2.2 := fun t ht => by
    have h : ∀ᶠ y in 𝓝 ((0, 0, t) : ℝ × ℝ × ℝ), β y.2.2 = 1 :=
      ((continuous_snd.comp continuous_snd).tendsto' ((0, 0, t) : ℝ × ℝ × ℝ) t rfl).eventually
        (hr1 t (mem_ball_zero_iff.2 ht))
    filter_upwards [h] with y hy
    show S 0 + L (y + β y.2.2 • d y.2.2) = _
    rw [hy, one_smul, map_add, L.apply_symm_apply, hL]
    abel
  refine ⟨c, r, hr0, fun t ht => by simpa using (hc t ht).self_of_nhds, fun t ht x => ?_⟩
  have h : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.1 • a + y.2.1 • b + S y.2.2)
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight a +
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight b) +
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (deriv S t)) (0, 0, t) := by
    refine ((hasFDerivAt_fst.smul_const a).add
      ((hasFDerivAt_fst.comp _ hasFDerivAt_snd).smul_const b)).add ?_
    have h3 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, 0, t) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    refine ((hS.differentiable (by simp) t).hasFDerivAt.comp _ h3).congr_fderiv ?_
    ext <;> simp
  rw [(h.congr_of_eventuallyEq (hc t ht)).fderiv]
  rfl

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
