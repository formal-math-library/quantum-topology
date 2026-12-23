/-
Straightening charts from coordinates on a parametrised piece of the surface.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FloerAnalysis.HS.PantsDisc
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Straightening charts from coordinates

Let `ψ` parametrise an open piece of a Riemann surface and let `F` be plane coordinates near a
point of its domain, centred there, such that the two orientation signs multiply to a positive
one.  Then the coordinates, scaled and read on the surface, are a straightening chart.

## Main result

* `FloerAnalysis.HS.exists_straightening_coordinates`.
-/

open Set Filter Topology Metric Complex
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The Jacobian determinant of a map into the surface, read in any chart at a point of the
surface, is a positive multiple of the determinant of its derivative. -/
theorem exists_pos_det_chartAt_comp {ψ : ℂ → S} {z : ℂ}
    (hψ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z) {q : S} (hq : ψ z ∈ (chartAt ℂ q).source) :
    ∃ m : ℝ, 0 < m ∧ (fderiv ℝ (chartAt ℂ q ∘ ψ) z).det =
      m * (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z : ℂ →L[ℝ] ℂ).det := by
  have hcz : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ q) (ψ z) :=
    mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hq
  have h1 := mfderiv_comp z hcz hψ
  rw [mfderiv_eq_fderiv, mfderiv_chartAt_eq_tangentCoordChange hq] at h1
  set T : ℂ →L[ℝ] ℂ := tangentCoordChange 𝓘(ℝ, ℂ) (ψ z) q (ψ z)
  set a : ℂ := tangentCoordChange 𝓘(ℂ) (ψ z) q (ψ z) 1
  have hT : ∀ v, T v = v * a := fun v =>
    tangentCoordChange_eq_mul (by
      simp only [extChartAt_source, mem_inter_iff]
      exact ⟨mem_chart_source ℂ _, hq⟩) v
  have ha : a ≠ 0 := fun ha => by
    have h2 : tangentCoordChange 𝓘(ℝ, ℂ) q (ψ z) (ψ z) (T 1) = 1 := by
      rw [tangentCoordChange_comp ⟨⟨by simp, by simpa using hq⟩, by simp⟩,
        tangentCoordChange_self (by simp)]
    rw [hT, ha, mul_zero, map_zero] at h2
    exact zero_ne_one h2
  exact ⟨normSq a, normSq_pos.2 ha, by
    rw [h1, ← det_of_forall_eq_mul hT]; exact LinearMap.det_comp _ _⟩

/-- **Straightening charts from coordinates.**  Near `ψ z₀` the map `F`, read through `ψ` and
scaled, is a straightening chart; its domain consists of values of `ψ` near `z₀`. -/
theorem exists_straightening_coordinates {ψ : ℂ → S} {O : Set ℂ} (hO : IsOpen O)
    (hψ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ O) (hinj : InjOn ψ O) {z₀ : ℂ} (hz₀ : z₀ ∈ O)
    {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (hF₀ : F z₀ = 0)
    (hdet : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z₀ : ℂ →L[ℝ] ℂ).det * (fderiv ℝ F z₀).det)
    {N : Set ℂ} (hN : N ∈ 𝓝 z₀) :
    ∃ (Ψ : OpenPartialHomeomorph S ℂ) (r : ℝ), 0 < r ∧ IsStraightening 1 (ψ z₀) Ψ ∧
      ∀ x ∈ Ψ.source, ∃ z ∈ O, z ∈ N ∧ ψ z = x ∧ Ψ x = (r⁻¹ : ℝ) • F z := by
  set p := ψ z₀
  set φ := chartAt ℂ p
  set g : ℂ → ℂ := φ ∘ ψ with hg
  have hne : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  set W : Set ℂ := O ∩ ψ ⁻¹' φ.source
  have hW : IsOpen W := hψ.continuousOn.isOpen_inter_preimage hO φ.open_source
  have hz₀W : z₀ ∈ W := ⟨hz₀, mem_chart_source ℂ p⟩
  have hgC : ContDiffOn ℝ ∞ g W :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := p)).comp
      (hψ.mono inter_subset_left) fun z hz => hz.2)
  have hψd : ∀ z ∈ O, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z := fun z hz =>
    (hψ.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp)
  -- the product of the two determinants is positive near the centre
  set P : ℂ → ℝ := fun z => (fderiv ℝ g z).det * (fderiv ℝ F z).det
  have hPc : ContinuousAt P z₀ :=
    (((ContinuousLinearMap.continuous_det.comp_continuousOn
      (hgC.continuousOn_fderiv_of_isOpen hW (by simp))).continuousAt (hW.mem_nhds hz₀W))).mul
      (ContinuousLinearMap.continuous_det.comp
        (hF.continuous_fderiv (by simp))).continuousAt
  have hP0 : 0 < P z₀ := by
    obtain ⟨m, hm, he⟩ := exists_pos_det_chartAt_comp (hψd z₀ hz₀) (q := p) hz₀W.2
    show 0 < (fderiv ℝ (φ ∘ ψ) z₀).det * _
    rw [he, mul_assoc]
    exact mul_pos hm hdet
  have hF₀' : (fderiv ℝ F z₀).det ≠ 0 := fun h0 => by rw [h0, mul_zero] at hdet; exact hdet.false
  set Φ₀ := (hF.contDiffAt (x := z₀)).toOpenPartialHomeomorph F
    (f' := (fderiv ℝ F z₀).toContinuousLinearEquivOfDetNeZero hF₀')
    (((hF.differentiable (by simp)) z₀).hasFDerivAt.congr_fderiv (by ext; simp)) (by simp)
  have hΦ₀ : (Φ₀ : ℂ → ℂ) = F :=
    ContDiffAt.toOpenPartialHomeomorph_coe (hF.contDiffAt) _ (by simp)
  have hz₀Φ : z₀ ∈ Φ₀.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source (hF.contDiffAt) _ (by simp)
  obtain ⟨U, hUsub, hU, hz₀U⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem (hW.mem_nhds hz₀W) hN)
    (inter_mem (Φ₀.open_source.mem_nhds hz₀Φ) (hPc.eventually (eventually_gt_nhds hP0))))
  set Φ₁ := Φ₀.restrOpen U hU
  have hz₀1 : z₀ ∈ Φ₁.source := ⟨hz₀Φ, hz₀U⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (Φ₁.open_target.mem_nhds
    (show (0 : ℂ) ∈ Φ₁.target by
      have := Φ₁.map_source hz₀1
      rwa [show Φ₁ z₀ = 0 from (congrFun hΦ₀ z₀).trans hF₀] at this))
  -- the parametrisation by the scaled coordinates
  set sc : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero (r : ℝ) hr.ne'
  set Γ : ℂ → ℂ := fun w => Φ₁.symm (r • w) with hΓ
  have hball : ∀ w ∈ ball (0 : ℂ) 1, r • w ∈ Φ₁.target := fun w hw => hrsub (by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hw)
  have hΓU : ∀ w ∈ ball (0 : ℂ) 1, Γ w ∈ Φ₁.source := fun w hw => Φ₁.map_target (hball w hw)
  have hFΓ : ∀ w ∈ ball (0 : ℂ) 1, F (Γ w) = r • w := fun w hw => by
    rw [← hΦ₀]
    exact Φ₁.right_inv (hball w hw)
  have hPpos : ∀ z ∈ Φ₁.source, 0 < P z ∧ z ∈ W ∧ z ∈ N := fun z hz =>
    ⟨(hUsub hz.2).2.2, (hUsub hz.2).1.1, (hUsub hz.2).1.2⟩
  have hdetF : ∀ z ∈ Φ₁.source, (fderiv ℝ F z).det ≠ 0 := fun z hz h0 => by
    have := (hPpos z hz).1
    simp only [P, h0, mul_zero, lt_self_iff_false] at this
  have hdetg : ∀ z ∈ Φ₁.source, (fderiv ℝ g z).det ≠ 0 := fun z hz h0 => by
    have := (hPpos z hz).1
    simp only [P, h0, zero_mul, lt_self_iff_false] at this
  have hΓC : ∀ w ∈ ball (0 : ℂ) 1, ContDiffAt ℝ ∞ Γ w := fun w hw => by
    refine ContDiffAt.comp (f := fun w : ℂ => r • w) w ?_ (by fun_prop)
    exact Φ₁.contDiffAt_symm (hball w hw)
      (f₀' := (fderiv ℝ F (Γ w)).toContinuousLinearEquivOfDetNeZero (hdetF _ (hΓU w hw)))
      (((hF.differentiable (by simp)) (Γ w)).hasFDerivAt.congr_fderiv (by ext; simp)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [Φ₁, hΦ₀]))
      (hF.contDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [Φ₁, hΦ₀]))
  set B : Set ℂ := Γ '' ball 0 1
  have hB : IsOpen B := by
    have : B = Φ₁.symm '' (sc '' ball 0 1) := by
      simp only [B, image_image]
      exact image_congr fun w _ => rfl
    rw [this]
    refine Φ₁.symm.isOpen_image_of_subset_source (sc.isOpenMap _ isOpen_ball) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hball w hw
  have hBsub : B ⊆ Φ₁.source := image_subset_iff.2 hΓU
  have hgd : ∀ z ∈ Φ₁.source, ContDiffAt ℝ ∞ g z := fun z hz =>
    hgC.contDiffAt (hW.mem_nhds (hPpos z hz).2.1)
  -- the piece of the surface
  set H : OpenPartialHomeomorph ℂ S := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (InjOn.toPartialEquiv ψ B (hinj.mono (hBsub.trans fun z hz => (hPpos z hz).2.1.1)))
    (hψ.continuousOn.mono (hBsub.trans fun z hz => (hPpos z hz).2.1.1))
    (by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hs
      have hloc : ∀ z ∈ t ∩ B, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ z := by
        intro z hz
        have hzO := (hPpos z (hBsub hz.2)).2.1
        refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          BoundarylessManifold.isInteriorPoint ?_ (BP.bijective_of_det_ne_zero fun h0 => ?_)
        · filter_upwards [hO.mem_nhds hzO.1] with y hy using hψ.contMDiffAt (hO.mem_nhds hy)
        · obtain ⟨m, -, he⟩ := exists_pos_det_chartAt_comp (hψd z hzO.1) (q := p) hzO.2
          exact hdetg z (hBsub hz.2) (he.trans (mul_eq_zero_of_right m h0))
      have himage := Manifold.isOpen_image_of_isLocalDiffeomorphAt (ht.inter hB) hloc
      convert himage using 1
      ext x
      constructor
      · rintro ⟨⟨y, hyB⟩, hy, rfl⟩
        exact ⟨y, ⟨hy, hyB⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hyB⟩, rfl⟩
        exact ⟨⟨y, hyB⟩, hy, rfl⟩)
    hB
  set Γe : OpenPartialHomeomorph ℂ ℂ :=
    (sc.toOpenPartialHomeomorph.trans Φ₁.symm).restrOpen (ball 0 1) isOpen_ball
  have hΓsrc : Γe.source = ball 0 1 := by
    ext w
    simp only [Γe, OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.symm_source]
    exact ⟨fun h => h.2, fun h => ⟨hball w h, h⟩⟩
  set Ψ : OpenPartialHomeomorph S ℂ := (Γe.trans H).symm
  have hsymm : ∀ w, Ψ.symm w = ψ (Γ w) := fun w => rfl
  have htgt : Ψ.target = ball 0 1 := by
    ext w
    simp only [Ψ, OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.trans_source, hΓsrc,
      mem_inter_iff, mem_preimage]
    exact ⟨fun h => h.1, fun h => ⟨h, mem_image_of_mem _ h⟩⟩
  have hsrc : ∀ x ∈ Ψ.source, ∃ w ∈ ball (0 : ℂ) 1, ψ (Γ w) = x ∧ Ψ x = w := fun x hx =>
    ⟨Ψ x, htgt ▸ Ψ.map_source hx, (hsymm _).symm.trans (Ψ.left_inv hx), rfl⟩
  have hrΓ : ∀ w ∈ ball (0 : ℂ) 1, r⁻¹ • F (Γ w) = w := fun w hw => by
    rw [hFΓ w hw, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  refine ⟨Ψ, r, hr, ⟨htgt, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun x hx => ?_⟩
  · have h0 : ψ (Γ 0) = p := by
      simp only [hΓ, smul_zero]
      rw [show (0 : ℂ) = Φ₁ z₀ from ((congrFun hΦ₀ z₀).trans hF₀).symm, Φ₁.left_inv hz₀1]
    rw [← h0, ← hsymm]
    exact Ψ.map_target (htgt ▸ mem_ball_self one_pos)
  · have h0 : Ψ.symm 0 = p := by
      rw [hsymm]
      simp only [hΓ, smul_zero]
      rw [show (0 : ℂ) = Φ₁ z₀ from ((congrFun hΦ₀ z₀).trans hF₀).symm, Φ₁.left_inv hz₀1]
    rw [← h0]
    exact Ψ.right_inv (htgt ▸ mem_ball_self one_pos)
  · intro x hx
    obtain ⟨w, hw, rfl, -⟩ := hsrc x hx
    exact (hPpos _ (hΓU w hw)).2.1.2
  · intro w hw
    exact ((hgd _ (hΓU w hw)).comp w (hΓC w hw)).contDiffWithinAt.of_le (by simp)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, rfl, -⟩ := hsrc x hx
    have hzs := hΓU w hw
    set z := Γ w
    set E := H.trans φ
    have hzE : z ∈ E.source := ⟨mem_image_of_mem _ hw, (hPpos z hzs).2.1.2⟩
    have hE : (E : ℂ → ℂ) = g := rfl
    have hEs : ContDiffAt ℝ ∞ E.symm (E z) := by
      refine E.contDiffAt_symm (E.map_source hzE)
        (f₀' := (fderiv ℝ g z).toContinuousLinearEquivOfDetNeZero (hdetg z hzs)) ?_ ?_
      · rw [E.left_inv hzE, hE]
        exact ((hgd z hzs).differentiableAt (by simp)).hasFDerivAt.congr_fderiv (by ext; simp)
      · rw [E.left_inv hzE, hE]
        exact hgd z hzs
    refine (((hF.contDiffAt.comp _ hEs).const_smul r⁻¹).congr_of_eventuallyEq ?_).contDiffWithinAt
      |>.of_le (by simp)
    filter_upwards [E.open_target.mem_nhds (E.map_source hzE)] with y hy
    have hy' := E.map_target hy
    obtain ⟨w', hw', hw''⟩ := hy'.1
    have hyy : φ.symm y = ψ (E.symm y) := by
      conv_lhs => rw [← E.right_inv hy]
      exact φ.left_inv (hPpos _ (hBsub hy'.1)).2.1.2
    simp only [Function.comp_apply]
    rw [hyy, ← hw'', ← hsymm, Ψ.right_inv (htgt ▸ hw'), hrΓ w' hw']
  · intro w hw
    have hz := hΓU w hw
    have hg' := ((hgd _ hz).differentiableAt (by simp)).hasFDerivAt
    have hΓ' := ((hΓC w hw).differentiableAt (by simp)).hasFDerivAt
    have hF' := ((hF.differentiable (by simp)) (Γ w)).hasFDerivAt
    have hid := (hF'.comp w hΓ').congr_of_eventuallyEq
      (f₁ := fun w : ℂ => r • w) (eventually_of_mem (isOpen_ball.mem_nhds hw) fun y hy =>
        (hFΓ y hy).symm)
    have hlin : (fderiv ℝ F (Γ w)).comp (fderiv ℝ Γ w) = r • ContinuousLinearMap.id ℝ ℂ :=
      hid.unique (r • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
    rw [show φ ∘ Ψ.symm = g ∘ Γ from rfl, (hg'.comp w hΓ').fderiv]
    have h1 : (fderiv ℝ F (Γ w)).det * (fderiv ℝ Γ w).det = r ^ 2 := by
      rw [← BP.det_comp, hlin]
      simp [ContinuousLinearMap.det, LinearMap.det_smul, Complex.finrank_real_complex]
    refine lt_of_lt_of_eq ?_ (BP.det_comp _ _).symm
    nlinarith [(hPpos _ hz).1, sq_nonneg (fderiv ℝ F (Γ w)).det, pow_pos hr 2,
      mul_pos (hPpos _ hz).1 (pow_pos hr 2)]
  · obtain ⟨w, hw, rfl, hxw⟩ := hsrc x hx
    exact ⟨Γ w, (hPpos _ (hΓU w hw)).2.1.1, (hPpos _ (hΓU w hw)).2.2, rfl,
      by rw [hxw, hrΓ w hw]⟩

end FloerAnalysis.HS

end
