/-
A trace that ends straight run anew as the leg of the model ends.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FaceSplice
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Lift
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Legs
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# A trace run anew to end as a leg

A trace that is, at its parameters but the last, a smooth regular curve run by an increasing
parameter, and that reaches its face straight at the barycentre, framed along the first edge up to
velocities, is run anew by a smooth parameter of positive velocity so that it ends as the leg of
the model does; its framing changes by positive factors and multiples of the velocity.

Route: the new parameter blends a slow linear one with the one given by the depth.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.leg_eventually`: the end of a leg of the model.
* `FieldTheoryResults.Orbifold.Rigidity.exists_run`: the new parameter.
* `FieldTheoryResults.Orbifold.Rigidity.IsLegTrace.exists_finishedLeg`: the leg.
-/

open Set Filter Function RibbonGraphB DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- **The end of a leg of the model** is the axis at its face, framed by half the first edge. -/
theorem leg_eventually (j : Fin 4) {u : ℝ} (hu : 9 / 10 ≤ u) :
    leg j u = faceDiffeo j (0, 0, 17 / 20 * (1 - u)) ∧
      legFraming j u = (2 : ℝ)⁻¹ • FaceCoordinates.faceVector j (1, 0, 0) := by
  refine ⟨by rw [faceDiffeo_apply]; exact leg_eq_inward (by linarith), ?_⟩
  rw [legFraming_eq hu]
  congr 1
  have h : firstVertex j = j.succAbove 0 ∧ lastVertex j = j.succAbove 2 := by
    fin_cases j <;> exact ⟨rfl, rfl⟩
  simp [FaceCoordinates.faceVector, h.1, h.2]

/-- **A new parameter.**  A smooth `A` that rises to `1` at `v` with positive derivative gives a
smooth increasing parameter from `0` at `0` to `1` at `v` that is `A` near `v`, by an inverse. -/
theorem exists_run {v m₁ : ℝ} (hv : 0 < v) (hm₁ : m₁ ∈ Ioo 0 v) {A : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hUsub : Ico 0 v ⊆ U) (hA : ContDiffOn ℝ ∞ A U)
    (hrange : ∀ m ∈ Ico m₁ v, A m ∈ Ico (9 / 10 : ℝ) 1 ∧ 0 < deriv A m)
    (hlim : Tendsto A (𝓝[<] v) (𝓝 1)) :
    ∃ (θ : ℝ → ℝ) (V : Set ℝ), IsOpen V ∧ Ico 0 1 ⊆ V ∧ ContDiffOn ℝ ∞ θ V ∧ MapsTo θ V U ∧
      θ 0 = 0 ∧ (∀ u ∈ Ico (0 : ℝ) 1, θ u ∈ Ico 0 v ∧ 0 < deriv θ u) ∧
      StrictMonoOn θ (Ico 0 1) ∧ Tendsto θ (𝓝[<] 1) (𝓝 v) ∧
      ∀ᶠ u in 𝓝[<] (1 : ℝ), θ u ∈ Ico m₁ v ∧ A (θ u) = u := by
  set c : ℝ := 9 / (10 * v) with hc
  have hc0 : 0 < c := by positivity
  set m₂ : ℝ := (m₁ + v) / 2
  have hm₂ : m₁ < m₂ ∧ m₂ < v := ⟨by simp only [m₂]; linarith [hm₁.2], by
    simp only [m₂]; linarith [hm₁.2]⟩
  set χ : ℝ → ℝ := fun m => Real.smoothTransition ((m - m₁) / (m₂ - m₁)) with hχdef
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχmono : Monotone χ := fun x y hxy => Real.smoothTransition.monotone
    (by gcongr; exact (sub_pos.2 hm₂.1).le)
  have hχ0 : ∀ m ≤ m₁, χ m = 0 := fun m hm => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hm) (sub_pos.2 hm₂.1).le)
  have hχ1 : ∀ m ≥ m₂, χ m = 1 := fun m hm => Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.2 hm₂.1)).2 (by linarith))
  obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.1 hU 0 (hUsub ⟨le_rfl, hv⟩)
  set I : Set ℝ := Ioo (-η) v
  have hIU : I ⊆ U := fun m hm => by
    rcases lt_or_ge m 0 with h0 | h0
    · exact hηU (by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_neg h0]; linarith [hm.1])
    · exact hUsub ⟨h0, hm.2⟩
  set τ : ℝ → ℝ := fun m => c * m + χ m * (A m - c * m) with hτdef
  have hτ : ContDiffOn ℝ ∞ τ I :=
    ((contDiff_const.mul contDiff_id).contDiffOn).add
      (hχ.contDiffOn.mul ((hA.mono hIU).sub (contDiff_const.mul contDiff_id).contDiffOn))
  have hτ' : ∀ m ∈ I, 0 < deriv τ m := fun m hm => by
    have hAd : HasDerivAt A (deriv A m) m :=
      ((hA.contDiffAt (hU.mem_nhds (hIU hm))).differentiableAt (by simp)).hasDerivAt
    have hd : HasDerivAt τ (c + (deriv χ m * (A m - c * m) + χ m * (deriv A m - c))) m := by
      have h1 : HasDerivAt (fun x => c * x) c m := by simpa using (hasDerivAt_id m).const_mul c
      exact h1.add ((hχ.differentiable (by simp) m).hasDerivAt.mul (hAd.sub h1))
    rw [hd.deriv]
    rcases le_or_gt m m₁ with h1 | h1
    · have hmin : IsLocalMin χ m := Eventually.of_forall fun x => by
        rw [hχ0 m h1]; exact Real.smoothTransition.nonneg _
      rw [hχ0 m h1, hmin.deriv_eq_zero]
      simpa using hc0
    · obtain ⟨hAm, hA'⟩ := hrange m ⟨h1.le, hm.2⟩
      have hcm : c * m < 9 / 10 := by
        calc c * m < c * v := mul_lt_mul_of_pos_left hm.2 hc0
          _ = 9 / 10 := by rw [hc]; field_simp
      have h2 : 0 ≤ deriv χ m * (A m - c * m) :=
        mul_nonneg hχmono.deriv_nonneg (by linarith [hAm.1])
      rcases (Real.smoothTransition.le_one ((m - m₁) / (m₂ - m₁))).lt_or_eq with h3 | h3
      · nlinarith [mul_pos (sub_pos.2 h3) hc0, mul_nonneg (Real.smoothTransition.nonneg
          ((m - m₁) / (m₂ - m₁))) hA'.le]
      · have : χ m = 1 := h3
        rw [this]
        linarith
  have hmono : StrictMonoOn τ I := strictMonoOn_of_deriv_pos (convex_Ioo _ _) hτ.continuousOn
    fun m hm => hτ' m (interior_subset hm)
  have hopen : IsOpen (τ '' I) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨m, hm, rfl⟩
    have hs := ((hτ.contDiffAt (isOpen_Ioo.mem_nhds hm)).hasStrictDerivAt (by simp))
    rw [← hs.map_nhds_eq (hτ' m hm).ne']
    exact image_mem_map (isOpen_Ioo.mem_nhds hm)
  have hloc : ∀ m ∈ I, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ τ m := fun m hm => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [isOpen_Ioo.mem_nhds hm] with x hx
      exact contMDiffAt_iff_contDiffAt.2 (hτ.contDiffAt (isOpen_Ioo.mem_nhds hx))
    · rw [mfderiv_eq_fderiv]
      have e : ∀ w, fderiv ℝ τ m w = w * deriv τ m := fun w => by
        rw [← toSpanSingleton_deriv]
        simp
      show Bijective (fun w : ℝ => fderiv ℝ τ m w)
      simp only [e]
      refine ⟨fun x y h => mul_right_cancel₀ (hτ' m hm).ne' h, fun y => ⟨y / deriv τ m, ?_⟩⟩
      exact div_mul_cancel₀ y (hτ' m hm).ne'
  set θ := invFunOn τ I
  have hθτ : ∀ m ∈ I, θ (τ m) = m := fun m hm => hmono.injOn.leftInvOn_invFunOn hm
  have hlift : ∀ u ∈ τ '' I, ContDiffAt ℝ ∞ θ u ∧ θ u ∈ I ∧ τ (θ u) = u ∧
      0 < deriv θ u := by
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨h1, h2, -, h4⟩ := contDiffAt_invFunOn_comp isOpen_Ioo hmono.injOn hm (hloc m hm)
      (g := fun y : ℝ => y) (x := τ m) (Eventually.of_forall fun _ => contMDiffAt_id) rfl
    refine ⟨h2.self_of_nhds, by rw [hθτ m hm]; exact hm, by rw [hθτ m hm], ?_⟩
    have h5 := h4 1
    rw [mfderiv_eq_fderiv] at h5
    have h6 : deriv θ (τ m) * deriv τ m = 1 := by
      have e : fderiv ℝ τ m (fderiv ℝ θ (τ m) 1) = 1 :=
        h5.trans (by rw [mfderiv_eq_fderiv, fderiv_fun_id]; rfl)
      rwa [← toSpanSingleton_deriv, ← toSpanSingleton_deriv,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul, smul_eq_mul] at e
    nlinarith [hτ' m hm]
  have hτ0 : τ 0 = 0 := by simp [hτdef, hχ0 0 hm₁.1.le]
  have hτA : ∀ m ≥ m₂, τ m = A m := fun m hm => by simp [hτdef, hχ1 m hm]
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, hv⟩
  have hlt1 : ∀ m ∈ Ico 0 v, τ m < 1 := fun m hm => by
    have hM : max m m₂ ∈ I := ⟨by linarith [hm.1, le_max_left m m₂], max_lt hm.2 hm₂.2⟩
    calc τ m ≤ τ (max m m₂) := hmono.monotoneOn ⟨by linarith [hm.1], hm.2⟩ hM (le_max_left _ _)
      _ = A (max m m₂) := hτA _ (le_max_right _ _)
      _ < 1 := (hrange _ ⟨hm₂.1.le.trans (le_max_right _ _), max_lt hm.2 hm₂.2⟩).1.2
  have hevv : ∀ᶠ m in 𝓝[<] v, m ∈ Ioo m₂ v := Ioo_mem_nhdsLT hm₂.2
  have hsurj : ∀ u ∈ Ico (0 : ℝ) 1, ∃ m ∈ Ico 0 v, τ m = u := fun u hu => by
    obtain ⟨M, hM, hMu⟩ := (hevv.and (hlim.eventually (eventually_gt_nhds hu.2))).exists
    obtain ⟨m, hm, rfl⟩ := intermediate_value_Icc (by linarith [hM.1, hm₁.1, hm₂.1] : (0 : ℝ) ≤ M)
      (hτ.continuousOn.mono fun x hx => ⟨by linarith [hx.1], hx.2.trans_lt hM.2⟩)
      ⟨hτ0.le.trans hu.1, (hτA M hM.1.le).symm ▸ hMu.le⟩
    exact ⟨m, ⟨hm.1, hm.2.trans_lt hM.2⟩, rfl⟩
  have hmem : ∀ m ∈ Ico 0 v, m ∈ I := fun m hm => ⟨by linarith [hm.1], hm.2⟩
  have hval : ∀ u ∈ Ico (0 : ℝ) 1, θ u ∈ Ico 0 v ∧ τ (θ u) = u := fun u hu => by
    obtain ⟨m, hm, rfl⟩ := hsurj u hu
    rw [hθτ m (hmem m hm)]
    exact ⟨hm, rfl⟩
  have hsub : Ico (0 : ℝ) 1 ⊆ τ '' I := fun u hu =>
    ⟨θ u, hmem _ (hval u hu).1, (hval u hu).2⟩
  have hlate : ∀ b ∈ Ico 0 v, ∀ᶠ u in 𝓝[<] (1 : ℝ), b < θ u ∧ θ u < v := fun b hb => by
    filter_upwards [Ioo_mem_nhdsLT (hlt1 b hb)] with u hu
    have hu' : u ∈ Ico (0 : ℝ) 1 := by
      refine ⟨le_trans ?_ hu.1.le, hu.2⟩
      exact hτ0.symm.le.trans (hmono.monotoneOn h0I (hmem b hb) hb.1)
    refine ⟨(hmono.lt_iff_lt (hmem b hb) (hmem _ (hval u hu').1)).1 ?_, (hval u hu').1.2⟩
    rw [(hval u hu').2]
    exact hu.1
  refine ⟨θ, τ '' I, hopen, hsub, fun u hu => (hlift u hu).1.contDiffWithinAt,
    fun u hu => hIU (hlift u hu).2.1, ?_, fun u hu => ⟨(hval u hu).1, (hlift u (hsub hu)).2.2.2⟩,
    fun x hx y hy hxy => ?_, ?_, ?_⟩
  · conv_lhs => rw [← hτ0]
    exact hθτ 0 h0I
  · refine (hmono.lt_iff_lt (hmem _ (hval x hx).1) (hmem _ (hval y hy).1)).1 ?_
    rwa [(hval x hx).2, (hval y hy).2]
  · refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · filter_upwards [hlate (max b 0) ⟨le_max_right _ _, max_lt hb hv⟩] with u hu
      exact (le_max_left _ _).trans_lt hu.1
    · filter_upwards [hlate 0 ⟨le_rfl, hv⟩] with u hu
      exact hu.2.trans hb
  · filter_upwards [hlate m₂ ⟨by linarith [hm₁.1, hm₂.1], hm₂.2⟩,
      Ioo_mem_nhdsLT zero_lt_one] with u hu hu1
    refine ⟨⟨hm₂.1.le.trans hu.1.le, hu.2⟩, ?_⟩
    rw [← hτA _ hu.1.le]
    exact (hval u (Ioo_subset_Ico_self hu1)).2

/-- **A trace that ends straight, run anew to end as a leg.**  The trace is the smooth regular
curve `y` run by `μ`, and its framing the field `N`; near its end it is on the axis of the face,
framed by the first edge up to velocities. -/
theorem IsLegTrace.exists_finishedLeg {K : Set (ℝ × ℝ × ℝ)} {j : Fin 4} {v : ℝ}
    {z n : ℝ → ℝ × ℝ × ℝ} (h : IsLegTrace K j v z n) {μ : ℝ → ℝ}
    (hμc : ContinuousOn μ (Icc 0 v)) (hμm : StrictMonoOn μ (Icc 0 v)) (hμ0 : μ 0 = 0)
    (hμv : μ v = v) {y N : ℝ → ℝ × ℝ × ℝ} {U : Set ℝ} (hU : IsOpen U) (hUsub : Ico 0 v ⊆ U)
    (hy : ContDiffOn ℝ ∞ y U) (hN : ContDiffOn ℝ ∞ N U)
    (hrun : ∀ u ∈ Ico 0 v, z u = y (μ u) ∧ n u = N (μ u) ∧
      ∃ c > (0 : ℝ), derivWithin z (Icc 0 v) u = c • deriv y (μ u))
    (hstraight : ∀ᶠ u in 𝓝[<] v,
      z u = faceDiffeo j (0, 0, ((faceDiffeo j).symm (z u)).2.2) ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ,
        n u = b • FaceCoordinates.faceVector j (1, 0, 0) + c • derivWithin z (Icc 0 v) u) :
    ∃ (γ f : ℝ → ℝ × ℝ × ℝ) (θ : ℝ → ℝ), ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ f ∧
      IsLegTrace K j 1 γ f ∧ (∀ᶠ u in 𝓝[≤] (1 : ℝ), γ u = leg j u ∧ f u = legFraming j u) ∧
      ContinuousOn θ (Icc 0 1) ∧ StrictMonoOn θ (Icc 0 1) ∧ θ 0 = 0 ∧ θ 1 = v ∧
      ∀ u ∈ Ico (0 : ℝ) 1, θ u ∈ Ico 0 v ∧ γ u = y (θ u) ∧
        (∃ a > (0 : ℝ), deriv γ u = a • deriv y (θ u)) ∧
        ∃ b > (0 : ℝ), ∃ c : ℝ, f u = b • N (θ u) + c • deriv y (θ u) := by
  set z' : ℝ → ℝ × ℝ × ℝ := derivWithin z (Icc 0 v)
  set F : ℝ × ℝ × ℝ := FaceCoordinates.faceVector j (1, 0, 0)
  set Lc := (legVector j).symm
  have hud := uniqueDiffOn_Icc h.pos
  have hzd : ∀ u ∈ Icc 0 v, HasDerivWithinAt z (z' u) (Icc 0 v) u := fun u hu =>
    ((h.contDiffOn u hu).differentiableWithinAt one_ne_zero).hasDerivWithinAt
  have hold : ∀ u ∈ Icc 0 v, derivWithin (fun w => legCoord j (z w)) (Icc 0 v) u = Lc (z' u) :=
    fun u hu => ((hasFDerivAt_legCoord j (z u)).comp_hasDerivWithinAt u (hzd u hu)).derivWithin
      (hud u hu)
  -- the parameter read back
  have hmap : ∀ m ∈ Ico 0 v, ∃ u ∈ Ico 0 v, μ u = m := fun m hm => by
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc h.pos.le hμc
      ⟨hμ0.le.trans hm.1, hm.2.le.trans hμv.ge⟩
    refine ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 fun e => ?_⟩, rfl⟩
    rw [e, hμv] at hm
    exact lt_irrefl _ hm.2
  have hev : ∀ {P : ℝ → Prop}, (∀ᶠ u in 𝓝[<] v, P u) →
      ∃ b ∈ Ioo 0 v, ∀ m ∈ Ioo b v, ∃ u ∈ Ico 0 v, μ u = m ∧ P u := fun {P} hP => by
    obtain ⟨l, hl, hls⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hP
    set l' := max l (v / 2)
    have hl' : l' ∈ Ioo 0 v :=
      ⟨lt_of_lt_of_le (half_pos h.pos) (le_max_right _ _), max_lt hl (half_lt_self h.pos)⟩
    have hI : l' ∈ Icc 0 v := Ioo_subset_Icc_self hl'
    refine ⟨μ l', ⟨hμ0.symm.le.trans_lt (hμm (left_mem_Icc.2 h.pos.le) hI hl'.1),
      (hμm hI (right_mem_Icc.2 h.pos.le) hl'.2).trans_le hμv.le⟩, fun m hm => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hmap m ⟨le_of_lt ((hμ0.symm.le.trans
      (hμm.monotoneOn (left_mem_Icc.2 h.pos.le) hI hl'.1.le)).trans_lt hm.1), hm.2⟩
    have := (hμm.lt_iff_lt hI (Ico_subset_Icc_self hu)).1 hm.1
    exact ⟨u, hu, rfl, hls ⟨(le_max_left _ _).trans_lt this, hu.2⟩⟩
  -- the depth
  set D : ℝ → ℝ := fun m => (legCoord j (y m)).2.2 with hD
  set A : ℝ → ℝ := fun m => 1 - 80 / 17 * D m with hA
  have hDC : ContDiffOn ℝ ∞ D U := ((contDiff_legCoord j).comp_contDiffOn hy).snd.snd
  have hAC : ContDiffOn ℝ ∞ A U := contDiffOn_const.sub (contDiffOn_const.mul hDC)
  have hyd : ∀ m ∈ U, HasDerivAt y (deriv y m) m := fun m hm =>
    ((hy.contDiffAt (hU.mem_nhds hm)).differentiableAt (by simp)).hasDerivAt
  have hfact : ∀ m ∈ Ico 0 v, y m ∈ openTetrahedron ∧ (Lc (deriv y m)).2.2 < 0 ∧
      outward (isUpper j) * det3 (Lc (deriv y m)) (sheet j) (Lc (N m)) < 0 := fun m hm => by
    obtain ⟨u, hu, rfl⟩ := hmap m hm
    obtain ⟨hz, hn, c, hc, hd⟩ := hrun u hu
    have h1 := h.approach u (Ico_subset_Icc_self hu)
    have h2 := h.framed u hu
    rw [hold u (Ico_subset_Icc_self hu), show z' u = c • deriv y (μ u) from hd, map_smul] at h1 h2
    rw [fderiv_legCoord, hn] at h2
    refine ⟨hz ▸ h.mem u hu, by simp at h1; nlinarith, ?_⟩
    change outward (isUpper j) * det3 (c • Lc (deriv y (μ u))) (sheet j) (Lc (N (μ u))) < 0 at h2
    rw [show det3 (c • Lc (deriv y (μ u))) (sheet j) (Lc (N (μ u))) =
      c * det3 (Lc (deriv y (μ u))) (sheet j) (Lc (N (μ u))) by simp [det3]; ring,
      mul_left_comm] at h2
    nlinarith [h2]
  have hAd : ∀ m ∈ Ico 0 v, 0 < deriv A m := fun m hm => by
    have h0 : HasDerivAt (fun x => legCoord j (y x)) (Lc (deriv y m)) m :=
      (hasFDerivAt_legCoord j (y m)).comp_hasDerivAt m (hyd m (hUsub hm))
    have h0' : HasDerivAt D (Lc (deriv y m)).2.2 m := h0.snd.snd
    have h1 : HasDerivAt A (-(80 / 17 * (Lc (deriv y m)).2.2)) m :=
      (h0'.const_mul (80 / 17 : ℝ)).const_sub 1
    rw [h1.deriv]
    linarith [(hfact m hm).2.1]
  have hzt : Tendsto z (𝓝[<] v) (𝓝 (z v)) :=
    (h.contDiffOn.continuousOn v (right_mem_Icc.2 h.pos.le)).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset
        (Ioo_mem_nhdsLT h.pos) Ioo_subset_Icc_self)))
  have hDz : Tendsto (fun u => (legCoord j (z u)).2.2) (𝓝[<] v) (𝓝 0) := by
    have hzero : (legCoord j (z v)).2.2 = 0 := h.finish
    exact hzero ▸ (((contDiff_legCoord j).continuous.snd.snd).tendsto _).comp hzt
  obtain ⟨b₀, hb₀, hb₀s⟩ := hev (hstraight.and (hDz.eventually
    (eventually_lt_nhds (show (0 : ℝ) < 17 / 800 by norm_num))))
  set m₁ : ℝ := (b₀ + v) / 2
  have hm₁ : b₀ < m₁ ∧ m₁ < v := ⟨by simp only [m₁]; linarith [hb₀.2], by
    simp only [m₁]; linarith [hb₀.2]⟩
  have hend : ∀ m ∈ Ico m₁ v, y m = faceDiffeo j (0, 0, 4 * D m) ∧ 0 < D m ∧ D m < 17 / 800 ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ, N m = b • F + c • deriv y m := fun m hm => by
    obtain ⟨u, hu, rfl, ⟨hs, b, hb, c, hn'⟩, hD'⟩ := hb₀s m ⟨hm₁.1.trans_le hm.1, hm.2⟩
    obtain ⟨hz, hn, c', -, hd⟩ := hrun u hu
    have hDu : D (μ u) = (legCoord j (z u)).2.2 := by rw [hz]
    refine ⟨?_, (hfact _ ⟨hb₀.1.le.trans (hm₁.1.le.trans hm.1), hm.2⟩).1 j, hDu ▸ hD',
      b, hb, c * c', ?_⟩
    · rw [hz] at hs
      have : 4 * D (μ u) = ((faceDiffeo j).symm (y (μ u))).2.2 := by
        show 4 * bary (y (μ u)) j = _
        conv_lhs => rw [hs, bary_faceDiffeo_self]
        ring
      rw [this]
      exact hs
    · rw [← hn, hn', show z' u = c' • deriv y (μ u) from hd, smul_smul]
  have hlim : Tendsto A (𝓝[<] v) (𝓝 1) := by
    suffices hD0 : Tendsto D (𝓝[<] v) (𝓝 0) by
      simpa using (hD0.const_mul (80 / 17 : ℝ)).const_sub 1
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨b, hb, hbs⟩ := hev (Metric.tendsto_nhds.1 hDz ε hε)
    filter_upwards [Ioo_mem_nhdsLT hb.2] with m hm
    obtain ⟨u, hu, rfl, hu'⟩ := hbs m hm
    simp only [hD]
    rwa [← (hrun u hu).1]
  obtain ⟨θ, V, hV, hVsub, hθ, hθU, hθ0, hθd, hθm, hθlim, hθA⟩ :=
    exists_run h.pos (m₁ := m₁) ⟨hb₀.1.trans hm₁.1, hm₁.2⟩ hU hUsub hAC
      (fun m hm => ⟨⟨by simp only [hA]; linarith [(hend m hm).2.2.1],
        by simp only [hA]; linarith [(hend m hm).2.1]⟩,
        hAd m ⟨hb₀.1.le.trans (hm₁.1.le.trans hm.1), hm.2⟩⟩) hlim
  -- the last part
  obtain ⟨u₁, hu₁, hlast⟩ : ∃ u₁ ∈ Ioo (9 / 10 : ℝ) 1, ∀ u ∈ Ioo u₁ 1,
      y (θ u) = leg j u ∧ ∃ b > (0 : ℝ), ∃ c : ℝ,
        legFraming j u = b • N (θ u) + c • deriv y (θ u) := by
    obtain ⟨l, hl, hls⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hθA
    have hl1 : max l (19 / 20) < 1 := max_lt hl (by norm_num)
    refine ⟨max l (19 / 20), ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), hl1⟩,
      fun u hu => ?_⟩
    obtain ⟨hm, hAu⟩ : θ u ∈ Ico m₁ v ∧ A (θ u) = u :=
      hls ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩
    have h9 : 9 / 10 ≤ u := by linarith [le_max_right l (19 / 20 : ℝ), hu.1]
    obtain ⟨hl1, hl2⟩ := leg_eventually j h9
    obtain ⟨hy', -, -, b, hb, c, hN'⟩ := hend _ hm
    refine ⟨?_, (2 * b)⁻¹, by positivity, -(c / (2 * b)), ?_⟩
    · rw [hy', hl1]
      simp only [hA] at hAu
      rw [show 4 * D (θ u) = 17 / 20 * (1 - u) by linarith]
    · rw [hl2, hN', smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
      have hb' := hb.ne'
      rw [show (2 * b)⁻¹ * b = (2 : ℝ)⁻¹ by field_simp,
        show (2 * b)⁻¹ * c + -(c / (2 * b)) = 0 by field_simp; ring, zero_smul, add_zero]
  set u₂ : ℝ := (u₁ + 1) / 2
  have hu₂ : u₁ < u₂ ∧ u₂ < 1 := ⟨by simp only [u₂]; linarith [hu₁.2], by
    simp only [u₂]; linarith [hu₁.2]⟩
  set χ : ℝ → ℝ := fun u => Real.smoothTransition ((u - u₁) / (u₂ - u₁))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  set G₁ : ℝ → ℝ × ℝ × ℝ := fun u => if u < u₂ then y (θ u) else leg j u with hG₁
  set G₂ : ℝ → ℝ × ℝ × ℝ := fun u =>
    if u < u₂ then (1 - χ u) • N (θ u) + χ u • legFraming j u else legFraming j u with hG₂
  have hlow : ∀ u < (1 : ℝ), G₁ u = y (θ u) ∧
      G₂ u = (1 - χ u) • N (θ u) + χ u • legFraming j u := fun u hu => by
    by_cases hu' : u < u₂
    · simp [hG₁, hG₂, hu']
    · have hχ1 : χ u = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div (sub_pos.2 hu₂.1)).2 (by linarith))
      simp [hG₁, hG₂, hu', hχ1, (hlast u ⟨hu₂.1.trans_le (not_lt.1 hu'), hu⟩).1]
  set O : Set ℝ := (V ∩ Iio 1) ∪ Ioi u₂
  have hO : IsOpen O := (hV.inter isOpen_Iio).union isOpen_Ioi
  have hOsub : Icc 0 1 ⊆ O := fun u hu => by
    rcases lt_or_ge u 1 with h1 | h1
    exacts [Or.inl ⟨hVsub ⟨hu.1, h1⟩, h1⟩, Or.inr (hu₂.2.trans_le h1)]
  have hG : ContDiffOn ℝ ∞ G₁ O ∧ ContDiffOn ℝ ∞ G₂ O := by
    have hθy : ContDiffOn ℝ ∞ (fun u => y (θ u)) (V ∩ Iio 1) :=
      hy.comp (hθ.mono inter_subset_left) fun u hu => hθU hu.1
    have hθN : ContDiffOn ℝ ∞ (fun u => N (θ u)) (V ∩ Iio 1) :=
      hN.comp (hθ.mono inter_subset_left) fun u hu => hθU hu.1
    constructor <;> refine fun u hu => ?_ <;> rcases hu with hu | hu
    · exact (((hθy.congr fun w hw => (hlow w hw.2).1) u hu).contDiffAt
        ((hV.inter isOpen_Iio).mem_nhds hu)).contDiffWithinAt
    · exact ((contDiff_leg j).contDiffAt.congr_of_eventuallyEq (eventually_of_mem
        (Ioi_mem_nhds hu) fun w hw => if_neg (not_lt.2 (le_of_lt (mem_Ioi.1 hw))))).contDiffWithinAt
    · exact ((((((contDiff_const.sub hχ).contDiffOn).smul hθN).add
        (hχ.contDiffOn.smul (contDiff_legFraming j).contDiffOn)).congr
          fun w hw => (hlow w hw.2).2) u hu |>.contDiffAt
            ((hV.inter isOpen_Iio).mem_nhds hu)).contDiffWithinAt
    · exact ((contDiff_legFraming j).contDiffAt.congr_of_eventuallyEq (eventually_of_mem
        (Ioi_mem_nhds hu) fun w hw => if_neg (not_lt.2 (le_of_lt (mem_Ioi.1 hw))))).contDiffWithinAt
  obtain ⟨γ, hγ, hγe⟩ := exists_contDiff_eventuallyEq isClosed_Icc hO hOsub hG.1
  obtain ⟨f, hf, hfe⟩ := exists_contDiff_eventuallyEq isClosed_Icc hO hOsub hG.2
  -- the points before the face
  have hin : ∀ u ∈ Ico (0 : ℝ) 1, θ u ∈ Ico 0 v ∧ γ u = y (θ u) ∧
      (∃ a > (0 : ℝ), deriv γ u = a • deriv y (θ u)) ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ, f u = b • N (θ u) + c • deriv y (θ u) := fun u hu => by
    obtain ⟨hθu, hθ'⟩ := hθd u hu
    have hγu : γ =ᶠ[𝓝 u] fun w => y (θ w) := (hγe u (Ico_subset_Icc_self hu)).trans
      (eventually_of_mem (Iio_mem_nhds hu.2) fun w hw => (hlow w hw).1)
    refine ⟨hθu, hγu.self_of_nhds, ⟨deriv θ u, hθ', ?_⟩, ?_⟩
    · rw [hγu.deriv_eq]
      exact ((hyd (θ u) (hUsub hθu)).scomp u
        ((hθ.contDiffAt (hV.mem_nhds (hVsub hu))).differentiableAt (by simp)).hasDerivAt).deriv
    · rw [(hfe u (Ico_subset_Icc_self hu)).self_of_nhds, (hlow u hu.2).2]
      rcases le_or_gt u u₁ with h1 | h1
      · refine ⟨1, one_pos, 0, ?_⟩
        rw [show χ u = 0 from Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1) (sub_pos.2 hu₂.1).le)]
        simp
      · obtain ⟨-, b, hb, c, e⟩ := hlast u ⟨h1, hu.2⟩
        refine ⟨(1 - χ u) + χ u * b, ?_, χ u * c, ?_⟩
        · have h3 : χ u ≤ 1 := Real.smoothTransition.le_one _
          rcases h3.lt_or_eq with h2 | h2
          · nlinarith [mul_nonneg (Real.smoothTransition.nonneg ((u - u₁) / (u₂ - u₁))) hb.le]
          · rw [h2]
            linarith
        · rw [e]
          module
  have hlegEnd : ∀ᶠ u in 𝓝 (1 : ℝ), γ u = leg j u ∧ f u = legFraming j u := by
    filter_upwards [hγe 1 (right_mem_Icc.2 zero_le_one), hfe 1 (right_mem_Icc.2 zero_le_one),
      Ioi_mem_nhds hu₂.2] with u h1 h2 h3
    rw [h1, h2]
    simp [hG₁, hG₂, not_lt.2 (le_of_lt (mem_Ioi.1 h3))]
  have hz1 : γ 1 = z v := by
    rw [hlegEnd.self_of_nhds.1, (leg_eventually j (by norm_num : (9 / 10 : ℝ) ≤ 1)).1, sub_self,
      mul_zero]
    have hz3 : Tendsto (fun u => faceDiffeo j (0, 0, 4 * (legCoord j (z u)).2.2)) (𝓝[<] v)
        (𝓝 (faceDiffeo j (0, 0, 0))) := by
      have hc : Continuous fun s : ℝ => faceDiffeo j (0, 0, 4 * s) :=
        (faceDiffeo j).continuous.comp (by fun_prop)
      exact (hc.tendsto' 0 _ (by simp)).comp hDz
    refine (tendsto_nhds_unique (hzt.congr' ?_) hz3).symm
    filter_upwards [hstraight] with u hu
    refine hu.1.trans (congrArg (fun s : ℝ => faceDiffeo j (0, 0, s)) ?_)
    show _ = 4 * bary (z u) j
    conv_rhs => rw [hu.1, bary_faceDiffeo_self]
    ring
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1,
      derivWithin (fun w => legCoord j (γ w)) (Icc 0 1) u = Lc (deriv γ u) := fun u hu =>
    ((hasFDerivAt_legCoord j (γ u)).comp_hasDerivWithinAt u
      (hγ.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc zero_lt_one u hu)
  refine ⟨γ, f, fun u => if u < 1 then θ u else v, hγ, hf, ?_,
    hlegEnd.filter_mono nhdsWithin_le_nhds, ?_, ?_, by simp [hθ0], by simp, fun u hu => by
      simpa [hu.2] using hin u hu⟩
  · refine
      { pos := one_pos
        contDiffOn := (hγ.of_le (by simp)).contDiffOn
        continuousOn_framing := hf.continuous.continuousOn
        mem := fun u hu => ?_
        start := ?_
        finish := ?_
        quarter := fun u hu => ?_
        approach := fun u hu => ?_
        framed := fun u hu => ?_
        frontUp := ?_
        beside := fun u hu p hp e => ?_ }
    · rw [(hin u hu).2.1]
      exact (hfact _ (hin u hu).1).1
    · rw [(hin 0 ⟨le_rfl, zero_lt_one⟩).2.1, hθ0, ← hμ0, ← (hrun 0 ⟨le_rfl, h.pos⟩).1]
      exact h.start
    · rw [hz1]
      exact h.finish
    · rcases lt_or_eq_of_le hu.2 with h1 | rfl
      · obtain ⟨u', hu', e'⟩ := hmap _ (hin u ⟨hu.1, h1⟩).1
        rw [(hin u ⟨hu.1, h1⟩).2.1, ← e', ← (hrun u' hu').1]
        exact h.quarter u' (Ico_subset_Icc_self hu')
      · rw [hz1]
        exact h.quarter v (right_mem_Icc.2 h.pos.le)
    · rw [hderiv u hu]
      rcases lt_or_eq_of_le hu.2 with h1 | rfl
      · obtain ⟨hθu, -, ⟨a, ha, hd⟩, -⟩ := hin u ⟨hu.1, h1⟩
        rw [hd, map_smul]
        simpa using mul_neg_of_pos_of_neg ha (hfact _ hθu).2.1
      · have h2 : HasDerivAt (fun w => (legCoord j (γ w)).2.2) (-(17 / 80 : ℝ)) 1 := by
          refine HasDerivAt.congr_of_eventuallyEq (f := fun w => 17 / 80 * (1 - w)) ?_ ?_
          · simpa using ((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul (17 / 80 : ℝ)
          · filter_upwards [hlegEnd, eventually_ge_nhds (show (9 / 10 : ℝ) < 1 by norm_num)]
              with w h1 h2
            show bary (γ w) j = _
            rw [h1.1, (leg_eventually j h2).1, bary_faceDiffeo_self]
            ring
        have h4 : HasDerivAt (fun w => legCoord j (γ w)) (Lc (deriv γ 1)) 1 :=
          (hasFDerivAt_legCoord j (γ 1)).comp_hasDerivAt 1
            (hγ.differentiable (by simp) 1).hasDerivAt
        have h4' : HasDerivAt (fun w => (legCoord j (γ w)).2.2) (Lc (deriv γ 1)).2.2 1 :=
          h4.snd.snd
        have h3 := h4'.unique h2
        rw [show (Lc (deriv γ 1)).2.2 = -(17 / 80 : ℝ) from h3]
        norm_num
    · obtain ⟨hθu, -, ⟨a, ha, hd⟩, b, hb, c, hfu⟩ := hin u hu
      rw [hderiv u (Ico_subset_Icc_self hu), fderiv_legCoord, hd, hfu]
      show outward (isUpper j) *
        det3 (Lc (a • deriv y (θ u))) (sheet j) (Lc (b • N (θ u) + c • deriv y (θ u))) < 0
      rw [map_add, map_smul, map_smul, map_smul,
        show det3 (a • Lc (deriv y (θ u))) (sheet j)
            (b • Lc (N (θ u)) + c • Lc (deriv y (θ u))) =
          a * b * det3 (Lc (deriv y (θ u))) (sheet j) (Lc (N (θ u))) by simp [det3]; ring,
        mul_left_comm]
      exact mul_neg_of_pos_of_neg (mul_pos ha hb) (hfact _ hθu).2.2
    · obtain ⟨-, -, ⟨a, ha, hd⟩, -⟩ := hin 0 ⟨le_rfl, zero_lt_one⟩
      obtain ⟨-, -, c, hc, hd'⟩ := hrun 0 ⟨le_rfl, h.pos⟩
      have h1 := h.frontUp
      rw [hold 0 (left_mem_Icc.2 h.pos.le), show z' 0 = c • deriv y (μ 0) from hd', hμ0] at h1
      rw [hderiv 0 (left_mem_Icc.2 zero_le_one), hd, hθ0]
      simp only [map_smul] at h1 ⊢
      have e : ∀ r : ℝ, det3 (r • Lc (deriv y 0)) (sheet j) (0, 0, faceSide j / 4) =
          r * det3 (Lc (deriv y 0)) (sheet j) (0, 0, faceSide j / 4) := fun r => by
        simp [det3]; ring
      rw [e, mul_left_comm] at h1 ⊢
      exact mul_neg_of_pos_of_neg ha (by nlinarith [h1])
    · rcases lt_or_eq_of_le hu.2 with h1 | rfl
      · obtain ⟨u', hu', e'⟩ := hmap _ (hin u ⟨hu.1, h1⟩).1
        have hzu : γ u = z u' := by rw [(hin u ⟨hu.1, h1⟩).2.1, ← e', ← (hrun u' hu').1]
        rw [hzu] at e ⊢
        refine (h.beside u' (Ico_subset_Icc_self hu') p hp e).imp_left fun ⟨h2, h3⟩ => ?_
        have hθu : θ u = θ 0 := by rw [hθ0, ← hμ0, ← h2, e']
        have hu0 : u = 0 := hθm.injOn ⟨hu.1, h1⟩ ⟨le_rfl, zero_lt_one⟩ hθu
        subst hu0
        refine ⟨rfl, ?_⟩
        rw [hzu, h3, h2]
      · rw [hz1] at e ⊢
        refine (h.beside v (right_mem_Icc.2 h.pos.le) p hp e).imp_left fun ⟨h2, _⟩ => ?_
        exact absurd h2 h.pos.ne'
  · intro u hu
    rcases lt_or_eq_of_le hu.2 with h1 | rfl
    · exact (((hθ.contDiffAt (hV.mem_nhds (hVsub ⟨hu.1, h1⟩))).continuousAt).congr
        (eventually_of_mem (Iio_mem_nhds h1) fun w hw => (if_pos hw).symm)).continuousWithinAt
    · rw [continuousWithinAt_Icc_iff_Iic zero_lt_one, ← continuousWithinAt_Iio_iff_Iic]
      show Tendsto _ _ (𝓝 (if (1 : ℝ) < 1 then θ 1 else v))
      rw [if_neg (lt_irrefl 1)]
      exact hθlim.congr' (eventually_nhdsWithin_of_forall fun w hw => (if_pos hw).symm)
  · intro x hx w hw hxw
    rcases lt_or_eq_of_le hw.2 with h1 | rfl
    · simpa [h1, hxw.trans h1] using hθm ⟨hx.1, hxw.trans h1⟩ ⟨hw.1, h1⟩ hxw
    · simpa [hxw] using (hθd x ⟨hx.1, hxw⟩).1.2

end FieldTheoryResults.Orbifold.Rigidity

end
