/-
Coordinates along a surface in the product of the line with a three-manifold.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PlaneMaps
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Thick
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Coordinates along a surface

## Main results

* `EmbeddedContact.IsInvariantStructure.exists_isBox`: near a point of an immersed surface there are
  coordinates in which the surface is a plane and the structure is nearly the standard one.
* `EmbeddedContact.IsInvariantStructure.exists_isBox_apply_zero_eq`: the same near any point.
-/

open Complex Filter Function Metric Set Topology Module FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E →L[ℝ] E} {D : ℂ →L[ℝ] E}

/-- The plane spanned by `w` and `J w` as a map of the complex numbers. -/
def complexSpan (J : E →L[ℝ] E) (w : E) : ℂ →L[ℝ] E :=
  reCLM.smulRight w + imCLM.smulRight (J w)

theorem complexSpan_apply (w : E) (z : ℂ) : complexSpan J w z = z.re • w + z.im • J w := rfl

theorem complexSpan_I_mul (hJ : ∀ w, J (J w) = -w) (w : E) (z : ℂ) :
    complexSpan J w (I * z) = J (complexSpan J w z) := by
  simp [complexSpan_apply, hJ, add_comm]

theorem map_complex_mul (h : ∀ v, D (I * v) = J (D v)) (c v : ℂ) :
    D (c * v) = c.re • D v + c.im • J (D v) := by
  have h1 : c * v = c.re • v + c.im • (I * v) := by
    refine Complex.ext ?_ (by simp)
    simp
    ring
  rw [h1, map_add, map_smul, map_smul, h]

/-- A complex line in a complex plane has a complement. -/
theorem exists_equiv_coprod (hE : finrank ℝ E = 4) (hJ : ∀ w, J (J w) = -w) (hD : D ≠ 0)
    (h : ∀ v, D (I * v) = J (D v)) :
    ∃ (w : E) (L : (ℂ × ℂ) ≃L[ℝ] E), (L : ℂ × ℂ →L[ℝ] E) = D.coprod (complexSpan J w) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by lia)
  have hi (v : ℂ) (hv : D v = 0) : v = 0 := by
    by_contra h0
    refine hD (ContinuousLinearMap.ext fun u => ?_)
    rw [← div_mul_cancel₀ u h0, map_complex_mul h, hv]
    simp
  obtain ⟨w, hw⟩ : ∃ w, w ∉ LinearMap.range D.toLinearMap := by
    by_contra! hw
    have h1 := LinearMap.finrank_range_le D.toLinearMap
    rw [(Submodule.eq_top_iff'.2 hw), finrank_top, hE, finrank_real_complex] at h1
    lia
  have h1 : Injective (D.coprod (complexSpan J w)) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨a, z⟩ h1 => ?_
    rw [ContinuousLinearMap.coprod_apply] at h1
    by_cases hz : z = 0
    · subst hz
      exact Prod.ext (hi a (by simpa using h1)) rfl
    · refine absurd ⟨z⁻¹ * -a, ?_⟩ hw
      have h2 : complexSpan J w 1 = w := by simp [complexSpan_apply]
      have h3 := map_complex_mul (complexSpan_I_mul hJ w) z⁻¹ z
      rw [inv_mul_cancel₀ hz, h2, eq_neg_of_add_eq_zero_right h1, ← map_neg] at h3
      exact (map_complex_mul h _ _).trans h3.symm
  exact ⟨w, (LinearEquiv.ofBijective (D.coprod (complexSpan J w)).toLinearMap ⟨h1,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hE])).1
      h1⟩).toContinuousLinearEquiv, by ext <;> rfl⟩

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {X : M → ℝ× Space →L[ℝ] ℝ × Space} {x₀ : M}

/-- The differential of a map to the product, read in a chart. -/
theorem fderiv_extChartAt_eq {Φ : ℂ × ℂ → ℝ × M} {q : ℂ × ℂ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ q)
    (hq : (Φ q).2 ∈ (extChartAt (𝓡 3) x₀).source) :
    fderiv ℝ (fun q => ((Φ q).1, extChartAt (𝓡 3) x₀ (Φ q).2)) q =
      (lineChange (Φ q).2 x₀ (Φ q).2).comp (boxDeriv Φ q) := by
  have h1 : HasFDerivAt (fun q => (Φ q).1) (fderiv ℝ (fun q => (Φ q).1) q) q :=
    hΦ.fst.differentiableAt.hasFDerivAt
  rw [extChartAt_source] at hq
  have hx := hasMFDerivAt_extChartAt (I := 𝓡 3) hq
  rw [mfderiv_chartAt_eq_tangentCoordChange hq] at hx
  exact (h1.prodMk (hasMFDerivAt_iff_hasFDerivAt.1 (hx.comp q hΦ.snd.hasMFDerivAt))).fderiv

private theorem chartStructure_lineChange_aux {x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source)
    (w : ℝ × Space) :
    chartStructure X x₀ (extChartAt (𝓡 3) x₀ x) (lineChange x x₀ x w) =
      lineChange x x₀ x (X x w) := by
  have h : lineChange x₀ x x (lineChange x x₀ x w) = w :=
    DFunLike.congr_fun (lineChange_comp (mem_extChartAt_source _) hx) w
  simp only [chartStructure, (extChartAt (𝓡 3) x₀).left_inv hx,
    ContinuousLinearMap.comp_apply, h]

private theorem chartStructure_chartStructure_aux (hX : IsInvariantStructure X) {y : Space}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).target) (w : ℝ × Space) :
    chartStructure X x₀ y (chartStructure X x₀ y w) = -w := by
  have hs (x : M) (u : ℝ × Space) : X x (X x u) = -u := by
    exact hX.apply_apply x u
  have hx := (extChartAt (𝓡 3) x₀).map_target hy
  have h : lineChange ((extChartAt (𝓡 3) x₀).symm y) x₀ ((extChartAt (𝓡 3) x₀).symm y)
      (lineChange x₀ ((extChartAt (𝓡 3) x₀).symm y) ((extChartAt (𝓡 3) x₀).symm y) w) = w :=
    DFunLike.congr_fun (lineChange_comp hx (mem_extChartAt_source _)) w
  have h1 := chartStructure_lineChange_aux (X := X) hx
  rw [(extChartAt (𝓡 3) x₀).right_inv hy] at h1
  rw [← h, h1, h1, hs, map_neg]

private theorem fderiv_chart_aux {ψ : ℂ → ℝ × M} {z : ℂ}
    (hψ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ψ z)
    (hz : (ψ z).2 ∈ (extChartAt (𝓡 3) x₀).source) :
    fderiv ℝ (fun z => ((ψ z).1, extChartAt (𝓡 3) x₀ (ψ z).2)) z =
      (lineChange (ψ z).2 x₀ (ψ z).2).comp (curveDeriv (planeMap ∅ ψ) z) := by
  have hz' := hz
  rw [extChartAt_source] at hz'
  have hx := hasMFDerivAt_extChartAt (I := 𝓡 3) hz'
  rw [mfderiv_chartAt_eq_tangentCoordChange hz'] at hx
  exact ((hasMFDerivAt_iff_hasFDerivAt.1 hψ.fst.hasMFDerivAt).prodMk
    (hasMFDerivAt_iff_hasFDerivAt.1 (hx.comp z hψ.snd.hasMFDerivAt))).fderiv

/-- **Coordinates near a point** from a local diffeomorphism to a chart. -/
theorem IsInvariantStructure.exists_isBox_of_equiv (hX : IsInvariantStructure X)
    {F : ℂ × ℂ → ℝ × Space} (hF : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ F p)
    (hF0 : (F 0).2 ∈ (extChartAt (𝓡 3) x₀).target) {L : (ℂ × ℂ) ≃L[ℝ] ℝ × Space}
    (hL : HasFDerivAt F (L : ℂ × ℂ →L[ℝ] ℝ × Space) 0)
    (hLI : ∀ v, L (I • v) = chartStructure X x₀ (F 0).2 (L v)) {W : Set (ℝ × M)}
    (hW : W ∈ 𝓝 ((F 0).1, (extChartAt (𝓡 3) x₀).symm (F 0).2)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
      IsBox X (ball 0 3) (fun q => ((F (r • q)).1, (extChartAt (𝓡 3) x₀).symm (F (r • q)).2)) J ∧
      MapsTo (fun q => ((F (r • q)).1, (extChartAt (𝓡 3) x₀).symm (F (r • q)).2)) (ball 0 3) W ∧
      (∀ v, J 0 v = I • v) ∧ ∀ q ∈ ball (0 : ℂ × ℂ) 3, ∀ v, ‖J q v - I • v‖ ≤ ‖v‖ / 9 := by
  let T := (extChartAt (𝓡 3) x₀).target
  have hT : IsOpen T := isOpen_extChartAt_target x₀
  have hF0' := hF.self_of_nhds
  let e := hF0'.toOpenPartialHomeomorph F hL (by simp)
  let G (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (fderiv ℝ F p).inverse.comp ((chartStructure X x₀ (F p).2).comp (fderiv ℝ F p))
  have hG0 (v : ℂ × ℂ) : G 0 v = I • v := by
    simp only [G, hL.fderiv, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.comp_apply]
    exact (congrArg L.symm (hLI v).symm).trans (L.symm_apply_apply _)
  have h1 : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), ContDiffAt ℝ ∞ F p ∧ p ∈ e.source ∧ (F p).2 ∈ T ∧
      fderiv ℝ F p ∈ range ((↑) : ((ℂ × ℂ) ≃L[ℝ] ℝ × Space) → ℂ × ℂ →L[ℝ] ℝ × Space) := by
    have h2 : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), p ∈ e.source :=
      e.open_source.mem_nhds (hF0'.mem_toOpenPartialHomeomorph_source hL (by simp))
    refine hF.and (h2.and ((hF0'.continuousAt.snd.eventually (hT.mem_nhds hF0)).and ?_))
    have h2 := (hF0'.fderiv_right (m := ∞) (by simp)).continuousAt
    rw [ContinuousAt, hL.fderiv] at h2
    exact h2.eventually L.nhds
  have hG {p : ℂ × ℂ} (hp : ContDiffAt ℝ ∞ F p) (hT' : (F p).2 ∈ T)
      (hi : fderiv ℝ F p ∈ range ((↑) : ((ℂ × ℂ) ≃L[ℝ] ℝ × Space) → ℂ × ℂ →L[ℝ] ℝ × Space)) :
      ContDiffAt ℝ ∞ G p := by
    obtain ⟨A, hA⟩ := hi
    have h2 := hp.fderiv_right (m := ∞) (by simp)
    have h3 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (fderiv ℝ F p) :=
      hA ▸ contDiffAt_map_inverse A
    have h4 : ContDiffAt ℝ ∞ (chartStructure X x₀) (F p).2 :=
      (hX.contDiffOn x₀).contDiffAt (hT.mem_nhds hT')
    have h5 : ContDiffAt ℝ ∞ (fun p => chartStructure X x₀ (F p).2) p :=
      ContDiffAt.comp (g := chartStructure X x₀) p h4 hp.snd
    exact (h3.comp p h2).clm_comp (h5.clm_comp h2)
  obtain ⟨h0, -, h0T, h0i⟩ := h1.self_of_nhds
  have h2 : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), ‖G p - G 0‖ ≤ 1 / 9 := by
    have h3 : ContinuousAt (fun p => ‖G p - G 0‖) 0 :=
      ((hG h0 h0T h0i).continuousAt.sub continuousAt_const).norm
    exact (h3.tendsto.eventually_lt_const (by norm_num)).mono fun _ h => h.le
  have h3 : ContMDiffOn 𝓘(ℝ, Space) (𝓡 3) ∞ (extChartAt (𝓡 3) x₀).symm T :=
    contMDiffOn_extChartAt_symm x₀
  let Ψ (p : ℂ × ℂ) : ℝ × M := ((F p).1, (extChartAt (𝓡 3) x₀).symm (F p).2)
  have hΨ {p : ℂ × ℂ} (hp : ContDiffAt ℝ ∞ F p) (hT' : (F p).2 ∈ T) :
      ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Ψ p :=
    hp.fst.contMDiffAt.prodMk
      ((h3.contMDiffAt (hT.mem_nhds hT')).comp p hp.snd.contMDiffAt)
  have h4 : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), Ψ p ∈ W := (hΨ h0 h0T).continuousAt.eventually hW
  obtain ⟨ρ, hρ, hP⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and h4))
  filter_upwards [Ioo_mem_nhdsGT (show 0 < ρ / 3 by positivity)] with r hr
  have hr' {q : ℂ × ℂ} (hq : q ∈ ball (0 : ℂ × ℂ) 3) : r • q ∈ ball (0 : ℂ × ℂ) ρ := by
    rw [mem_ball_zero_iff] at hq ⊢
    rw [norm_smul, Real.norm_of_nonneg hr.1.le]
    nlinarith [hr.1, hr.2, norm_nonneg q]
  have hd {q : ℂ × ℂ} (hq : q ∈ ball (0 : ℂ × ℂ) 3) :
      (lineChange (Ψ (r • q)).2 x₀ (Ψ (r • q)).2).comp (boxDeriv (fun q => Ψ (r • q)) q) =
        r • fderiv ℝ F (r • q) := by
    obtain ⟨⟨h5, -, h6, -⟩, -⟩ := hP _ (hr' hq)
    have h7 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun q => Ψ (r • q)) q :=
      (hΨ h5 h6).comp q (contDiff_const_smul r).contDiffAt.contMDiffAt
    rw [← fderiv_extChartAt_eq (h7.mdifferentiableAt (by simp))
      ((extChartAt (𝓡 3) x₀).map_target h6)]
    have h8 : (fun q => ((Ψ (r • q)).1, extChartAt (𝓡 3) x₀ (Ψ (r • q)).2)) =ᶠ[𝓝 q]
        fun q => F (r • q) := by
      filter_upwards [isOpen_ball.mem_nhds hq] with q hq
      exact Prod.ext rfl ((extChartAt (𝓡 3) x₀).right_inv (hP _ (hr' hq)).1.2.2.1)
    rw [h8.fderiv_eq]
    exact ((h5.differentiableAt (by simp)).hasFDerivAt.comp q
      ((hasFDerivAt_id q).const_smul r)).fderiv.trans (by ext <;> simp)
  refine ⟨fun q => G (r • q), ⟨fun q hq => ?_, fun q hq q' hq' h => ?_, fun q hq => ?_,
    fun q hq => ?_, fun q hq u => ?_⟩, fun q hq => (hP _ (hr' hq)).2.2, fun v => ?_,
      fun q hq v => ?_⟩
  · obtain ⟨⟨h5, -, h6, -⟩, -⟩ := hP _ (hr' hq)
    exact ((hΨ h5 h6).comp q (contDiff_const_smul r).contDiffAt.contMDiffAt).contMDiffWithinAt
  · obtain ⟨⟨-, h5, h6, -⟩, -⟩ := hP _ (hr' hq)
    obtain ⟨⟨-, h5', h6', -⟩, -⟩ := hP _ (hr' hq')
    obtain ⟨h7, h8⟩ := Prod.mk.inj h
    have h7 : F (r • q) = F (r • q') :=
      Prod.ext h7 ((extChartAt (𝓡 3) x₀).symm.injOn h6 h6' h8)
    exact smul_right_injective _ hr.1.ne' (e.injOn h5 h5' h7)
  · obtain ⟨A, hA⟩ := (hP _ (hr' hq)).1.2.2.2
    have h5 := hd hq
    rw [← hA] at h5
    refine Injective.of_comp (f := lineChange (Ψ (r • q)).2 x₀ (Ψ (r • q)).2) ?_
    rw [← ContinuousLinearMap.coe_comp, h5]
    exact (smul_right_injective _ hr.1.ne').comp A.injective
  · obtain ⟨⟨h5, -, h6, h7⟩, -⟩ := hP _ (hr' hq)
    exact ((hG h5 h6 h7).comp q (contDiff_const_smul r).contDiffAt).contDiffWithinAt
  · obtain ⟨⟨h5, -, h6, A, hA⟩, -⟩ := hP _ (hr' hq)
    have h7 := (extChartAt (𝓡 3) x₀).map_target h6
    have h8 (v : ℂ × ℂ) : lineChange (Ψ (r • q)).2 x₀ (Ψ (r • q)).2
        (boxDeriv (fun q => Ψ (r • q)) q v) = r • fderiv ℝ F (r • q) v :=
      DFunLike.congr_fun (hd hq) v
    have h9 : Injective (lineChange (Ψ (r • q)).2 x₀ (Ψ (r • q)).2) :=
      LeftInverse.injective (g := lineChange x₀ (Ψ (r • q)).2 (Ψ (r • q)).2) fun v =>
        DFunLike.congr_fun (lineChange_comp (mem_extChartAt_source _) h7) v
    refine h9 ?_
    rw [h8, ← chartStructure_lineChange_aux h7, h8, map_smul]
    congr 1
    rw [(extChartAt (𝓡 3) x₀).right_inv h6]
    simp only [G, ← hA, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.comp_apply]
    exact A.apply_symm_apply _
  · simp [hG0]
  · have h5 := (hP _ (hr' hq)).2.1
    rw [← hG0, ← sub_apply]
    refine ((G (r • q) - G 0).le_opNorm v).trans ?_
    linarith [mul_le_mul_of_nonneg_right h5 (norm_nonneg v)]

set_option maxHeartbeats 1000000 in
/-- **Coordinates along a surface** in which the structure is nearly the standard one. -/
theorem IsInvariantStructure.exists_isBox (hX : IsInvariantStructure X) {ψ : ℂ → ℝ × M}
    (hψ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ ψ (ball 0 1))
    (h0 : curveDeriv (planeMap ∅ ψ) (0 : ℂ) ≠ 0)
    (h : ∀ v, curveDeriv (planeMap ∅ ψ) (0 : ℂ) (I * v) =
      X (ψ 0).2 (curveDeriv (planeMap ∅ ψ) (0 : ℂ) v)) {W : Set (ℝ × M)} (hW : W ∈ 𝓝 (ψ 0)) :
    ∃ (r : ℝ) (Φ : ℂ × ℂ → ℝ × M) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), 0 < r ∧ r < 1 / 3 ∧
      IsBox X (ball 0 3) Φ J ∧ MapsTo Φ (ball 0 3) W ∧ (∀ z, ‖z‖ < 3 → Φ (z, 0) = ψ (r * z)) ∧
      (∀ v, J 0 v = I • v) ∧ ∀ q ∈ ball (0 : ℂ × ℂ) 3, ∀ v, ‖J q v - I • v‖ ≤ ‖v‖ / 9 := by
  let x₀ := (ψ 0).2
  let f (z : ℂ) : ℝ × Space := ((ψ z).1, extChartAt (𝓡 3) x₀ (ψ z).2)
  have hx : x₀ ∈ (extChartAt (𝓡 3) x₀).source := mem_extChartAt_source x₀
  have hψ0 (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ ψ z := hψ.contMDiffAt (isOpen_ball.mem_nhds hz)
  have hD : fderiv ℝ f 0 = (lineChange x₀ x₀ x₀).comp (curveDeriv (planeMap ∅ ψ) (0 : ℂ)) :=
    fderiv_chart_aux (x₀ := x₀) ((hψ0 0 (mem_ball_self one_pos)).mdifferentiableAt (by simp)) hx
  have hU : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) 1 ∧ (ψ z).2 ∈ (extChartAt (𝓡 3) x₀).source :=
    Filter.Eventually.and (ball_mem_nhds _ one_pos)
      ((hψ0 0 (mem_ball_self one_pos)).continuousAt.snd.eventually (extChartAt_source_mem_nhds x₀))
  have hf (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1 ∧ (ψ z).2 ∈ (extChartAt (𝓡 3) x₀).source) :
      ContDiffAt ℝ ∞ f z := by
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) ∞ (fun ζ => extChartAt (𝓡 3) x₀ (ψ ζ).2) z :=
      (contMDiffAt_extChartAt' (by simpa using hz.2)).comp z
        (contMDiffAt_snd.comp z (hψ0 z hz.1))
    exact (contMDiffAt_fst.comp z (hψ0 z hz.1)).contDiffAt.prodMk h2.contDiffAt
  have hy : (f 0).2 ∈ (extChartAt (𝓡 3) x₀).target := (extChartAt (𝓡 3) x₀).map_source hx
  have hJ := chartStructure_chartStructure_aux hX hy
  have hD0 : fderiv ℝ f 0 ≠ 0 := fun h1 => h0 <| by
    rw [← (curveDeriv (planeMap ∅ ψ) (0 : ℂ)).id_comp, ← lineChange_comp hx hx,
      ContinuousLinearMap.comp_assoc, ← hD, h1, ContinuousLinearMap.comp_zero]
  have hDI (v : ℂ) : fderiv ℝ f 0 (I * v) = chartStructure X x₀ (f 0).2 (fderiv ℝ f 0 v) := by
    rw [hD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h]
    exact (chartStructure_lineChange_aux hx _).symm
  obtain ⟨w, L, hL⟩ := exists_equiv_coprod (by simp) hJ hD0 hDI
  let F (p : ℂ × ℂ) : ℝ × Space := f p.1 + complexSpan (chartStructure X x₀ (f 0).2) w p.2
  have hF0 : F 0 = f 0 := by simp [F]
  have hF : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), ContDiffAt ℝ ∞ F p := by
    filter_upwards [(continuous_fst.tendsto (0 : ℂ × ℂ)).eventually hU] with p hp
    exact ((hf _ hp).comp p contDiffAt_fst).add
      ((ContinuousLinearMap.contDiff _).comp contDiff_snd).contDiffAt
  have hL' : HasFDerivAt F (L : ℂ × ℂ →L[ℝ] ℝ × Space) 0 := by
    have h1 := ((hf 0 hU.self_of_nhds).differentiableAt (by simp)).hasFDerivAt.comp (0 : ℂ × ℂ)
      hasFDerivAt_fst |>.add ((complexSpan (chartStructure X x₀ (f 0).2) w).hasFDerivAt.comp
        (0 : ℂ × ℂ) hasFDerivAt_snd)
    rw [hL]
    exact h1
  have h1 := hX.exists_isBox_of_equiv hF (x₀ := x₀) (by rwa [hF0]) hL' (fun v => ?_) (W := W) ?_
  · obtain ⟨ε, hε, hU⟩ := Metric.eventually_nhds_iff_ball.1 hU
    obtain ⟨r, ⟨G, h2, h3, h4⟩, hr⟩ := (h1.and
      (Ioo_mem_nhdsGT (show 0 < min (ε / 3) (1 / 3) by positivity))).exists
    refine ⟨r, _, G, hr.1, hr.2.trans_le (min_le_right _ _), h2, h3, fun z hz => ?_, h4⟩
    have h5 : (r * z : ℂ) ∈ ball (0 : ℂ) ε := by
      have := hr.2.trans_le (min_le_left _ _)
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr.1.le]
      nlinarith [norm_nonneg z, hr.1]
    have h6 : F (r • (z, 0)) = f (r * z) := by simp [F]
    simp only [h6]
    exact Prod.ext rfl ((extChartAt (𝓡 3) x₀).left_inv (hU _ h5).2)
  · have h2 (v : ℂ × ℂ) : L v =
        fderiv ℝ f 0 v.1 + complexSpan (chartStructure X x₀ (f 0).2) w v.2 :=
      DFunLike.congr_fun hL v
    rw [hF0, h2, h2, map_add, ← hDI, ← complexSpan_I_mul hJ]
    rfl
  · rw [hF0]
    exact (Prod.ext rfl ((extChartAt (𝓡 3) x₀).left_inv hx) :
      ((f 0).1, (extChartAt (𝓡 3) x₀).symm (f 0).2) = ψ 0) ▸ hW

set_option maxHeartbeats 1000000 in
/-- **Coordinates near a point** in which the structure is nearly the standard one. -/
theorem IsInvariantStructure.exists_isBox_apply_zero_eq (hX : IsInvariantStructure X) (x : ℝ × M) :
    ∃ (Φ : ℂ × ℂ → ℝ × M) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), IsBox X (ball 0 3) Φ J ∧ Φ 0 = x ∧
      (∀ v, J 0 v = I • v) ∧ ∀ q ∈ ball (0 : ℂ × ℂ) 3, ∀ v, ‖J q v - I • v‖ ≤ ‖v‖ / 9 := by
  have hx := mem_extChartAt_source (I := 𝓡 3) x.2
  have hy := (extChartAt (𝓡 3) x.2).map_source hx
  obtain ⟨S, hS⟩ : ∃ S : ℝ × Space →L[ℝ] ℝ × Space,
      S = chartStructure X x.2 (extChartAt (𝓡 3) x.2 x.2) := ⟨_, rfl⟩
  have hJ : ∀ w, S (S w) = -w := fun w => by
    rw [hS]
    exact chartStructure_chartStructure_aux hX hy w
  obtain ⟨w, L, hL⟩ := exists_equiv_coprod (J := S) (D := complexSpan S (1, 0)) (by simp) hJ
    (fun h => by simpa [complexSpan_apply] using DFunLike.congr_fun h 1) (complexSpan_I_mul hJ _)
  have h1 (v : ℂ × ℂ) : L v = complexSpan S (1, 0) v.1 + complexSpan S w v.2 :=
    DFunLike.congr_fun hL v
  obtain ⟨r, J, h2, -, h3⟩ := (hX.exists_isBox_of_equiv (x₀ := x.2) (L := L) (W := univ)
    (F := fun p => (x.1, extChartAt (𝓡 3) x.2 x.2) + L p)
    (.of_forall fun _ => (contDiff_const.add L.contDiff).contDiffAt) (by simp)
    (L.hasFDerivAt.const_add _) (fun v => by
      have h2 : ((x.1, extChartAt (𝓡 3) x.2 x.2) + L 0).2 = extChartAt (𝓡 3) x.2 x.2 := by simp
      rw [h2, ← hS, h1, h1, map_add, ← complexSpan_I_mul hJ, ← complexSpan_I_mul hJ]
      rfl) univ_mem).exists
  refine ⟨_, J, h2, ?_, h3⟩
  simp

end EmbeddedContact
