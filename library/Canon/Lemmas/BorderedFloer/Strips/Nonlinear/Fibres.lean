/-
Exponential maps in flat charts and oriented flat charts.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.OrientedChart
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Exponential

/-!
# Exponential maps in flat charts

In a flat chart the inverse of the flat difference is a family `E a` of diffeomorphisms of small
discs, with `E a 0 = a` and positive determinant, that carries the tangent line of either curve at
one of its points into the curve; where two flat charts meet the inverses differ by the derivative
of the change of chart.  Every point off the puncture has a flat chart that keeps the orientation.

## Main results

* `BorderedFloer.Strips.FlatSystem.exists_chartExponential`: the inverse.
* `BorderedFloer.Strips.exists_oriented_isFlatChart`: oriented flat charts.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric HeegaardFloer FloerAnalysis.CPT BorderedFloer.CurveBootstrap

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- A continuous real function that is injective on an interval takes, inside it, all values near
a value. -/
theorem eventually_exists_eq_of_injOn {h : ℝ → ℝ} {t η : ℝ} (hη : 0 < η)
    (hc : ContinuousOn h (Icc (t - η) (t + η))) (hi : InjOn h (Icc (t - η) (t + η))) :
    ∀ᶠ v in 𝓝 (h t), ∃ t' ∈ Icc (t - η) (t + η), h t' = v := by
  have hle : t - η ≤ t + η := by linarith
  have ht : t ∈ Icc (t - η) (t + η) := ⟨by linarith, by linarith⟩
  rcases hc.strictMonoOn_of_injOn_Icc' hle hi with hm | hm
  · filter_upwards [Ioo_mem_nhds (hm (left_mem_Icc.2 hle) ht (by linarith))
      (hm ht (right_mem_Icc.2 hle) (by linarith))] with v hv
    exact intermediate_value_Icc hle hc (Ioo_subset_Icc_self hv)
  · filter_upwards [Ioo_mem_nhds (hm ht (right_mem_Icc.2 hle) (by linarith))
      (hm (left_mem_Icc.2 hle) ht (by linarith))] with v hv
    exact intermediate_value_Icc' hle hc (Ioo_subset_Icc_self hv)

/-- A diffeomorphism `Θ (a, z) = (a, δ (a, z))` with `δ (a, a) = 0` whose second component keeps
a line through the origin has an inverse that keeps it, as far as a segment of the line stays in
the target. -/
theorem symm_mem_line_of_segment {Θ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)}
    (hfst : ∀ y ∈ Θ.source, (Θ y).1 = y.1) {L M : ℂ →L[ℝ] ℝ} {u : ℂ}
    (hL : ∀ w, L w = 0 ↔ w = M w • u) (hM : ∀ t : ℝ, M (t • u) = t)
    (hline : ∀ y ∈ Θ.source, L y.1 = 0 → L y.2 = 0 → L (Θ y).2 = 0) {a : ℂ} (ha : L a = 0)
    (haΘ : (a, a) ∈ Θ.source) (hdiag : (Θ (a, a)).2 = 0) {v : ℂ} (hv : L v = 0)
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, (a, τ • v) ∈ Θ.target) : L (Θ.symm (a, v)).2 = 0 := by
  set g : ℝ → ℂ := fun τ => (Θ.symm (a, τ • v)).2
  have hgc : ContinuousOn g (Icc 0 1) := continuous_snd.comp_continuousOn
    (Θ.continuousOn_symm.comp (by fun_prop : Continuous fun τ : ℝ => (a, τ • v)).continuousOn hseg)
  have hg0 : g 0 = a := by
    have h : Θ (a, a) = (a, 0) := Prod.ext (hfst _ haΘ) hdiag
    simp only [g, zero_smul, ← h, Θ.left_inv haΘ]
  set T : Set ℝ := {τ | L (g τ) = 0}
  have hclosed : IsClosed (T ∩ Icc 0 1) := by
    rw [inter_comm]
    exact (L.continuous.comp_continuousOn hgc).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  suffices h : Icc (0 : ℝ) 1 ⊆ T by simpa [T, g] using h (right_mem_Icc.2 zero_le_one)
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin hclosed
    (by simp [T, hg0, ha]) fun τ hτ => ?_
  -- near such a time the line through `g τ` gives the values
  obtain ⟨hτT, hτ0, hτ1⟩ := hτ
  set y := Θ.symm (a, τ • v) with hy
  have hys : y ∈ Θ.source := Θ.map_target (hseg τ ⟨hτ0, hτ1.le⟩)
  have hy1 : y.1 = a := by rw [← hfst y hys, hy, Θ.right_inv (hseg τ ⟨hτ0, hτ1.le⟩)]
  set t₀ := M y.2
  have hy2 : y.2 = t₀ • u := (hL _).1 hτT
  have hcont : Continuous fun t : ℝ => (a, t • u) := by fun_prop
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1
    ((Θ.open_source.preimage hcont).mem_nhds (show (a, t₀ • u) ∈ Θ.source by
      rw [← hy2, ← hy1]; exact hys))
  have hI : ∀ t ∈ Icc (t₀ - η / 2) (t₀ + η / 2), (a, t • u) ∈ Θ.source := fun t ht => hsub (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2])
  have hval : ∀ t ∈ Icc (t₀ - η / 2) (t₀ + η / 2),
      Θ (a, t • u) = (a, M (Θ (a, t • u)).2 • u) := fun t ht =>
    Prod.ext (hfst _ (hI t ht)) ((hL _).1 (hline _ (hI t ht) ha ((hL _).2 (by rw [hM]))))
  have hhc : ContinuousOn (fun t : ℝ => M (Θ (a, t • u)).2) (Icc (t₀ - η / 2) (t₀ + η / 2)) :=
    M.continuous.comp_continuousOn (continuous_snd.comp_continuousOn
      (Θ.continuousOn.comp hcont.continuousOn hI))
  have hhi : InjOn (fun t : ℝ => M (Θ (a, t • u)).2) (Icc (t₀ - η / 2) (t₀ + η / 2)) := by
    intro t ht t' ht' h
    have h1 : Θ (a, t • u) = Θ (a, t' • u) := by
      rw [hval t ht, hval t' ht', show M (Θ (a, t • u)).2 = M (Θ (a, t' • u)).2 from h]
    have h2 := congrArg M (congrArg Prod.snd (Θ.injOn (hI t ht) (hI t' ht') h1))
    rwa [hM, hM] at h2
  have h0 : M (Θ (a, t₀ • u)).2 = τ * M v := by
    rw [show (a, t₀ • u) = y from Prod.ext hy1.symm hy2.symm, hy,
      Θ.right_inv (hseg τ ⟨hτ0, hτ1.le⟩)]
    exact (map_smul M τ v).trans (smul_eq_mul _ _)
  have hev := eventually_exists_eq_of_injOn (half_pos hη) hhc hhi
  rw [h0] at hev
  have hev' : ∀ᶠ τ' in 𝓝[>] τ, (∃ t ∈ Icc (t₀ - η / 2) (t₀ + η / 2),
      M (Θ (a, t • u)).2 = τ' * M v) ∧ τ' ∈ Icc (0 : ℝ) 1 := by
    refine (((continuous_id.mul continuous_const).continuousAt.eventually hev).filter_mono
      nhdsWithin_le_nhds).and ?_
    filter_upwards [Ioo_mem_nhdsGT hτ1] with τ' hτ'
    exact ⟨hτ0.trans hτ'.1.le, hτ'.2.le⟩
  filter_upwards [hev'] with τ' h'
  obtain ⟨⟨t, ht, htv⟩, hτ'⟩ := h'
  have h1 : Θ (a, t • u) = (a, τ' • v) := by
    rw [hval t ht, htv, mul_smul, ← (hL v).1 hv]
  show L (Θ.symm (a, τ' • v)).2 = 0
  rw [← h1, Θ.left_inv (hI t ht)]
  exact (hL _).2 (by rw [hM])

namespace FlatSystem

variable (e : FlatSystem H) {c : OpenPartialHomeomorph H.Surface ℂ}

/-- **The exponential map in a flat chart.** -/
theorem exists_chartExponential (hc : IsFlatChart H c) {K : Set ℂ} (hK : IsCompact K)
    (hKc : K ⊆ c.target) :
    ∃ (E : ℂ → ℂ → ℂ) (O : Set (ℂ × ℂ)) (ρ : ℝ), IsOpen O ∧ 0 < ρ ∧ K ×ˢ ball 0 ρ ⊆ O ∧
      ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => E q.1 q.2) O ∧
      (∀ a ∈ K, E a 0 = a) ∧
      (∀ q ∈ O, q.1 ∈ c.target ∧ E q.1 q.2 ∈ c.target ∧
        (c.symm q.1, c.symm (E q.1 q.2)) ∈ e.domain ∧
        flatDifference e c (c.symm q.1) (c.symm (E q.1 q.2)) = q.2 ∧
        0 < planeDet (fderiv ℝ (E q.1) q.2) ∧ (fderiv ℝ (E q.1) q.2).IsInvertible) ∧
      (∀ a ∈ K, ∀ z, ‖z - a‖ < ρ → z ∈ c.target ∧ (c.symm a, c.symm z) ∈ e.domain ∧
        E a (flatDifference e c (c.symm a) (c.symm z)) = z) ∧
      (∀ a ∈ K, c.symm a ∈ H.alphaSet → ∀ v ∈ ball (0 : ℂ) ρ, v.im = 0 →
        c.symm (E a v) ∈ H.alphaSet) ∧
      ∀ a ∈ K, c.symm a ∈ H.betaSet → ∀ v ∈ ball (0 : ℂ) ρ, v.re = 0 →
        c.symm (E a v) ∈ H.betaSet := by
  obtain ⟨Θ, hdiag, hΘ, hΘs, hΘs'⟩ := e.exists_exponential hc hK hKc
  set E : ℂ → ℂ → ℂ := fun a v => (Θ.symm (a, v)).2
  have hEs : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => E q.1 q.2) Θ.target :=
    contDiff_snd.comp_contDiffOn hΘs'
  have h0 : ∀ a ∈ K, Θ (a, a) = (a, 0) := fun a ha => by
    rw [(hΘ _ (hdiag a ha)).2.2.2]
    exact congrArg (Prod.mk a) (e.flatDifference_self _)
  have hinv : ∀ q ∈ Θ.target, Θ.symm q = (q.1, E q.1 q.2) := fun q hq => by
    refine Prod.ext ?_ rfl
    have h := congrArg Prod.fst (hΘ _ (Θ.map_target hq)).2.2.2
    rw [Θ.right_inv hq] at h
    exact h.symm
  have hval : ∀ q ∈ Θ.target, (c.symm q.1, c.symm (E q.1 q.2)) ∈ e.domain ∧
      q.1 ∈ c.target ∧ E q.1 q.2 ∈ c.target ∧
      flatDifference e c (c.symm q.1) (c.symm (E q.1 q.2)) = q.2 := fun q hq => by
    have h := hΘ _ (Θ.map_target hq)
    rw [Θ.right_inv hq, hinv q hq] at h
    exact ⟨h.2.2.1, h.1, h.2.1, (congrArg Prod.snd h.2.2.2).symm⟩
  -- the derivative in the second variable
  have hd : ∀ q ∈ Θ.target, HasFDerivAt (E q.1)
      ((fderiv ℝ (fun q : ℂ × ℂ => E q.1 q.2) q).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) q.2 :=
    fun q hq => HasFDerivAt.comp (g := fun q : ℂ × ℂ => E q.1 q.2) (f := fun v => (q.1, v)) q.2
      ((hEs.contDiffAt (Θ.open_target.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_right q.1 q.2)
  have hd0 : ∀ a ∈ K, fderiv ℝ (E a) 0 = ContinuousLinearMap.id ℝ ℂ := fun a ha => by
    have ht : (a, (0 : ℂ)) ∈ Θ.target := h0 a ha ▸ Θ.map_source (hdiag a ha)
    have hδ := e.hasFDerivAt_flatDifference hc (c.map_target (hKc ha))
    rw [c.right_inv (hKc ha)] at hδ
    have hE0 : E a 0 = a := by
      show (Θ.symm (a, 0)).2 = a
      rw [← h0 a ha, Θ.left_inv (hdiag a ha)]
    have hEa : DifferentiableAt ℝ (E a) 0 := (hd (a, 0) ht).differentiableAt
    have hev : (fun v => flatDifference e c (c.symm a) (c.symm (E a v))) =ᶠ[𝓝 0] id := by
      filter_upwards [(Θ.open_target.preimage (Continuous.prodMk_right a)).mem_nhds ht]
        with v hv using (hval _ hv).2.2.2
    rw [← hE0] at hδ
    have h1 := (hδ.comp (0 : ℂ) hEa.hasFDerivAt).fderiv
    rw [hE0] at h1
    have h2 : fderiv ℝ (fun v => flatDifference e c (c.symm a) (c.symm (E a v))) 0 =
        ContinuousLinearMap.id ℝ ℂ := by rw [hev.fderiv_eq, fderiv_id]
    rw [← h2]
    exact (ContinuousLinearMap.id_comp _).symm.trans h1.symm
  set O : Set (ℂ × ℂ) := Θ.target ∩
    (fun q : ℂ × ℂ => planeDet ((fderiv ℝ (fun q : ℂ × ℂ => E q.1 q.2) q).comp
      (ContinuousLinearMap.inr ℝ ℂ ℂ))) ⁻¹' Ioi 0
  have hO : IsOpen O := by
    have hc' : ContinuousOn (fun q : ℂ × ℂ => (fderiv ℝ (fun q : ℂ × ℂ => E q.1 q.2) q).comp
        (ContinuousLinearMap.inr ℝ ℂ ℂ)) Θ.target :=
      (hEs.continuousOn_fderiv_of_isOpen Θ.open_target (by simp)).clm_comp continuousOn_const
    have hdet : Continuous planeDet := by unfold planeDet; fun_prop
    exact (hdet.comp_continuousOn hc').isOpen_inter_preimage Θ.open_target isOpen_Ioi
  have hKO : K ×ˢ {(0 : ℂ)} ⊆ O := by
    rintro ⟨a, v⟩ ⟨ha, rfl : v = 0⟩
    have ht : (a, (0 : ℂ)) ∈ Θ.target := h0 a ha ▸ Θ.map_source (hdiag a ha)
    refine ⟨ht, ?_⟩
    rw [mem_preimage, ← (hd (a, 0) ht).fderiv, hd0 a ha, planeDet_id]
    exact zero_lt_one' ℝ
  obtain ⟨U₁, V₁, -, hV₁o, hKU, hV₁, hUV⟩ := generalized_tube_lemma hK isCompact_singleton hO hKO
  obtain ⟨r₁, hr₁, hr₁V⟩ := Metric.isOpen_iff.1 hV₁o 0 (hV₁ rfl)
  -- the diagonal has a uniform neighbourhood in the source
  have hS : IsOpen ((fun w : ℂ × ℂ => (w.1, w.1 + w.2)) ⁻¹' Θ.source) :=
    Θ.open_source.preimage (by fun_prop)
  obtain ⟨U₂, V₂, -, hV₂o, hKU₂, hV₂, hUV₂⟩ := generalized_tube_lemma hK isCompact_singleton hS
    (by rintro ⟨a, v⟩ ⟨ha, rfl : v = 0⟩; simpa using hdiag a ha)
  obtain ⟨r₂, hr₂, hr₂V⟩ := Metric.isOpen_iff.1 hV₂o 0 (hV₂ rfl)
  set ρ := min r₁ r₂
  have hKρ : K ×ˢ ball 0 ρ ⊆ O := fun q hq =>
    hUV ⟨hKU hq.1, hr₁V (ball_subset_ball (min_le_left _ _) hq.2)⟩
  have hfst : ∀ y ∈ Θ.source, (Θ y).1 = y.1 := fun y hy => by rw [(hΘ y hy).2.2.2]
  have hseg : ∀ a ∈ K, ∀ v ∈ ball (0 : ℂ) ρ, ∀ τ ∈ Icc (0 : ℝ) 1,
      (a, τ • v) ∈ Θ.target := fun a ha v hv τ hτ => by
    refine (hKρ ⟨ha, ?_⟩).1
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) hτ.2).trans_lt hv
  refine ⟨E, O, ρ, hO, lt_min hr₁ hr₂, hKρ, hEs.mono inter_subset_left, fun a ha => ?_,
    fun q hq => ?_, fun a ha z hz => ?_, fun a ha hα v hv hv0 => ?_, fun a ha hβ v hv hv0 => ?_⟩
  · show (Θ.symm (a, 0)).2 = a
    rw [← h0 a ha, Θ.left_inv (hdiag a ha)]
  · obtain ⟨h1, h2, h3, h4⟩ := hval q hq.1
    have hpos : 0 < planeDet (fderiv ℝ (E q.1) q.2) := by
      rw [(hd q hq.1).fderiv]
      exact hq.2
    refine ⟨h2, h3, h1, h4, hpos, ?_⟩
    set D := fderiv ℝ (E q.1) q.2
    refine ⟨(LinearEquiv.ofInjectiveEndo (D : ℂ →ₗ[ℝ] ℂ) ?_).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun w => rfl⟩
    refine (injective_iff_map_eq_zero (D : ℂ →ₗ[ℝ] ℂ)).2 fun w hw => ?_
    have h5 : ∀ w', planeDet D * area w w' = 0 := fun w' => by
      rw [← area_planeDet D w w', show D w = 0 from hw]
      simp [area]
    have h6 := h5 1
    have h7 := h5 Complex.I
    simp [area, hpos.ne'] at h6 h7
    exact Complex.ext h7 h6
  · have hmem : (a, z) ∈ Θ.source := by
      have h := hUV₂ (show (a, z - a) ∈ U₂ ×ˢ V₂ from
        ⟨hKU₂ ha, hr₂V (mem_ball_zero_iff.2 (hz.trans_le (min_le_right _ _)))⟩)
      simpa using h
    obtain ⟨-, hzt, hdom, hΘz⟩ := hΘ _ hmem
    refine ⟨hzt, hdom, ?_⟩
    have h := Θ.left_inv hmem
    rw [hΘz] at h
    exact congrArg Prod.snd h
  · have hmem : (a, v) ∈ Θ.target := (hKρ ⟨ha, hv⟩).1
    have hd' := hc.alpha.resolve_left (not_disjoint_iff.2 ⟨_, c.map_target (hKc ha), hα⟩)
    have ha0 : a.im = 0 := by
      have h := (hd' _ (c.map_target (hKc ha))).1 hα
      rwa [c.right_inv (hKc ha)] at h
    refine (hd' _ (c.map_target (hval _ hmem).2.2.1)).2 ?_
    rw [c.right_inv (hval _ hmem).2.2.1]
    refine symm_mem_line_of_segment (L := Complex.imCLM) (M := Complex.reCLM) (u := 1) hfst
      (fun w => ?_) (fun t => by simp) (fun y hy h1 h2 => ?_) ha0 (hdiag a ha)
      (congrArg Prod.snd (h0 a ha)) hv0 (hseg a ha v hv)
    · simp [Complex.ext_iff]
    · obtain ⟨hy1, hy2, hyd, hyΘ⟩ := hΘ y hy
      rw [hyΘ]
      refine e.im_flatDifference hc (c.map_target hy1) ((hd' _ (c.map_target hy1)).2 ?_)
        ((hd' _ (c.map_target hy2)).2 ?_) hyd
      · rw [c.right_inv hy1]; exact h1
      · rw [c.right_inv hy2]; exact h2
  · have hmem : (a, v) ∈ Θ.target := (hKρ ⟨ha, hv⟩).1
    have hd' := hc.beta.resolve_left (not_disjoint_iff.2 ⟨_, c.map_target (hKc ha), hβ⟩)
    have ha0 : a.re = 0 := by
      have h := (hd' _ (c.map_target (hKc ha))).1 hβ
      rwa [c.right_inv (hKc ha)] at h
    refine (hd' _ (c.map_target (hval _ hmem).2.2.1)).2 ?_
    rw [c.right_inv (hval _ hmem).2.2.1]
    refine symm_mem_line_of_segment (L := Complex.reCLM) (M := Complex.imCLM) (u := Complex.I) hfst
      (fun w => ?_) (fun t => by simp) (fun y hy h1 h2 => ?_) ha0 (hdiag a ha)
      (congrArg Prod.snd (h0 a ha)) hv0 (hseg a ha v hv)
    · simp [Complex.ext_iff]
    · obtain ⟨hy1, hy2, hyd, hyΘ⟩ := hΘ y hy
      rw [hyΘ]
      refine e.re_flatDifference hc (c.map_target hy1) ((hd' _ (c.map_target hy1)).2 ?_)
        ((hd' _ (c.map_target hy2)).2 ?_) hyd
      · rw [c.right_inv hy1]; exact h1
      · rw [c.right_inv hy2]; exact h2

end FlatSystem

/-- A flat chart followed by complex conjugation is flat. -/
theorem IsFlatChart.trans_conj {c : OpenPartialHomeomorph H.Surface ℂ} (hc : IsFlatChart H c) :
    IsFlatChart H (c.transHomeomorph Complex.conjCLE.toHomeomorph) where
  smooth := (Complex.conjCLE.contDiff.contMDiff).comp_contMDiffOn hc.smooth
  smooth_symm := hc.smooth_symm.comp Complex.conjCLE.symm.contDiff.contMDiff.contMDiffOn
    fun z hz => hz
  puncture_notMem := hc.puncture_notMem
  alpha := hc.alpha.imp id fun h a ha => by simpa using h a ha
  beta := hc.beta.imp id fun h a ha => by simpa using h a ha

/-- **Oriented flat charts.**  Every point other than the puncture has a flat chart inside any of
its open neighbourhoods whose derivatives have positive determinant. -/
theorem exists_oriented_isFlatChart {a : H.Surface} (hne : a ≠ H.puncture) {U : Set H.Surface}
    (hU : IsOpen U) (ha : a ∈ U) :
    ∃ c : OpenPartialHomeomorph H.Surface ℂ, a ∈ c.source ∧ c.source ⊆ U ∧ IsFlatChart H c ∧
      ∀ q ∈ c.source, 0 < planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c q) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  obtain ⟨c, hac, hcU, hc⟩ := exists_isFlatChart hne hU ha
  have hca : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    c.mem_maximalAtlas_of_contMDiffOn hc.smooth hc.smooth_symm
  obtain ⟨L, φ', R, hR, -, hsrc, hφ', -, hball, hdet⟩ := exists_orientedChart hca hac
  set W : Set H.Surface := φ'.source ∩ φ' ⁻¹' ball 0 R
  have hW : IsOpen W := φ'.isOpen_inter_preimage isOpen_ball
  have haW : a ∈ W := ⟨hsrc ▸ hac, by simpa [hφ'] using hR⟩
  -- the determinant of the chart times that of `L` is positive near the point
  have hne0 : ∀ q ∈ c.source, planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c q) ≠ 0 := fun q hq h0 => by
    set M : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c q
    set M' : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c q)
    have hw : ∀ w, M (M' w) = w := fun w => by
      have key : ∀ b : H.Surface, b = q →
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c b : ℂ →L[ℝ] ℂ) (M' w) = w → M (M' w) = w := by
        rintro b rfl h
        exact h
      exact key _ (c.left_inv hq) (FloerAnalysis.mfderiv_apply_mfderiv_symm hca (c.map_source hq) w)
    have h1 := congrArg planeDet
      (show M.comp M' = ContinuousLinearMap.id ℝ ℂ from ContinuousLinearMap.ext hw)
    rw [planeDet_comp, h0, zero_mul, planeDet_id] at h1
    exact zero_ne_one h1
  have hL : planeDet (L : ℂ →L[ℝ] ℂ) ≠ 0 := fun h0 => by
    have h := planeDet_comp (L : ℂ →L[ℝ] ℂ) (L.symm : ℂ →L[ℝ] ℂ)
    rw [h0, zero_mul, show (L : ℂ →L[ℝ] ℂ).comp (L.symm : ℂ →L[ℝ] ℂ) =
      ContinuousLinearMap.id ℝ ℂ from ContinuousLinearMap.ext fun w => by simp, planeDet_id] at h
    exact one_ne_zero h
  have hmd : ∀ q ∈ c.source, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c q := fun q hq =>
    (hc.smooth.contMDiffAt (c.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hprod : ∀ q ∈ W,
      0 ≤ planeDet (L : ℂ →L[ℝ] ℂ) * planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c q) := fun q hq => by
    have hqc : q ∈ c.source := hsrc ▸ hq.1
    have h := hdet (φ' q) (ball_subset_closedBall hq.2)
    rw [φ'.left_inv hq.1] at h
    have hfun : (φ' : H.Surface → ℂ) = (fun z => L (z - c a)) ∘ c := funext hφ'
    have hLd : HasFDerivAt (fun z => L (z - c a)) (L : ℂ →L[ℝ] ℂ) (c q) :=
      L.hasFDerivAt.comp (c q) ((hasFDerivAt_id (c q)).sub_const (c a))
    rw [hfun, mfderiv_comp q hLd.differentiableAt.mdifferentiableAt (hmd q hqc),
      mfderiv_eq_fderiv, hLd.fderiv] at h
    exact h.trans_eq (planeDet_comp (L : ℂ →L[ℝ] ℂ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c q))
  rcases lt_or_gt_of_ne hL with hneg | hpos
  · set c' := c.transHomeomorph Complex.conjCLE.toHomeomorph with hc'def
    refine ⟨c'.restrOpen W hW, ⟨hac, haW⟩, fun q hq => hcU hq.1, hc.trans_conj.restrOpen hW,
      fun q hq => ?_⟩
    have hfun : (c'.restrOpen W hW : H.Surface → ℂ) = Complex.conjCLE ∘ c := rfl
    rw [hfun, mfderiv_comp q Complex.conjCLE.differentiableAt.mdifferentiableAt (hmd q hq.1),
      mfderiv_eq_fderiv, Complex.conjCLE.fderiv]
    refine lt_of_lt_of_eq ?_ (planeDet_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c q)).symm
    have h1 := hprod q hq.2
    have h2 := lt_of_le_of_ne (nonpos_of_mul_nonneg_right h1 hneg) (hne0 q hq.1)
    simpa [planeDet] using h2
  · refine ⟨c.restrOpen W hW, ⟨hac, haW⟩, fun q hq => hcU hq.1, hc.restrOpen hW, fun q hq => ?_⟩
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right (hprod q hq.2) hpos) (hne0 q hq.1).symm

end BorderedFloer.Strips
