/-
Integrals of densities: charts, additivity and positivity.
-/
import Canon.Geometry.Manifold.ChernSimons.DensityIntegral
import Canon.Lemmas.Manifold.Integral.Basic

/-!
# Properties of the integral of a density

The coefficient of a density in a chart is its coefficient in the preferred chart of the point times
the Jacobian factor of the change of coordinates, so that the integral of a density is a sum of
integrals of the kind studied for differential forms.

## Main results

* `ComplementaryLemmas.density_coordFrame`: change of chart for the coefficients of a density.
* `ComplementaryLemmas.densityIntegral_eq_finsum`: the integral as a sum of chart integrals.
* `ComplementaryLemmas.densityIntegral_eq_of_partition`: every partition of unity subordinate to chart
  domains gives the same integral.
* `ComplementaryLemmas.densityIntegral_add`, `ComplementaryLemmas.densityIntegral_smul`: linearity.
* `ComplementaryLemmas.eq_zero_of_densityIntegral_eq_zero`: a continuous non-negative density with
  integral zero vanishes.
-/

open Set Bundle MeasureTheory Module MulOpposite
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace ComplementaryLemmas

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {P : Type*} [TopologicalSpace P]
  [ChartedSpace H P] [IsManifold I ∞ P] {n : ℕ} (h : finrank ℝ E = n)

/-- Over the domain of the chart, the coordinate frame is given by the linear trivialization. -/
theorem coordFrame_eq {c x : P}
    (hx : x ∈ (trivializationAt E (TangentSpace I : P → Type _) c).baseSet) :
    Manifold.coordFrame I h c x =
      (((trivializationAt E (TangentSpace I : P → Type _) c).linearEquivAt ℝ x hx).trans
        (FrameBundle.modelEquiv E h)).symm :=
  dif_pos hx

/-- The vectors of the coordinate frame of a chart have in this chart the coordinates of the basis
of the model space. -/
theorem coordFrame_apply {c x : P} (hx : x ∈ (chartAt H c).source) (w : Fin n → ℝ) :
    Manifold.coordFrame I h c x w =
      tangentCoordChange I c x x ((FrameBundle.modelEquiv E h).symm w) := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I : P → Type _) c).baseSet := hx
  have h2 := DFunLike.congr_fun (TangentBundle.symmL_trivializationAt_eq_core (I := I) (𝕜 := ℝ) hx)
    ((FrameBundle.modelEquiv E h).symm w)
  rw [Trivialization.symmL_apply _ hx', ← Trivialization.linearEquivAt_symm_apply (R := ℝ) _ x hx']
    at h2
  rw [Manifold.coordFrame, dif_pos hx']
  exact h2

/-- The coordinate frame of the preferred chart at `x` itself is the basis of the model space. -/
theorem coordFrame_self_apply (x : P) (w : Fin n → ℝ) :
    Manifold.coordFrame I h x x w = (FrameBundle.modelEquiv E h).symm w := by
  rw [coordFrame_apply I h (mem_chart_source H x)]
  exact tangentCoordChange_self (I := I) (mem_extChartAt_source x)

/-- Two coordinate frames at a point differ by an invertible matrix, the absolute value of whose
determinant is the Jacobian factor of the change of coordinates. -/
theorem exists_coordFrame_eq_smul {c x : P} (hx : x ∈ (chartAt H c).source) :
    ∃ g : GL (Fin n) ℝ, (⟨x, Manifold.coordFrame I h c x⟩ :
        (frameBundle E (TangentSpace I : P → Type _) h).E) =
      op g • (⟨x, Manifold.coordFrame I h x x⟩ :
        (frameBundle E (TangentSpace I : P → Type _) h).E) ∧
      |(g : Matrix (Fin n) (Fin n) ℝ).det| = Manifold.chartJac I c x := by
  refine ⟨FrameBundle.chart (FrameBundle.modelEquiv E h)
    (trivializationAt E (TangentSpace I : P → Type _) x) (mem_chart_source H x)
      (Manifold.coordFrame I h c x),
    Manifold.mk_eq_smul_coordFrame I h x x (mem_chart_source H x) _, ?_⟩
  unfold FrameBundle.chart
  rw [FrameBundle.coe_toGL, LinearMap.det_toMatrix', Manifold.chartJac, ContinuousLinearMap.det]
  congr 1
  set L := (trivializationAt E (TangentSpace I : P → Type _) x).linearEquivAt ℝ x
    (mem_chart_source H x) with hL
  have hid : ∀ v : E, L v = v := fun v ↦ by
    have h1 : L.symm v = v := by
      have := (LinearEquiv.congr_fun (coordFrame_eq I h (mem_chart_source H x))
        (FrameBundle.modelEquiv E h v)).symm.trans
          (coordFrame_self_apply I h x (FrameBundle.modelEquiv E h v))
      simpa only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
        using this
    exact (LinearEquiv.symm_apply_eq L).1 h1 |>.symm
  have hconj : (((Manifold.coordFrame I h c x).trans (L.trans (FrameBundle.modelEquiv E h)) :
        (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      ((FrameBundle.modelEquiv E h : E →ₗ[ℝ] (Fin n → ℝ)) ∘ₗ
        ((tangentCoordChange I c x x : E →L[ℝ] E) : E →ₗ[ℝ] E)) ∘ₗ
          ((FrameBundle.modelEquiv E h).symm : (Fin n → ℝ) →ₗ[ℝ] E) := by
    refine LinearMap.ext fun w ↦ ?_
    exact congrArg (FrameBundle.modelEquiv E h) ((hid _).trans (coordFrame_apply I h hx w))
  rw [hconj, LinearMap.comp_assoc]
  exact LinearMap.det_conj _ _

/-- The value of a continuous function of the frames at the coordinate frame of a chart depends
continuously on the point of the domain of the chart. -/
theorem continuousOn_apply_coordFrame
    {δ : (frameBundle E (TangentSpace I : P → Type _) h).E → ℂ} (hc : Continuous δ) (c : P) :
    ContinuousOn (fun x ↦ δ ⟨x, Manifold.coordFrame I h c x⟩) (chartAt H c).source := by
  let := FrameBundle.totalSpaceTopology (FrameBundle.modelEquiv E h) (TangentSpace I : P → Type _)
  let T := FrameBundle.triv (FrameBundle.modelEquiv E h) (TangentSpace I : P → Type _)
    (trivializationAt E (TangentSpace I : P → Type _) c)
  have hT := T.toOpenPartialHomeomorph.continuousOn_symm
  rw [show T.toOpenPartialHomeomorph.target = T.baseSet ×ˢ univ from T.target_eq] at hT
  refine (hc.comp_continuousOn (hT.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
    ⟨hx, mem_univ 1⟩)).congr fun x hx ↦ congrArg δ ?_
  have hx' : x ∈ (trivializationAt E (TangentSpace I : P → Type _) c).baseSet := hx
  refine congrArg (TotalSpace.mk x) ((coordFrame_eq I h hx').trans (Eq.trans ?_ (dif_pos hx').symm))
  rw [map_one]
  rfl

variable {δ δ' : (frameBundle E (TangentSpace I : P → Type _) h).E → ℂ}
  (hδ : ∀ (g : GL (Fin n) ℝ) p, δ (op g • p) =
      ((|(g : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 : ℝ) : ℝ) : ℂ) * δ p)
  (hδ' : ∀ (g : GL (Fin n) ℝ) p, δ' (op g • p) =
      ((|(g : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 : ℝ) : ℝ) : ℂ) * δ' p)

include hδ in
/-- **Change of chart.** The coefficient of a density in a chart is its coefficient in the preferred
chart of the point times the Jacobian factor of the change of coordinates. -/
theorem density_coordFrame {c x : P} (hx : x ∈ (chartAt H c).source) :
    δ ⟨x, Manifold.coordFrame I h c x⟩ =
      Manifold.chartJac I c x • δ ⟨x, Manifold.coordFrame I h x x⟩ := by
  obtain ⟨g, hg, hdet⟩ := exists_coordFrame_eq_smul I h hx
  exact (congrArg δ hg).trans ((hδ g _).trans (by rw [hdet, Real.rpow_one, Complex.real_smul]))

include hδ in
/-- The coefficients of a continuous density are continuous in every chart. -/
theorem isContinuousDensity (hc : Continuous δ) :
    Manifold.IsContinuousDensity I fun x : P ↦ δ ⟨x, Manifold.coordFrame I h x x⟩ := by
  intro c
  rw [extChartAt_source]
  exact (continuousOn_apply_coordFrame I h hc c).congr fun x hx ↦
    (density_coordFrame I h hδ hx).symm

variable [MeasurableSpace E] [BorelSpace E] [T2Space P] [SigmaCompactSpace P]

include hδ in
/-- The integral of a density is the sum of the chart integrals of its coefficients. -/
theorem densityIntegral_eq_finsum :
    densityIntegral I h δ = ∑ᶠ c : P, Manifold.chartIntegral I (finBasisOfFinrankEq ℝ E h).addHaar
      (fun x ↦ δ ⟨x, Manifold.coordFrame I h x x⟩) c ((Manifold.chartPartition I P).1 c) := by
  refine finsum_congr fun c ↦ setIntegral_congr_fun (Manifold.measurableSet_extChartAt_target I c)
    fun y hy ↦ ?_
  have hx : (extChartAt I c).symm y ∈ (chartAt H c).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I c).map_target hy
  change _ * _ = (_ * _) • _
  rw [density_coordFrame I h hδ hx, mul_smul,
    Complex.real_smul (x := (Manifold.chartPartition I P).1 c _)]

omit [BorelSpace E] in
/-- The chart integrals of a density of compact support vanish for all but finitely many functions
of the partition of unity. -/
theorem finite_support_chartIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : P → F} (hD : HasCompactSupport D) (μ : Measure E) :
    (Function.support fun c : P ↦ Manifold.chartIntegral I μ D c
      ((Manifold.chartPartition I P).1 c)).Finite := by
  refine ((Manifold.chartPartition I P).1.locallyFinite.finite_nonempty_inter_compact hD).subset
    fun c hne ↦ ?_
  by_contra hcon
  refine hne (Manifold.chartIntegral_eq_zero I _ D c _ fun x ↦ ?_)
  by_contra hx
  push Not at hx
  exact hcon ⟨x, hx.1, subset_tsupport D hx.2⟩

/-- Sums of chart integrals are additive in the density. -/
theorem finsum_chartIntegral_add {D D' : P → ℂ} (hD : HasCompactSupport D)
    (hD' : HasCompactSupport D') (hc : Manifold.IsContinuousDensity I D)
    (hc' : Manifold.IsContinuousDensity I D') (μ : Measure E) [IsFiniteMeasureOnCompacts μ] :
    ∑ᶠ c : P, Manifold.chartIntegral I μ (D + D') c ((Manifold.chartPartition I P).1 c) =
      ∑ᶠ c : P, Manifold.chartIntegral I μ D c ((Manifold.chartPartition I P).1 c) +
        ∑ᶠ c : P, Manifold.chartIntegral I μ D' c ((Manifold.chartPartition I P).1 c) := by
  rw [← finsum_add_distrib (finite_support_chartIntegral I hD μ)
    (finite_support_chartIntegral I hD' μ)]
  refine finsum_congr fun c ↦ ?_
  have hs := Manifold.chartPartition_isSubordinate I (M := P) c
  have hg : Continuous ((Manifold.chartPartition I P).1 c) :=
    ((Manifold.chartPartition I P).1 c).2.continuous
  unfold Manifold.chartIntegral
  rw [← integral_add (Manifold.integrableOn_chart I μ hD hc c hg hs)
    (Manifold.integrableOn_chart I μ hD' hc' c hg hs)]
  simp only [Pi.add_apply, smul_add]

/-- A continuous non-negative density of compact support on a manifold vanishes when its integral
is zero. -/
theorem eq_zero_of_finsum_chartIntegral_eq_zero {D : P → ℝ} (hD : HasCompactSupport D)
    (hc : Manifold.IsContinuousDensity I D) (hnn : ∀ x, 0 ≤ D x) (μ : Measure E)
    [μ.IsAddHaarMeasure] (h0 : ∑ᶠ c : P, Manifold.chartIntegral I μ D c
      ((Manifold.chartPartition I P).1 c) = 0) (x : P) : D x = 0 := by
  set ρ := (Manifold.chartPartition I P).1 with hρ
  have hpos : ∀ c y, 0 ≤ (ρ c ((extChartAt I c).symm y) *
      Manifold.chartJac I c ((extChartAt I c).symm y)) • D ((extChartAt I c).symm y) := fun c y ↦
    mul_nonneg (mul_nonneg (ρ.nonneg c _) (abs_nonneg _)) (hnn _)
  have hge : ∀ c, 0 ≤ Manifold.chartIntegral I μ D c (ρ c) := fun c ↦
    setIntegral_nonneg (Manifold.measurableSet_extChartAt_target I c) fun y _ ↦ hpos c y
  have hterm : ∀ c, Manifold.chartIntegral I μ D c (ρ c) = 0 := fun c ↦
    le_antisymm (h0 ▸ single_le_finsum c (finite_support_chartIntegral I hD μ) hge) (hge c)
  obtain ⟨c, hcx⟩ : ∃ c, ρ c x ≠ 0 := by
    by_contra! hall
    exact one_ne_zero ((ρ.sum_eq_one (mem_univ x)).symm.trans
      (finsum_eq_zero_of_forall_eq_zero hall))
  have hsub : tsupport (ρ c) ⊆ (extChartAt I c).source := Manifold.chartPartition_isSubordinate I c
  have hxc : x ∈ (extChartAt I c).source := hsub (subset_tsupport _ hcx)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall (hpos c))
    (Manifold.integrableOn_chart I μ hD hc c (ρ c).2.continuous hsub)).1 (hterm c)
  have hcont : ContinuousOn (fun y ↦ (ρ c ((extChartAt I c).symm y) *
      Manifold.chartJac I c ((extChartAt I c).symm y)) • D ((extChartAt I c).symm y))
      (extChartAt I c).target :=
    (((ρ c).2.continuous.comp_continuousOn (continuousOn_extChartAt_symm (I := I) c)).smul
      ((hc c).comp (continuousOn_extChartAt_symm (I := I) c) (extChartAt I c).mapsTo_symm)).congr
        fun y _ ↦ mul_smul _ _ _
  have hzero := Measure.eqOn_of_ae_eq hae hcont continuousOn_const
    (extChartAt_target_subset_closure_interior (I := I) (x := c)) ((extChartAt I c).map_source hxc)
  simp only [(extChartAt I c).left_inv hxc, Pi.zero_apply, smul_eq_mul] at hzero
  exact (mul_eq_zero.1 hzero).resolve_left (mul_ne_zero hcx
    (abs_ne_zero.2 (Manifold.det_tangentCoordChange_ne_zero I hxc)))

variable (hc : Continuous δ) (hc' : Continuous δ') {K K' : Set P} (hK : IsCompact K)
  (hK' : IsCompact K')
  (hδK : ∀ p, (frameBundle E (TangentSpace I : P → Type _) h).proj p ∉ K → δ p = 0)
  (hδK' : ∀ p, (frameBundle E (TangentSpace I : P → Type _) h).proj p ∉ K' → δ' p = 0)

include hδ hδ' hc hc' hK hK' hδK hδK' in
/-- The integral is additive on continuous densities which vanish outside a compact set. -/
theorem densityIntegral_add : densityIntegral I h (δ + δ') =
    densityIntegral I h δ + densityIntegral I h δ' := by
  rw [densityIntegral_eq_finsum I h hδ, densityIntegral_eq_finsum I h hδ',
    densityIntegral_eq_finsum I h fun g p ↦ by rw [Pi.add_apply, hδ, hδ', Pi.add_apply, mul_add]]
  exact finsum_chartIntegral_add I (HasCompactSupport.intro hK fun x hx ↦
      hδK ⟨x, Manifold.coordFrame I h x x⟩ hx)
    (HasCompactSupport.intro hK' fun x hx ↦
      hδK' ⟨x, Manifold.coordFrame I h x x⟩ hx) (isContinuousDensity I h hδ hc)
    (isContinuousDensity I h hδ' hc') _

include hδ hc hK hδK in
/-- **Independence of the partition of unity.** -/
theorem densityIntegral_eq_of_partition {ι : Type*} (ρ : PartitionOfUnity ι P) (c : ι → P)
    (hρ : ρ.IsSubordinate fun i ↦ (extChartAt I (c i)).source) :
    densityIntegral I h δ = ∑ᶠ i, ∫ y in (extChartAt I (c i)).target,
      (ρ i ((extChartAt I (c i)).symm y) : ℂ) *
        δ ⟨(extChartAt I (c i)).symm y, Manifold.coordFrame I h (c i) ((extChartAt I (c i)).symm y)⟩
          ∂(finBasisOfFinrankEq ℝ E h).addHaar := by
  rw [densityIntegral_eq_finsum I h hδ]
  refine (Manifold.finsum_chartIntegral_eq I _ (HasCompactSupport.intro hK fun x hx ↦
      hδK ⟨x, Manifold.coordFrame I h x x⟩ hx)
    (isContinuousDensity I h hδ hc) _ _ (Manifold.chartPartition_isSubordinate I) ρ c hρ).trans ?_
  refine finsum_congr fun i ↦ setIntegral_congr_fun
    (Manifold.measurableSet_extChartAt_target I (c i)) fun y hy ↦ ?_
  have hx : (extChartAt I (c i)).symm y ∈ (chartAt H (c i)).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I (c i)).map_target hy
  change (_ * _) • _ = _ * _
  rw [density_coordFrame I h hδ hx, mul_smul, Complex.real_smul (x := ρ i _)]

/-- The integral is linear over the complex numbers. -/
theorem densityIntegral_smul (a : ℂ) (δ : (frameBundle E (TangentSpace I : P → Type _) h).E → ℂ) :
    densityIntegral I h (a • δ) = a * densityIntegral I h δ := by
  rw [← smul_eq_mul, densityIntegral, densityIntegral, smul_finsum]
  refine finsum_congr fun c ↦ ?_
  rw [smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_left_comm _ _ _)

/-- The integral of the conjugate density is the conjugate of the integral. -/
theorem densityIntegral_conj (δ : (frameBundle E (TangentSpace I : P → Type _) h).E → ℂ) :
    densityIntegral I h (fun p ↦ conj (δ p)) = conj (densityIntegral I h δ) := by
  rw [densityIntegral, densityIntegral]
  refine Eq.trans (finsum_congr fun c ↦ ?_)
    ((starRingAut : RingAut ℂ).toAddEquiv.map_finsum _).symm
  refine Eq.trans ?_ integral_conj
  simp only [map_mul, Complex.conj_ofReal]

/-- The integral of a density with real values is a sum of real chart integrals. -/
theorem densityIntegral_ofReal {d : (frameBundle E (TangentSpace I : P → Type _) h).E → ℝ}
    (hd : ∀ (g : GL (Fin n) ℝ) p, d (op g • p) = |(g : Matrix (Fin n) (Fin n) ℝ).det| * d p) :
    densityIntegral I h (fun p ↦ (d p : ℂ)) =
      ((∑ᶠ c : P, Manifold.chartIntegral I (finBasisOfFinrankEq ℝ E h).addHaar
        (fun x ↦ d ⟨x, Manifold.coordFrame I h x x⟩) c ((Manifold.chartPartition I P).1 c) : ℝ) :
          ℂ) := by
  rw [densityIntegral_eq_finsum I h fun g p ↦ by rw [hd, Real.rpow_one, Complex.ofReal_mul]]
  refine Eq.trans (finsum_congr fun c ↦ ?_)
    (Complex.ofRealHom.toAddMonoidHom.map_finsum_of_injective Complex.ofReal_injective _).symm
  exact Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y ↦
    Complex.real_smul.trans (Complex.ofReal_mul _ _).symm)) integral_complex_ofReal

/-- The integral of the square of the absolute value of a half-density is non-negative. -/
theorem re_densityIntegral_nonneg {d : (frameBundle E (TangentSpace I : P → Type _) h).E → ℝ}
    (hd : ∀ (g : GL (Fin n) ℝ) p, d (op g • p) = |(g : Matrix (Fin n) (Fin n) ℝ).det| * d p)
    (hnn : ∀ p, 0 ≤ d p) : 0 ≤ (densityIntegral I h fun p ↦ (d p : ℂ)).re := by
  rw [densityIntegral_ofReal I h hd, Complex.ofReal_re]
  exact finsum_nonneg fun c ↦ setIntegral_nonneg (Manifold.measurableSet_extChartAt_target I c)
    fun y _ ↦ mul_nonneg (mul_nonneg ((Manifold.chartPartition I P).1.nonneg c _) (abs_nonneg _))
      (hnn _)

/-- A continuous non-negative density which vanishes outside a compact set and has integral zero is
zero on every frame. -/
theorem eq_zero_of_densityIntegral_eq_zero
    {d : (frameBundle E (TangentSpace I : P → Type _) h).E → ℝ}
    (hd : ∀ (g : GL (Fin n) ℝ) p, d (op g • p) = |(g : Matrix (Fin n) (Fin n) ℝ).det| * d p)
    (hnn : ∀ p, 0 ≤ d p) (hc : Continuous d) {K : Set P} (hK : IsCompact K)
    (hdK : ∀ p, (frameBundle E (TangentSpace I : P → Type _) h).proj p ∉ K → d p = 0)
    (h0 : densityIntegral I h (fun p ↦ (d p : ℂ)) = 0)
    (p : (frameBundle E (TangentSpace I : P → Type _) h).E) : d p = 0 := by
  rw [densityIntegral_ofReal I h hd, Complex.ofReal_eq_zero] at h0
  have hcont := isContinuousDensity I h (δ := fun p ↦ (d p : ℂ))
    (fun g p ↦ by rw [hd, Real.rpow_one, Complex.ofReal_mul]) (Complex.continuous_ofReal.comp hc)
  have hx := eq_zero_of_finsum_chartIntegral_eq_zero I
    (D := fun x ↦ d ⟨x, Manifold.coordFrame I h x x⟩)
    (HasCompactSupport.intro hK fun x hx ↦ hdK ⟨x, Manifold.coordFrame I h x x⟩ hx)
    (fun c ↦ (Complex.continuous_re.comp_continuousOn (hcont c)).congr fun x _ ↦ by
      rw [Function.comp_apply, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re,
        smul_eq_mul]) (fun x ↦ hnn _) _ h0
    ((frameBundle E (TangentSpace I : P → Type _) h).proj p)
  have hp := Manifold.mk_eq_smul_coordFrame I h p.1 p.1 (mem_chart_source H p.1) p.2
  exact (congrArg d hp).trans ((hd _ _).trans (mul_eq_zero_of_right _ hx))

end ComplementaryLemmas
