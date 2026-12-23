import Canon.Geometry.Manifold.ChernSimons.Action
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# The integral of a top form does not depend on the oriented volume

Two oriented volumes of one oriented three-manifold differ by a continuous positive factor, in
the form and in the measure, so they give every top form the same integral.
-/

open scoped Manifold ContDiff ENNReal NNReal
open MeasureTheory Set

noncomputable section

namespace ChernSimons.VolumeIndep

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] {o : HQFT.ManifoldOrientation (𝓡 3) M}

/-- The standard basis of `ℝ³`. -/
def stdBasis : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- The standard basis, as a frame, is `e_i = single i 1`. -/
theorem coe_stdBasis :
    (⇑stdBasis : Fin 3 → EuclideanSpace ℝ (Fin 3)) = fun i ↦ EuclideanSpace.single i 1 := by
  funext i
  simp [stdBasis]

/-- A 3-form on `ℝ³` is its value on the standard frame times the determinant. -/
theorem form_eq_mul_det (om : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    om v = om (fun i ↦ EuclideanSpace.single i 1) * stdBasis.det v := by
  have h := congrArg (fun f : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→ₗ[ℝ] ℝ ↦ f v)
    (om.toAlternatingMap.eq_smul_basis_det stdBasis)
  rw [← coe_stdBasis]
  simpa using h

/-- Two 3-forms on `ℝ³` are proportional. -/
theorem form_mul_comm (om om' : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    om' v * om (fun i ↦ EuclideanSpace.single i 1) =
      om' (fun i ↦ EuclideanSpace.single i 1) * om v := by
  rw [form_eq_mul_det om' v, form_eq_mul_det om v]
  ring

/-- The volume form of an oriented volume does not vanish on the standard frame. -/
theorem nu_ne_zero (V : OrientedVolume M o) (x : M) :
    V.ν x (fun i ↦ EuclideanSpace.single i 1) ≠ 0 := by
  intro h
  have := V.pos x
  rw [h, mul_zero] at this
  exact lt_irrefl _ this

/-- The ratio `ν'(e)/ν(e)` of the volume forms of two oriented volumes. -/
def ratio (V V' : OrientedVolume M o) (x : M) : ℝ :=
  V'.ν x (fun i ↦ EuclideanSpace.single i 1) / V.ν x (fun i ↦ EuclideanSpace.single i 1)

/-- The ratio of two volume forms on the same orientation is positive. -/
theorem ratio_pos (V V' : OrientedVolume M o) (x : M) : 0 < ratio V V' x := by
  have h1 := V.pos x
  have h2 := V'.pos x
  have hs : ((o.sign x : ℤ) : ℝ) ≠ 0 := left_ne_zero_of_mul h1.ne'
  unfold ratio
  rw [← mul_div_mul_left _ _ hs]
  exact div_pos h2 h1

/-- `ν' = k ν` on every frame, `k` the ratio. -/
theorem nu'_eq (V V' : OrientedVolume M o) (x : M) (v : Fin 3 → TangentSpace (𝓡 3) x) :
    V'.ν x v = ratio V V' x * V.ν x v := by
  have h := form_mul_comm (V.ν x) (V'.ν x) v
  unfold ratio
  rw [div_mul_eq_mul_div, eq_div_iff (nu_ne_zero V x)]
  exact h

omit [MeasurableSpace M] in
/-- The coordinate change from the chart at `z` back to the chart at `x` undoes the one from `x`
to `z`, at a point `z` of the chart domain at `x`. -/
theorem tcc_left_inv (x z : M) (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x).source)
    (v : EuclideanSpace ℝ (Fin 3)) :
    tangentCoordChange (𝓡 3) z x z (tangentCoordChange (𝓡 3) x z z v) = v := by
  have hzx : z ∈ (extChartAt (𝓡 3) x).source := by rwa [extChartAt_source]
  have hzz : z ∈ (extChartAt (𝓡 3) z).source := mem_extChartAt_source z
  rw [tangentCoordChange_comp ⟨⟨hzx, hzz⟩, hzx⟩, tangentCoordChange_self hzx]

omit [MeasurableSpace M] in
/-- The coordinate change from the chart at `x` to the chart at `z` has non-zero determinant. -/
theorem det_tcc_ne_zero (x z : M) (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x).source) :
    LinearMap.det (tangentCoordChange (𝓡 3) x z z :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  intro h
  have hc : (tangentCoordChange (𝓡 3) z x z :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
        (tangentCoordChange (𝓡 3) x z z :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = LinearMap.id := by
    ext v : 1
    exact tcc_left_inv x z hz v
  have := congrArg LinearMap.det hc
  rw [LinearMap.det_comp, h, mul_zero, LinearMap.det_id] at this
  exact zero_ne_one this

/-- The chart coefficient of a volume form does not vanish on the chart domain. -/
theorem chart_coeff_ne_zero (V : OrientedVolume M o) (x z : M)
    (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x).source) :
    V.ν z (fun i ↦ tangentCoordChange (𝓡 3) x z z (EuclideanSpace.single i 1)) ≠ 0 := by
  have h := form_eq_mul_det (V.ν z)
    (fun i ↦ tangentCoordChange (𝓡 3) x z z (EuclideanSpace.single i 1))
  intro h0
  rcases mul_eq_zero.1 (h.symm.trans h0) with h2 | h2
  · exact nu_ne_zero V z h2
  revert h2
  have hfr : (fun i ↦ tangentCoordChange (𝓡 3) x z z (EuclideanSpace.single i 1)) =
      ⇑(tangentCoordChange (𝓡 3) x z z :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ ⇑stdBasis := by
    funext i
    simp only [Function.comp_apply]
    rw [congrFun coe_stdBasis i]
    rfl
  have hd := stdBasis.det_comp (tangentCoordChange (𝓡 3) x z z :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) stdBasis
  rw [Module.Basis.det_self, mul_one] at hd
  rw [hfr, hd]
  exact det_tcc_ne_zero x z hz

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] in
/-- Every point of a chart target lies over the chart domain. -/
theorem symm_mem_source (x : M) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ (extChartAt (𝓡 3) x).target) :
    (extChartAt (𝓡 3) x).symm y ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x).source := by
  rw [← extChartAt_source (𝓡 3)]
  exact (extChartAt (𝓡 3) x).map_target hy

/-- The ratio, read in the chart at `x`, is the ratio of the chart coefficients. -/
theorem ratio_symm_eq (V V' : OrientedVolume M o) (x : M) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ (extChartAt (𝓡 3) x).target) :
    ratio V V' ((extChartAt (𝓡 3) x).symm y) =
      V'.ν ((extChartAt (𝓡 3) x).symm y) (fun i ↦ tangentCoordChange (𝓡 3) x
        ((extChartAt (𝓡 3) x).symm y) ((extChartAt (𝓡 3) x).symm y)
          (EuclideanSpace.single i 1)) /
      V.ν ((extChartAt (𝓡 3) x).symm y) (fun i ↦ tangentCoordChange (𝓡 3) x
        ((extChartAt (𝓡 3) x).symm y) ((extChartAt (𝓡 3) x).symm y)
          (EuclideanSpace.single i 1)) := by
  rw [eq_div_iff (chart_coeff_ne_zero V x _ (symm_mem_source x hy))]
  exact (nu'_eq V V' _ _).symm

/-- The ratio of two volume forms is continuous. -/
theorem continuous_ratio (V V' : OrientedVolume M o) : Continuous (ratio V V') := by
  rw [continuous_iff_continuousAt]
  intro x
  have hS : (chartAt (EuclideanSpace ℝ (Fin 3)) x).source ∈ nhds x :=
    (chartAt (EuclideanSpace ℝ (Fin 3)) x).open_source.mem_nhds (mem_chart_source _ x)
  have hφ : ContinuousOn (extChartAt (𝓡 3) x) (chartAt (EuclideanSpace ℝ (Fin 3)) x).source := by
    have h := continuousOn_extChartAt (I := 𝓡 3) x
    rwa [extChartAt_source] at h
  have hmaps : MapsTo (extChartAt (𝓡 3) x) (chartAt (EuclideanSpace ℝ (Fin 3)) x).source
      (extChartAt (𝓡 3) x).target :=
    fun z hz ↦ (extChartAt (𝓡 3) x).map_source (by rwa [extChartAt_source])
  have hsymm : ContinuousOn (fun y ↦ ratio V V' ((extChartAt (𝓡 3) x).symm y))
      (extChartAt (𝓡 3) x).target :=
    ((V'.continuousOn_chart x).div (V.continuousOn_chart x)
      (fun y hy ↦ chart_coeff_ne_zero V x _ (symm_mem_source x hy))).congr
      (fun y hy ↦ ratio_symm_eq V V' x hy)
  have heq : EqOn (ratio V V') ((fun y ↦ ratio V V' ((extChartAt (𝓡 3) x).symm y)) ∘
      extChartAt (𝓡 3) x) (chartAt (EuclideanSpace ℝ (Fin 3)) x).source := by
    intro z hz
    simp only [Function.comp_apply]
    rw [(extChartAt (𝓡 3) x).left_inv (by rwa [extChartAt_source])]
  exact ((hsymm.comp hφ hmaps).congr heq).continuousAt hS

section Borel

variable [BorelSpace M]

/-- On each chart domain, `μ' = k μ`, `k` the ratio of the volume forms. -/
theorem restrict_chart_eq (V V' : OrientedVolume M o) (x : M) :
    V'.μ.restrict (chartAt (EuclideanSpace ℝ (Fin 3)) x).source =
      (V.μ.withDensity fun z ↦ ENNReal.ofReal (ratio V V' z)).restrict
        (chartAt (EuclideanSpace ℝ (Fin 3)) x).source := by
  classical
  set S := (chartAt (EuclideanSpace ℝ (Fin 3)) x).source with hSdef
  set φ := extChartAt (𝓡 3) x with hφdef
  set T := φ.target with hTdef
  have hSm : MeasurableSet S := (chartAt (EuclideanSpace ℝ (Fin 3)) x).open_source.measurableSet
  have hTm : MeasurableSet T := (isOpen_extChartAt_target x).measurableSet
  have hφ : ContinuousOn φ S := by
    have h := continuousOn_extChartAt (I := 𝓡 3) x
    rwa [extChartAt_source] at h
  have hψ : ContinuousOn φ.symm T := continuousOn_extChartAt_symm x
  set φt : M → EuclideanSpace ℝ (Fin 3) := S.piecewise φ (fun _ ↦ 0) with hφtdef
  set ψt : EuclideanSpace ℝ (Fin 3) → M := T.piecewise φ.symm (fun _ ↦ x) with hψtdef
  have hφt : Measurable φt := hφ.measurable_piecewise continuousOn_const hSm
  have hψt : Measurable ψt := hψ.measurable_piecewise continuousOn_const hTm
  have hsrc : ∀ z ∈ S, z ∈ φ.source := fun z hz ↦ by rwa [hφdef, extChartAt_source]
  have hback : ∀ z ∈ S, ψt (φt z) = z := by
    intro z hz
    rw [hφtdef, Set.piecewise_eq_of_mem _ _ _ hz, hψtdef,
      Set.piecewise_eq_of_mem _ _ _ (φ.map_source (hsrc z hz)), φ.left_inv (hsrc z hz)]
  have hmapφ : ∀ ρ : Measure M, (ρ.restrict S).map φ = (ρ.restrict S).map φt := fun ρ ↦
    Measure.map_congr ((ae_restrict_mem hSm).mono fun z hz ↦
      (Set.piecewise_eq_of_mem _ _ _ hz).symm)
  have hinj : ∀ ρ₁ ρ₂ : Measure M, (ρ₁.restrict S).map φt = (ρ₂.restrict S).map φt →
      ρ₁.restrict S = ρ₂.restrict S := by
    intro ρ₁ ρ₂ h
    ext B hB
    have hC : MeasurableSet (T ∩ ψt ⁻¹' (B ∩ S)) := hTm.inter (hψt (hB.inter hSm))
    have hpre : φt ⁻¹' (T ∩ ψt ⁻¹' (B ∩ S)) ∩ S = B ∩ S := by
      ext z
      constructor
      · rintro ⟨⟨-, hz⟩, hzS⟩
        rw [Set.mem_preimage, hback z hzS] at hz
        exact hz
      · rintro ⟨hzB, hzS⟩
        refine ⟨⟨?_, ?_⟩, hzS⟩
        · show φt z ∈ T
          rw [hφtdef, Set.piecewise_eq_of_mem _ _ _ hzS]
          exact φ.map_source (hsrc z hzS)
        · show ψt (φt z) ∈ B ∩ S
          rw [hback z hzS]
          exact ⟨hzB, hzS⟩
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB, ← hpre,
      ← Measure.restrict_apply (hφt hC), ← Measure.restrict_apply (hφt hC),
      ← Measure.map_apply hφt hC, ← Measure.map_apply hφt hC, h]
  set K : M → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (ratio V V' z) with hKdef
  have hK : Measurable K := (continuous_ratio V V').measurable.ennreal_ofReal
  have hmapK : ((V.μ.withDensity K).restrict S).map φt =
      ((V.μ.restrict S).map φt).withDensity (K ∘ ψt) := by
    rw [restrict_withDensity hSm]
    have hae : K =ᵐ[V.μ.restrict S] (K ∘ ψt) ∘ φt :=
      (ae_restrict_mem hSm).mono fun z hz ↦ by simp only [Function.comp_apply, hback z hz]
    rw [withDensity_congr_ae hae]
    ext B hB
    rw [Measure.map_apply hφt hB, withDensity_apply _ (hφt hB), withDensity_apply _ hB,
      setLIntegral_map hB (hK.comp hψt) hφt]
    rfl
  have hc : AEMeasurable (fun y ↦ ENNReal.ofReal |V.ν (φ.symm y) fun i ↦
      tangentCoordChange (𝓡 3) x (φ.symm y) (φ.symm y) (EuclideanSpace.single i 1)|)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict T) :=
    (((V.continuousOn_chart x).abs).aemeasurable hTm).ennreal_ofReal
  apply hinj
  rw [← hmapφ, V'.map_chart x, hmapK, ← hmapφ, V.map_chart x,
    ← withDensity_mul₀ hc (hK.comp hψt).aemeasurable]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hTm] with y hy
  simp only [Pi.mul_apply, Function.comp_apply, hψtdef, hKdef]
  rw [Set.piecewise_eq_of_mem _ _ _ hy]
  have hn : V'.ν (φ.symm y) (fun i ↦ tangentCoordChange (𝓡 3) x (φ.symm y) (φ.symm y)
      (EuclideanSpace.single i 1)) = ratio V V' (φ.symm y) * V.ν (φ.symm y)
        (fun i ↦ tangentCoordChange (𝓡 3) x (φ.symm y) (φ.symm y) (EuclideanSpace.single i 1)) :=
    nu'_eq V V' _ _
  refine (congrArg (fun t : ℝ ↦ ENNReal.ofReal |t|) hn).trans ?_
  rw [abs_mul, abs_of_pos (ratio_pos V V' _), ENNReal.ofReal_mul (ratio_pos V V' _).le, mul_comm]

variable [LindelofSpace M]

/-- On a Lindelöf `M`, as a second countable or compact one, `μ' = k μ`, `k` the ratio of the volume forms. -/
theorem mu_eq_withDensity (V V' : OrientedVolume M o) :
    V'.μ = V.μ.withDensity fun z ↦ ENNReal.ofReal (ratio V V' z) := by
  obtain ⟨t, htc, ht⟩ := isLindelof_univ.elim_countable_subcover
    (fun z : M ↦ (chartAt (EuclideanSpace ℝ (Fin 3)) z).source)
    (fun z ↦ (chartAt (EuclideanSpace ℝ (Fin 3)) z).open_source)
    (fun z _ ↦ mem_iUnion.2 ⟨z, mem_chart_source _ z⟩)
  have := htc.to_subtype
  refine Measure.ext_of_iUnion_eq_univ
    (s := fun i : t ↦ (chartAt (EuclideanSpace ℝ (Fin 3)) (i : M)).source) ?_
    (fun i ↦ restrict_chart_eq V V' i)
  apply eq_univ_of_univ_subset
  intro z hz
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz)
  exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩

/-- On a Lindelöf `M` with its Borel σ-algebra, two oriented volumes give the same integral of
every top form. -/
theorem integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V V' : OrientedVolume M o) (f : ∀ x : M, (Fin 3 → TangentSpace (𝓡 3) x) → E) :
    OrientedVolumeN.integral V' f = OrientedVolumeN.integral V f := by
  unfold OrientedVolumeN.integral
  rw [mu_eq_withDensity V V']
  have hK : (fun z ↦ ENNReal.ofReal (ratio V V' z)) =
      fun z ↦ ((Real.toNNReal (ratio V V' z) : ℝ≥0) : ℝ≥0∞) := rfl
  rw [hK]
  refine (integral_withDensity_eq_integral_smul (μ := V.μ)
    (continuous_real_toNNReal.comp (continuous_ratio V V')).measurable
    (fun z ↦ (V'.ν z fun i ↦ EuclideanSpace.single i 1)⁻¹ •
      f z fun i ↦ EuclideanSpace.single i 1)).trans ?_
  congr 1
  funext z
  have hn : V'.ν z (fun i ↦ EuclideanSpace.single i 1) =
      ratio V V' z * V.ν z (fun i ↦ EuclideanSpace.single i 1) := nu'_eq V V' z _
  simp only [Function.comp_apply]
  rw [NNReal.smul_def, Real.coe_toNNReal _ (ratio_pos V V' z).le, smul_smul, hn,
    mul_inv, ← mul_assoc, mul_inv_cancel₀ (ratio_pos V V' z).ne', one_mul]

end Borel

end ChernSimons.VolumeIndep
