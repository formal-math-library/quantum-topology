import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Mathlib.MeasureTheory.Integral.IntegrableOn

noncomputable section

namespace FlatConnection.SUnModuli.FurtherChecks2

open MeasureTheory Manifold Set

/-- The change of frame of the Gram determinant of a bilinear form: for frames `v` and
`w j = ∑ₖ P k j • v k`, `det B(wᵢ, wⱼ) = (det P)² · det B(vᵢ, vⱼ)`. This is the identity behind
the change of variables of the chart density `√det ω(eᵢ, eⱼ)` of `LiouvilleMeasure`.
Catalogue: qt-def-l-inner-product-on-holomorphic-sections. -/
theorem det_gram_frame_change {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (v : Fin n → E) (P : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.det fun i j => B (∑ k, P k i • v k) (∑ k, P k j • v k)) =
      P.det ^ 2 * Matrix.det fun i j => B (v i) (v j) := by
  have hm : (fun i j => B (∑ k, P k i • v k) (∑ k, P k j • v k)) =
      P.transpose * (Matrix.of fun i j => B (v i) (v j)) * P := by
    ext i j
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sq, mul_right_comm]
  rfl

/-- The chart density `√det ω(eᵢ, eⱼ)` under a change of frame `w j = ∑ₖ P k j • v k`: it is
multiplied by `|det P|`, the Jacobian factor of the change of variables formula.
Catalogue: qt-def-l-inner-product-on-holomorphic-sections. -/
theorem sqrt_det_gram_frame_change {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (v : Fin n → E) (P : Matrix (Fin n) (Fin n) ℝ) :
    √(Matrix.det fun i j => B (∑ k, P k i • v k) (∑ k, P k j • v k)) = |P.det| *
      √(Matrix.det fun i j => B (v i) (v j)) := by
  rw [det_gram_frame_change, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The chart density `√det B(bᵢ, bⱼ)` pulled back by a linear map `T` (the derivative of a change
of charts): `√det B(T bᵢ, T bⱼ) = |det T| · √det B(bᵢ, bⱼ)`, the Jacobian factor `|det T|` of the
change of variables formula.
Catalogue: qt-def-l-inner-product-on-holomorphic-sections. -/
theorem sqrt_det_gram_comp {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (b : Module.Basis (Fin n) ℝ E) (T : E →ₗ[ℝ] E) :
    √(Matrix.det fun i j => B (T (b i)) (T (b j))) = |LinearMap.det T| *
      √(Matrix.det fun i j => B (b i) (b j)) := by
  have hT : ∀ i, T (b i) = ∑ k, LinearMap.toMatrix b b T k i • b k := fun i => by
    simp only [LinearMap.toMatrix_apply]
    exact (b.sum_repr (T (b i))).symm
  simp only [hT]
  rw [sqrt_det_gram_frame_change, LinearMap.det_toMatrix]

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  [MeasurableSpace E] [BorelSpace E]

/-- The target of an extended chart is a Borel set.
Catalogue: qt-def-l-inner-product-on-holomorphic-sections. -/
theorem measurableSet_extChartAt_target (x : M) : MeasurableSet (extChartAt I x).target := by
  rw [extChartAt_target]
  exact ((chartAt H x).open_target.preimage I.continuous_symm).measurableSet.inter
    I.isClosed_range.measurableSet

variable [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]

/-- The chart law of `LiouvilleMeasure` fixes `μ` on each chart domain: two Liouville measures
for the same `Ω` agree there.
Catalogue: qt-def-l-inner-product-on-holomorphic-sections. -/
theorem restrict_chart_eq (vol₁ vol₂ : LiouvilleMeasure I Ω) (x : M) :
    vol₁.μ.restrict (extChartAt I x).source = vol₂.μ.restrict (extChartAt I x).source := by
  set e := extChartAt I x
  have hs : MeasurableSet e.source := (isOpen_extChartAt_source x).measurableSet
  have key : ∀ vol : LiouvilleMeasure I Ω, vol.μ.restrict e.source =
      ((vol.μ.restrict e.source).map e).map e.symm := by
    intro vol
    have he : AEMeasurable e (vol.μ.restrict e.source) :=
      ContinuousOn.aemeasurable (continuousOn_extChartAt (I := I) x) hs
    have hsymm : AEMeasurable e.symm ((vol.μ.restrict e.source).map e) := by
      have hc : ((vol.μ.restrict e.source).map e).restrict e.target =
          (vol.μ.restrict e.source).map e := by
        refine Measure.restrict_eq_self_of_ae_mem
          ((ae_map_iff he (p := fun y => y ∈ e.target) (measurableSet_extChartAt_target x)).2 ?_)
        filter_upwards [ae_restrict_mem hs] with y hy using e.map_source hy
      rw [← hc]
      exact ContinuousOn.aemeasurable (continuousOn_extChartAt_symm (I := I) x)
        (measurableSet_extChartAt_target x)
    rw [AEMeasurable.map_map_of_aemeasurable hsymm he]
    conv_lhs => rw [← Measure.map_id (μ := vol.μ.restrict e.source)]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem hs] with y hy using (e.left_inv hy).symm
  rw [key vol₁, key vol₂, vol₁.map_chart x, vol₂.map_chart x]

/-- Uniqueness of the Liouville measure: on a second countable `M`, the chart law of
`LiouvilleMeasure` determines `μ`, so two Liouville measures for the same `Ω` are equal.
Catalogue: qt-def-l-inner-product-on-holomorphic-sections. -/
theorem liouvilleMeasure_unique [SecondCountableTopology M] (vol₁ vol₂ : LiouvilleMeasure I Ω) :
    vol₁.μ = vol₂.μ := by
  obtain ⟨T, hT, hU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : M => (extChartAt I x).source) fun x => isOpen_extChartAt_source x
  have hcov : ⋃ x ∈ T, (extChartAt I x).source = univ := by
    rw [hU, eq_univ_iff_forall]
    exact fun y => mem_iUnion.2 ⟨y, mem_extChartAt_source y⟩
  exact (Measure.ext_iff_of_biUnion_eq_univ hT hcov).2 fun x _ => restrict_chart_eq vol₁ vol₂ x

/-- A multiple `cΩ` changes the Liouville measure by `|c|^m` on a manifold of real dimension
`2m`: from a Liouville measure `μ` for `Ω` one has one for `cΩ` whose measure is `|c|^m • μ`
(and, on a second countable `M`, it is the only one: `liouvilleMeasure_unique`).
Catalogue: qt-def-l-inner-product-on-holomorphic-sections. -/
theorem exists_liouvilleMeasure_smul {m : ℕ} (hm : Module.finrank ℝ E = 2 * m)
    (vol : LiouvilleMeasure I Ω) (c : ℝ) :
    ∃ vol' : LiouvilleMeasure I (c • Ω), vol'.μ = ENNReal.ofReal (|c| ^ m) • vol.μ := by
  refine ⟨⟨ENNReal.ofReal (|c| ^ m) • vol.μ, fun x => ?_⟩, rfl⟩
  rw [Measure.restrict_smul, Measure.map_smul, vol.map_chart x,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext y
  have hc : c ^ Module.finrank ℝ E = (|c| ^ m) ^ 2 := by
    rw [hm, ← pow_mul, mul_comm m 2, (even_two_mul m).pow_abs]
  have hdet : ∀ A : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ,
      √(c • A).det = |c| ^ m * √A.det := by
    intro A
    rw [Matrix.det_smul, Fintype.card_fin, hc, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine congrArg ENNReal.ofReal ((hdet _).symm.trans ?_)
  congr 2

end FlatConnection.SUnModuli.FurtherChecks2
