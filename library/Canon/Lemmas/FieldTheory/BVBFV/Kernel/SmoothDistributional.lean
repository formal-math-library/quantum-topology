/-
Smooth forms and values at a point are distributional forms.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.DistributionalForm
import Canon.Lemmas.Manifold.Integral.Fubini
import Canon.Lemmas.Manifold.Integral.ProductStokes.Core
import Canon.Lemmas.Manifold.SmoothFormTopology.Pullback

/-!
# Examples of distributional forms

On a closed oriented manifold a smooth form `γ` gives the distributional form `η ↦ ∫ γ η`.  The
values of forms at a point are distributional forms, too.

## Main results

* `Manifold.exists_norm_integral_le`: a bound for the integral of a form by its values in charts.
* `BVBFV.integralFunctional_mem`: the functional `η ↦ ∫ γ η` is a distributional form.
* `BVBFV.valueFunctional_mem`: the value at a point is a distributional form.
-/

open scoped Manifold ContDiff Topology
open Filter Set Manifold MeasureTheory Module Published3

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [CompactSpace X]

namespace Manifold

/-- The integral of a form over a closed manifold is bounded by its values in charts on compact
sets. -/
theorem exists_norm_integral_le (o : Orientation I X) (k : ℕ) :
    ∃ (C : ℝ) (K : X → Set E), (∀ c, IsCompact (K c) ∧ K c ⊆ (extChartAt I c).target) ∧
      ∃ T : Finset X, ∀ (β : (x : X) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) {ε : ℝ}, 0 ≤ ε →
        (∀ c ∈ T, ∀ z ∈ K c, ‖formInChartB I c β z‖ ≤ ε) → ‖integral I o β‖ ≤ C * ε := by
  let ρ := (chartPartition I X).1
  let K : X → Set E := fun c => extChartAt I c '' tsupport (ρ c)
  have hsub (c) : tsupport (ρ c) ⊆ (extChartAt I c).source := chartPartition_isSubordinate I c
  have hK (c) : IsCompact (K c) := (isClosed_tsupport _).isCompact.image_of_continuousOn
    ((continuousOn_extChartAt c).mono (hsub c))
  have hKt (c) : K c ⊆ (extChartAt I c).target := by
    rintro _ ⟨y, hy, rfl⟩
    exact (extChartAt I c).map_source (hsub c hy)
  let μ := (finBasis ℝ E).addHaar
  let D : ℝ := ∏ i, ‖finBasis ℝ E i‖
  let T := (finite_partition_ne_zero (chartPartition I X).1.toPartitionOfUnity).toFinset
  refine ⟨∑ c ∈ T, D * (μ (K c)).toReal, K, fun c => ⟨hK c, hKt c⟩, T, fun β ε hε h => ?_⟩
  obtain rfl | hk := eq_or_ne k (finrank ℝ E)
  · rw [integral_eq_sum_chartTerm, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_extChartAt_target I c)
      (hKt c) fun z hz => ?_]
    · refine (norm_setIntegral_le_of_norm_le_const (hK c).measure_lt_top fun z hz => ?_).trans
        (le_of_eq (mul_right_comm ..))
      have h1 : ‖β ((extChartAt I c).symm z) (chartFrame I c ((extChartAt I c).symm z))‖ ≤ D * ε :=
        ((formInChartB I c β z).le_opNorm (finBasis ℝ E)).trans ((mul_comm ..).trans_le
          (mul_le_mul_of_nonneg_left (h c hc z hz) (by positivity)))
      have h2 : ‖ρ c ((extChartAt I c).symm z) * frameSign (o.toFun ((extChartAt I c).symm z))
          (chartFrame I c ((extChartAt I c).symm z))‖ ≤ 1 := by
        rw [norm_mul, Real.norm_of_nonneg (ρ.nonneg c _), frameSign]
        split_ifs <;> simpa using ρ.le_one c _
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans h1
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz.2 ⟨_, h, (extChartAt I c).right_inv hz.1⟩,
        zero_mul, zero_smul]
  · rw [integral, dif_neg hk, norm_zero]
    positivity

end Manifold

namespace BVBFV

/-- The integral of the forms of one degree. -/
def integralLinear (o : Orientation I X) (k : ℕ) : smoothForms I X k →ₗ[ℝ] ℝ where
  toFun η := integral I o η.1
  map_add' η θ := by
    obtain rfl | h := eq_or_ne k (finrank ℝ E)
    · exact integral_add_of_continuousInCharts I o (η.2.continuousInCharts I)
        (θ.2.continuousInCharts I) rfl
    · simp only [Manifold.integral, dif_neg h, add_zero]
  map_smul' c η := by
    obtain rfl | h := eq_or_ne k (finrank ℝ E)
    · exact integral_smul_top o rfl c η.1
    · simp only [Manifold.integral, dif_neg h, smul_zero]

/-- The functional `η ↦ ∫ γ η` of a smooth form `γ`. -/
def integralFunctional (o : Orientation I X) (γ : DeRhamForms I X) : DeRhamForms I X →ₗ[ℝ] ℝ :=
  DirectSum.toModule ℝ ℕ ℝ (integralLinear o) ∘ₗ Algebra.lmul ℝ (DeRhamForms I X) γ

/-- The values of this functional on forms of one degree. -/
theorem integralFunctional_of_of (o : Orientation I X) {p q : ℕ} (γ : smoothForms I X p)
    (η : smoothForms I X q) :
    integralFunctional o (DeRhamForms.of I X p γ) (DeRhamForms.of I X q η) =
      integral I o (wedgeForms γ.1 η.1) :=
  (congrArg (DirectSum.toModule ℝ ℕ ℝ (integralLinear o)) (DeRhamForms.of_mul_of γ η)).trans
    (DirectSum.toModule_lof (M := fun q => smoothForms I X q) ℝ (p + q) _)

/-- **Smooth forms are distributional forms**: the functional `η ↦ ∫ γ η` is continuous. -/
theorem integralFunctional_mem [I.Boundaryless] (o : Orientation I X) (γ : DeRhamForms I X) :
    integralFunctional o γ ∈ distributionalForms I X ℝ := by
  induction γ using DirectSum.induction_on with
  | zero =>
    have h : integralFunctional o (0 : DeRhamForms I X) = 0 := by
      rw [integralFunctional, map_zero, LinearMap.comp_zero]
    exact h ▸ zero_mem _
  | add γ γ' h h' =>
    have h0 : integralFunctional o (γ + γ') =
        integralFunctional o γ + integralFunctional o γ' := by
      rw [integralFunctional, map_add, LinearMap.comp_add]
      rfl
    exact h0 ▸ add_mem h h'
  | of p γ =>
    intro q
    refine continuous_iff_continuousAt.2 fun η₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨C, K, hK, T, hT⟩ := exists_norm_integral_le o (p + q)
    obtain ⟨B, hB⟩ := WedgeAlgebra.exists_continuousBilinear_wedgeAt (A := ℝ) (E := E) (p := p)
      (q := q)
    have hM (c) : ∃ M, ∀ z ∈ K c, ‖B (formInChartB I c γ.1 z)‖ ≤ M :=
      (hK c).1.exists_bound_of_continuousOn
        (B.continuous.comp_continuousOn ((γ.2 c).continuousOn.mono (hK c).2))
    choose M hM using hM
    let N := ∑ c ∈ T, |M c|
    have hN : 0 ≤ N := Finset.sum_nonneg fun c _ => abs_nonneg _
    let δ := ε / (|C| * N + 1)
    have hδ : 0 < δ := by positivity
    have hlt : |C| * (N * δ) < ε := by
      rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    filter_upwards [T.eventually_all.2 fun c _ => Metric.tendstoUniformlyOn_iff.1
      (FormSpace.tendsto_iff_tendstoUniformlyOn.1 (tendsto_id (x := 𝓝 η₀)) c 0 (K c) (hK c).1
        (hK c).2) δ hδ] with η hη
    have h1 : integralFunctional o (DeRhamForms.of I X p γ) (DeRhamForms.of I X q η) -
        integralFunctional o (DeRhamForms.of I X p γ) (DeRhamForms.of I X q η₀) =
          integral I o (wedgeForms γ.1 (η.1 - η₀.1)) :=
      (map_sub (integralFunctional o (DeRhamForms.of I X p γ) ∘ₗ DeRhamForms.of I X q)
        η η₀).symm.trans (integralFunctional_of_of o γ _)
    refine (dist_eq_norm _ _).trans_lt ((congrArg norm h1).trans_lt ?_)
    refine ((hT _ (by positivity) fun c hc z hz => ?_).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))).trans_lt hlt
    rw [WedgeAlgebra.formInChartB_wedgeForms, ← hB]
    refine ((B _).le_opNorm _).trans (mul_le_mul
      ((hM c z hz).trans ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun c => |M c|) (fun c _ => abs_nonneg _) hc))) ?_ (norm_nonneg _) hN)
    have h := (hη c hc z hz).le
    rw [dist_comm, iteratedFDerivWithin_zero_eq_comp, iteratedFDerivWithin_zero_eq_comp] at h
    rw [formInChart_sub, Pi.sub_apply, ← dist_eq_norm]
    exact ((LinearIsometryEquiv.dist_map _ _ _).symm.trans_le h)

variable (I) in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space X] [CompactSpace X] in
/-- The value at the point `y` of the part of degree `k` on given vectors, a linear functional. -/
def valueFunctional (y : X) {k : ℕ} (v : Fin k → TangentSpace I y) : DeRhamForms I X →ₗ[ℝ] ℝ where
  toFun η := (η k).1 y v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space X] [CompactSpace X] in
/-- **The value at a point is a distributional form.** -/
theorem valueFunctional_mem (y : X) {k : ℕ} (v : Fin k → TangentSpace I y) :
    valueFunctional I y v ∈ distributionalForms I X ℝ := by
  intro q
  obtain rfl | h := eq_or_ne q k
  · exact (FormSpace.continuous_eval y v).congr fun η =>
      congrArg (fun θ : smoothForms I X q => θ.1 y v) (DeRhamForms.of_apply η).symm
  · exact (continuous_const (y := (0 : ℝ))).congr fun η =>
      congrArg (fun θ : smoothForms I X k => θ.1 y v) (DirectSum.of_eq_of_ne
        (β := fun q => smoothForms I X q) q k η h.symm).symm

end BVBFV

end
