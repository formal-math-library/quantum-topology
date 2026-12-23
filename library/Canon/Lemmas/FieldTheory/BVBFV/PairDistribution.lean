/-
Distributional functionals of two fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.PairFunctional

/-!
# Distributional functionals of two fields

A bilinear form on boundary fields that is continuous in each of them gives a distributional
functional.  This holds for the integral of `a(x) b(y)` against a measure on `N × N`, which need
have no smooth density: it may be singular along the diagonal or carried by it.

## Main definitions

* `BVBFV.measurePairing μ`: the integral of `a(x) b(y)` against the measure `μ` on `N × N`.
* `BVBFV.densityMeasure hK g`: the measure with the integrable density `K` in coordinates `g`.

## Main results

* `BVBFV.isDistributional_pairFunctional`: forms that are continuous in each field.
* `BVBFV.isDistributional_measurePairing`: measures on `N × N`.
-/

open scoped Manifold ContDiff Topology
open Filter MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The function of a form of degree zero, read in a chart. -/
theorem formInChart_zeroForm (α : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ) (c x : P.N)
    (hx : x ∈ (extChartAt (𝓡 n) c).source) :
    Manifold.formInChartB (𝓡 n) c α (extChartAt (𝓡 n) c x) ![] = α x ![] := by
  have h : (extChartAt (𝓡 n) c).symm (extChartAt (𝓡 n) c x) = x :=
    (extChartAt (𝓡 n) c).left_inv hx
  show α ((extChartAt (𝓡 n) c).symm (extChartAt (𝓡 n) c x)) _ = _
  rw [h]
  exact congrArg _ (Subsingleton.elim _ _)

/-- The function of a smooth form of degree zero is continuous. -/
theorem continuous_zeroForm {α : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm (𝓡 n) α) : Continuous fun x => α x ![] := by
  refine continuous_iff_continuousAt.2 fun c => ?_
  have h1 : ContinuousAt (fun x => Manifold.formInChartB (𝓡 n) c α (extChartAt (𝓡 n) c x) ![]) c :=
    (continuous_eval_const ![]).continuousAt.comp
      (((hα c).continuousOn.continuousAt ((isOpen_extChartAt_target c).mem_nhds
        (mem_extChartAt_target c))).comp (continuousAt_extChartAt c))
  refine h1.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) c] with x hx
    using formInChart_zeroForm α c x hx

/-- Functions that tend to zero smoothly tend to zero uniformly. -/
theorem TendsToZeroSmoothly.tendstoUniformly
    {β : ℕ → (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ} (h : TendsToZeroSmoothly β) :
    TendstoUniformly (fun j x => β j x ![]) 0 atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  choose K hK hc hKt using fun c : P.N =>
    exists_compact_subset (isOpen_extChartAt_target (I := 𝓡 n) c) (mem_extChartAt_target c)
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := P.N)).elim_nhds_subcover
    (fun c => (extChartAt (𝓡 n) c).source ∩ extChartAt (𝓡 n) c ⁻¹' K c) fun c _ =>
      Filter.inter_mem (extChartAt_source_mem_nhds c)
        ((continuousAt_extChartAt c).preimage_mem_nhds (mem_interior_iff_mem_nhds.1 (hc c)))
  filter_upwards [(t.eventually_all (l := atTop) (p := fun c j => ∀ u ∈ K c,
    dist (0 : EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ)
      (Manifold.formInChartB (𝓡 n) c (β j) u) < ε)).2 fun c _ => Metric.tendstoUniformlyOn_iff.1
        (h.tendstoUniformlyOn c (hKt c) (hK c)) ε hε] with j hj x
  obtain ⟨c, hct, hx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  have h1 := hj c hct _ hx.2
  rw [dist_zero_left] at h1
  rw [Pi.zero_apply, dist_zero_left, ← formInChart_zeroForm (β j) c x hx.1]
  refine ((ContinuousAlternatingMap.le_opNorm _ _).trans_eq ?_).trans_lt h1
  simp

/-- A field of degree zero as a continuous function. -/
def fieldFunction : formsOn P P.aPart 0 →ₗ[ℝ] C(P.N, ℝ) where
  toFun a := ⟨fun x => a.1 x ![], continuous_zeroForm a.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Fields that tend to zero smoothly tend to zero as continuous functions. -/
theorem tendsto_fieldFunction {α : ℕ → formsOn P P.aPart 0}
    (h : TendsToZeroSmoothly fun j => (α j).1) :
    Tendsto (fun j => fieldFunction (α j)) atTop (𝓝 0) :=
  ContinuousMap.tendsto_iff_tendstoUniformly.2 h.tendstoUniformly

/-- The integral of `a(x) b(y)` for a complex measure on `N × N`, given as a continuous linear
functional on the continuous functions. -/
def measurePairing (μ : C(P.N × P.N, ℝ) →L[ℝ] ℂ) :
    formsOn P P.aPart 0 →ₗ[ℝ] formsOn P P.aPart 0 →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun a b => μ ((fieldFunction a).comp .fst * (fieldFunction b).comp .snd))
    (fun a a' b => by rw [map_add, ContinuousMap.add_comp, add_mul, map_add])
    (fun c a b => by rw [map_smul, ContinuousMap.smul_comp, smul_mul_assoc, map_smul])
    (fun a b b' => by rw [map_add, ContinuousMap.add_comp, mul_add, map_add])
    fun c a b => by rw [map_smul, ContinuousMap.smul_comp, mul_smul_comm, map_smul]

/-- An integrable function times a continuous function on a compact space is integrable. -/
theorem integrable_mul_continuousMap {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [CompactSpace Y] {ν : Measure X} {K : X → ℝ}
    (hK : Integrable K ν) (g : C(X, Y)) (f : C(Y, ℝ)) : Integrable (fun x => K x * f (g x)) ν :=
  hK.mul_bdd (f.comp g).continuous.aestronglyMeasurable
    (.of_forall fun x => f.norm_coe_le_norm (g x))

/-- The measure on `N × N` with an integrable density, given in coordinates `g`. -/
def densityMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} {K : X → ℝ} (hK : Integrable K ν) (g : C(X, P.N × P.N)) :
    C(P.N × P.N, ℝ) →L[ℝ] ℂ :=
  have hint := integrable_mul_continuousMap hK g
  Complex.ofRealCLM.comp (LinearMap.mkContinuous
    { toFun := fun f => ∫ x, K x * f (g x) ∂ν
      map_add' := fun f f' => by
        rw [← integral_add (hint f) (hint f')]
        simp only [ContinuousMap.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm] }
    (∫ x, ‖K x‖ ∂ν) fun f => by
      rw [← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans (integral_mono (hint f).norm
        (hK.norm.mul_const _) fun x => ?_)
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (g x)) (norm_nonneg _))

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- **A bilinear form that is continuous in each field gives a distributional functional.** -/
theorem isDistributional_pairFunctional {i j : (boundaryFields P).Index}
    (B : (boundaryFields P).space i →ₗ[ℝ] (boundaryFields P).space j →ₗ[ℝ] ℂ)
    (hi : ∀ a : ℕ → (boundaryFields P).space i,
      TendsToZeroSmoothly (fun k => stateFieldForm i (a k)) →
      ∀ b, Tendsto (fun k => B (a k) b) atTop (𝓝 0))
    (hj : ∀ b : ℕ → (boundaryFields P).space j,
      TendsToZeroSmoothly (fun k => stateFieldForm j (b k)) →
      ∀ a, Tendsto (fun k => B a (b k)) atTop (𝓝 0)) :
    IsDistributional (pairFunctional (W := (GradedSpace.ofDegrees V).prod (boundaryFields P))
      (i := Sum.inr i) (j := Sum.inr j) B) := by
  let W := (GradedSpace.ofDegrees V).prod (boundaryFields P)
  refine (isDistributional_iff _).2 ⟨pairFunctional_mem _, fun k a ha l => ?_⟩
  by_cases hl : l.length = 1
  · obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hl
    have h₁ (b) : Tendsto (fun m => B ((boundaryFields P).component i ⟨k, a m⟩) b) atTop (𝓝 0) := by
      by_cases h : k = i
      · subst h
        simpa only [GradedSpace.component_self] using hi a ha b
      · simp [GradedSpace.component_of_ne (x := ⟨k, a _⟩) h]
    have h₂ (b) : Tendsto (fun m => B b ((boundaryFields P).component j ⟨k, a m⟩)) atTop (𝓝 0) := by
      by_cases h : k = j
      · subst h
        simpa only [GradedSpace.component_self] using hj a ha b
      · simp [GradedSpace.component_of_ne (x := ⟨k, a _⟩) h]
    have h := (h₁ (W.component (Sum.inr j) y)).add ((h₂ (W.component (Sum.inr i) y)).const_mul
      (koszulSign ℂ ((boundaryFields P).degree i) ((boundaryFields P).degree j)))
    rw [mul_zero, add_zero] at h
    refine h.congr fun m => Eq.symm ((pairFunctional_pair (W := W) (i := Sum.inr i)
      (j := Sum.inr j) B (boundaryPoint V (a m)) y).trans ?_)
    simp only [W, component_boundaryPoint]
    rfl
  · exact tendsto_const_nhds.congr fun m => (pairFunctional_of_length (W := W) (i := Sum.inr i)
      (j := Sum.inr j) B (l := ⟨Sum.inr k, a m⟩ :: l) (by simpa using hl)).symm

/-- **A measure on `N × N` gives a distributional functional of two functions**: the integral of a
smooth or merely integrable kernel, and the pairing along the diagonal. -/
theorem isDistributional_measurePairing (μ : C(P.N × P.N, ℝ) →L[ℝ] ℂ) :
    IsDistributional (pairFunctional (W := (GradedSpace.ofDegrees V).prod (boundaryFields P))
      (i := Sum.inr (Sum.inl 0)) (j := Sum.inr (Sum.inl 0)) (measurePairing μ)) := by
  refine isDistributional_pairFunctional (i := Sum.inl 0) (j := Sum.inl 0) _ (fun a ha b => ?_)
    fun b hb a => ?_
  · have h := (μ.continuous.tendsto _).comp
      ((((ContinuousMap.continuous_precomp (.fst : C(P.N × P.N, P.N))).tendsto _).comp
        (tendsto_fieldFunction ha)).mul_const ((fieldFunction b).comp .snd))
    rwa [ContinuousMap.zero_comp, zero_mul, map_zero] at h
  · have h := (μ.continuous.tendsto _).comp
      ((((ContinuousMap.continuous_precomp (.snd : C(P.N × P.N, P.N))).tendsto _).comp
        (tendsto_fieldFunction hb)).const_mul ((fieldFunction a).comp .fst))
    rwa [ContinuousMap.zero_comp, mul_zero, map_zero] at h

end BVBFV

end
