/-
Formal transposes of differential operators on a manifold with a smooth positive density.
-/
import Canon.Lemmas.FieldTheory.BV.Euclidean.Transpose

/-!
# Formal transposes of differential operators on manifolds

For a smooth positive density every differential operator on maps to `ℝ^N` has a formal
transpose, of the same order.  The transpose is built in charts from the one on Euclidean space
and glued by the uniqueness of a smooth map with given pairings against test maps.  That it is a
differential operator follows by moving iterated commutators to the other side of the pairing.

## Main results

* `BVTheory.eqOn_of_forall_integral_eq`: pairings with test maps determine a smooth map.
* `BVTheory.isDiffOpOfOrder_of_forall_integral_eq`: a transpose has the order of the operator.
* `BVTheory.IsDiffOpOfOrder.exists_transpose`: transposes exist.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter Set

noncomputable section

universe u

namespace BVTheory

section

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type*}
  [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace HY Y] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {r : ℕ} {A : (X → V) → X → W}

/-- **Transport of differential operators.**  Linear maps that carry multiplication by a
function to multiplication by another one carry an operator of order `r` to one of order `r`. -/
theorem IsDiffOpOfOrder.comp_of_smul (hA : IsDiffOpOfOrder IX r A) (R : (Y → V) →ₗ[ℝ] (X → V))
    (Q : (X → W) →ₗ[ℝ] (Y → W)) (T : (Y → ℝ) → X → ℝ)
    (hR : ∀ g, ContMDiff IY 𝓘(ℝ, V) ∞ g → ContMDiff IX 𝓘(ℝ, V) ∞ (R g))
    (hQ : ∀ w, ContMDiff IX 𝓘(ℝ, W) ∞ w → ContMDiff IY 𝓘(ℝ, W) ∞ (Q w))
    (hT : ∀ f, ContMDiff IY 𝓘(ℝ, ℝ) ∞ f → ContMDiff IX 𝓘(ℝ, ℝ) ∞ (T f))
    (hRT : ∀ f g, R (f • g) = T f • R g) (hQT : ∀ f w, Q (T f • w) = f • Q w) :
    IsDiffOpOfOrder IY r fun g => Q (A (R g)) := by
  have key : ∀ (fs : List (Y → ℝ)) (g : Y → V),
      iteratedCommutator fs (fun g => Q (A (R g))) g =
        Q (iteratedCommutator (fs.map T) A (R g)) := fun fs => by
    induction fs with
    | nil => exact fun g => rfl
    | cons f fs ih =>
      intro g
      show iteratedCommutator fs _ (f • g) - f • iteratedCommutator fs _ g =
        Q (iteratedCommutator (fs.map T) A (T f • R g) -
          T f • iteratedCommutator (fs.map T) A (R g))
      rw [ih, ih, _root_.map_sub, hQT, hRT]
  refine ⟨fun g hg => hQ _ (hA.contMDiff_apply _ (hR g hg)), fun g g' hg hg' => ?_,
    fun c g hg => ?_, fun fs hlen hf g hg => ?_⟩
  · rw [_root_.map_add R, hA.map_add _ _ (hR g hg) (hR g' hg'), _root_.map_add Q]
  · rw [_root_.map_smul R, hA.map_smul _ _ (hR g hg), _root_.map_smul Q]
  · rw [key, hA.iteratedCommutator_eq_zero _ (by rw [List.length_map]; exact hlen)
      (fun f hf' => ?_) _ (hR g hg), _root_.map_zero]
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf'
    exact hT _ (hf _ hf₀)

/-- Iterated commutators with smooth functions take smooth maps to smooth maps if the operator
does, and test maps to test maps if it does. -/
theorem contMDiff_iteratedCommutator
    (h : ∀ u, ContMDiff IX 𝓘(ℝ, V) ∞ u → ContMDiff IX 𝓘(ℝ, W) ∞ (A u)) :
    ∀ fs : List (X → ℝ), (∀ f ∈ fs, ContMDiff IX 𝓘(ℝ, ℝ) ∞ f) →
      ∀ u, ContMDiff IX 𝓘(ℝ, V) ∞ u → ContMDiff IX 𝓘(ℝ, W) ∞ (iteratedCommutator fs A u) ∧
        ((∀ v, ContMDiff IX 𝓘(ℝ, V) ∞ v → HasCompactSupport v → HasCompactSupport (A v)) →
          HasCompactSupport u → HasCompactSupport (iteratedCommutator fs A u)) := by
  intro fs
  induction fs with
  | nil => exact fun _ u hu => ⟨h u hu, fun hc => hc u hu⟩
  | cons f fs ih =>
    intro hf u hu
    have hf₀ := hf f List.mem_cons_self
    have ih' := ih fun g hg => hf g (List.mem_cons_of_mem _ hg)
    have h1 := ih' (f • u) (hf₀.smul hu)
    have h2 := ih' u hu
    exact ⟨h1.1.sub (hf₀.smul h2.1),
      fun hc huc => (h1.2 hc huc.smul_left).sub (h2.2 hc huc).smul_left⟩

end

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {N r : ℕ} {A B : (M → Fin N → ℝ) → M → Fin N → ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The image of a test map under a differential operator is supported where the map is. -/
theorem IsDiffOpOfOrder.tsupport_apply_subset (hA : IsDiffOpOfOrder (𝓡 n) r A)
    {u : M → Fin N → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u) :
    tsupport (A u) ⊆ tsupport u :=
  closure_minimal (fun _ hx => by_contra fun h => hx
    (hA.apply_eq_zero_of_eventuallyEq hu (notMem_tsupport_iff_eventuallyEq.1 h)))
    (isClosed_tsupport u)

/-- Smooth maps with equal pairings against the test maps supported in an open set agree there. -/
theorem eqOn_of_forall_integral_eq (hμ : IsSmoothPositiveDensity n μ) {W : Set M} (hW : IsOpen W)
    {a b : M → Fin N → ℝ} (ha : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ a)
    (hb : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ b)
    (h : ∀ u : M → Fin N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u → HasCompactSupport u →
      tsupport u ⊆ W → ∫ y, ∑ i, u y i * a y i ∂μ = ∫ y, ∑ i, u y i * b y i ∂μ) :
    EqOn a b W := by
  have := hμ.isLocallyFiniteMeasure
  have := hμ.isOpenPosMeasure
  intro x hx
  obtain ⟨χ, hχ, hc, hχW, h1⟩ :=
    exists_bump_eq_one (n := n) hW (finite_singleton x) (singleton_subset_iff.2 hx)
  have hsupp : tsupport (fun y => χ y ^ 2 • (a - b) y) ⊆ tsupport χ :=
    closure_minimal (fun y hy => by_contra fun hn => hy (by
      simp [image_eq_zero_of_notMem_tsupport hn])) (isClosed_tsupport χ)
  have hus : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ fun y => χ y ^ 2 • (a - b) y :=
    (hχ.pow 2).smul (ha.sub hb)
  have huc : HasCompactSupport fun y => χ y ^ 2 • (a - b) y :=
    hc.of_isClosed_subset (isClosed_tsupport _) hsupp
  have h' := h _ hus huc (hsupp.trans hχW)
  rw [← sub_eq_zero, ← integral_sub (integrable_sum_mul hus.continuous huc ha.continuous)
    (integrable_sum_mul hus.continuous huc hb.continuous)] at h'
  refine sub_eq_zero.1 (show (a - b) x = 0 from eq_zero_of_integral_sq_eq_zero (μ := μ)
    hχ.continuous (ha.continuous.sub hb.continuous) hc (h1 x rfl).eq_of_nhds ?_)
  rw [← h']
  congr 1
  funext y
  simp [mul_sub, Finset.sum_sub_distrib]

/-- Smooth maps with equal pairings against all test maps are equal. -/
theorem eq_of_forall_test_integral_eq (hμ : IsSmoothPositiveDensity n μ)
    {a b : M → Fin N → ℝ} (ha : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ a)
    (hb : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ b)
    (h : ∀ u : M → Fin N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u → HasCompactSupport u →
      ∫ y, ∑ i, u y i * a y i ∂μ = ∫ y, ∑ i, u y i * b y i ∂μ) : a = b :=
  funext fun _ =>
    eqOn_of_forall_integral_eq hμ isOpen_univ ha hb (fun u hu huc _ => h u hu huc) (mem_univ _)

/-- Iterated commutators move to the other side of a transposed pairing, with a sign for each
function. -/
theorem integral_iteratedCommutator_eq (hμ : IsSmoothPositiveDensity n μ)
    (hA : IsDiffOpOfOrder (𝓡 n) r A)
    (hB : ∀ v, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v → ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ (B v))
    (h : ∀ u v : M → Fin N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u → HasCompactSupport u →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v →
        ∫ x, ∑ a, A u x a * v x a ∂μ = ∫ x, ∑ a, u x a * B v x a ∂μ) :
    ∀ fs : List (M → ℝ), (∀ f ∈ fs, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) →
      ∀ u v : M → Fin N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u → HasCompactSupport u →
        ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v →
          ∫ x, ∑ a, iteratedCommutator fs A u x a * v x a ∂μ =
            (-1) ^ fs.length * ∫ x, ∑ a, u x a * iteratedCommutator fs B v x a ∂μ := by
  have := hμ.isLocallyFiniteMeasure
  have hAc : ∀ v : M → Fin N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v → HasCompactSupport v →
      HasCompactSupport (A v) := fun v hv hvc =>
    hvc.of_isClosed_subset (isClosed_tsupport _) (hA.tsupport_apply_subset hv)
  intro fs
  induction fs with
  | nil => exact fun _ u v hu huc hv => by simpa [iteratedCommutator] using h u v hu huc hv
  | cons f fs ih =>
    intro hfs u v hu huc hv
    have hf := hfs f List.mem_cons_self
    have hfs' : ∀ g ∈ fs, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g := fun g hg =>
      hfs g (List.mem_cons_of_mem _ hg)
    have hC := contMDiff_iteratedCommutator hA.contMDiff_apply fs hfs'
    have hD := contMDiff_iteratedCommutator hB fs hfs'
    have e1 : ∫ x, ∑ a, iteratedCommutator (f :: fs) A u x a * v x a ∂μ =
        (∫ x, ∑ a, iteratedCommutator fs A (f • u) x a * v x a ∂μ) -
          ∫ x, ∑ a, iteratedCommutator fs A u x a * (f • v) x a ∂μ := by
      rw [← integral_sub
        (integrable_sum_mul (hC _ (hf.smul hu)).1.continuous
          ((hC _ (hf.smul hu)).2 hAc huc.smul_left) hv.continuous)
        (integrable_sum_mul (hC _ hu).1.continuous ((hC _ hu).2 hAc huc)
          (hf.smul hv).continuous)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show ∑ a, (iteratedCommutator fs A (f • u) - f • iteratedCommutator fs A u) x a * v x a = _
      simp only [Pi.sub_apply, Pi.smul_apply', Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have e2 : ∫ x, ∑ a, u x a * iteratedCommutator (f :: fs) B v x a ∂μ =
        (∫ x, ∑ a, u x a * iteratedCommutator fs B (f • v) x a ∂μ) -
          ∫ x, ∑ a, (f • u) x a * iteratedCommutator fs B v x a ∂μ := by
      rw [← integral_sub
        (integrable_sum_mul hu.continuous huc (hD _ (hf.smul hv)).1.continuous)
        (integrable_sum_mul (hf.smul hu).continuous huc.smul_left (hD _ hv).1.continuous)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show ∑ a, u x a * (iteratedCommutator fs B (f • v) - f • iteratedCommutator fs B v) x a = _
      simp only [Pi.sub_apply, Pi.smul_apply', Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e1, e2, ih hfs' _ _ (hf.smul hu) huc.smul_left hv,
      ih hfs' _ _ hu huc (hf.smul hv), List.length_cons, pow_succ]
    ring

/-- **A transpose has the order of the operator.** -/
theorem isDiffOpOfOrder_of_forall_integral_eq (hμ : IsSmoothPositiveDensity n μ)
    (hA : IsDiffOpOfOrder (𝓡 n) r A)
    (hB : ∀ v, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v → ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ (B v))
    (h : ∀ u v : M → Fin N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u → HasCompactSupport u →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v →
        ∫ x, ∑ a, A u x a * v x a ∂μ = ∫ x, ∑ a, u x a * B v x a ∂μ) :
    IsDiffOpOfOrder (𝓡 n) r B := by
  have := hμ.isLocallyFiniteMeasure
  have hAc : ∀ v : M → Fin N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v → HasCompactSupport v →
      HasCompactSupport (A v) := fun v hv hvc =>
    hvc.of_isClosed_subset (isClosed_tsupport _) (hA.tsupport_apply_subset hv)
  refine ⟨hB, fun v w hv hw => eq_of_forall_test_integral_eq hμ (hB _ (hv.add hw))
    ((hB v hv).add (hB w hw)) fun u hu huc => ?_, fun c v hv => ?_, fun fs hlen hfs v hv => ?_⟩
  · have hAu := hA.contMDiff_apply u hu
    simp only [← h u _ hu huc (hv.add hw), Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [integral_add (integrable_sum_mul hAu.continuous (hAc u hu huc) hv.continuous)
        (integrable_sum_mul hAu.continuous (hAc u hu huc) hw.continuous),
      integral_add (integrable_sum_mul hu.continuous huc (hB v hv).continuous)
        (integrable_sum_mul hu.continuous huc (hB w hw).continuous), h u v hu huc hv,
      h u w hu huc hw]
  · have hcv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ (c • v) :=
      (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul hv
    refine eq_of_forall_test_integral_eq hμ (hB _ hcv)
      ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul (hB v hv))
      fun u hu huc => ?_
    simp only [← h u _ hu huc hcv, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
      ← Finset.mul_sum, integral_const_mul, h u v hu huc hv]
  · refine eq_of_forall_test_integral_eq hμ (contMDiff_iteratedCommutator hB fs hfs v hv).1
      contMDiff_const fun u hu huc => ?_
    have := integral_iteratedCommutator_eq hμ hA hB h fs hfs u v hu huc hv
    rw [hA.iteratedCommutator_eq_zero fs hlen hfs u hu] at this
    simpa using this

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The integral of a continuous function that vanishes outside the source of a chart, in the
chart. -/
theorem integral_eq_setIntegral_chart {x₀ : M} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContinuousOn ρ (extChartAt (𝓡 n) x₀).target)
    (hpos : ∀ y ∈ (extChartAt (𝓡 n) x₀).target, 0 < ρ y)
    (hmap : μ.restrict (extChartAt (𝓡 n) x₀).source =
      Measure.map (extChartAt (𝓡 n) x₀).symm
        ((volume.restrict (extChartAt (𝓡 n) x₀).target).withDensity
          fun y => ENNReal.ofReal (ρ y)))
    {G : M → ℝ} (hG : Continuous G) (h0 : ∀ x ∉ (extChartAt (𝓡 n) x₀).source, G x = 0) :
    ∫ x, G x ∂μ =
      ∫ y in (extChartAt (𝓡 n) x₀).target, ρ y * G ((extChartAt (𝓡 n) x₀).symm y) := by
  have hT : MeasurableSet (extChartAt (𝓡 n) x₀).target :=
    (isOpen_extChartAt_target x₀).measurableSet
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, hmap,
    integral_map (((continuousOn_extChartAt_symm x₀).aemeasurable hT).mono_ac
      (withDensity_absolutelyContinuous _ _)) hG.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ (hρ.aemeasurable hT).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun hT fun y hy => by
    simp [ENNReal.toReal_ofReal (hpos y hy).le]

/-- A positive smooth function on Euclidean space is the density of a smooth positive density. -/
theorem isSmoothPositiveDensity_withDensity {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ z, 0 < ρ z) :
    IsSmoothPositiveDensity n (volume.withDensity fun z => ENNReal.ofReal (ρ z)) :=
  fun x₀ => ⟨ρ, hρ.contDiffOn, fun z _ => hpos z, by simp [chartAt_self_eq]⟩

/-- In a chart a transpose exists. -/
theorem IsDiffOpOfOrder.exists_local_transpose (hμ : IsSmoothPositiveDensity n μ)
    (hA : IsDiffOpOfOrder (𝓡 n) r A) {v : M → Fin N → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v) (x₀ : M) :
    ∃ W, IsOpen W ∧ x₀ ∈ W ∧ ∃ w : M → Fin N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ w ∧
      ∀ u : M → Fin N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u → HasCompactSupport u →
        tsupport u ⊆ W → ∫ x, ∑ a, A u x a * v x a ∂μ = ∫ x, ∑ a, u x a * w x a ∂μ := by
  classical
  obtain ⟨ρ, hρ, hpos, hmap⟩ := hμ x₀
  set φ := extChartAt (𝓡 n) x₀ with hφ
  set z₀ := φ x₀
  have hsrc : φ.source = (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source := extChartAt_source _ _
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓡 n) x₀) z₀
    (mem_extChartAt_target x₀)
  obtain ⟨b, hbi, hbo⟩ : ∃ b : ContDiffBump z₀, b.rIn = R / 4 ∧ b.rOut = R / 2 :=
    ⟨⟨R / 4, R / 2, by positivity, by linarith⟩, rfl, rfl⟩
  obtain ⟨c, hci, hco⟩ : ∃ c : ContDiffBump z₀, c.rIn = R / 16 ∧ c.rOut = R / 8 :=
    ⟨⟨R / 16, R / 8, by positivity, by linarith⟩, rfl, rfl⟩
  have hsub : ∀ t, t < R → Metric.closedBall (extChartAt (𝓡 n) x₀ x₀) t ∩ range (𝓡 n) ⊆ φ.target :=
    fun t ht => inter_subset_left.trans ((Metric.closedBall_subset_ball ht).trans hball)
  obtain ⟨χ, hχi, hχo⟩ :
      ∃ χ : SmoothBumpFunction (𝓡 n) x₀, χ.rIn = R / 8 ∧ χ.rOut = R / 4 :=
    ⟨⟨⟨R / 8, R / 4, by positivity, by linarith⟩, hsub _ (by linarith)⟩, rfl, rfl⟩
  obtain ⟨χ', hχ'i, hχ'o⟩ :
      ∃ χ : SmoothBumpFunction (𝓡 n) x₀, χ.rIn = R / 4 ∧ χ.rOut = R / 2 :=
    ⟨⟨⟨R / 4, R / 2, by positivity, by linarith⟩, hsub _ (by linarith)⟩, rfl, rfl⟩
  -- the retraction into the chart
  let q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => z₀ + b z • (z - z₀)
  have hq : ∀ z, q z ∈ φ.target := fun z => hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg b.nonneg]
    rcases lt_or_ge ‖z - z₀‖ R with hz | hz
    · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt hz
    · rw [b.zero_of_le_dist (by rw [dist_eq_norm, hbo]; linarith), zero_mul]
      exact hR
  have hqs : ContDiff ℝ ∞ q :=
    contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
  have hqid : ∀ z, dist z z₀ ≤ R / 4 → q z = z := fun z hz => by
    simp [q, b.one_of_mem_closedBall (by rw [hbi]; exact hz)]
  let σ : EuclideanSpace ℝ (Fin n) → M := fun z => φ.symm (q z)
  have hσ : ContMDiff (𝓡 n) (𝓡 n) ∞ σ :=
    (contMDiffOn_extChartAt_symm x₀).comp_contMDiff hqs.contMDiff hq
  have hc : ∀ z, c z ≠ 0 → dist z z₀ < R / 8 := fun z hz => by
    by_contra h
    exact hz (c.zero_of_le_dist (by rw [hco]; exact not_lt.1 h))
  have hcσ : ∀ z, c z ≠ 0 → σ z = φ.symm z ∧ z ∈ φ.target := fun z hz => by
    have e := hqid z (by linarith [hc z hz])
    exact ⟨congrArg φ.symm e, by simpa [e] using hq z⟩
  have hχne : ∀ x, χ x ≠ 0 → x ∈ φ.source ∧ dist (φ x) z₀ < R / 4 := fun x hx => by
    have hx' : x ∈ Function.support χ := hx
    rw [χ.support_eq_inter_preimage, hχo, ← hsrc] at hx'
    exact hx'
  let W : Set M := φ.source ∩ φ ⁻¹' Metric.ball z₀ (R / 16)
  have hWo : IsOpen W := isOpen_extChartAt_preimage' x₀ Metric.isOpen_ball
  have hW : ∀ x ∈ W, χ x = 1 ∧ c (φ x) = 1 ∧ σ (φ x) = x := fun x hx => by
    have hd : dist (φ x) z₀ < R / 16 := hx.2
    refine ⟨χ.one_of_dist_le (hsrc ▸ hx.1) (by rw [hχi]; show dist (φ x) z₀ ≤ R / 8; linarith),
      c.one_of_mem_closedBall (by rw [hci]; exact hd.le), ?_⟩
    show φ.symm (q (φ x)) = x
    rw [hqid _ (by linarith), φ.left_inv hx.1]
  -- lifting maps on Euclidean space and reading maps on the manifold
  have hφs : ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ
      (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source := contMDiffOn_extChartAt
  let L : (EuclideanSpace ℝ (Fin n) → Fin N → ℝ) →ₗ[ℝ] (M → Fin N → ℝ) :=
    { toFun := fun g x => χ x • g (φ x)
      map_add' := fun g g' => funext fun x => smul_add _ _ _
      map_smul' := fun t g => funext fun x => smul_comm (χ x) t (g (φ x)) }
  let Q : (M → Fin N → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) → Fin N → ℝ) :=
    { toFun := fun w z => c z • w (σ z)
      map_add' := fun w w' => funext fun z => smul_add _ _ _
      map_smul' := fun t w => funext fun z => smul_comm (c z) t (w (σ z)) }
  have hL : ∀ g, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ g → ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ (L g) :=
    fun g hg => χ.contMDiff_smul (hg.comp_contMDiffOn hφs)
  have hQ : ∀ w, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ w → ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ (Q w) :=
    fun w hw => c.contDiff.contMDiff.smul (hw.comp hσ)
  have hA' : IsDiffOpOfOrder (𝓡 n) r fun g => Q (A (L g)) := by
    refine hA.comp_of_smul L Q (fun f x => χ' x • f (φ x)) hL hQ
      (fun f hf => χ'.contMDiff_smul (hf.comp_contMDiffOn hφs)) (fun f g => ?_) fun f w => ?_
    · funext x a
      by_cases hx : χ x = 0
      · simp [L, hx]
      · have h := hχne x hx
        have h1 : χ' x = 1 := χ'.one_of_dist_le (hsrc ▸ h.1) (by rw [hχ'i]; exact h.2.le)
        simp [L, h1, mul_left_comm]
    · funext z a
      by_cases hz : c z = 0
      · simp [Q, hz]
      · obtain ⟨e, hzT⟩ := hcσ z hz
        have hs : φ.symm z ∈ φ.source := φ.map_target hzT
        have h1 : χ' (φ.symm z) = 1 := χ'.one_of_dist_le (hsrc ▸ hs) (by
          rw [hχ'i]
          show dist (φ (φ.symm z)) z₀ ≤ R / 4
          rw [φ.right_inv hzT]
          linarith [hc z hz])
        simp [Q, e, h1, φ.right_inv hzT, mul_left_comm]
  -- the transpose on Euclidean space for an extended density
  let ρ' : EuclideanSpace ℝ (Fin n) → ℝ := fun z => ρ (q z)
  have hρ' : ContDiff ℝ ∞ ρ' := hρ.comp_contDiff hqs hq
  have hρ'pos : ∀ z, 0 < ρ' z := fun z => hpos _ (hq z)
  let E₀ : FieldBundle n (EuclideanSpace ℝ (Fin n)) :=
    { size := N
      degree := fun _ => 0
      proj := fun _ => 1
      contMDiff_proj := fun _ _ => contMDiff_const
      proj_mul_proj := fun _ => one_mul 1
      proj_transpose := fun _ => Matrix.transpose_one
      proj_eq_zero := fun _ _ _ h => absurd rfl h }
  obtain ⟨B', ⟨r', hB'⟩, hpair⟩ := exists_isTranspose (E := E₀)
    (isSmoothPositiveDensity_withDensity hρ' hρ'pos) hA'
  have hQc : ∀ w, HasCompactSupport (Q w) := fun w => c.hasCompactSupport.smul_right
  have key : ∀ (G : M → ℝ) (H : EuclideanSpace ℝ (Fin n) → ℝ), Continuous G →
      (∀ x ∉ W, G x = 0) → (∀ z ∈ Metric.ball z₀ (R / 16), H z = G (φ.symm z)) →
      (∀ z ∉ Metric.ball z₀ (R / 16), H z = 0) →
        ∫ x, G x ∂μ = ∫ z, H z ∂volume.withDensity fun z => ENNReal.ofReal (ρ' z) := by
    intro G H hG h0 h1 h2
    rw [integral_eq_setIntegral_chart hρ.continuousOn hpos hmap hG
        fun x hx => h0 x fun h => hx h.1,
      integral_withDensity_eq_integral_toReal_smul₀
        hρ'.continuous.measurable.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := φ.target)
        (f := fun z => (ENNReal.ofReal (ρ' z)).toReal • H z) fun z hz => by
          rw [h2 z fun h => hz (hball (Metric.ball_subset_ball (by linarith) h)), smul_zero]]
    refine setIntegral_congr_fun (isOpen_extChartAt_target x₀).measurableSet fun z hz => ?_
    by_cases hb : z ∈ Metric.ball z₀ (R / 16)
    · have e : q z = z := hqid z (by linarith [Metric.mem_ball.1 hb])
      simp only [ρ', e, h1 z hb, ENNReal.toReal_ofReal (hpos z hz).le, smul_eq_mul]
      rfl
    · have : G (φ.symm z) = 0 := h0 _ fun h => hb (by simpa [φ.right_inv hz] using h.2)
      simp only [h2 z hb, smul_zero, ← hφ, this, mul_zero]
  refine ⟨W, hWo, ⟨mem_extChartAt_source x₀, Metric.mem_ball_self (by positivity)⟩,
    L (B' (Q v)), hL _ (hB'.contMDiff_apply _ (hQ v hv)), fun u hu huc huW => ?_⟩
  have hu0 : ∀ x ∉ W, u x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (huW h)
  have hlift : L (Q u) = u := funext fun x => by
    show χ x • c (φ x) • u (σ (φ x)) = u x
    by_cases hx : x ∈ W
    · obtain ⟨e1, e2, e3⟩ := hW x hx
      simp [e1, e2, e3]
    · by_cases h : χ x = 0 ∨ c (φ x) = 0
      · rcases h with h | h <;> simp [h, hu0 x hx]
      · simp only [not_or] at h
        have e : σ (φ x) = x := (hcσ _ h.2).1.trans (φ.left_inv (hχne x h.1).1)
        simp [e, hu0 x hx]
  have hAu0 : ∀ x ∉ W, A u x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h =>
    hx (huW (hA.tsupport_apply_subset hu h))
  have hball1 : ∀ z ∈ Metric.ball z₀ (R / 16),
      c z = 1 ∧ σ z = φ.symm z ∧ φ.symm z ∈ W ∧ φ (φ.symm z) = z := fun z hz => by
    have hzT : z ∈ φ.target := hball (Metric.ball_subset_ball (by linarith) hz)
    exact ⟨c.one_of_mem_closedBall (by rw [hci]; exact Metric.ball_subset_closedBall hz),
      congrArg φ.symm (hqid z (by linarith [Metric.mem_ball.1 hz])),
      ⟨φ.map_target hzT, by simpa [φ.right_inv hzT] using hz⟩, φ.right_inv hzT⟩
  have hout : ∀ z ∉ Metric.ball z₀ (R / 16), ∀ w : M → Fin N → ℝ,
      (∀ x ∉ W, w x = 0) → c z • w (σ z) = 0 := fun z hz w hw => by
    by_cases h : c z = 0
    · simp [h]
    · obtain ⟨e, hzT⟩ := hcσ z h
      rw [hw _ fun hm => hz (by simpa [e, φ.right_inv hzT] using hm.2), smul_zero]
  have h := hpair (Q u) (Q v) (hQ u hu) (hQc u) (hQ v hv) (hQc v)
  simp only [hlift] at h
  have hLB := hL _ (hB'.contMDiff_apply _ (hQ v hv))
  rw [key (fun x => ∑ a, A u x a * v x a) (fun z => ∑ a, Q (A u) z a * Q v z a)
      (continuous_finsetSum _ fun a _ => ((continuous_apply a).comp
        (hA.contMDiff_apply u hu).continuous).mul ((continuous_apply a).comp hv.continuous))
      (fun x hx => by simp [hAu0 x hx])
      (fun z hz => by simp [Q, (hball1 z hz).1, (hball1 z hz).2.1])
      (fun z hz => by simp [Q, congrFun (hout z hz (A u) hAu0)]),
    key (fun x => ∑ a, u x a * L (B' (Q v)) x a) (fun z => ∑ a, Q u z a * B' (Q v) z a)
      (continuous_finsetSum _ fun a _ => ((continuous_apply a).comp hu.continuous).mul
        ((continuous_apply a).comp hLB.continuous))
      (fun x hx => by simp [hu0 x hx])
      (fun z hz => by
        obtain ⟨h1, h2, h3, h4⟩ := hball1 z hz
        simp [Q, L, h1, h2, (hW _ h3).1, h4])
      fun z hz => by simp [Q, congrFun (hout z hz u hu0)]]
  exact h

/-- A smooth map has a smooth image under the transpose. -/
theorem IsDiffOpOfOrder.exists_forall_integral_eq (hμ : IsSmoothPositiveDensity n μ)
    (hA : IsDiffOpOfOrder (𝓡 n) r A) {v : M → Fin N → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v) :
    ∃ w : M → Fin N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ w ∧
      ∀ u : M → Fin N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u → HasCompactSupport u →
        ∫ x, ∑ a, A u x a * v x a ∂μ = ∫ x, ∑ a, u x a * w x a ∂μ := by
  have := hμ.isLocallyFiniteMeasure
  choose W hW hxW w hw hpair using fun x => hA.exists_local_transpose hμ hv x
  have hagree : ∀ x y, y ∈ W x → w y y = w x y := fun x y hy =>
    eqOn_of_forall_integral_eq hμ ((hW y).inter (hW x)) (hw y) (hw x)
      (fun u hu huc hsub => by
        rw [← hpair y u hu huc (hsub.trans inter_subset_left),
          hpair x u hu huc (hsub.trans inter_subset_right)]) ⟨hxW y, hy⟩
  have hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ fun y => w y y := fun x =>
    (hw x).contMDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hW x).mem_nhds (hxW x)) fun y hy => hagree x y hy)
  refine ⟨fun y => w y y, hg, fun u hu huc => ?_⟩
  choose χ hχ _ hχW hχ1 using fun p =>
    exists_bump_eq_one (n := n) (hW p) (finite_singleton p) (singleton_subset_iff.2 (hxW p))
  obtain ⟨t, ψ, -, hψ, O, -, hKO, hsum⟩ :=
    exists_cutoffs huc χ (fun p _ => hχ p) fun p _ => hχ1 p p rfl
  have hψu : ∀ p ∈ t, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ (ψ p • u) := fun p hp =>
    (hψ p hp).1.smul hu
  have e : u = ∑ p ∈ t, ψ p • u := by
    funext x
    by_cases hx : x ∈ tsupport u
    · simp [Finset.sum_apply, ← Finset.sum_smul, hsum x (hKO hx)]
    · simp [Finset.sum_apply, image_eq_zero_of_notMem_tsupport hx]
  have e1 : ∀ x, ∑ a, A u x a * v x a = ∑ p ∈ t, ∑ a, A (ψ p • u) x a * v x a := fun x => by
    conv_lhs => rw [e, hA.map_sum t hψu]
    simp only [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have e2 : ∀ x, ∑ a, u x a * w x x a = ∑ p ∈ t, ∑ a, (ψ p • u) x a * w x x a := fun x => by
    conv_lhs => rw [e]
    simp only [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  simp only [e1, e2]
  rw [integral_finsetSum _ fun p hp => integrable_sum_mul
      (hA.contMDiff_apply _ (hψu p hp)).continuous
      (huc.smul_left.of_isClosed_subset (isClosed_tsupport _)
        (hA.tsupport_apply_subset (hψu p hp))) hv.continuous,
    integral_finsetSum _ fun p hp => integrable_sum_mul (hψu p hp).continuous huc.smul_left
      hg.continuous]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsub : tsupport (ψ p • u) ⊆ W p :=
    (tsupport_smul_subset_left _ _).trans ((hψ p hp).2.1.trans (hχW p))
  rw [hpair p _ (hψu p hp) huc.smul_left hsub]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport (ψ p • u)
  · simp only [hagree p x (hsub hx)]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Transposes exist**, of the order of the operator; the pairing extends to all smooth maps
in the second place. -/
theorem IsDiffOpOfOrder.exists_transpose (hμ : IsSmoothPositiveDensity n μ)
    (hA : IsDiffOpOfOrder (𝓡 n) r A) :
    ∃ B : (M → Fin N → ℝ) → M → Fin N → ℝ, IsDiffOpOfOrder (𝓡 n) r B ∧
      ∀ u v : M → Fin N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u → HasCompactSupport u →
        ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v →
          ∫ x, ∑ a, A u x a * v x a ∂μ = ∫ x, ∑ a, u x a * B v x a ∂μ := by
  choose! B hB hpair using fun (v : M → Fin N → ℝ)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v) => hA.exists_forall_integral_eq hμ hv
  exact ⟨B, isDiffOpOfOrder_of_forall_integral_eq hμ hA hB
    fun u v hu huc hv => hpair v hv u hu huc, fun u v hu huc hv => hpair v hv u hu huc⟩

end BVTheory
