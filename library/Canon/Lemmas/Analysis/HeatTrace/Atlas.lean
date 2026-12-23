/-
The index from approximate heat kernels given in finitely many charts.
-/
import Canon.Lemmas.Analysis.HeatTrace.Limit
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Heat kernels in finitely many charts

Finitely many compact sets `K j` of a measured space with nonnegative weights `w j`, for instance
the supports of a partition of unity read in charts, form one finite measure space.  Approximate
heat solutions issued from their points give the index as a sum of weighted integrals over them.
-/

open Filter Finset MeasureTheory Set
open scoped Topology InnerProductSpace

noncomputable section

namespace HeatTrace

variable {J E : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [IsFiniteMeasureOnCompacts μ]

/-- The weighted sum of the measure over the sets `K j`. -/
def atlasMeasure (μ : Measure E) (K : J → Set E) (w : J → E → ℝ) : Measure (J × E) :=
  ∑ j, Measure.map (Prod.mk j) ((μ.restrict (K j)).withDensity fun y => ENNReal.ofReal (w j y))

omit [TopologicalSpace E] [T2Space E] [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- A function continuous on each set is measurable for the weighted sum. -/
theorem aestronglyMeasurable_atlasMeasure {G : Type*} [TopologicalSpace G]
    [TopologicalSpace.PseudoMetrizableSpace G] {K : J → Set E} {w : J → E → ℝ} {f : J → E → G}
    (hf : ∀ j, AEStronglyMeasurable (f j) (μ.restrict (K j))) :
    AEStronglyMeasurable (fun q : J × E => f q.1 q.2) (atlasMeasure μ K w) := by
  rw [atlasMeasure, ← Measure.sum_fintype]
  refine AEStronglyMeasurable.sum_measure fun j => ?_
  rw [(measurableEmbedding_prodMk_left j).aestronglyMeasurable_map_iff]
  exact (hf j).mono_ac (withDensity_absolutelyContinuous _ _)

variable {K : J → Set E} {w : J → E → ℝ} (hK : ∀ j, IsCompact (K j))
  (hw : ∀ j, ContinuousOn (w j) (K j)) (hw0 : ∀ j, ∀ y ∈ K j, 0 ≤ w j y)
include hK hw

omit [MeasurableSingletonClass J] in
/-- The weighted sum is finite. -/
theorem isFiniteMeasure_atlasMeasure : IsFiniteMeasure (atlasMeasure μ K w) := by
  have h : ∀ j, IsFiniteMeasure (Measure.map (Prod.mk j)
      ((μ.restrict (K j)).withDensity fun y => ENNReal.ofReal (w j y))) := fun j => by
    have := isFiniteMeasure_withDensity_ofReal ((hw j).integrableOn_compact (μ := μ) (hK j)).2
    infer_instance
  rw [atlasMeasure]
  refine ⟨?_⟩
  rw [Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.2 fun j _ => (h j).measure_univ_lt_top

include hw0

omit [IsFiniteMeasureOnCompacts μ] in
/-- An integral for the weighted sum. -/
theorem integral_atlasMeasure {f : J → E → ℝ}
    (hf : Integrable (fun q : J × E => f q.1 q.2) (atlasMeasure μ K w)) :
    ∫ q, f q.1 q.2 ∂atlasMeasure μ K w = ∑ j, ∫ y in K j, w j y * f j y ∂μ := by
  rw [atlasMeasure] at hf ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.1 hf)]
  refine sum_congr rfl fun j _ => ?_
  rw [(measurableEmbedding_prodMk_left j).integral_map]
  have hm : AEMeasurable (w j) (μ.restrict (K j)) :=
    ((hw j).aestronglyMeasurable (hK j).measurableSet).aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (hK j).measurableSet fun y hy => ?_
  simp [ENNReal.toReal_ofReal (hw0 j y hy)]

variable {ι ι' n n' V W : Type*} [Fintype n] [Fintype n']
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit hw0 in
/-- Approximate solutions from the points of the sets, continued by zero, form an approximate
kernel for the weighted sum. -/
theorem isApproxKernel_atlas (hw0 : ∀ j, ∀ y ∈ K j, 0 ≤ w j y) {φ : ι → V} {eig : ι → ℝ}
    (hφ : Orthonormal ℂ φ) (hpar : ∀ v, HasSum (fun i => ‖⟪φ i, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2))
    (heig : ∀ i, 0 ≤ eig i) {c : ι → J → E → n → ℂ}
    (hc : ∀ i j k, ContinuousOn (fun y => c i j y k) (K j))
    (hnorm : ∀ i, ∑ j, ∫ y in K j, w j y * ∑ k, ‖c i j y k‖ ^ 2 ∂μ = 1)
    {u r : J → E → n → ℝ → V} {T : ℝ} (hT : 0 < T) {M R : ℝ → ℝ}
    (happ : ∀ j, ∀ y ∈ K j, ∀ k, ∀ t ∈ Ioc 0 T,
      IsApproxSolution φ eig (u j y k) (r j y k) (fun i => c i j y k) t (R t))
    (hM : ∀ j, ∀ y ∈ K j, ∀ k, ∀ t ∈ Ioc 0 T, ‖u j y k t‖ ≤ M t)
    (hM0 : ∀ t ∈ Ioc 0 T, 0 ≤ M t) (hR0 : ∀ t ∈ Ioc 0 T, 0 ≤ R t) :
    IsApproxKernel (atlasMeasure μ K w) φ eig
      (fun i q => (K q.1).indicator (fun y => c i q.1 y) q.2)
      (fun q => (K q.1).indicator (fun y => u q.1 y) q.2)
      (fun q => (K q.1).indicator (fun y => r q.1 y) q.2) T M R where
  parseval := hpar
  eig_nonneg := heig
  measurable i k := by
    refine aestronglyMeasurable_atlasMeasure
      (f := fun j y => (K j).indicator (fun y => c i j y) y k) fun j => ?_
    refine ((hc i j k).aestronglyMeasurable (hK j).measurableSet).congr ?_
    filter_upwards [ae_restrict_mem (hK j).measurableSet] with y hy
    simp [hy]
  integral_eq_one i := by
    have := isFiniteMeasure_atlasMeasure (μ := μ) hK hw
    have hB : ∀ j, ∃ B, ∀ y ∈ K j, ‖∑ k, ‖c i j y k‖ ^ 2‖ ≤ B := fun j =>
      (hK j).exists_bound_of_continuousOn (continuousOn_finsetSum _ fun k _ => (hc i j k).norm.pow 2)
    choose B hB using hB
    have hf : Integrable (fun q : J × E => ∑ k, ‖(K q.1).indicator (fun y => c i q.1 y) q.2 k‖ ^ 2)
        (atlasMeasure μ K w) := by
      refine Integrable.mono' (integrable_const (∑ j, |B j|))
        (aestronglyMeasurable_atlasMeasure
          (f := fun j y => ∑ k, ‖(K j).indicator (fun y => c i j y) y k‖ ^ 2) fun j => ?_)
        (Eventually.of_forall fun q => ?_)
      · have hcs : ContinuousOn (fun y => ∑ k, ‖c i j y k‖ ^ 2) (K j) :=
          continuousOn_finsetSum _ fun k _ => (hc i j k).norm.pow 2
        refine (hcs.aestronglyMeasurable (hK j).measurableSet).congr ?_
        filter_upwards [ae_restrict_mem (hK j).measurableSet] with y hy
        simp [hy]
      · by_cases hy : q.2 ∈ K q.1
        · rw [Set.indicator_of_mem hy]
          exact ((hB _ _ hy).trans (le_abs_self _)).trans
            (single_le_sum (fun j _ => abs_nonneg (B j)) (mem_univ q.1))
        · simp [hy, sum_nonneg]
    rw [integral_atlasMeasure hK hw hw0
      (f := fun j y => ∑ k, ‖(K j).indicator (fun y => c i j y) y k‖ ^ 2) hf, ← hnorm i]
    refine sum_congr rfl fun j _ => setIntegral_congr_fun (hK j).measurableSet fun y hy => ?_
    simp [hy]
  pos := hT
  approx q k t ht := by
    by_cases hy : q.2 ∈ K q.1
    · simpa [hy] using happ _ _ hy k t ht
    · exact
        { orthonormal := hφ
          eig_nonneg := heig
          hasDerivAt := fun i s _ => by simpa [hy] using hasDerivAt_const s (0 : ℂ)
          norm_le := fun s hs => by simpa [hy] using hR0 t ht
          tendsto := fun i => by simp [hy] }
  norm_le q k t ht := by
    by_cases hy : q.2 ∈ K q.1
    · simpa [hy] using hM _ _ hy k t ht
    · simpa [hy] using hM0 t ht

/-- **The index in finitely many charts.**  Approximate heat solutions from the points of the
weighted compact sets, with diagonal difference bounded and tending to `δ`, give the difference
of the dimensions of the kernels as the sum of the weighted integrals of `δ`. -/
theorem finrank_ker_sub_eq_sum_integral {D : V →ₗ[ℂ] W} {D' : W →ₗ[ℂ] V}
    (hadj : ∀ v w, ⟪D v, w⟫_ℂ = ⟪v, D' w⟫_ℂ)
    {φ : ι → V} {eig : ι → ℝ} (hφ : Orthonormal ℂ φ)
    (hφe : ∀ i, D' (D (φ i)) = (eig i : ℂ) • φ i)
    (hpar : ∀ v, HasSum (fun i => ‖⟪φ i, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2)) (heig : ∀ i, 0 ≤ eig i)
    {ψ : ι' → W} {eig' : ι' → ℝ} (hψ : Orthonormal ℂ ψ)
    (hψe : ∀ i, D (D' (ψ i)) = (eig' i : ℂ) • ψ i)
    (hpar' : ∀ v, HasSum (fun i => ‖⟪ψ i, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2)) (heig' : ∀ i, 0 ≤ eig' i)
    {c : ι → J → E → n → ℂ} (hc : ∀ i j k, ContinuousOn (fun y => c i j y k) (K j))
    (hnorm : ∀ i, ∑ j, ∫ y in K j, w j y * ∑ k, ‖c i j y k‖ ^ 2 ∂μ = 1)
    {c' : ι' → J → E → n' → ℂ} (hc' : ∀ i j k, ContinuousOn (fun y => c' i j y k) (K j))
    (hnorm' : ∀ i, ∑ j, ∫ y in K j, w j y * ∑ k, ‖c' i j y k‖ ^ 2 ∂μ = 1)
    {u r : J → E → n → ℝ → V} {u' r' : J → E → n' → ℝ → W} {T : ℝ} (hT : 0 < T)
    {M R : ℝ → ℝ}
    (happ : ∀ j, ∀ y ∈ K j, ∀ k, ∀ t ∈ Ioc 0 T,
      IsApproxSolution φ eig (u j y k) (r j y k) (fun i => c i j y k) t (R t))
    (happ' : ∀ j, ∀ y ∈ K j, ∀ k, ∀ t ∈ Ioc 0 T,
      IsApproxSolution ψ eig' (u' j y k) (r' j y k) (fun i => c' i j y k) t (R t))
    (hM : ∀ j, ∀ y ∈ K j, ∀ k, ∀ t ∈ Ioc 0 T, ‖u j y k t‖ ≤ M t)
    (hM' : ∀ j, ∀ y ∈ K j, ∀ k, ∀ t ∈ Ioc 0 T, ‖u' j y k t‖ ≤ M t)
    (hM0 : ∀ t ∈ Ioc 0 T, 0 ≤ M t) (hR0 : ∀ t ∈ Ioc 0 T, 0 ≤ R t)
    (hMR : Tendsto (fun t => M t * (t * R t)) (𝓝[>] 0) (𝓝 0))
    (hR : Tendsto (fun t => t * R t) (𝓝[>] 0) (𝓝 0)) {δ : J → E → ℝ} {B : ℝ}
    (hB : ∀ᶠ t in 𝓝[>] 0, ∀ j, ∀ y ∈ K j,
      |(∑ k, ‖u j y k t‖ ^ 2) - ∑ k, ‖u' j y k t‖ ^ 2| ≤ B)
    (hδ : ∀ j, ∀ y ∈ K j, Tendsto (fun t => (∑ k, ‖u j y k t‖ ^ 2) - ∑ k, ‖u' j y k t‖ ^ 2)
      (𝓝[>] 0) (𝓝 (δ j y))) :
    Module.Finite ℂ (LinearMap.ker D) ∧ Module.Finite ℂ (LinearMap.ker D') ∧
      (Module.finrank ℂ (LinearMap.ker D) : ℝ) - Module.finrank ℂ (LinearMap.ker D') =
        ∑ j, ∫ y in K j, w j y * δ j y ∂μ := by
  have hfin := isFiniteMeasure_atlasMeasure (μ := μ) hK hw
  have h := isApproxKernel_atlas hK hw hw0 hφ hpar heig hc hnorm hT happ hM hM0 hR0
  have h' := isApproxKernel_atlas hK hw hw0 hψ hpar' heig' hc' hnorm' hT happ' hM' hM0 hR0
  have hB' : ∀ᶠ t in 𝓝[>] 0, ∀ q : J × E,
      |(∑ k, ‖(K q.1).indicator (fun y => u q.1 y) q.2 k t‖ ^ 2)
        - ∑ k, ‖(K q.1).indicator (fun y => u' q.1 y) q.2 k t‖ ^ 2| ≤ max B 0 := by
    filter_upwards [hB] with t ht q
    by_cases hy : q.2 ∈ K q.1
    · simpa [hy] using Or.inl (ht _ _ hy)
    · simp [hy]
  have hδ' : ∀ q : J × E, Tendsto (fun t => (∑ k, ‖(K q.1).indicator (fun y => u q.1 y) q.2 k t‖ ^ 2)
        - ∑ k, ‖(K q.1).indicator (fun y => u' q.1 y) q.2 k t‖ ^ 2)
      (𝓝[>] 0) (𝓝 ((K q.1).indicator (δ q.1) q.2)) := fun q => by
    by_cases hy : q.2 ∈ K q.1
    · simpa [hy] using hδ _ _ hy
    · simp [hy]
  obtain ⟨h1, h2, h3⟩ :=
    finrank_ker_sub_eq_integral hadj hφ hφe hψ hψe h h' hMR hR hMR hR hB' hδ'
  refine ⟨h1, h2, h3.trans ?_⟩
  have hbound : ∀ q : J × E, ‖(K q.1).indicator (δ q.1) q.2‖ ≤ max B 0 := fun q =>
    le_of_tendsto (hδ' q).norm (hB'.mono fun t ht => (Real.norm_eq_abs _).trans_le (ht q))
  have hmeas : AEStronglyMeasurable (fun q : J × E => (K q.1).indicator (δ q.1) q.2)
      (atlasMeasure μ K w) := by
    set S : ℝ → (J × E) → ℝ := fun t q =>
      (∑' i, Real.exp (-(2 * t * eig i)) *
          ∑ k, ‖(K q.1).indicator (fun y => c i q.1 y) q.2 k‖ ^ 2)
        - ∑' i, Real.exp (-(2 * t * eig' i)) *
          ∑ k, ‖(K q.1).indicator (fun y => c' i q.1 y) q.2 k‖ ^ 2
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc 0 T := Ioc_mem_nhdsGT hT
    obtain ⟨s, hs⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.eventually hev)
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun l => S (s (l + N)))
      (fun l => ((h.integrable_and_integral_eq (hN _ (by omega))).1.sub
        (h'.integrable_and_integral_eq (hN _ (by omega))).1).aestronglyMeasurable)
      (Eventually.of_forall fun q => ?_)
    have hlim : Tendsto (fun t => S t q) (𝓝[>] 0) (𝓝 ((K q.1).indicator (δ q.1) q.2)) := by
      refine tendsto_of_tendsto_of_dist (hδ' q) ?_
      have herr : Tendsto (fun t => (Fintype.card n : ℝ) * (2 * M t * (t * R t) + (t * R t) ^ 2)
          + (Fintype.card n' : ℝ) * (2 * M t * (t * R t) + (t * R t) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_error (Fintype.card n : ℝ) hMR hR).add
          (tendsto_error (Fintype.card n' : ℝ) hMR hR)
      refine squeeze_zero' (g := fun t => (Fintype.card n : ℝ) * (2 * M t * (t * R t) + (t * R t) ^ 2)
        + (Fintype.card n' : ℝ) * (2 * M t * (t * R t) + (t * R t) ^ 2))
        (Eventually.of_forall fun _ => dist_nonneg) ?_ herr
      filter_upwards [hev] with t ht
      obtain ⟨-, e1⟩ := h.summable_and_abs_sub_le q ht
      obtain ⟨-, e2⟩ := h'.summable_and_abs_sub_le q ht
      rw [abs_le] at e1 e2
      rw [dist_comm, Real.dist_eq, abs_le]
      constructor <;> simp only [S] <;> linarith [e1.1, e1.2, e2.1, e2.2]
    exact hlim.comp (hs.comp (tendsto_add_atTop_nat N))
  rw [integral_atlasMeasure hK hw hw0 (f := fun j y => (K j).indicator (δ j) y)
    (Integrable.mono' (integrable_const (max B 0)) hmeas (Eventually.of_forall hbound))]
  exact sum_congr rfl fun j _ => setIntegral_congr_fun (hK j).measurableSet fun y hy => by simp [hy]

end HeatTrace
