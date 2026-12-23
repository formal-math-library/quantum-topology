/-
Domination on configurations of forms of top degree bounded on tame velocities.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ChartFactors

/-!
# Domination by tame bounds

In centred coordinates on a compact set there is one integrable function which bounds, up to the
constant, the weighted coefficient of every form of top degree that is bounded by a constant on
tame velocities at separated configurations.  As the function does not depend on the form, this
serves both for integrability and for dominated limits.

* `BVBFV.measurableSet_separatedSet`: the separated configurations form a measurable set.
* `BVBFV.exists_configurationIntegrand_bound`: the domination.
-/

open MeasureTheory Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n} {c : Fin k → P.M} {e : Fin m → P.N}
  {s : Set (ConfigurationVector n k m)} {K : Centring P c e s}

/-- The bulk points depend continuously on the coordinates. -/
theorem continuousOn_bulkPoints (K : Centring P c e s) (v : Fin k) :
    ContinuousOn (fun u => bulkPoints P c u v) s :=
  (continuousOn_extChartAt_symm (c v)).comp
    ((continuous_apply v).comp continuous_fst).continuousOn fun u hu => K.bulk_mem u hu v

/-- The boundary points depend continuously on the coordinates. -/
theorem continuousOn_boundaryPoints (K : Centring P c e s) (b : Fin m) :
    ContinuousOn (fun u => boundaryPoints P e u b) s :=
  (continuousOn_extChartAt_symm (e b)).comp
    ((continuous_apply b).comp continuous_snd).continuousOn fun u hu => K.boundary_mem u hu b

/-- The parameters in a measurable set at which continuously varying points are pairwise different
form a measurable set. -/
theorem measurableSet_injective {U X ι : Type*} [TopologicalSpace U] [MeasurableSpace U]
    [OpensMeasurableSpace U] [TopologicalSpace X] [T2Space X] [Countable ι] {t : Set U}
    (ht : MeasurableSet t) (f : U → ι → X) (hf : ∀ i, ContinuousOn (fun u => f u i) t) :
    MeasurableSet {u | u ∈ t ∧ Function.Injective (f u)} := by
  have h : {u | u ∈ t ∧ Function.Injective (f u)} =
      t \ ⋃ (p : ι × ι) (_ : p.1 ≠ p.2), t ∩ (fun u => (f u p.1, f u p.2)) ⁻¹' diagonal X := by
    ext u
    constructor
    · rintro ⟨hu, hinj⟩
      refine ⟨hu, fun h' => ?_⟩
      obtain ⟨p, hp, -, hpe⟩ := mem_iUnion₂.1 h'
      exact hp (hinj hpe)
    · rintro ⟨hu, hnot⟩
      refine ⟨hu, fun i j hij => by_contra fun hne => hnot ?_⟩
      exact mem_iUnion₂.2 ⟨(i, j), hne, hu, hij⟩
  rw [h]
  refine ht.diff (MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => ?_)
  obtain ⟨C, hC, hCeq⟩ := continuousOn_iff_isClosed.1 ((hf p.1).prodMk (hf p.2)) (diagonal X)
    isClosed_diagonal
  rw [inter_comm, hCeq]
  exact hC.measurableSet.inter ht

/-- The separated set of a centring on a compact set is measurable. -/
theorem measurableSet_separatedSet (hs : IsCompact s) (K : Centring P c e s) :
    MeasurableSet (separatedSet K) := by
  have h : separatedSet K = {u | u ∈ s ∧ Function.Injective (bulkPoints P c u)} ∩
      {u | u ∈ s ∧ Function.Injective (boundaryPoints P e u)} ∩
      (⋂ v : Fin k, {u : ConfigurationVector n k m | u.1 v 0 = 0}ᶜ) := by
    ext u
    exact ⟨fun h => ⟨⟨⟨h.1, h.2.1⟩, h.1, h.2.2.1⟩, mem_iInter.2 h.2.2.2⟩,
      fun h => ⟨h.1.1.1, h.1.1.2, h.1.2.2, fun v => mem_iInter.1 h.2 v⟩⟩
  rw [h]
  exact ((measurableSet_injective hs.measurableSet _ (continuousOn_bulkPoints K)).inter
    (measurableSet_injective hs.measurableSet _ (continuousOn_boundaryPoints K))).inter
    (MeasurableSet.iInter fun v => (isClosed_eq ((PiLp.continuous_apply 2 _ 0).comp
      ((continuous_apply v).comp continuous_fst)) continuous_const).measurableSet.compl)

/-- The sign of a frame is one in absolute value. -/
theorem abs_frameSign {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]
    (o : _root_.Orientation ℝ V ι) (v : ι → V) : |Manifold.frameSign o v| = 1 := by
  unfold Manifold.frameSign
  split <;> simp

/-- The weighted sign of the configuration frames is continuous. -/
theorem continuousOn_weightSign (K : Centring P c e s) :
    ContinuousOn (fun u =>
      ((∏ v, (Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c v) (bulkPoints P c u v)) *
        ∏ b, (Manifold.chartPartition (𝓡 n) P.N).1 (e b) (boundaryPoints P e u b)) *
      configurationSign P.orientation P.boundaryOrientation c (bulkPoints P c u) e
        (boundaryPoints P e u)) s := by
  refine ((continuousOn_finsetProd _ fun v _ => ?_).mul
    (continuousOn_finsetProd _ fun b _ => ?_)).mul
      ((continuousOn_finsetProd _ fun v _ => ?_).mul (continuousOn_finsetProd _ fun b _ => ?_))
  · exact ((Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c v)).contMDiff.continuous.comp_continuousOn
      (continuousOn_bulkPoints K v)
  · exact ((Manifold.chartPartition (𝓡 n) P.N).1 (e b)).contMDiff.continuous.comp_continuousOn
      (continuousOn_boundaryPoints K b)
  · have h := (continuousOn_frameSign_tangentCoordChange (𝓡∂ (n + 1)) P.orientation (c v)
      ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm))).comp (continuousOn_bulkPoints K v)
      fun u hu => (extChartAt (𝓡∂ (n + 1)) (c v)).map_target (K.bulk_mem u hu v)
    simpa [Function.comp_def] using h
  · have h := (continuousOn_frameSign_tangentCoordChange (𝓡 n) P.boundaryOrientation (e b)
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm))).comp (continuousOn_boundaryPoints K b)
      fun u hu => (extChartAt (𝓡 n) (e b)).map_target (K.boundary_mem u hu b)
    simpa [Function.comp_def] using h

/-- The weighted sign is at most one in absolute value. -/
theorem abs_weightSign_le (x : Fin k → P.M) (y : Fin m → P.N) :
    |((∏ v, (Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c v) (x v)) *
        ∏ b, (Manifold.chartPartition (𝓡 n) P.N).1 (e b) (y b)) *
      configurationSign P.orientation P.boundaryOrientation c x e y| ≤ 1 := by
  have hsgn : |configurationSign P.orientation P.boundaryOrientation c x e y| = 1 := by
    refine (abs_mul _ _).trans ?_
    have h1 : |∏ v, Manifold.frameSign (P.orientation.toFun (x v)) fun a =>
        (tangentCoordChange (𝓡∂ (n + 1)) (c v) (x v) (x v)
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1) :
            TangentSpace (𝓡∂ (n + 1)) (x v))| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one fun v _ => abs_frameSign _ _
    have h2 : |∏ v, Manifold.frameSign (P.boundaryOrientation.toFun (y v)) fun a =>
        (tangentCoordChange (𝓡 n) (e v) (y v) (y v)
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1) :
            TangentSpace (𝓡 n) (y v))| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one fun v _ => abs_frameSign _ _
    exact (congrArg₂ (· * ·) h1 h2).trans (one_mul 1)
  rw [abs_mul, hsgn, mul_one]
  rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
  refine mul_le_one₀ ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) ?_ <;>
    refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => ?_ <;>
    rw [abs_of_nonneg (SmoothPartitionOfUnity.nonneg _ _ _)] <;>
    exact SmoothPartitionOfUnity.le_one _ _ _

/-- There are a constant and an integrable function `g` such that the weighted coefficient of a
form of top degree, given by an alternating map in centred coordinates, is at most `g` times any
bound of this map on the tame velocities with that constant. -/
theorem exists_configurationIntegrand_bound (hs : IsCompact s) (K : Centring P c e s) :
    ∃ (C : ℝ) (g : ConfigurationVector n k m → ℝ), IntegrableOn g (separatedSet K) ∧
      ∀ (F : (Fin k → P.M) → (Fin m → P.N) →
          (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ)
        (u : ConfigurationVector n k m), u ∈ separatedSet K →
      ∀ (ς : ℂ) (Ω : ConfigurationVector n k m [⋀^Fin (k * (n + 1) + m * n)]→ₗ[ℝ] ℝ) (R : ℝ),
        F (bulkPoints P c u) (boundaryPoints P e u)
            (configurationFrame c (bulkPoints P c u) e (boundaryPoints P e u)) =
          ς * (Ω (⇑(K.deriv u) ∘ ⇑(configurationBasis n k m)) : ℂ) →
        (∀ x, (∀ i, IsConfigurationTame K C u (x i)) → |Ω x| ≤ R) →
        ‖configurationIntegrand P.orientation P.boundaryOrientation F c e u‖ ≤
          ‖ς‖ * (R * g u) := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  have hmeas := measurableSet_separatedSet hs K
  obtain ⟨C, g, hg, hbound⟩ := exists_configurationBound (n := n) K.centre
  let Ψ := centredMap P c e K.centre
  have hsub : separatedSet K ⊆ s := fun u hu => hu.1
  refine ⟨C, fun u => |(K.deriv u).det| * g (Ψ u), ?_, fun F u hu ς Ω R hF hΩ => ?_⟩
  · have himg : IntegrableOn g (Ψ '' separatedSet K) :=
      hg _ ((hs.image_of_continuousOn K.continuousOn).isBounded.subset (image_mono hsub))
    have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hmeas
      (fun u hu => (K.hasFDerivWithinAt u hu.1).mono hsub) (K.injOn.mono hsub) g).1 himg
    simpa only [smul_eq_mul] using h
  have h1 := hbound (Ψ u) (isSeparated_centredMap hu) Ω R hΩ
  have h2 : Ω (⇑(K.deriv u) ∘ ⇑(configurationBasis n k m)) =
      LinearMap.det (K.deriv u : ConfigurationVector n k m →ₗ[ℝ] _) *
        Ω (configurationBasis n k m) := by
    exact (Manifold.alternatingMap_apply_comp_basis (configurationBasis n k m) Ω
      (K.deriv u : ConfigurationVector n k m →ₗ[ℝ] _)).trans (smul_eq_mul _ _)
  have h3 : |Ω (⇑(K.deriv u) ∘ ⇑(configurationBasis n k m))| ≤
      R * (|(K.deriv u).det| * g (Ψ u)) := by
    rw [h2, abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  unfold configurationIntegrand
  change ‖((_ : ℝ) : ℂ) * F (bulkPoints P c u) (boundaryPoints P e u)
    (configurationFrame c (bulkPoints P c u) e (boundaryPoints P e u))‖ ≤ _
  rw [hF, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (by positivity) (abs_weightSign_le _ _)).trans ?_
  exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)

end BVBFV
