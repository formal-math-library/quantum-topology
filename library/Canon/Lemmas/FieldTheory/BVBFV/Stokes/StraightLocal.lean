/-
Integrability over configurations from straight coordinates near each configuration.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.TameFactors
import Mathlib.Topology.PartitionOfUnity

/-!
# Integrability from straight coordinates

A form on configurations is absolutely integrable when near every configuration, of distinct
points or not, it is in straight coordinates an integrable multiple of the determinant at the
configurations of distinct points off the boundary.  It then is alternating at all of these.

* `BVBFV.isConfigurationIntegrable_of_straight`: the criterion.
* `BVBFV.configurationIntegral_eq_straight_density`: the integral of such a form living in one
  product of charts.
-/

open Function MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n}

/-- The base of straight coordinates has distinct points off the boundary when the configuration
has. -/
theorem straightBase_mem_straightInterior {x : Fin k → P.M} {y : Fin m → P.N}
    (hx : Injective x) (hy : Injective y) (hxi : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) :
    straightBase P x y ∈ straightInterior P x y := by
  refine ⟨⟨straightBase_mem_region P x y, fun b => ?_, ?_, ?_⟩, fun v => ?_⟩
  · rw [straightBoundary_straightBase]
    exact mem_extChartAt_source _
  · rwa [straightBulk_straightBase]
  · rwa [straightBoundary_straightBase]
  · refine lt_of_le_of_ne (configurationPosition_nonneg (straightBase_mem_region P x y) (Sum.inl v))
      fun h0 => ?_
    refine ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hxi v)
      ((Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
        (x := x v) (by simp)).2 h0.symm)

/-- The differential of straight coordinates is invertible at their base. -/
theorem straightTangent_straightBase_injective (x : Fin k → P.M) (y : Fin m → P.N) :
    Injective (straightTangent P x y (straightBase P x y)) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw =>
    Prod.ext (funext fun i => ?_) (funext fun b => ?_)
  · have h := congrFun (congrArg Prod.fst hw) i
    simp only [straightTangent, straightBulk_straightBase] at h
    exact (tangentCoordChange_self (I := 𝓡∂ (n + 1)) (v := w.1 i)
      (mem_extChartAt_source (x i))).symm.trans h
  · have h := congrFun (congrArg Prod.snd hw) b
    have hdet := det_mfderiv_boundaryParam_ne_zero (P := P) (y := y b)
      ((straightBase_mem_region P x y).2 b)
    exact (injective_iff_map_eq_zero _).1
      (LinearEquiv.ofIsUnitDet (v := EuclideanSpace.basisFun (Fin n) ℝ |>.toBasis)
        (v' := EuclideanSpace.basisFun (Fin n) ℝ |>.toBasis)
        (by rwa [LinearMap.det_toMatrix, isUnit_iff_ne_zero])).injective _ h

/-- Straight coordinates of configurations are continuous and lie in the half spaces near their
base. -/
private theorem eventually_straightCoordinates (x₀ : Fin k → P.M) (y₀ : Fin m → P.N)
    {O : Set (ConfigurationVector n k m)} (hO : IsOpen O) (hbase : straightBase P x₀ y₀ ∈ O) :
    ∀ᶠ z : (Fin k → P.M) × (Fin m → P.N) in 𝓝 (x₀, y₀),
      (IsInCharts (n := n) x₀ y₀ z.1 z.2 ∧
        ∀ b, P.incl (z.2 b) ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl (y₀ b))).source) ∧
      ((fun i => extChartAt (𝓡∂ (n + 1)) (x₀ i) (z.1 i)),
        fun b => boundaryCoord P (y₀ b) (z.2 b)) ∈ O := by
  have h1 : ∀ i, ∀ᶠ z : (Fin k → P.M) × (Fin m → P.N) in 𝓝 (x₀, y₀),
      z.1 i ∈ (extChartAt (𝓡∂ (n + 1)) (x₀ i)).source := fun i =>
    (((continuous_apply i).comp continuous_fst).tendsto (x₀, y₀)).eventually
      ((isOpen_extChartAt_source (x₀ i)).mem_nhds (mem_extChartAt_source _))
  have h2 : ∀ b, ∀ᶠ z : (Fin k → P.M) × (Fin m → P.N) in 𝓝 (x₀, y₀),
      z.2 b ∈ (extChartAt (𝓡 n) (y₀ b)).source := fun b =>
    (((continuous_apply b).comp continuous_snd).tendsto (x₀, y₀)).eventually
      ((isOpen_extChartAt_source (y₀ b)).mem_nhds (mem_extChartAt_source _))
  have h3 : ∀ b, ∀ᶠ z : (Fin k → P.M) × (Fin m → P.N) in 𝓝 (x₀, y₀),
      P.incl (z.2 b) ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl (y₀ b))).source := fun b =>
    ((P.smooth_incl.continuous.comp ((continuous_apply b).comp continuous_snd)).tendsto
      (x₀, y₀)).eventually
        ((isOpen_extChartAt_source (P.incl (y₀ b))).mem_nhds (mem_extChartAt_source _))
  have hc : ContinuousAt (fun z : (Fin k → P.M) × (Fin m → P.N) =>
      (((fun i => extChartAt (𝓡∂ (n + 1)) (x₀ i) (z.1 i)),
        fun b => boundaryCoord P (y₀ b) (z.2 b)) : ConfigurationVector n k m)) (x₀, y₀) := by
    refine (continuousAt_pi.2 fun i => ?_).prodMk (continuousAt_pi.2 fun b => ?_)
    · exact (continuousAt_extChartAt (x₀ i)).comp_of_eq
        ((continuous_apply i).comp continuous_fst).continuousAt rfl
    · exact (contMDiffAt_boundaryCoord (P := P) (y₀ := y₀ b)
        (mem_extChartAt_source _)).continuousAt.comp_of_eq
          ((continuous_apply b).comp continuous_snd).continuousAt rfl
  filter_upwards [eventually_all.2 h1, eventually_all.2 h2, eventually_all.2 h3,
    hc.preimage_mem_nhds (hO.mem_nhds hbase)] with z a b c d
  exact ⟨⟨⟨a, b⟩, c⟩, d⟩

/-- **Integrability from straight coordinates near every configuration.** -/
theorem isConfigurationIntegrable_of_straight
    {F : (Fin k → P.M) → (Fin m → P.N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hloc : ∀ (x₀ : Fin k → P.M) (y₀ : Fin m → P.N),
      ∃ (B : Set (ConfigurationVector n k m)) (D : ConfigurationVector n k m → ℂ),
        B ∈ 𝓝[configurationHalfSpace n k m] straightBase P x₀ y₀ ∧
        IntegrableOn D (B ∩ straightInterior P x₀ y₀) ∧
        ∀ v ∈ B ∩ straightInterior P x₀ y₀,
          ∀ w : Fin (k * (n + 1) + m * n) → ConfigurationVector n k m,
          (straightSign P x₀ y₀ v : ℂ) * F (straightBulk P x₀ v) (straightBoundary P y₀ v)
              (straightTangent P x₀ y₀ v ∘ w) =
            D v * ((configurationBasis n k m).det w : ℂ)) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation F := by
  classical
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  let good : (Fin k → P.M) → (Fin m → P.N) → Prop := fun x y =>
    Injective x ∧ Injective y ∧ ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)
  let F' := fun x y w => if good x y then F x y w else 0
  have htop : IsTopForm F' := fun x y => by
    by_cases hg : good x y
    · obtain ⟨B, D, hB, -, hD⟩ := hloc x y
      set v := straightBase P x y
      have hvI : v ∈ straightInterior P x y :=
        straightBase_mem_straightInterior hg.1 hg.2.1 hg.2.2
      have hvB : v ∈ B := mem_of_mem_nhdsWithin
        (show v ∈ configurationHalfSpace n k m from fun i => (hvI.2 i).le) hB
      let T := LinearEquiv.ofInjectiveEndo (straightTangent P x y v).toLinearMap
        (straightTangent_straightBase_injective x y)
      refine ⟨((straightSign P x y v : ℂ)⁻¹ * D v) • Complex.ofRealLI.toLinearMap.compAlternatingMap
        ((configurationBasis n k m).det.compLinearMap T.symm.toLinearMap), fun w => ?_⟩
      have hs : (straightSign P x y v : ℂ) ≠ 0 := fun h => by
        have h1 := abs_straightSign (P := P) (x₀ := x) (y₀ := y) v
        rw [Complex.ofReal_eq_zero.1 h, abs_zero] at h1
        exact zero_ne_one h1
      have h := hD v ⟨hvB, hvI⟩ (fun i => T.symm (w i))
      rw [straightBulk_straightBase, straightBoundary_straightBase,
        show (⇑(straightTangent P x y v) ∘ fun i => T.symm (w i)) = w from
          funext fun i => T.apply_symm_apply (w i)] at h
      simp only [F', if_pos hg]
      refine mul_left_cancel₀ hs (h.trans ?_)
      simp [← mul_assoc, mul_inv_cancel₀ hs]
    · exact ⟨0, fun w => by simp [F', hg]⟩
  refine (configurationIntegral_congr (F' := F') fun x y hx hy hi w =>
    (if_pos (⟨hx, hy, hi⟩ : good x y)).symm).1.2 ?_
  -- near every configuration
  have hlocal : ∀ z₀ : (Fin k → P.M) × (Fin m → P.N), ∃ U, IsOpen U ∧ z₀ ∈ U ∧
      ∀ f : (Fin k → P.M) × (Fin m → P.N) → ℝ, Continuous f → (∀ z, |f z| ≤ 1) →
        (∀ z ∉ U, f z = 0) → IsConfigurationIntegrable P.orientation P.boundaryOrientation
          fun x y w => (f (x, y) : ℂ) * F' x y w := by
    rintro ⟨x₀, y₀⟩
    obtain ⟨B, D, hB, hDint, hD⟩ := hloc x₀ y₀
    obtain ⟨O, hO, hbase, hOB⟩ := mem_nhdsWithin.1 hB
    obtain ⟨U, hU, hUo, hU0⟩ :=
      eventually_nhds_iff.1 (eventually_straightCoordinates x₀ y₀ hO hbase)
    refine ⟨U, hUo, hU0, fun f hf hf1 hfU => ?_⟩
    have hfF : IsTopForm fun x y w => (f (x, y) : ℂ) * F' x y w := fun x y => by
      obtain ⟨Ω, hΩ⟩ := htop x y
      exact ⟨(f (x, y) : ℂ) • Ω, fun w => by
        simp only [AlternatingMap.smul_apply, smul_eq_mul, hΩ]⟩
    refine (isConfigurationIntegrable_iff_straight (x₀ := x₀) (y₀ := y₀) hfF
      fun x y h w => ?_).2 ?_
    · rw [hfU _ fun hz => h (hU _ hz).1, Complex.ofReal_zero, zero_mul]
    set A := O ∩ straightInterior P x₀ y₀
    have hA : MeasurableSet A := (hO.inter isOpen_straightInterior).measurableSet
    have hAB : A ⊆ B ∩ straightInterior P x₀ y₀ := fun v hv =>
      ⟨hOB ⟨hv.1, fun i => (hv.2.2 i).le⟩, hv.2⟩
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := A) ?_ measurableSet_straightTarget
      fun v hv => ?_
    · have hfc : ContinuousOn
          (fun v => (f (straightBulk P x₀ v, straightBoundary P y₀ v) : ℂ)) A := by
        refine (Complex.continuous_ofReal.comp hf).comp_continuousOn
          ((continuousOn_pi.2 fun i => ?_).prodMk (continuousOn_pi.2 fun b v hv => ?_))
        · exact (continuousOn_straightPoint (x₀ := x₀) (y₀ := y₀) (Sum.inl i)).mono
            fun v hv => hv.2.1.1
        · exact (ContinuousAt.comp (f := fun v : ConfigurationVector n k m => v.2 b)
            (contMDiffAt_boundaryParam (hv.2.1.1.2 b)).continuousAt
            ((continuous_apply b).comp continuous_snd).continuousAt).continuousWithinAt
      refine (integrableOn_congr_fun (f := fun v =>
        (f (straightBulk P x₀ v, straightBoundary P y₀ v) : ℂ) * D v) (fun v hv => ?_) hA).1 ?_
      · have hg : good (straightBulk P x₀ v) (straightBoundary P y₀ v) :=
          ⟨hv.2.1.2.2.1, hv.2.1.2.2.2, fun i =>
            isInteriorPoint_symm_of_pos (hv.2.1.1.1 i) (hv.2.2 i)⟩
        have h := hD v (hAB hv) (configurationBasis n k m)
        rw [Basis.det_self, Complex.ofReal_one, mul_one] at h
        simp only [straightCoefficient, F', if_pos hg, ← h]
        ring
      · exact Integrable.bdd_mul (c := 1) (hDint.mono_set hAB)
          (hfc.aestronglyMeasurable hA) (Eventually.of_forall fun v => by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact hf1 _)
    · rw [straightCoefficient]
      by_cases hg : good (straightBulk P x₀ v) (straightBoundary P y₀ v)
      · have hvI : v ∈ straightInterior P x₀ y₀ := by
          refine ⟨hv.1, fun i => lt_of_le_of_ne
            (configurationPosition_nonneg hv.1.1 (Sum.inl i)) fun h0 => ?_⟩
          refine ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hg.2.2 i)
            ((extChartAt_apply_zero_eq_zero_iff
              ((extChartAt (𝓡∂ (n + 1)) (x₀ i)).map_target (hv.1.1.1 i))).1 ?_)
          rw [(extChartAt (𝓡∂ (n + 1)) (x₀ i)).right_inv (hv.1.1.1 i)]
          exact h0.symm
        have hzU : (straightBulk P x₀ v, straightBoundary P y₀ v) ∉ U := fun hz => by
          refine hv.2 ⟨?_, hvI⟩
          convert (hU _ hz).2 using 1
          exact Prod.ext (funext fun i => ((extChartAt _ _).right_inv (hv.1.1.1 i)).symm)
            (funext fun b => (boundaryCoord_boundaryParam (hv.1.1.2 b)).symm)
        rw [hfU _ hzU, Complex.ofReal_zero, zero_mul, mul_zero]
      · simp [F', hg]
  choose U hUo hU0 hUint using hlocal
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hUo
    fun z _ => mem_iUnion.2 ⟨z, hU0 z⟩
  set S := ρ.locallyFinite.finite_nonempty_of_compact.toFinset
  have hsum : F' = fun x y w => ∑ z ∈ S, (ρ z (x, y) : ℂ) * F' x y w := by
    funext x y w
    rw [← Finset.sum_mul, ← Complex.ofReal_sum,
      ← finsum_eq_sum_of_support_subset _ (s := S) fun z hz =>
        (Set.Finite.mem_toFinset _).2 ⟨(x, y), hz⟩,
      ρ.sum_eq_one (mem_univ (x, y)), Complex.ofReal_one, one_mul]
  rw [hsum]
  refine (configurationIntegral_finsetSum S _ fun z _ => ?_).1
  exact hUint z (ρ z) (ρ z).continuous
    (fun z' => by rw [abs_of_nonneg (ρ.nonneg _ _)]; exact ρ.le_one _ _)
    fun z' hz' => image_eq_zero_of_notMem_tsupport fun h => hz' (hρ z h)

/-- Coordinates with vanishing height form a null set. -/
theorem ae_straightTarget_eq_straightInterior {x₀ : Fin k → P.M} {y₀ : Fin m → P.N} :
    straightTarget P x₀ y₀ =ᵐ[volume] straightInterior P x₀ y₀ := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (measure_iUnion_null fun v : Fin k => volume_height_eq_zero (n := n) (m := m) v)] with v hv
  exact propext ⟨fun h => ⟨h, fun i => lt_of_le_of_ne
    (configurationPosition_nonneg h.1 (Sum.inl i))
      fun h0 => hv (mem_iUnion.2 ⟨i, h0.symm⟩)⟩, fun h => h.1⟩

/-- **The integral from straight coordinates.** An integrable form which lives in the charts at
one configuration and is a multiple of the determinant at all configurations of distinct points
off the boundary is integrated by its coefficient in straight coordinates off the boundary. -/
theorem configurationIntegral_eq_straight_density
    {F : (Fin k → P.M) → (Fin m → P.N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hint : IsConfigurationIntegrable P.orientation P.boundaryOrientation F)
    {x₀ : Fin k → P.M} {y₀ : Fin m → P.N}
    (hsupp : ∀ x y, ¬(IsInCharts (n := n) x₀ y₀ x y ∧ ∀ b, P.incl (y b) ∈
      (extChartAt (𝓡∂ (n + 1)) (P.incl (y₀ b))).source) → ∀ w, F x y w = 0)
    (htop : ∀ x y, Injective x → Injective y → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      straightBase P x y ∈ straightInterior P x y → ∃ d : ℂ, ∀ w,
        (straightSign P x y (straightBase P x y) : ℂ) * F x y
          (straightTangent P x y (straightBase P x y) ∘ w) =
            d * ((configurationBasis n k m).det w : ℂ)) :
    IntegrableOn (straightCoefficient P x₀ y₀ F) (straightInterior P x₀ y₀) ∧
      configurationIntegral P.orientation P.boundaryOrientation F =
        ∫ v in straightInterior P x₀ y₀, straightCoefficient P x₀ y₀ F v := by
  classical
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  let good : (Fin k → P.M) → (Fin m → P.N) → Prop := fun x y =>
    Injective x ∧ Injective y ∧ ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)
  let F' := fun x y w => if good x y then F x y w else 0
  have hF' : IsTopForm F' := fun x y => by
    by_cases hg : good x y
    · obtain ⟨d, hd⟩ := htop x y hg.1 hg.2.1 hg.2.2
        (straightBase_mem_straightInterior hg.1 hg.2.1 hg.2.2)
      set v := straightBase P x y
      let T := LinearEquiv.ofInjectiveEndo (straightTangent P x y v).toLinearMap
        (straightTangent_straightBase_injective x y)
      refine ⟨((straightSign P x y v : ℂ)⁻¹ * d) • Complex.ofRealLI.toLinearMap.compAlternatingMap
        ((configurationBasis n k m).det.compLinearMap T.symm.toLinearMap), fun w => ?_⟩
      have hs : (straightSign P x y v : ℂ) ≠ 0 := fun h => by
        have h1 := abs_straightSign (P := P) (x₀ := x) (y₀ := y) v
        rw [Complex.ofReal_eq_zero.1 h, abs_zero] at h1
        exact zero_ne_one h1
      have h := hd (fun i => T.symm (w i))
      rw [show (⇑(straightTangent P x y v) ∘ fun i => T.symm (w i)) = w from
          funext fun i => T.apply_symm_apply (w i)] at h
      simp only [F', if_pos hg]
      refine mul_left_cancel₀ hs (h.trans ?_)
      simp [← mul_assoc, mul_inv_cancel₀ hs]
    · exact ⟨0, fun w => by simp [F', hg]⟩
  have hcong := configurationIntegral_congr (oM := P.orientation) (oN := P.boundaryOrientation)
    (F := F) (F' := F') fun x y hx hy hi w => (if_pos (show good x y from ⟨hx, hy, hi⟩)).symm
  have hsupp' : ∀ x y, ¬(IsInCharts (n := n) x₀ y₀ x y ∧ ∀ b, P.incl (y b) ∈
      (extChartAt (𝓡∂ (n + 1)) (P.incl (y₀ b))).source) → ∀ w, F' x y w = 0 := fun x y h w => by
    simp only [F', hsupp x y h w, ite_self]
  have hint' := hcong.1.1 hint
  have hnull := ae_straightTarget_eq_straightInterior (P := P) (x₀ := x₀) (y₀ := y₀)
  have heq : EqOn (straightCoefficient P x₀ y₀ F') (straightCoefficient P x₀ y₀ F)
      (straightInterior P x₀ y₀) := fun v hv => by
    have hg : good (straightBulk P x₀ v) (straightBoundary P y₀ v) :=
      ⟨hv.1.2.2.1, hv.1.2.2.2, fun i => isInteriorPoint_symm_of_pos (hv.1.1.1 i) (hv.2 i)⟩
    simp only [straightCoefficient, F', if_pos hg]
  have hm : MeasurableSet (straightInterior P x₀ y₀) := isOpen_straightInterior.measurableSet
  refine ⟨(integrableOn_congr_fun heq hm).1 ((integrableOn_congr_set_ae hnull).1
    ((isConfigurationIntegrable_iff_straight hF' hsupp').1 hint')), ?_⟩
  rw [hcong.2, configurationIntegral_eq_straight hF' hsupp' hint', setIntegral_congr_set hnull,
    setIntegral_congr_fun hm heq]

end BVBFV
