/-
Smooth positive densities on a manifold, as sections of the density bundle and as measures.
-/
import Canon.Lemmas.FurtherNotions.SmoothDensity
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Smooth positive densities as sections and as measures

A density on an `n`-dimensional vector space is a function of `n` vectors that a linear map
multiplies by the absolute value of its determinant, and a smooth positive density on a manifold is
one on every tangent space, positive on linearly independent vectors and smooth in charts.  Its
integral over Borel sets is a measure.  So `BVTheory.IsSmoothPositiveDensity`, which is a property
of measures, is the notion of differential topology.

## Main results

* `BVTheory.isSmoothPositiveDensity_iff_existsUnique`: the measures with
  `BVTheory.IsSmoothPositiveDensity` are the integrals of the smooth positive densities, each of
  exactly one.
* `BVTheory.existsUnique_isIntegralOf`: every smooth positive density has exactly one integral.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set

noncomputable section

namespace BVTheory

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The coefficient of `δ` in the chart at `x₀`: its value on the coordinate vector fields. -/
def chartCoefficient (δ : ∀ x : M, (Fin n → TangentSpace (𝓡 n) x) → ℝ) (x₀ : M)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  δ ((extChartAt (𝓡 n) x₀).symm y) fun i =>
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x₀).symm y (EuclideanSpace.single i (1 : ℝ))

/-- `δ` is a **smooth positive density** on the manifold `M`: a smooth positive section of the
density bundle.  At every point it is a function of `n` tangent vectors.

See more: standard notion (Nicolaescu, Lectures on the geometry of manifolds, Definitions 2.2.72 and 3.4.1;
positivity in Section 9.1; Michor, Topics in Differential Geometry) -/
structure IsDensitySection (δ : ∀ x : M, (Fin n → TangentSpace (𝓡 n) x) → ℝ) : Prop where
  /-- At every point it is a density on the tangent space. -/
  map_comp : ∀ x (T : TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x) v,
    δ x (fun i => T (v i)) = |LinearMap.det T| * δ x v
  /-- It is positive. -/
  pos : ∀ x v, LinearIndependent ℝ v → 0 < δ x v
  /-- Its coefficients in charts are smooth. -/
  contDiffOn : ∀ x₀, ContDiffOn ℝ ∞ (chartCoefficient δ x₀) (extChartAt (𝓡 n) x₀).target

/-- The measure `μ` is the **integral** of `δ`: the measure of a Borel set in a chart is the
integral of the coefficient of `δ` over its image.

See more: standard notion (Michor, Topics in differential geometry, Section 10.3; Nicolaescu, Lectures on the
Geometry of Manifolds) -/
def IsIntegralOf [MeasurableSpace M] (μ : Measure M)
    (δ : ∀ x : M, (Fin n → TangentSpace (𝓡 n) x) → ℝ) : Prop :=
  ∀ (x₀ : M) (B : Set M), MeasurableSet B → B ⊆ (extChartAt (𝓡 n) x₀).source →
    μ B = ∫⁻ y in extChartAt (𝓡 n) x₀ '' B, ENNReal.ofReal (chartCoefficient δ x₀ y)

/-- A density on a vector space is known from one basis. -/
theorem eq_mul_abs_det {V : Type*} [AddCommGroup V] [Module ℝ V] {f : (Fin n → V) → ℝ}
    (hf : ∀ (T : V →ₗ[ℝ] V) v, f (fun i => T (v i)) = |LinearMap.det T| * f v)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] V) (v : Fin n → V) :
    f v = f (fun i => A (EuclideanSpace.single i 1)) *
      |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det fun i => A.symm (v i)| := by
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis with hb
  have hbi (i : Fin n) : b i = EuclideanSpace.single i 1 := by simp [hb]
  let S := b.constr ℝ fun i => A.symm (v i)
  have hS (i : Fin n) : S (EuclideanSpace.single i 1) = A.symm (v i) := by
    rw [← hbi, Module.Basis.constr_basis]
  have hd : b.det (fun i => A.symm (v i)) = LinearMap.det S := by
    rw [← mul_one (LinearMap.det S), ← b.det_self, ← b.det_comp]
    exact congrArg b.det (funext fun i => ((congrArg S (hbi i)).trans (hS i)).symm)
  have h := hf (A.toLinearMap ∘ₗ S ∘ₗ A.symm.toLinearMap) fun i => A (EuclideanSpace.single i 1)
  rw [LinearMap.det_conj, ← hd, mul_comm] at h
  refine Eq.trans (congrArg f (funext fun i => ?_)) h
  simp [hS]

variable [IsManifold (𝓡 n) ∞ M] {δ : ∀ x : M, (Fin n → TangentSpace (𝓡 n) x) → ℝ}

/-- The derivatives of a chart and of its inverse are inverse to each other. -/
theorem exists_chartEquiv {x₀ : M} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) x₀).target) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡 n) ((extChartAt (𝓡 n) x₀).symm y),
      (∀ v, A v = mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x₀).symm y v) ∧
      ∀ v, A.symm v =
        mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x₀) ((extChartAt (𝓡 n) x₀).symm y) v := by
  have : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have h₁ := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hy
  have h₂ := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hy
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h₁ h₂
  exact ⟨LinearEquiv.ofLinearMap _ _ (congrArg ContinuousLinearMap.toLinearMap h₁)
    (congrArg ContinuousLinearMap.toLinearMap h₂), fun _ => rfl, fun _ => rfl⟩

/-- A density on a manifold is known from its coefficients in charts. -/
theorem IsDensitySection.apply_eq (hδ : IsDensitySection δ) {x₀ p : M}
    (hp : p ∈ (extChartAt (𝓡 n) x₀).source) (v : Fin n → TangentSpace (𝓡 n) p) :
    δ p v = chartCoefficient δ x₀ (extChartAt (𝓡 n) x₀ p) *
      |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det fun i =>
        mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x₀) p (v i)| := by
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (extChartAt (𝓡 n) x₀).target, (extChartAt (𝓡 n) x₀).symm y = p :=
    ⟨_, (extChartAt (𝓡 n) x₀).map_source hp, (extChartAt (𝓡 n) x₀).left_inv hp⟩
  obtain ⟨A, hA, hA'⟩ := exists_chartEquiv hy
  have h := eq_mul_abs_det (hδ.map_comp _) A v
  simp only [hA, hA'] at h
  rw [(extChartAt (𝓡 n) x₀).right_inv hy]
  exact h

/-- The derivative of a change of coordinates. -/
theorem mfderiv_extChartAt_mfderiv_symm {x₀ x₁ : M} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) x₁).target)
    (hy' : (extChartAt (𝓡 n) x₁).symm y ∈ (extChartAt (𝓡 n) x₀).source)
    (v : EuclideanSpace ℝ (Fin n)) :
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x₀) ((extChartAt (𝓡 n) x₁).symm y)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x₁).symm y v) =
      fderiv ℝ (extChartAt (𝓡 n) x₀ ∘ (extChartAt (𝓡 n) x₁).symm) y v := by
  have : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have h₁ := mdifferentiableWithinAt_extChartAt_symm hy
  rw [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at h₁
  have h₀ : MDifferentiableAt (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x₀) ((extChartAt (𝓡 n) x₁).symm y) :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hy')
  have h := mfderiv_comp y h₀ h₁
  rw [mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h v).symm

/-- The determinant of a linear map as the determinant of the images of the unit vectors. -/
theorem det_apply_single (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det fun i => L (EuclideanSpace.single i 1)) =
      L.det := by
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis with hb
  have h := b.det_comp (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) b
  rw [b.det_self, mul_one] at h
  exact Eq.trans (congrArg b.det (funext fun i => by simp [hb])) h

/-- Linearly independent vectors have a determinant. -/
theorem det_ne_zero_of_linearIndependent {w : Fin n → EuclideanSpace ℝ (Fin n)}
    (hw : LinearIndependent ℝ w) : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det w ≠ 0 :=
  ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.is_basis_iff_det.1
    ⟨hw, hw.span_eq_top_of_card_eq_finrank' (by simp)⟩).ne_zero

/-- **The change of coordinates** multiplies the coefficient of a density by the absolute value of
the Jacobian determinant. -/
theorem IsDensitySection.chartCoefficient_eq (hδ : IsDensitySection δ) {x₀ x₁ : M}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡 n) x₁).target)
    (hy' : (extChartAt (𝓡 n) x₁).symm y ∈ (extChartAt (𝓡 n) x₀).source) :
    chartCoefficient δ x₁ y =
      |(fderiv ℝ (extChartAt (𝓡 n) x₀ ∘ (extChartAt (𝓡 n) x₁).symm) y).det| *
        chartCoefficient δ x₀ (extChartAt (𝓡 n) x₀ ((extChartAt (𝓡 n) x₁).symm y)) := by
  rw [chartCoefficient, hδ.apply_eq hy', mul_comm, ← det_apply_single]
  simp only [mfderiv_extChartAt_mfderiv_symm hy hy']

/-- The coefficients of a positive density are positive. -/
theorem IsDensitySection.chartCoefficient_pos (hδ : IsDensitySection δ) {x₀ : M}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡 n) x₀).target) :
    0 < chartCoefficient δ x₀ y := by
  obtain ⟨A, hA, -⟩ := exists_chartEquiv hy
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.map' A.toLinearMap A.ker
  refine hδ.pos _ _ ?_
  convert! h using 1
  exact funext fun i => (hA _).symm.trans (congrArg A (by simp))

omit [IsManifold (𝓡 n) ∞ M] in
/-- The image of a subset of a chart. -/
theorem extChartAt_image {x : M} {B : Set M}
    (hB : B ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x).source) :
    extChartAt (𝓡 n) x '' B = (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∩
      (chartAt (EuclideanSpace ℝ (Fin n)) x).symm ⁻¹' B := by
  simpa using
    (chartAt (EuclideanSpace ℝ (Fin n)) x).toPartialEquiv.image_eq_target_inter_inv_preimage hB

variable [MeasurableSpace M] [BorelSpace M] {μ ν : Measure M}

open FurtherNotions.SmoothDensity in
/-- A measure is the integral of a density exactly if the coefficients of the density are its
functions in the charts. -/
theorem isIntegralOf_iff (hδ : IsDensitySection δ) :
    IsIntegralOf μ δ ↔ ∀ x, FurtherTheory.BV.IsChartDensity μ x (chartCoefficient δ x) := by
  have e (x : M) : FurtherTheory.BV.IsChartDensity μ x (chartCoefficient δ x) ↔
      IsDensityIn μ (chartAt (EuclideanSpace ℝ (Fin n)) x) (chartCoefficient δ x) := by
    simp [FurtherTheory.BV.IsChartDensity, IsDensityIn]
  refine forall_congr' fun x => ?_
  rw [e]
  constructor
  · refine fun h => ⟨by simpa using hδ.contDiffOn x, fun y hy =>
      hδ.chartCoefficient_pos (by simpa using hy), Measure.ext fun S hS => ?_⟩
    have hm := hS.inter (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.measurableSet
    rw [Measure.restrict_apply hS, map_symm_apply _ _ hS,
      h _ hm (by simp), extChartAt_image inter_subset_right]
    congr 2
    ext z
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, OpenPartialHomeomorph.map_target _ h.1⟩⟩
  · intro h B hB hBx
    have hBx' : B ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x).source := by simpa using hBx
    rw [← Measure.restrict_eq_self μ hBx', h.2.2, map_symm_apply _ _ hB, extChartAt_image hBx']

/-- The functions that present a measure in the charts are the coefficients of a density. -/
theorem exists_isDensitySection (hμ : IsSmoothPositiveDensity n μ) :
    ∃ δ : ∀ x : M, (Fin n → TangentSpace (𝓡 n) x) → ℝ, IsDensitySection δ ∧ IsIntegralOf μ δ := by
  have : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hμ' : ∀ x, ∃ ρ, FurtherTheory.BV.IsChartDensity μ x ρ := hμ
  choose r hr using hμ'
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis with hb
  let δ : ∀ x : M, (Fin n → TangentSpace (𝓡 n) x) → ℝ := fun x v =>
    r x (extChartAt (𝓡 n) x x) * |b.det (v : Fin n → EuclideanSpace ℝ (Fin n))|
  have hc (x₀ : M) : EqOn (chartCoefficient δ x₀) (r x₀) (extChartAt (𝓡 n) x₀).target := by
    intro y hy
    have hs := mem_extChartAt_source (I := 𝓡 n) ((extChartAt (𝓡 n) x₀).symm y)
    rw [FurtherTheory.BV.chartDensity_eq_mul_abs_det (hr _) (hr x₀) hy hs, ← det_apply_single]
    simp only [← mfderiv_extChartAt_mfderiv_symm hy hs, mfderiv_extChartAt_self]
    rfl
  have h : IsDensitySection δ :=
    { map_comp := fun x T v => ?_
      pos := fun x v hv => ?_
      contDiffOn := fun x₀ => (hr x₀).1.congr (hc x₀) }
  · exact ⟨δ, h, (isIntegralOf_iff h).2 fun x => by
      obtain ⟨h₁, h₂, h₃⟩ := hr x
      refine ⟨h.contDiffOn x, fun y hy => h.chartCoefficient_pos hy, h₃.trans ?_⟩
      congr 1
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem (isOpen_extChartAt_target x).measurableSet] with y hy
      rw [hc x hy]⟩
  · have h := b.det_comp (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) v
    have h' := congrArg (fun t => r x (extChartAt (𝓡 n) x x) * |t|) h
    simp only [abs_mul] at h'
    exact h'.trans (mul_left_comm _ _ _)
  · refine mul_pos ((hr x).2.1 _ (mem_extChartAt_target x)) (abs_pos.2 ?_)
    exact det_ne_zero_of_linearIndependent (w := v) hv

/-- **The measures that are smooth positive densities** are the integrals of the smooth positive
sections of the density bundle, and such a measure is the integral of exactly one of them. -/
theorem isSmoothPositiveDensity_iff_existsUnique :
    IsSmoothPositiveDensity n μ ↔
      ∃! δ : ∀ x : M, (Fin n → TangentSpace (𝓡 n) x) → ℝ,
        IsDensitySection δ ∧ IsIntegralOf μ δ := by
  refine ⟨fun h => ?_, fun ⟨δ, ⟨h, h'⟩, _⟩ x => ⟨_, (isIntegralOf_iff h).1 h' x⟩⟩
  obtain ⟨δ, hδ, hμ⟩ := exists_isDensitySection h
  refine ⟨δ, ⟨hδ, hμ⟩, fun δ' ⟨hδ', hμ'⟩ => ?_⟩
  funext x v
  rw [hδ.apply_eq (mem_extChartAt_source x), hδ'.apply_eq (mem_extChartAt_source x)]
  congr 1
  have h₁ := (isIntegralOf_iff hδ).1 hμ x
  have h₂ := (isIntegralOf_iff hδ').1 hμ' x
  refine FurtherTheory.BV.eq_of_forall_setLIntegral_eq (isOpen_extChartAt_target x)
    h₂.1.continuousOn h₁.1.continuousOn (fun z hz => (h₂.2.1 z hz).le)
    (fun z hz => (h₁.2.1 z hz).le) (fun V hV hVT => ?_) (mem_extChartAt_target x)
  rw [← h₁.measure_image hV hVT, h₂.measure_image hV hVT]

omit [IsManifold (𝓡 n) ∞ M] in
/-- A measure is known from its values on the Borel subsets of the charts. -/
theorem measure_ext_of_charts [SecondCountableTopology M]
    (h : ∀ (x : M) (B : Set M), MeasurableSet B → B ⊆ (extChartAt (𝓡 n) x).source → μ B = ν B) :
    μ = ν := by
  obtain ⟨T, hT, hcover⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : M => (extChartAt (𝓡 n) x).source) fun x => extChartAt_source_mem_nhds x
  rw [← Measure.restrict_univ (μ := μ), ← Measure.restrict_univ (μ := ν), ← hcover,
    Measure.restrict_biUnion_congr hT]
  intro x _
  refine Measure.ext fun B hB => ?_
  have hs : MeasurableSet (extChartAt (𝓡 n) x).source := (isOpen_extChartAt_source x).measurableSet
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  exact h x _ (hB.inter hs) inter_subset_right

open FurtherNotions.SmoothDensity in
/-- **Every smooth positive density has an integral**, exactly one measure. -/
theorem existsUnique_isIntegralOf [SecondCountableTopology M] (hδ : IsDensitySection δ) :
    ∃! μ : Measure M, IsIntegralOf μ δ := by
  refine existsUnique_of_exists_of_unique ?_ fun μ ν hμ hν => measure_ext_of_charts (n := n)
    fun x B hB hx => (hμ x B hB hx).trans (hν x B hB hx).symm
  let e (x : M) := chartAt (EuclideanSpace ℝ (Fin n)) x
  let m (x : M) : Measure M := Measure.map (e x).symm
    ((volume.restrict (e x).target).withDensity fun y => ENNReal.ofReal (chartCoefficient δ x y))
  have hm (x : M) : IsDensityIn (m x) (e x) (chartCoefficient δ x) := by
    refine ⟨by simpa [e] using hδ.contDiffOn x, fun y hy =>
      hδ.chartCoefficient_pos (by simpa [e] using hy), Measure.ext fun S hS => ?_⟩
    rw [Measure.restrict_apply hS, map_symm_apply _ _ hS,
      map_symm_apply _ _ (hS.inter (e x).open_source.measurableSet)]
    congr 2
    ext z
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (e x).map_target h.1⟩⟩
  have hag (x x' : M) (S : Set M) (hS : MeasurableSet S) (hx : S ⊆ (e x).source)
      (hx' : S ⊆ (e x').source) : m x S = m x' S := by
    rw [(hm x).measure_eq (e := e x') ?_ hS hx' hx, map_symm_apply _ _ hS]
    · refine setLIntegral_congr_fun (measurableSet_target_inter _ hS) fun y hy => ?_
      have h := hδ.chartCoefficient_eq (x₀ := x) (x₁ := x') (y := y) (by simpa [e] using hy.1)
        (by simpa [e] using hx hy.2)
      simp only [extChartAt, mfld_simps] at h
      exact congrArg ENNReal.ofReal h.symm
    · simpa [overlap, e] using contMDiffOn_iff_contDiffOn.1
        (contMDiffOn_of_mem_contDiffGroupoid (IsManifold.compatible_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) (n := ∞) x')
            (IsManifold.chart_mem_maximalAtlas x)))
  have hU : ∀ μ : Measure M, IsIntegralOf μ δ ↔
      ∀ (x : M) (S : Set M), MeasurableSet S → S ⊆ (e x).source → μ S = m x S := fun μ => by
    refine forall₃_congr fun x S hS => ?_
    rw [map_symm_apply _ _ hS, extChartAt_source]
    exact forall_congr' fun hx => by rw [extChartAt_image hx]
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, fun x => hM.elim x⟩
  obtain ⟨T, hT, hcover⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : M => (e x).source) fun x => chart_source_mem_nhds _ x
  have hTn : T.Nonempty := by
    obtain ⟨x⟩ := hM
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcover ▸ mem_univ x)
    exact ⟨y, hy⟩
  obtain ⟨f, rfl⟩ := hT.exists_eq_range hTn
  set D := disjointed fun k => (e (f k)).source with hD
  have hDm (k : ℕ) : MeasurableSet (D k) :=
    MeasurableSet.disjointed (fun k => (e (f k)).open_source.measurableSet) k
  have hDs (k : ℕ) : D k ⊆ (e (f k)).source := disjointed_subset _ k
  have hDU : ⋃ k, D k = univ := by
    rw [hD, iUnion_disjointed]
    simpa using hcover
  refine ⟨Measure.sum fun k => (m (f k)).restrict (D k), (hU _).2 fun x S hS hx => ?_⟩
  have h (k : ℕ) : (m (f k)).restrict (D k) S = m x (S ∩ D k) := by
    rw [Measure.restrict_apply hS]
    exact hag _ _ _ (hS.inter (hDm k)) (inter_subset_right.trans (hDs k))
      (inter_subset_left.trans hx)
  simp only [Measure.sum_apply _ hS, h]
  rw [← measure_iUnion ?_ fun k => hS.inter (hDm k), ← inter_iUnion, hDU, inter_univ]
  exact fun i j hij => ((disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right)

end BVTheory
