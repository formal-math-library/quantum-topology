/-
The equation of a holomorphic curve in charts of the surface and of the target.
-/
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Homfly.FramedAnnulus.SkeinCount.Perturbation
import Canon.Lemmas.BareCurves.EdgePoints
import Canon.Lemmas.BareCurves.TameCurves
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Lemmas.RiemannSurface.Bordered
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Form

/-!
# The equation of a curve in charts

A chart of a surface gives coordinates `(s, t)` of a half plane, and a chart of the target gives
coefficients of an almost complex structure.  At interior points a curve is holomorphic when it
solves `∂ₛ u + J ∂ₜ u = 0` in these coordinates.

## Main results

* `BareCurves.isHolomorphicAt_edgePoint_iff`: the equation in charts.
* `BareCurves.contDiffOn_chartCoeff`: the coefficients are smooth.
* `BareCurves.exists_norm_chartCoeff_sub_le`: structures that are near in the norm of a symplectic
  form have near coefficients.
-/

open EuclideanHalfSpace Filter FloerAnalysis Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Edge

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)} {z : ℝ × ℝ}

/-- The vector of the model half plane with the coordinate `i (s + i t)`. -/
def edgeVector : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)

/-- The number `i (s + i t)`. -/
def edgeNumber : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Complex.I -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight 1

/-- The vector with a given coordinate. -/
def planeVector : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.imCLM.smulRight (EuclideanSpace.single 0 1) +
    Complex.reCLM.smulRight (EuclideanSpace.single 1 1)

/-- The vector of the coordinates `(s, t)`. -/
theorem edgeVector_apply (z : ℝ × ℝ) : edgeVector z = WithLp.toLp 2 ![z.1, -z.2] := by
  ext i
  fin_cases i <;> simp [edgeVector]

/-- The number of the coordinates `(s, t)`. -/
theorem edgeNumber_apply (z : ℝ × ℝ) : edgeNumber z = ⟨-z.2, z.1⟩ := by
  apply Complex.ext <;> simp [edgeNumber]

/-- The vector of the coordinate of a point. -/
theorem planeVector_toComplex (x : EuclideanHalfSpace 2) : planeVector (toComplex x) = x.val := by
  ext i
  fin_cases i <;> simp [planeVector, toComplex]

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The coordinates `(s, t)` through the extended chart. -/
theorem edgePoint_eq (c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) :
    edgePoint c = (c.extend (𝓡∂ 2)).symm ∘ edgeVector := by
  funext z
  rw [Function.comp_apply, edgeVector_apply]
  rfl

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The coordinates `(s, t)` of points are coordinates in the extended chart. -/
theorem mapsTo_edgeVector : MapsTo edgeVector (edgeDomain c) ((𝓡∂ 2) '' c.target) := by
  intro z hz
  refine ⟨_, hz.2, ?_⟩
  rw [edgeVector_apply]
  refine (𝓡∂ 2).right_inv ?_
  rw [range_modelWithCornersEuclideanHalfSpace]
  simpa using hz.1

/-- The coordinates `(s, t)` are smooth up to the edge. -/
theorem contMDiffOn_edgePoint (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (edgePoint c) (edgeDomain c) := by
  rw [edgePoint_eq]
  exact (contMDiffOn_extend_symm hc).comp edgeVector.contMDiff.contMDiffOn mapsTo_edgeVector

/-- The coordinates of a point. -/
private def edgeCoord (c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) (p : S) : ℝ × ℝ :=
  (c.extend (𝓡∂ 2) p 0, -c.extend (𝓡∂ 2) p 1)

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
private theorem edgePoint_edgeCoord {p : S} (hp : p ∈ c.source) :
    edgePoint c (edgeCoord c p) = p := by
  have h : edgeVector (edgeCoord c p) = c.extend (𝓡∂ 2) p := by
    rw [edgeVector_apply]
    ext i
    fin_cases i <;> simp [edgeCoord]
  rw [edgePoint_eq, Function.comp_apply, h]
  exact c.extend_left_inv hp

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
private theorem edgeCoord_edgePoint (hz : z ∈ edgeDomain c) :
    edgeCoord c (edgePoint c z) = z := by
  have h1 := mapsTo_edgeVector hz
  rw [← c.extend_target'] at h1
  have h : c.extend (𝓡∂ 2) (edgePoint c z) = edgeVector z := by
    rw [edgePoint_eq]
    exact (c.extend (𝓡∂ 2)).right_inv h1
  rw [edgeCoord, h, edgeVector_apply]
  simp

private theorem contMDiffOn_edgeCoord (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (edgeCoord c) c.source := by
  have h := c.contMDiffOn_extend hc
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj 0).prod (-EuclideanSpace.proj 1)
  exact L.contMDiff.comp_contMDiffOn h

end Edge

section Interior

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)} {z : ℝ × ℝ}

/-- The derivative of the coordinates `(s, t)` is complex linear. -/
theorem exists_mfderiv_edgePoint (hc : c ∈ atlas (EuclideanHalfSpace 2) S)
    (hz : z ∈ edgeDomain c) (hz0 : 0 < z.1) : ∃ a b : ℝ, a ^ 2 + b ^ 2 ≠ 0 ∧ ∀ w : ℝ × ℝ,
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (edgePoint c) z w =
        edgeVector (a * w.1 - b * w.2, b * w.1 + a * w.2) := by
  have hcm : c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S := IsManifold.subset_maximalAtlas hc
  have hn := edgeDomain_mem_nhds hz hz0
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (edgePoint c) z :=
    ((contMDiffOn_edgePoint hcm).contMDiffAt hn).mdifferentiableAt (by simp)
  set p := edgePoint c z with hp
  have hpc : p ∈ c.source := c.map_target hz.2
  set c' := chartAt (EuclideanHalfSpace 2) p with hc'
  let H : ℂ → ℂ := toComplex ∘ (c' ∘ c.symm) ∘ ofComplex
  have ho : IsOpen {z | 0 < z.im ∧ ofComplex z ∈ (c.symm ≫ₕ c').source} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      ((c.symm ≫ₕ c').open_source.preimage continuous_ofComplex)
  have hζ : edgeNumber z ∈ {z | 0 < z.im ∧ ofComplex z ∈ (c.symm ≫ₕ c').source} := by
    rw [edgeNumber_apply]
    exact ⟨hz0, hz.2, mem_chart_source _ p⟩
  have hH : DifferentiableAt ℂ H (edgeNumber z) :=
    (BorderedRiemannSurface.isHolomorphicInside c hc c'
      (chart_mem_atlas _ _)).differentiableAt (ho.mem_nhds hζ)
  set α := deriv H (edgeNumber z) with hα
  have h2 : HasFDerivAt H (α • ContinuousLinearMap.id ℝ ℂ) (edgeNumber z) := by
    convert! hH.hasDerivAt.hasFDerivAt.restrictScalars ℝ using 1
    ext
    simp [mul_comm, hα]
  have h3 : HasFDerivAt (fun w => extChartAt (𝓡∂ 2) p (edgePoint c w))
      (planeVector.comp ((α • ContinuousLinearMap.id ℝ ℂ).comp edgeNumber)) z := by
    refine (planeVector.hasFDerivAt.comp z
      (h2.comp z edgeNumber.hasFDerivAt)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp only [Function.comp_apply, H, planeVector_toComplex, edgeNumber_apply]
    rfl
  have h4 : (show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (edgePoint c) z) =
      planeVector.comp ((α • ContinuousLinearMap.id ℝ ℂ).comp edgeNumber) := by
    have h5 := hm.hasMFDerivAt.2
    simp only [writtenInExtChartAt, mfld_simps] at h5
    exact HasFDerivAt.unique (h5.hasFDerivAt univ_mem) h3
  have h5 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (edgePoint c) z (1, 0) ≠ 0 := fun h5 => by
    have h6 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (edgeCoord c) (edgePoint c z) :=
      ((contMDiffOn_edgeCoord hcm).contMDiffAt (c.open_source.mem_nhds hpc)).mdifferentiableAt
        (by simp)
    have h7 : edgeCoord c ∘ edgePoint c =ᶠ[𝓝 z] id :=
      eventually_of_mem hn fun w hw => edgeCoord_edgePoint hw
    have h8 := mfderiv_comp z h6 hm
    rw [h7.mfderiv_eq, mfderiv_id] at h8
    have h9 := DFunLike.congr_fun h8 (1, 0)
    have h10 : ((1, 0) : ℝ × ℝ) = 0 := h9.trans ((congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ)
      (edgeCoord c) (edgePoint c z)) h5).trans (map_zero _))
    simp at h10
  refine ⟨α.re, α.im, fun h => h5 ((DFunLike.congr_fun h4 _).trans ?_),
    fun w => (DFunLike.congr_fun h4 w).trans ?_⟩
  · have h6 : α = 0 := by
      rw [← Complex.normSq_eq_zero, Complex.normSq_apply]
      linear_combination h
    rw [h6]
    exact (congrArg planeVector (zero_mul _)).trans (map_zero _)
  · refine (?_ : planeVector (α * edgeNumber w) = _)
    rw [edgeVector_apply, edgeNumber_apply]
    ext i
    fin_cases i <;> simp [planeVector] <;> ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J' : S → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {e : OpenPartialHomeomorph X E}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **The equation** at an interior point, in charts. -/
theorem isHolomorphicAt_edgePoint_iff (hc : c ∈ atlas (EuclideanHalfSpace 2) S)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {v : S → X} (hv : Continuous v)
    (hJ : ∀ p x, (J' p x).comp (J' p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x))
    {z : ℝ × ℝ} (hz : z ∈ edgeDomain c) (hz0 : 0 < z.1) (hzv : v (edgePoint c z) ∈ e.source) :
    IsHolomorphicAt v J' (edgePoint c z) ↔
      ContDiffAt ℝ ∞ (fun z => e (v (edgePoint c z))) z ∧
        fderiv ℝ (fun z => e (v (edgePoint c z))) z (1, 0) +
          chartCoeff e (fun z => J' (edgePoint c z)) (z, e (v (edgePoint c z)))
            (fderiv ℝ (fun z => e (v (edgePoint c z))) z (0, 1)) = 0 := by
  have hcm : c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S := IsManifold.subset_maximalAtlas hc
  have hn := edgeDomain_mem_nhds hz hz0
  have hpc : edgePoint c z ∈ c.source := c.map_target hz.2
  have hm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (edgePoint c) z :=
    (contMDiffOn_edgePoint hcm).contMDiffAt hn
  have hev := (contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hzv)
  have hes := (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
    (e.open_target.mem_nhds (e.map_source hzv))
  -- smoothness
  have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ v (edgePoint c z) ↔
      ContDiffAt ℝ ∞ (fun z => e (v (edgePoint c z))) z := by
    refine ⟨fun h => ((hev.comp _ h).comp z hm).contDiffAt, fun h => ?_⟩
    have h2 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (edgeCoord c) (edgePoint c z) :=
      (contMDiffOn_edgeCoord hcm).contMDiffAt (c.open_source.mem_nhds hpc)
    have h3 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞
        (e.symm ∘ (fun z => e (v (edgePoint c z))) ∘ edgeCoord c) (edgePoint c z) := by
      refine ContMDiffAt.comp (I' := 𝓘(ℝ, E)) _ ?_ (ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) _ ?_ h2)
      · rwa [Function.comp_apply, edgeCoord_edgePoint hz]
      · rw [edgeCoord_edgePoint hz]
        exact h.contMDiffAt
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hpc,
      hv.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hzv)] with p hp hp'
    simp only [Function.comp_apply, edgePoint_edgeCoord hp]
    exact (e.left_inv hp').symm
  rw [IsHolomorphicAt, h1]
  refine and_congr_right fun h => ?_
  have hvd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) v (edgePoint c z) :=
    (h1.2 h).mdifferentiableAt (by simp)
  have hmd := hm.mdifferentiableAt (by simp)
  have hvz : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (v ∘ edgePoint c) z := hvd.comp z hmd
  refine Iff.trans ?_ ⟨fderiv_comp_equation (J := fun z => J' (edgePoint c z)) he hvz hzv,
    equation_of_fderiv_comp (J := fun z => J' (edgePoint c z)) he hvz hzv⟩
  obtain ⟨a, b, hab, hD⟩ := exists_mfderiv_edgePoint hc hz hz0
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v (edgePoint c z)
  let A : E →L[ℝ] E := J' (edgePoint c z) (v (edgePoint c z))
  have hA : ∀ u, A (A u) = -u := fun u => DFunLike.congr_fun (hJ (edgePoint c z) _) u
  let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (v ∘ edgePoint c) z
  have h5 : ∀ w : ℝ × ℝ, D w = T (edgeVector (a * w.1 - b * w.2, b * w.1 + a * w.2)) := fun w =>
    (DFunLike.congr_fun (mfderiv_comp z hvd hmd) w).trans (congrArg T (hD w))
  have h6 : ∀ x y : ℝ, T (edgeVector (x, y)) =
      x • T (EuclideanSpace.single 0 1) - y • T (EuclideanSpace.single 1 1) := fun x y => by
    rw [← map_smul, ← map_smul, ← map_sub]
    rfl
  set T₀ := T (EuclideanSpace.single 0 1) with hT₀
  set T₁ := T (EuclideanSpace.single 1 1) with hT₁
  refine (?_ : T₀ = A T₁ ↔ D (1, 0) + A (D (0, 1)) = 0)
  have h7 : D (1, 0) + A (D (0, 1)) = a • (T₀ - A T₁) - b • A (T₀ - A T₁) := by
    rw [h5, h5]
    simp only [h6, map_sub, map_smul, hA]
    module
  rw [h7, ← sub_eq_zero]
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  have h8 : (a ^ 2 + b ^ 2) • (T₀ - A T₁) = 0 := by
    have h9 := congrArg (fun x => a • x + b • A x) h
    simp only [map_sub, map_smul, map_neg, hA, map_zero, smul_zero, add_zero] at h9
    rw [← h9]
    module
  exact (smul_eq_zero.1 h8).resolve_left hab

end Interior

section Coefficients

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {e : OpenPartialHomeomorph X E}

/-- A smooth family of endomorphisms is smooth in a chart. -/
theorem contDiffOn_chartCoeff_of_contMDiffOn (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {K : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {s : Set (ℝ × ℝ)}
    (hK : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E)
        (e.symm q.2) (K q.1 (e.symm q.2))) (s ×ˢ e.target)) :
    ContDiffOn ℝ ∞ (chartCoeff e K) (s ×ˢ e.target) := by
  refine contDiffOn_clm_apply.2 fun u => ?_
  have h0 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y => (⟨e.symm y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y u⟩ : TangentBundle 𝓘(ℝ, E) X))
      e.target := by
    have h1 := (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffOn_tangentMapWithin
      (m := ∞) (by simp) e.open_target.uniqueMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun y => (⟨y, u⟩ : TangentBundle 𝓘(ℝ, E) E)) e.target :=
      contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const
    refine (h1.comp h2 fun y hy => hy).congr fun y hy => ?_
    rw [Function.comp_apply, tangentMapWithin, mfderivWithin_of_isOpen e.open_target hy]
  have h3 := hK.clm_bundle_apply
    (h0.comp (contDiff_snd (E := ℝ × ℝ)).contMDiff.contMDiffOn fun q hq => hq.2)
  have h4 := (contMDiffOn_of_mem_maximalAtlas he).contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) e.open_source.uniqueMDiffOn
  have h5 := (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E) (n := ∞)).comp_contMDiffOn
    (h4.comp h3 fun q hq => e.map_target hq.2)
  refine h5.contDiffOn.congr fun q hq => ?_
  exact congrArg (fun L : E →L[ℝ] E =>
    L (K q.1 (e.symm q.2) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm q.2 u)))
    (mfderivWithin_of_isOpen e.open_source (e.map_target hq.2)).symm

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
  {J' : S → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **A smooth family of endomorphisms** over a surface is smooth in charts. -/
theorem contDiffOn_chartCoeff (hc : c ∈ atlas (EuclideanHalfSpace 2) S)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (hJ : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun q : S × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J' q.1 q.2)) :
    ContDiffOn ℝ ∞ (chartCoeff e fun z => J' (edgePoint c z)) (edgeDomain c ×ˢ e.target) := by
  refine contDiffOn_chartCoeff_of_contMDiffOn he (hJ.comp_contMDiffOn
    (f := fun q : (ℝ × ℝ) × E => (edgePoint c q.1, e.symm q.2)) (ContMDiffOn.prodMk ?_ ?_))
  · exact (contMDiffOn_edgePoint (IsManifold.subset_maximalAtlas hc)).comp
      contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1
  · exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp
      (contDiff_snd (E := ℝ × ℝ)).contMDiff.contMDiffOn fun q hq => hq.2

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The coefficients of a structure act on the coordinates of vectors. -/
theorem chartCoeff_mfderiv (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (K : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (z : ℝ × ℝ) {x : X}
    (hx : x ∈ e.source) (w : TangentSpace 𝓘(ℝ, E) x) :
    chartCoeff e K (z, e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x w) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x (K z x w) := by
  have key : ∀ y : X, y = x → ∀ a : E, a = w → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y (K z y a) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x (K z x w) := by
    rintro y rfl a rfl
    rfl
  exact key _ (e.left_inv hx) _ (mfderiv_symm_apply_mfderiv he hx w)

/-- **Structures that are near** in the norm of `σ` and `J` have near coefficients in a chart. -/
theorem exists_norm_chartCoeff_sub_le (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {x₀ : X} (hx : x₀ ∈ e.source) :
    ∃ C, ∀ᶠ x in 𝓝 x₀, ∀ δ ≥ 0,
      ∀ A B : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x, ∀ z,
      IsWithin σ J δ x (A z x) (B z x) →
        ‖chartCoeff e A (z, e x) - chartCoeff e B (z, e x)‖ ≤ C * δ := by
  set ψ := chartAt E x₀ with hψ
  have hψa : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀ : x₀ ∈ ψ.source := mem_chart_source E x₀
  have hψc : ContinuousAt ψ x₀ := ψ.continuousAt hx₀
  let f := Manifold.localTwoForm 𝓘(ℝ, E) X σ.toFun x₀
  let F : E → E →L[ℝ] E := fun y => chartCoeff ψ (fun _ => J) (0, y)
  have hf : ContinuousAt f (ψ x₀) := by
    have h := σ.contDiffWithinAt x₀
    simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
    exact h.continuousAt
  have hF : ContinuousAt F (ψ x₀) := by
    have h := contDiffOn_chartCoeff_of_contMDiffOn (K := fun _ => J) (s := univ) hψa
      (hJ.contMDiff.comp_contMDiffOn (f := fun q : (ℝ × ℝ) × E => ψ.symm q.2)
        ((contMDiffOn_symm_of_mem_maximalAtlas hψa).comp
          (contDiff_snd (E := ℝ × ℝ)).contMDiff.contMDiffOn fun q hq => hq.2))
    have h1 := h.continuousOn.continuousAt (x := ((0 : ℝ × ℝ), ψ x₀))
      ((isOpen_univ.prod ψ.open_target).mem_nhds ⟨mem_univ _, ψ.map_source hx₀⟩)
    exact ContinuousAt.comp (f := fun y : E => ((0 : ℝ × ℝ), y)) h1 (by fun_prop)
  -- the form in the preferred chart
  have h1 : ∀ x ∈ ψ.source, ∀ w : TangentSpace 𝓘(ℝ, E) x, σ.toFun x ![w, J x w] =
      f (ψ x) ![(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x w : E),
        F (ψ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x w)] := fun x hx w =>
    (Symplectic.GromovCompactness.symplectic_apply_eq_chart σ hx w (J x w)).trans
      (congrArg (fun a : E => f (ψ x) ![(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x w : E), a])
        (chartCoeff_mfderiv hψa (fun _ => J) 0 hx w).symm)
  obtain ⟨c, hc, C, hC, hcC⟩ := exists_eventually_mul_sq_le hf hF fun u hu => by
    obtain ⟨w, rfl⟩ := (mdifferentiable_of_mem_maximalAtlas hψa).mfderiv_surjective hx₀ u
    exact (ht x₀ w fun h => hu ((congrArg _ h).trans (map_zero _))).trans_eq (h1 x₀ hx₀ w)
  -- the change of charts
  have h2 : ContinuousAt (fun x => ‖chartConjugation e ψ (e x)‖) x₀ := by
    have h3 : e x₀ ∈ chartOverlap e ψ :=
      ⟨e.map_source hx, by rwa [mem_preimage, e.left_inv hx]⟩
    have h4 : ContinuousOn (fun y => ‖chartConjugation e ψ y‖) (chartOverlap e ψ) :=
      ContinuousOn.norm (E := (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E)
        (contDiffOn_chartConjugation he hψa).continuousOn
    exact ContinuousAt.comp (f := e)
      (h4.continuousAt ((isOpen_chartOverlap e ψ).mem_nhds h3)) (e.continuousAt hx)
  refine ⟨(‖chartConjugation e ψ (e x₀)‖ + 1) * √(C / c), ?_⟩
  filter_upwards [h2.eventually_lt continuousAt_const (lt_add_one _), hψc.eventually hcC,
    ψ.open_source.mem_nhds hx₀, e.open_source.mem_nhds hx] with x hx1 hx2 hxψ hxe δ hδ A B z hAB
  have h3 : e x ∈ chartOverlap e ψ := ⟨e.map_source hxe, by rwa [mem_preimage, e.left_inv hxe]⟩
  have h4 : ‖chartCoeff ψ A (z, ψ x) - chartCoeff ψ B (z, ψ x)‖ ≤ √(C / c) * δ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    obtain ⟨w, rfl⟩ := (mdifferentiable_of_mem_maximalAtlas hψa).mfderiv_surjective hxψ u
    let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x
    have h5 : (chartCoeff ψ A (z, ψ x) - chartCoeff ψ B (z, ψ x)) (D w) =
        D ((A z x - B z x) w) :=
      (congrArg₂ (fun a b : E => a - b) (chartCoeff_mfderiv hψa A z hxψ w)
        (chartCoeff_mfderiv hψa B z hxψ w)).trans (map_sub D (A z x w) (B z x w)).symm
    have h6 : c * ‖D ((A z x - B z x) w)‖ ^ 2 ≤ δ ^ 2 * (C * ‖D w‖ ^ 2) :=
      ((hx2 _).1.trans_eq (h1 x hxψ _).symm).trans ((hAB w).trans
        (mul_le_mul_of_nonneg_left ((h1 x hxψ w).trans_le (hx2 _).2) (sq_nonneg δ)))
    refine (congrArg norm h5).trans_le (?_ : ‖D ((A z x - B z x) w)‖ ≤ √(C / c) * δ * ‖D w‖)
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  rw [chartCoeff_change he hψa A z h3, chartCoeff_change he hψa B z h3, e.left_inv hxe, ← map_sub,
    mul_assoc]
  exact ((chartConjugation e ψ (e x)).le_opNorm _).trans
    (mul_le_mul hx1.le h4 (norm_nonneg _) (by positivity))

end Coefficients

end BareCurves
