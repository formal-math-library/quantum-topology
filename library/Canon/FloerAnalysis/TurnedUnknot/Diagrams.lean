/-
The common Heegaard torus of the two ends of the two-handle cobordism of the zero-framed unknot.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.CliffordMoves
import Canon.Lemmas.FloerAnalysis.INV.SurfaceCopy
import Canon.Lemmas.FloerAnalysis.UnknotTrace.Example
import Canon.Lemmas.HeegaardFloer.Exchange
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Lemmas.FurtherNotions.SpinAdmissible.WoundDiagram
import Canon.FloerAnalysis.TurnedUnknot.SideModel
import Canon.FloerAnalysis.TurnedUnknot.SphereLinear

/-!
# The common torus of the ends of the cobordism of the zero-framed unknot

Surgery on the zero-framed unknot in the sphere gives `S² × S¹`, and a torus about the knot lies in
both.  Three circles are drawn on it: the first bounds discs in the common solid torus, the second
in the other solid torus of `S² × S¹`, the third in that of the sphere.

## Main definitions

* `FloerAnalysis.TurnedUnknot.sideDiagram`: the first two circles, as a diagram of `S² × S¹`.
* `FloerAnalysis.TurnedUnknot.sphereDiagram`: the first and the third, as a diagram of the sphere.

## Main results

* `FloerAnalysis.TurnedUnknot.surgeryMap_sideInclusion`: both lie on one torus.
-/

open scoped Manifold ContDiff Real
open Metric Module Set
open HeegaardFloer FloerAnalysis.UnknotTrace Manifold3.SphereCircle
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.CliffordMoves
open FloerAnalysis.StabilisationExample (torusEmbed coe_torusEmbed)
open Knot.SphereTube (zCoord wCoord)

noncomputable section

namespace FloerAnalysis.TurnedUnknot

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold Manifold.fact_finrank_euclideanSpace_succ

/-- The automorphism `(z, w) ↦ (z / 2, - conj w)` of `ℂ²`. -/
def narrow : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => !₂[y 0 / 2, y 1 / 2, -(y 2), y 3]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r y => by ext i; fin_cases i <;> simp <;> ring
      invFun := fun y => !₂[2 * y 0, 2 * y 1, -(y 2), y 3]
      left_inv := fun y => by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun y => by ext i; fin_cases i <;> simp }

/-- The automorphism in coordinates. -/
theorem narrow_apply (y : EuclideanSpace ℝ (Fin 4)) :
    narrow y = !₂[y 0 / 2, y 1 / 2, -(y 2), y 3] := rfl

/-- It reverses the orientation. -/
theorem det_narrow_neg : LinearMap.det (narrow.toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    show LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (narrow.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      Matrix.diagonal ![1 / 2, 1 / 2, -1, 1] from by
        ext i j
        rw [LinearMap.toMatrix_apply]
        fin_cases i <;> fin_cases j <;> simp [narrow_apply, Matrix.diagonal]]
  rw [Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- Smooth transverse circles on the torus which form a pointed diagram are in general position. -/
theorem isComplexHeegaardDiagram_of_crosses {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {ι : AngleTorus → M}
    (h : IsSurfaceComplexStructure o 1 H₁ H₂ ι) {a b : Fin 1 → Circle → AngleTorus}
    {w : Fin 1 → M}
    (hp : Manifold3.IsPointedHeegaardDiagram 1 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) w)
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i)) (hab : CurveFamily.Crosses a b) :
    IsComplexHeegaardDiagram o 1 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) w ι := by
  have hι := h.isEmbedding.injective
  have hs : ∀ {c : Fin 1 → Circle → AngleTorus},
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) →
        ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (ι ∘ c i) := fun hc i =>
    SmoothEmbedding.isSmoothEmbedding_comp_circle h.contMDiff h.injective_mfderiv (fun _ => rfl)
      (hι.comp (hc i).isEmbedding.injective)
      ((hc i).contMDiff.comp (contMDiff_circleExp.of_le le_top))
      ((Diag.isCurveFamily_of_isSmoothEmbedding hc Subsingleton.pairwise).velocity_ne_zero i)
  exact ⟨hp, h, hs ha, hs hb, fun i j s t hst =>
    h.exists_isHeegaardCrossing (hs ha i) (hs hb j) (hι hst) (hab i j s t (hι hst))⟩

/-! ### The torus in the outgoing end -/

/-- The translation of the torus by `π` in both angles. -/
def shift : AngleTorus ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ AngleTorus :=
  let F : AngleTorus → AngleTorus := fun q =>
    AngleTorus.mk (SphereCircleWaves.half * q.1) (SphereCircleWaves.half * q.2)
  have hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ F := by
    refine TorusSymmetries.IsChartLinear.contMDiff_complex (c := 1)
      ⟨AngleTorus.continuous_mk (continuous_const.mul AngleTorus.continuous_fst)
        (continuous_const.mul AngleTorus.continuous_snd), fun p w hw => ?_⟩
    obtain ⟨h1, h2⟩ := TorusSymmetries.mem_Ioo_of_mem_target hw
    rw [AngleTorus.chart_symm_apply, AngleTorus.chart_apply]
    change ((AngleTorus.angleChart (SphereCircleWaves.half * p.1)
        (SphereCircleWaves.half * (p.1 * Circle.exp w.re)) : ℝ) : ℂ) +
      ((AngleTorus.angleChart (SphereCircleWaves.half * p.2)
        (SphereCircleWaves.half * (p.2 * Circle.exp w.im)) : ℝ) : ℂ) * Complex.I = _
    rw [← mul_assoc, ← mul_assoc, AngleTorus.angleChart_mul_exp _ h1.1 h1.2,
      AngleTorus.angleChart_mul_exp _ h2.1 h2.2]
    apply Complex.ext <;> simp
  have hinv : ∀ q, F (F q) = q := fun q => by
    refine Prod.ext ?_ ?_ <;>
      exact (mul_assoc _ _ _).symm.trans (by rw [SphereCircleWaves.half_mul_half, one_mul])
  { toFun := F
    invFun := F
    left_inv := hinv
    right_inv := hinv
    contMDiff_toFun := hF
    contMDiff_invFun := hF }

/-- The torus of radius `1/2` about the circle over the north pole. -/
def sideInclusion : AngleTorus → N3 := ofModel ∘ SphereCircleWaves.inclusion ∘ shift

/-- The torus in the coordinates about the north pole. -/
theorem sideInclusion_apply (p : AngleTorus) :
    sideInclusion p = ofCoords ((p.1 : ℂ) / 2, (SphereCircleWaves.half * p.2)⁻¹) := by
  refine (ofModel_equator _ _).trans ?_
  show ofCoords (((SphereCircleWaves.half * p.1 * SphereCircleWaves.half : Circle) : ℂ) / 2, _) = _
  rw [mul_right_comm, SphereCircleWaves.half_mul_half, one_mul]
  rfl

/-- Crossing circles on the torus of the standard product, as waves. -/
theorem inclusion_shift_curves (i : Fin 1) :
    (SphereCircleWaves.inclusion ∘ shift) ∘ lowerCircle i = SphereCircleWaves.wave 0 i ∧
      (SphereCircleWaves.inclusion ∘ shift) ∘ finger' i = SphereCircleWaves.wave (-1) i := by
  have key : ∀ u v : Circle, (SphereCircleWaves.inclusion ∘ shift) (AngleTorus.mk u v) =
      equator (SphereCircleWaves.half * v)⁻¹ u := fun u v => by
    show equator _ (SphereCircleWaves.half * u * SphereCircleWaves.half) = _
    rw [mul_right_comm, SphereCircleWaves.half_mul_half, one_mul]
    rfl
  refine ⟨funext fun u => (key _ _).trans ?_, funext fun u => (key _ _).trans ?_⟩
  · rw [SphereCircleWaves.half_mul_half]
    simp [SphereCircleWaves.wave]
  · show equator (SphereCircleWaves.half * Circle.exp (fingerHeight 1 u))⁻¹ u = _
    rw [fingerHeight, Circle.exp_add, ← mul_assoc, SphereCircleWaves.half_mul_half, one_mul,
      ← Circle.exp_neg]
    simp [SphereCircleWaves.wave]

/-- The basepoint is off the meridian and the longitude. -/
theorem swap_point_notMem_lowerCircle : swap point ∉ Manifold3.circleSet lowerCircle := fun h => by
  have h' : (1 : Circle) = Circle.exp π := TorusCircles.mem_meridian.1 h
  have := congrArg (fun u : Circle => (u : ℂ).re) h'
  norm_num [Circle.coe_exp] at this

/-- The two circles are a diagram of the outgoing end with the opposite orientation. -/
theorem isDiagram_side : IsComplexHeegaardDiagram (-endOrientation) 1 1 (ofModel '' upper)
    (ofModel '' lower) (fun i => sideInclusion ∘ finger' i) (fun i => sideInclusion ∘ lowerCircle i)
    (fun _ => sideInclusion (swap point)) sideInclusion := by
  have hS := INV.isSurfaceComplexStructure_comp shift SphereCircleWaves.isSurfaceComplexStructure
  have hp : Manifold3.IsPointedHeegaardDiagram 1 1 lower upper
      (fun i => (SphereCircleWaves.inclusion ∘ shift) ∘ lowerCircle i)
      (fun i => (SphereCircleWaves.inclusion ∘ shift) ∘ finger' i)
      (fun _ => (SphereCircleWaves.inclusion ∘ shift) (swap point)) := by
    rw [funext fun i => (inclusion_shift_curves i).1, funext fun i => (inclusion_shift_curves i).2]
    refine SphereCircleWaves.isPointedHeegaardDiagram (by simp) ?_
    rw [SphereCircleWaves.offWaves, ← funext fun i => (inclusion_shift_curves i).1,
      ← funext fun i => (inclusion_shift_curves i).2, Manifold3.circleSet_comp,
      Manifold3.circleSet_comp, ← image_union, ← hS.range_eq]
    refine ⟨mem_range_self _, fun h => ?_⟩
    rcases (hS.isEmbedding.injective.mem_set_image).1 h with h | h
    · exact swap_point_notMem_lowerCircle h
    · exact point_notMem_finger.2 h
  have h := (isComplexHeegaardDiagram_of_crosses hS hp
    (TorusCircles.isSmoothEmbedding_meridianCurve _) isSmoothEmbedding_finger'
    fun i j s t h => transverse_lower_finger' h).exchange
  exact h.map_diffeomorph ofModel fun x =>
    Manifold.Orientation.preservesAt_neg_neg_iff.2 (preserves_ofModel x)

/-! ### The torus in the sphere -/

/-- The torus in the sphere. -/
def sphereInclusion : AngleTorus → S3 := Manifold.sphereLinear narrow ∘ torusEmbed

/-- The surgery map carries the one torus to the other. -/
theorem surgeryMap_sideInclusion (p : AngleTorus) :
    surgeryMap (sideInclusion p) = sphereInclusion p := by
  have hne := Manifold.linear_coe_sphere_ne_zero narrow (torusEmbed p)
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  refine surgeryMap_eq_of_topVec (c := √2 * ‖narrow (torusEmbed p)‖)
    (mul_pos h2 (norm_pos_iff.2 hne)) ?_
  rw [sphereInclusion, Function.comp_apply, Manifold.coe_sphereLinear, smul_smul,
    mul_inv_cancel_right₀ (norm_ne_zero_iff.2 hne), sideInclusion_apply, topVec_ofCoords,
    narrow_apply, show p = AngleTorus.mk p.1 p.2 from rfl, coe_torusEmbed]
  ext i
  fin_cases i <;> simp [pair] <;> field_simp <;> rfl

/-- The first and the third circle are a diagram of the sphere with the opposite orientation. -/
theorem isDiagram_sphere : IsComplexHeegaardDiagram (-Manifold.sphereOrientation 3) 1 1
    (Manifold.sphereLinear narrow '' lowerTorus) (Manifold.sphereLinear narrow '' upperTorus)
    (fun i => sphereInclusion ∘ finger' i) (fun i => sphereInclusion ∘ upperCircle i)
    (fun _ => sphereInclusion (swap point)) sphereInclusion := by
  have h : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 lowerTorus upperTorus
      (fun i => torusEmbed ∘ torusTwist' ∘ lowerCircle i)
      (fun i => torusEmbed ∘ torusTwist' ∘ upperCircle i) (fun _ => torusEmbed (swap point))
      torusEmbed := lowerImage.isDiagram
  have hι := h.complexStructure.isEmbedding
  have hlow : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (upperCircle i) :=
    TorusCircles.isSmoothEmbedding_longitudeCurve _
  have hp : Manifold3.IsPointedHeegaardDiagram 1 1 lowerTorus upperTorus
      (fun i => torusEmbed ∘ finger' i) (fun i => torusEmbed ∘ upperCircle i)
      (fun _ => torusEmbed (swap point)) := by
    refine h.isPointed.congr (fun i => hι.comp (isSmoothEmbedding_finger' i).isEmbedding)
      (fun i => hι.comp (hlow i).isEmbedding) (fun i => ?_) fun i => ?_
    · simp only [finger'_eq]
    · simp only [range_comp torusEmbed]
      refine congrArg _ (Subset.antisymm (range_subset_iff.2 fun u =>
        ⟨u * (Circle.exp (Circle.exp π : ℂ).re)⁻¹, ?_⟩) (range_subset_iff.2 fun u =>
          ⟨u * Circle.exp (Circle.exp π : ℂ).re, rfl⟩))
      exact Prod.ext rfl (inv_mul_cancel_right u _)
  exact (isComplexHeegaardDiagram_of_crosses h.complexStructure hp
      isSmoothEmbedding_finger' hlow fun i j s t _ => by
        rw [velocity_finger', show velocity (upperCircle j) t = Complex.I from
          AngleTorus.deriv_chartAt_snd _ t]
        simp).map_diffeomorph
    (Manifold.sphereLinear narrow) (Manifold.preserves_sphereLinear_of_det_neg det_narrow_neg)

/-! ### Analytic data -/

section Data

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {ι : AngleTorus → M}
  {γ δ : Fin (1 + 1 - 1) → Circle → AngleTorus} {y : AngleTorus}

/-- Data exist for a diagram on the torus of two angles. -/
theorem exists_torusData (h : IsComplexHeegaardDiagram o 1 1 H₁ H₂ (fun i => ι ∘ γ i)
      (fun i => ι ∘ δ i) (fun _ => ι y) ι) :
    ∃ (B : Set AngleTorus) (V : Set (SymmetricProductSpace AngleTorus (1 + 1 - 1)))
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p),
      {y} ⊆ B ∧ MeetsEveryRegion (range ∘ γ) (range ∘ δ) B ∧
        Disjoint (closure V) (torus (range ∘ γ) ∪ torus (range ∘ δ)) ∧
        ∃ J, IsNearlySymmetric (range ∘ γ) (range ∘ δ) B V g J := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses h (a := γ) (b := δ)
    fun _ _ => ⟨rfl, rfl⟩
  refine Diag.exists_analyticData ha hb hab (finite_singleton y) (disjoint_singleton_left.2 ?_)
  simp only [mem_iUnion, mem_union, not_exists, not_or]
  exact fun i => DiagramClasses.basepoint_notMem h (w' := fun _ : Fin 1 => y)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) 0 i

/-- A diagram on the torus of two angles, with data. -/
def torusDiagram (h : IsComplexHeegaardDiagram o 1 1 H₁ H₂ (fun i => ι ∘ γ i)
      (fun i => ι ∘ δ i) (fun _ => ι y) ι) : AnalyticDiagram o where
  genus := 1
  lowerBody := H₁
  upperBody := H₂
  Surface := AngleTorus
  nonemptySurface := ⟨y⟩
  inclusion := ι
  lower := γ
  upper := δ
  basepoint := y
  isDiagram := h
  sphere_eq_const _ _ hu hv huv _ :=
    haveI : Nonempty AngleTorus := ⟨y⟩
    sphere_eq_const hu hv huv
  marked := (exists_torusData h).choose
  nearDiagonal := (exists_torusData h).choose_spec.choose
  metric := (exists_torusData h).choose_spec.choose_spec.choose
  exists_isNearlySymmetric := (exists_torusData h).choose_spec.choose_spec.choose_spec.2.2.2
  meetsEveryRegion := (exists_torusData h).choose_spec.choose_spec.choose_spec.2.1
  basepoint_mem_marked := (exists_torusData h).choose_spec.choose_spec.choose_spec.1 rfl
  disjoint_closure := (exists_torusData h).choose_spec.choose_spec.choose_spec.2.2.1

end Data

/-- The diagram of the outgoing end with the opposite orientation. -/
abbrev sideDiagram : AnalyticDiagram (-sideBased.orientation) := torusDiagram isDiagram_side

/-- The diagram of the sphere with the opposite orientation. -/
abbrev sphereDiagram : AnalyticDiagram (-sphereBased.orientation) := torusDiagram isDiagram_sphere

end FloerAnalysis.TurnedUnknot
