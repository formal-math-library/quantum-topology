/-
Manifolds covered by two tubes of two-spheres, and the product of two spheres.
-/
import Canon.Lemmas.Bordism.StableInvariance.MeridianSwap
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Manifolds covered by two tubes

A 4-manifold is glued from two copies of `S² × ℝ²` along their complements of `S² × 0` by
`(s, t θ) ↦ (G (s, θ), t⁻¹ θ⁻¹)`.  For `G (s, θ) = s` this gives `S² × S²`, in which the tubes
are the products of the sphere with the two stereographic parametrisations.

## Main definitions

* `Manifold.IsTwoTubeModel G o F₁ F₂`: the maps `F₁`, `F₂` exhibit the oriented manifold as
  glued from two tubes by `G`.
* `Manifold.CircleSurgery.planeConj`: the reflection `(x, y) ↦ (x, -y)` of the plane.
* `Manifold.CircleSurgery.southParam`: the positive parametrisation of the sphere without its
  north pole, centred at the south pole.

## Main results

* `Manifold.IsTwoTubeModel.map`: transport along a diffeomorphism.
* `Manifold.isTwoTubeModel_sphereProduct`: the two tubes of `S² × S²`.
-/

open Set Function Metric Module
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Manifold

open CircleSurgery

/-- The maps `F₁`, `F₂` are positive tubes of two-spheres in the oriented manifold `X`, each
reaching everything but the core of the other, and glued by `(s, t θ) ↦ (G (s, θ), t⁻¹ θ⁻¹)`. -/
structure IsTwoTubeModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    (G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (o : Orientation I X)
    (F₁ F₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → X) : Prop where
  smooth₁ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) I ∞ F₁
  smooth₂ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) I ∞ F₂
  injective₁ : Injective F₁
  injective₂ : Injective F₂
  preserves₁ : ((sphereOrientation 2).prod (Orientation.euclidean 2)).Preserves o F₁
  preserves₂ : ((sphereOrientation 2).prod (Orientation.euclidean 2)).Preserves o F₂
  compl₁ : (range F₁)ᶜ = F₂ '' (univ ×ˢ {0})
  compl₂ : (range F₂)ᶜ = F₁ '' (univ ×ˢ {0})
  glue : ∀ s (θ : Circle) (t : ℝ), 0 < t →
    F₂ (G (s, θ), t⁻¹ • circleVector θ⁻¹) = F₁ (s, t • circleVector θ)

/-- Two tubes are carried along a diffeomorphism which preserves orientation. -/
theorem IsTwoTubeModel.map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    {G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {o : Orientation I X}
    {F₁ F₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → X}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]
    [IsManifold J 1 Y] {o' : Orientation J Y}
    (h : IsTwoTubeModel G o F₁ F₂) (e : X ≃ₘ^∞⟮I, J⟯ Y) (he : o.Preserves o' e) :
    IsTwoTubeModel G o' (e ∘ F₁) (e ∘ F₂) where
  smooth₁ x := IsLocalDiffeomorphAt.comp _ _ (h.smooth₁ x) (e.isLocalDiffeomorph _)
  smooth₂ x := IsLocalDiffeomorphAt.comp _ _ (h.smooth₂ x) (e.isLocalDiffeomorph _)
  injective₁ := e.injective.comp h.injective₁
  injective₂ := e.injective.comp h.injective₂
  preserves₁ x := Orientation.PreservesAt.comp (he _) (h.preserves₁ x)
    (e.contMDiff.mdifferentiableAt (by simp))
    ((h.smooth₁ x).contMDiffAt.mdifferentiableAt (by simp))
  preserves₂ x := Orientation.PreservesAt.comp (he _) (h.preserves₂ x)
    (e.contMDiff.mdifferentiableAt (by simp))
    ((h.smooth₂ x).contMDiffAt.mdifferentiableAt (by simp))
  compl₁ := by
    rw [range_comp, image_comp (e : X → Y) F₂, ← h.compl₁]
    exact (image_compl_eq e.bijective).symm
  compl₂ := by
    rw [range_comp, image_comp (e : X → Y) F₁, ← h.compl₂]
    exact (image_compl_eq e.bijective).symm
  glue s θ t ht := congrArg e (h.glue s θ t ht)

namespace CircleSurgery

/-- The reflection `(x, y) ↦ (x, -y)` of the plane. -/
def planeConj : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Complex.orthonormalBasisOneI.repr.symm.trans Complex.conjLIE).trans
    Complex.orthonormalBasisOneI.repr

/-- The reflection of the plane in coordinates. -/
theorem planeConj_apply (q : EuclideanSpace ℝ (Fin 2)) : planeConj q = !₂[q 0, -q 1] := by
  ext i
  fin_cases i <;>
    simp [planeConj, Complex.orthonormalBasisOneI_repr_apply,
      Complex.orthonormalBasisOneI_repr_symm_apply]

/-- The reflection of the plane inverts the points of the circle. -/
theorem planeConj_circleVector (θ : Circle) : planeConj (circleVector θ⁻¹) = circleVector θ := by
  rw [planeConj_apply]
  ext i
  fin_cases i <;>
    simp [circleVector, Complex.orthonormalBasisOneI_repr_apply]

/-- The parametrisation of the sphere without its north pole, centred at the south pole. -/
def southParam (q : EuclideanSpace ℝ (Fin 2)) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  flipSphere 2 (toSphere (planeConj q))

/-- The inverse of the parametrisation centred at the south pole. -/
def southCoord (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 2) :=
  planeConj (toPlane (flipSphere 2 v))

/-- The parametrisation of the sphere without its south pole as a partial diffeomorphism. -/
def northDiffeo : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2)
    (EuclideanSpace ℝ (Fin 2)) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞ where
  toFun := toSphere
  invFun := toPlane
  source := univ
  target := {v | (v : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1}
  map_source' q _ := toSphere_third_ne q
  map_target' _ _ := mem_univ _
  left_inv' q _ := toPlane_toSphere q
  right_inv' _ hv := toSphere_toPlane hv
  open_source := isOpen_univ
  open_target := isOpen_ne_fun ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
    continuous_const
  contMDiffOn_toFun := contMDiff_toSphere.contMDiffOn
  contMDiffOn_invFun _ hv := (contMDiffAt_toPlane hv).contMDiffWithinAt

/-- The inverse stereographic projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_toSphere :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ toSphere := fun q =>
  ⟨northDiffeo, mem_univ q, fun _ _ => rfl⟩

/-- The stereographic projection is a local diffeomorphism off the south pole. -/
theorem isLocalDiffeomorphAt_toPlane {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hv : (v : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1) :
    IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ toPlane v :=
  ⟨northDiffeo.symm, hv, fun _ _ => rfl⟩

/-- The third coordinate of the reflection in the equator. -/
theorem flipSphere_two_third (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (flipSphere 2 v : EuclideanSpace ℝ (Fin 3)) 2 = -(v : EuclideanSpace ℝ (Fin 3)) 2 := by
  rw [coe_flipSphere, negCoord_apply, if_pos rfl]

/-- The point centred at the south pole misses the north pole. -/
theorem southParam_third_ne (q : EuclideanSpace ℝ (Fin 2)) :
    (southParam q : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := by
  rw [southParam, flipSphere_two_third]
  exact fun h => toSphere_third_ne _ (neg_eq_iff_eq_neg.1 h)

/-- The two maps centred at the south pole are inverse on the plane. -/
theorem southCoord_southParam (q : EuclideanSpace ℝ (Fin 2)) : southCoord (southParam q) = q := by
  rw [southCoord, southParam, flipSphere_flipSphere, toPlane_toSphere]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [planeConj_apply]

/-- The two maps centred at the south pole are inverse off the north pole. -/
theorem southParam_southCoord {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hv : (v : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1) : southParam (southCoord v) = v := by
  have h : planeConj (planeConj (toPlane (flipSphere 2 v))) = toPlane (flipSphere 2 v) := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [planeConj_apply]
  rw [southParam, southCoord, h, toSphere_toPlane, flipSphere_flipSphere]
  rw [flipSphere_two_third]
  exact fun e => hv (neg_inj.1 e)

/-- The parametrisation centred at the south pole is a local diffeomorphism. -/
theorem isLocalDiffeomorph_southParam :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ southParam := fun q =>
  IsLocalDiffeomorphAt.comp _ _
    (planeConj.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph q)
    (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_toSphere _)
      ((flipSphere 2).isLocalDiffeomorph _))

/-- The coordinate centred at the south pole is a local diffeomorphism off the north pole. -/
theorem isLocalDiffeomorphAt_southCoord {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hv : (v : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1) :
    IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ southCoord v :=
  IsLocalDiffeomorphAt.comp _ _ ((flipSphere 2).isLocalDiffeomorph v)
    (IsLocalDiffeomorphAt.comp _ _
      (isLocalDiffeomorphAt_toPlane fun e => hv (by rwa [flipSphere_two_third, neg_inj] at e))
      (planeConj.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _))

/-- A parametrisation of the shape `q ↦ (1 + |q|²)⁻¹ (L q + (1 - |q|²) e)` is positive at `0`
exactly when `e` followed by the images under `L` of the standard basis is a positive basis. -/
theorem preservesAt_zero_of_coe_eq {f : EuclideanSpace ℝ (Fin 2) →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hf : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ f)
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (e : EuclideanSpace ℝ (Fin 3))
    (he : ∀ q, (f q : EuclideanSpace ℝ (Fin 3)) =
      (1 + ‖q‖ ^ 2)⁻¹ • (L q + (1 - ‖q‖ ^ 2) • e))
    (hdet : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![e, L (EuclideanSpace.single 0 1), L (EuclideanSpace.single 1 1)]) :
    (Orientation.euclidean 2).PreservesAt (sphereOrientation 2) f 0 := by
  refine (preservesAt_euclidean_sphereOrientation_iff 2
    ((hf 0).contMDiffAt.mdifferentiableAt (by simp))).2 ?_
  have hn : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => ‖q‖ ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin 2))).norm_sq
    simpa using h
  have hd : HasFDerivAt (fun q => (f q : EuclideanSpace ℝ (Fin 3))) L 0 := by
    simp only [he]
    have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => (1 + ‖q‖ ^ 2)⁻¹)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
      have := (hasDerivAt_inv (show (1 + ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ≠ 0 by
        simp)).comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 2)) (hn.const_add 1)
      simpa [Function.comp_def] using this
    have h := h1.smul (L.hasFDerivAt.add (((hasFDerivAt_const (1 : ℝ) 0).sub hn).smul_const e))
    refine h.congr_fderiv ?_
    ext v
    simp
  rw [hd.fderiv, he]
  convert hdet using 2
  ext j : 1
  refine Fin.cases ?_ (fun k => ?_) j
  · simp
  · fin_cases k <;> rfl

/-- The determinant in the standard basis of space. -/
theorem det_basisFun_three (a b c : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![a, b, c] =
      a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 + a 1 * b 2 * c 0 + a 2 * b 0 * c 1 -
        a 2 * b 1 * c 0 := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply]
  ring

/-- The inverse stereographic projection preserves orientation. -/
theorem preserves_toSphere :
    (Orientation.euclidean 2).Preserves (sphereOrientation 2) toSphere := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q => !₂[2 * q 0, 2 * q 1, 0]
        map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring }
  refine Orientation.preserves_of_connected isLocalDiffeomorph_toSphere (x₀ := 0)
    (preservesAt_zero_of_coe_eq isLocalDiffeomorph_toSphere L (EuclideanSpace.single 2 1)
      (fun q => ?_) ?_)
  · rw [coe_toSphere]
    congr 1
    ext i
    fin_cases i <;> simp [L]
  · rw [det_basisFun_three]
    simp [L]

/-- The parametrisation centred at the south pole preserves orientation. -/
theorem preserves_southParam :
    (Orientation.euclidean 2).Preserves (sphereOrientation 2) southParam := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q => !₂[2 * q 0, -(2 * q 1), 0]
        map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring }
  refine Orientation.preserves_of_connected isLocalDiffeomorph_southParam (x₀ := 0)
    (preservesAt_zero_of_coe_eq isLocalDiffeomorph_southParam L (-EuclideanSpace.single 2 1)
      (fun q => ?_) ?_)
  · ext i
    rw [southParam, coe_flipSphere, negCoord_apply, coe_toSphere, LinearIsometryEquiv.norm_map,
      planeConj_apply]
    fin_cases i <;> simp [L]
  · rw [det_basisFun_three]
    simp [L]

/-- On the north parametrisation the south coordinate is the inversion with reflection. -/
theorem southCoord_toSphere {a : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0) :
    southCoord (toSphere a) = planeConj ((‖a‖ ^ 2)⁻¹ • a) := by
  rw [southCoord, ← flipSphere_toSphere ha, flipSphere_flipSphere, toPlane_toSphere]

end CircleSurgery

/-- The product `S² × S²` is glued from two tubes by `G (s, θ) = s`. -/
theorem isTwoTubeModel_sphereProduct :
    IsTwoTubeModel Prod.fst ((sphereOrientation 2).prod (sphereOrientation 2))
      (Prod.map id toSphere) (Prod.map id southParam) where
  smooth₁ p := IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph p.1) (isLocalDiffeomorph_toSphere p.2)
  smooth₂ p := IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph p.1) (isLocalDiffeomorph_southParam p.2)
  injective₁ := injective_id.prodMap (LeftInverse.injective toPlane_toSphere)
  injective₂ := injective_id.prodMap (LeftInverse.injective southCoord_southParam)
  preserves₁ := Orientation.Preserves.prodMap (fun x => Orientation.preservesAt_id _ x)
    preserves_toSphere mdifferentiable_id
    (fun x => (isLocalDiffeomorph_toSphere x).contMDiffAt.mdifferentiableAt (by simp))
  preserves₂ := Orientation.Preserves.prodMap (fun x => Orientation.preservesAt_id _ x)
    preserves_southParam mdifferentiable_id
    (fun x => (isLocalDiffeomorph_southParam x).contMDiffAt.mdifferentiableAt (by simp))
  compl₁ := by
    have h0 : (southParam 0 : EuclideanSpace ℝ (Fin 3)) 2 = -1 := by
      rw [southParam, flipSphere_two_third, map_zero, coe_toSphere]
      simp
    ext ⟨s, v⟩
    simp only [mem_compl_iff, range_prodMap, range_id, mem_prod, mem_univ, true_and, mem_image,
      Prod.exists, Prod.map_apply, id_eq, Prod.mk.injEq, mem_singleton_iff]
    constructor
    · intro hv
      refine ⟨s, 0, rfl, rfl, ?_⟩
      have h1 : (v : EuclideanSpace ℝ (Fin 3)) 2 = -1 :=
        by_contra fun h => hv ⟨_, toSphere_toPlane h⟩
      have h2 : (v : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := by rw [h1]; norm_num
      rw [← southParam_southCoord h2]
      congr 1
      rw [eq_comm, southCoord]
      refine (congrArg planeConj ?_).trans (map_zero planeConj)
      have := norm_sq_toPlane (v := flipSphere 2 v) (by rw [flipSphere_two_third, h1]; norm_num)
      rw [flipSphere_two_third, h1] at this
      simpa using this
    · rintro ⟨_, _, rfl, rfl, rfl⟩ ⟨q, hq⟩
      exact toSphere_third_ne q (by rw [hq, h0])
  compl₂ := by
    have h0 : (toSphere 0 : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
      rw [coe_toSphere]
      simp
    ext ⟨s, v⟩
    simp only [mem_compl_iff, range_prodMap, range_id, mem_prod, mem_univ, true_and, mem_image,
      Prod.exists, Prod.map_apply, id_eq, Prod.mk.injEq, mem_singleton_iff]
    constructor
    · intro hv
      refine ⟨s, 0, rfl, rfl, ?_⟩
      have h1 : (v : EuclideanSpace ℝ (Fin 3)) 2 = 1 :=
        by_contra fun h => hv ⟨_, southParam_southCoord h⟩
      have h2 : (v : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1 := by rw [h1]; norm_num
      rw [← toSphere_toPlane h2]
      congr 1
      have := norm_sq_toPlane h2
      rw [h1] at this
      exact (by simpa using this : toPlane v = 0).symm
    · rintro ⟨_, _, rfl, rfl, rfl⟩ ⟨q, hq⟩
      exact southParam_third_ne q (by rw [hq, h0])
  glue s θ t ht := by
    refine Prod.ext rfl ?_
    show southParam (t⁻¹ • circleVector θ⁻¹) = toSphere (t • circleVector θ)
    have hne : circleVector θ ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_circleVector]
      exact one_ne_zero
    rw [southParam, map_smul, planeConj_circleVector,
      ← flipSphere_toSphere (smul_ne_zero ht.ne' hne), norm_smul, norm_circleVector,
      Real.norm_of_nonneg ht.le, mul_one, smul_smul]
    congr 3
    field_simp

end Manifold
