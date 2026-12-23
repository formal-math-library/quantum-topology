/-
The complement of a great circle of the 3-sphere as the sphere minus a point times the circle.
-/
import Canon.Lemmas.CGP.PlaneChart
import Canon.Lemmas.CGP.SphereReflection
import Canon.Lemmas.Kirby.FennRourkeWitness
import Canon.Lemmas.Kirby.UnknotTrace
import Canon.Lemmas.Knot.SphereTubeOrientation
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold3.MappingTorus.Thickening
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.UnknotSurgery
import Canon.Lemmas.Skein.SurfaceChart

/-!
# The complement of a great circle and `S² × S¹`

The complement of the great circle `w = 0` of the unit sphere of `ℂ²` is carried to
`(S² ∖ {(0, 1, 0)}) × S¹` by `(z, w) ↦ (F (z / (2 |w|)), w / |w|)`, where `F` is the inverse of
the stereographic projection from the point `(0, 1, 0)`, which takes `-1`, `i` and `1` to
`(-1, 0, 0)`, `(0, 0, 1)` and `(1, 0, 0)`.  The map preserves orientation, the sphere first.

## Main definitions and results

* `CGP.frontPoint`: the map `F`; `CGP.range_frontPoint`, `CGP.isOpenEmbedding_frontPoint`.
* `CGP.frontExp c`: the map `(t, ξ) ↦ (F (c ξ), exp (i t))`; `CGP.preserves_frontExp`.
* `CGP.axisProd`: the map of the complement of the great circle, on the whole 3-sphere;
  `CGP.axisProd_complMap`, `CGP.isOpenEmbedding_axisProd`, `CGP.preservesAt_axisProd`.
* `CGP.backExp c`: the solid torus `(t, ζ) ↦ (F (1 / conj (c ζ)), exp (- i t))` around the missing
  circle.

This file contains lemmas and the auxiliary objects they are about.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace CGP

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The point `(2 a, a² + b² - 1, 2 b) / (1 + a² + b²)` of the unit sphere of space, whose
stereographic projection from `(0, 1, 0)` is `a + b i`. -/
def frontVector (ζ : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (1 + Complex.normSq ζ)⁻¹ • !₂[2 * ζ.re, Complex.normSq ζ - 1, 2 * ζ.im]

theorem frontVector_apply_zero (ζ : ℂ) :
    frontVector ζ 0 = 2 * ζ.re / (1 + Complex.normSq ζ) := by
  simp [frontVector, div_eq_inv_mul]

theorem frontVector_apply_one (ζ : ℂ) :
    frontVector ζ 1 = (Complex.normSq ζ - 1) / (1 + Complex.normSq ζ) := by
  simp [frontVector, div_eq_inv_mul]

theorem frontVector_apply_two (ζ : ℂ) :
    frontVector ζ 2 = 2 * ζ.im / (1 + Complex.normSq ζ) := by
  simp [frontVector, div_eq_inv_mul]

/-- The half-turn of space `(x, y, z) ↦ (x, -z, y)` which takes the top `(0, 0, 1)` to the back
`(0, -1, 0)`. -/
def tiltMap : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, -v 2, v 1]
      map_add' := fun v v' => by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun a v => by
        ext i
        fin_cases i <;> simp }

theorem tiltMap_apply (v : EuclideanSpace ℝ (Fin 3)) : tiltMap v = !₂[v 0, -v 2, v 1] := rfl

/-- The quarter turn `tiltMap` has determinant `1`. -/
theorem det_tiltMap :
    LinearMap.det (tiltMap : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, tiltMap_apply]

/-- The vector `frontVector` is the point of the same stereographic coordinates for the
projection from the bottom, tilted. -/
theorem frontVector_eq_tiltMap (ζ : ℂ) :
    frontVector ζ = tiltMap (stereoVector ζ.re ζ.im) := by
  have h : (0 : ℝ) < 1 + Complex.normSq ζ := by
    have := Complex.normSq_nonneg ζ
    linarith
  rw [tiltMap_apply]
  ext i
  fin_cases i <;>
    simp [frontVector_apply_zero, frontVector_apply_one, frontVector_apply_two,
      stereoVector_apply_zero, stereoVector_apply_one, stereoVector_apply_two,
      Complex.normSq_apply] <;> ring

theorem norm_frontVector (ζ : ℂ) : ‖frontVector ζ‖ = 1 := by
  have h : (0 : ℝ) < 1 + Complex.normSq ζ := by
    have := Complex.normSq_nonneg ζ
    linarith
  have hsum : ‖frontVector ζ‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, frontVector_apply_zero, frontVector_apply_one,
      frontVector_apply_two]
    field_simp
    rw [Complex.normSq_apply]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsum

/-- The inverse of the stereographic projection of the sphere from the point `(0, 1, 0)`. -/
def frontPoint (ζ : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨frontVector ζ, mem_sphere_zero_iff_norm.2 (norm_frontVector ζ)⟩

@[simp] theorem coe_frontPoint (ζ : ℂ) :
    (frontPoint ζ : EuclideanSpace ℝ (Fin 3)) = frontVector ζ := rfl

/-- The stereographic projection of a point of the sphere from `(0, 1, 0)`. -/
def frontProj (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℂ :=
  ⟨(x : EuclideanSpace ℝ (Fin 3)) 0 / (1 - (x : EuclideanSpace ℝ (Fin 3)) 1),
    (x : EuclideanSpace ℝ (Fin 3)) 2 / (1 - (x : EuclideanSpace ℝ (Fin 3)) 1)⟩

theorem frontVector_one_ne_one (ζ : ℂ) : frontVector ζ 1 ≠ 1 := by
  have h : (0 : ℝ) < 1 + Complex.normSq ζ := by
    have := Complex.normSq_nonneg ζ
    linarith
  rw [frontVector_apply_one, Ne, div_eq_one_iff_eq h.ne']
  linarith

theorem frontProj_frontPoint (ζ : ℂ) : frontProj (frontPoint ζ) = ζ := by
  have h : (0 : ℝ) < 1 + Complex.normSq ζ := by
    have := Complex.normSq_nonneg ζ
    linarith
  apply Complex.ext <;>
    simp only [frontProj, coe_frontPoint, frontVector_apply_zero, frontVector_apply_one,
      frontVector_apply_two] <;>
    field_simp <;> ring

theorem frontPoint_injective : Function.Injective frontPoint :=
  Function.LeftInverse.injective frontProj_frontPoint

/-- A point of the sphere other than `(0, 1, 0)` has its stereographic projection as preimage. -/
theorem frontPoint_frontProj {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : (x : EuclideanSpace ℝ (Fin 3)) 1 ≠ 1) : frontPoint (frontProj x) = x := by
  set X := (x : EuclideanSpace ℝ (Fin 3)) 0
  set Y := (x : EuclideanSpace ℝ (Fin 3)) 1
  set Z := (x : EuclideanSpace ℝ (Fin 3)) 2
  have hsum : X ^ 2 + Y ^ 2 + Z ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 3))
    rw [show ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 by simp, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    linarith
  have h1 : 1 - Y ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have hY : 0 < 1 - Y := by
    refine lt_of_le_of_ne ?_ h1.symm
    nlinarith [sq_nonneg X, sq_nonneg Z]
  have hN : Complex.normSq (frontProj x) = (1 + Y) / (1 - Y) := by
    rw [Complex.normSq_apply]
    show X / (1 - Y) * (X / (1 - Y)) + Z / (1 - Y) * (Z / (1 - Y)) = _
    field_simp
    linarith [hsum, show (1 + Y) * (1 - Y) = 1 - Y ^ 2 by ring]
  apply Subtype.ext
  ext i
  fin_cases i
  · show frontVector (frontProj x) 0 = X
    rw [frontVector_apply_zero, hN]
    show 2 * (X / (1 - Y)) / _ = _
    field_simp
    ring
  · show frontVector (frontProj x) 1 = Y
    rw [frontVector_apply_one, hN]
    field_simp
    ring
  · show frontVector (frontProj x) 2 = Z
    rw [frontVector_apply_two, hN]
    show 2 * (Z / (1 - Y)) / _ = _
    field_simp
    ring

/-- The inverse projection reaches all points but `(0, 1, 0)`. -/
theorem range_frontPoint :
    range frontPoint =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | (x : EuclideanSpace ℝ (Fin 3)) 1 ≠ 1} := by
  ext x
  constructor
  · rintro ⟨ζ, rfl⟩
    exact frontVector_one_ne_one ζ
  · exact fun hx => ⟨frontProj x, frontPoint_frontProj hx⟩

theorem contDiff_frontVector : ContDiff ℝ ∞ frontVector := by
  unfold frontVector
  have hre : ContDiff ℝ ∞ fun ζ : ℂ => ζ.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun ζ : ℂ => ζ.im := Complex.imCLM.contDiff
  have hn : ContDiff ℝ ∞ fun ζ : ℂ => Complex.normSq ζ := by
    simp only [Complex.normSq_apply]
    exact (hre.mul hre).add (him.mul him)
  refine (ContDiff.inv (contDiff_const.add hn) fun ζ => ?_).smul ?_
  · have := Complex.normSq_nonneg ζ
    positivity
  · rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const.mul hre
    · exact hn.sub contDiff_const
    · exact contDiff_const.mul him

theorem contMDiff_frontPoint : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ frontPoint :=
  ContMDiff.codRestrict_sphere (n := 2) contDiff_frontVector.contMDiff fun ζ =>
    mem_sphere_zero_iff_norm.2 (norm_frontVector ζ)

/-- The inverse projection is an open embedding of the plane. -/
theorem isOpenEmbedding_frontPoint : Topology.IsOpenEmbedding frontPoint := by
  have hcont : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x : EuclideanSpace ℝ (Fin 3)) 1 := by fun_prop
  have hopen : IsOpen (range frontPoint) := by
    rw [range_frontPoint]
    exact isOpen_ne_fun hcont continuous_const
  have hproj : ContinuousOn frontProj (range frontPoint) := by
    rw [range_frontPoint]
    have h0 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (x : EuclideanSpace ℝ (Fin 3)) 0 := by fun_prop
    have h2 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (x : EuclideanSpace ℝ (Fin 3)) 2 := by fun_prop
    have hd : ContinuousOn (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        1 - (x : EuclideanSpace ℝ (Fin 3)) 1)
        {x | (x : EuclideanSpace ℝ (Fin 3)) 1 ≠ 1} :=
      (continuous_const.sub hcont).continuousOn
    have hne : ∀ x ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        (x : EuclideanSpace ℝ (Fin 3)) 1 ≠ 1}, 1 - (x : EuclideanSpace ℝ (Fin 3)) 1 ≠ 0 :=
      fun x hx => sub_ne_zero.2 (Ne.symm hx)
    have he : frontProj = fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (((x : EuclideanSpace ℝ (Fin 3)) 0 /
        (1 - (x : EuclideanSpace ℝ (Fin 3)) 1) : ℝ) : ℂ) + (((x : EuclideanSpace ℝ (Fin 3)) 2 /
        (1 - (x : EuclideanSpace ℝ (Fin 3)) 1) : ℝ) : ℂ) * Complex.I := by
      funext x
      exact (Complex.re_add_im (frontProj x)).symm
    rw [he]
    exact (Complex.continuous_ofReal.comp_continuousOn (h0.continuousOn.div hd hne)).add
      ((Complex.continuous_ofReal.comp_continuousOn (h2.continuousOn.div hd hne)).mul
        continuousOn_const)
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    contMDiff_frontPoint.continuous frontPoint_injective fun U hU => ?_
  have himage : frontPoint '' U = range frontPoint ∩ frontProj ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      exact ⟨mem_range_self ζ, by rwa [mem_preimage, frontProj_frontPoint]⟩
    · rintro ⟨⟨ζ, rfl⟩, hζ⟩
      exact ⟨ζ, by rwa [mem_preimage, frontProj_frontPoint] at hζ, rfl⟩
  rw [himage]
  exact hproj.isOpen_inter_preimage hopen hU

/-- The inverse projection of the plane scaled by `c`, on the Euclidean plane. -/
def frontPlane (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  frontPoint ((c : ℂ) * ⟨u 0, u 1⟩)

theorem contMDiff_frontPlane (c : ℝ) : ContMDiff (𝓡 2) (𝓡 2) ∞ (frontPlane c) := by
  have h : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 2) => (c : ℂ) * (⟨u 0, u 1⟩ : ℂ) := by
    have e : (fun u : EuclideanSpace ℝ (Fin 2) => (c : ℂ) * (⟨u 0, u 1⟩ : ℂ)) =
        fun u => (c : ℂ) * (((u 0 : ℝ) : ℂ) + ((u 1 : ℝ) : ℂ) * Complex.I) := by
      funext u
      congr 1
      apply Complex.ext <;> simp
    rw [e]
    exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)).mul contDiff_const))
  exact contMDiff_frontPoint.comp h.contMDiff

/-- The scaled inverse projection preserves the orientations of the plane and of the sphere. -/
theorem preserves_frontPlane {c : ℝ} (hc : c ≠ 0) :
    (Manifold.Orientation.euclidean 2).Preserves (Manifold.sphereOrientation 2) (frontPlane c) := by
  intro x
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    ((contMDiff_frontPlane c).mdifferentiableAt (by simp))]
  set d : EuclideanSpace ℝ (Fin 2) := (1 + c⁻¹) • EuclideanSpace.single 0 1 with hd
  have hfun : (fun y => (frontPlane c y : EuclideanSpace ℝ (Fin 3))) =
      fun y => tiltMap (planeMap c (y + d)) := by
    funext y
    rw [frontPlane, coe_frontPoint, frontVector_eq_tiltMap, planeMap_eq]
    congr 2
    · simp [hd]
      field_simp
      ring
    · simp [hd]
  have hder : HasFDerivAt (fun y => tiltMap (planeMap c (y + d)))
      (tiltMap.comp (fderiv ℝ (planeMap c) (x + d))) x := by
    have h1 : HasFDerivAt (planeMap c) (fderiv ℝ (planeMap c) (x + d)) (x + d) :=
      ((contDiff_planeMap c).differentiable (by simp) (x + d)).hasFDerivAt
    have h2 : HasFDerivAt (fun y => planeMap c (y + d)) (fderiv ℝ (planeMap c) (x + d)) x :=
      (hasFDerivAt_comp_add_right d).2 h1
    exact tiltMap.hasFDerivAt.comp x h2
  rw [hfun, hder.fderiv]
  obtain ⟨c₀, c₁, h0, h1⟩ := exists_fderiv_planeMap c (x + d)
  have hx : (frontPlane c x : EuclideanSpace ℝ (Fin 3)) = tiltMap (planeMap c (x + d)) :=
    congrFun hfun x
  have hfam : (Fin.cons (frontPlane c x : EuclideanSpace ℝ (Fin 3)) fun j : Fin 2 =>
      (tiltMap.comp (fderiv ℝ (planeMap c) (x + d))) (EuclideanSpace.single j (1 : ℝ)) :
        Fin 3 → EuclideanSpace ℝ (Fin 3)) =
      (tiltMap : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘
        Fin.cons (planeMap c (x + d)) fun j : Fin 2 =>
          fderiv ℝ (planeMap c) (x + d) (EuclideanSpace.single j (1 : ℝ)) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact hx
    · rfl
  rw [hfam, Module.Basis.det_comp, det_tiltMap, one_mul,
    det_stereoVector_frame c (c * ((x + d) 0 - 1) - 1) (c * (x + d) 1) c₀ c₁ _
      (planeMap_eq c (x + d)) h0 h1]
  positivity

/-- The map `(t, ξ) ↦ (F (c ξ), exp (i t))`. -/
def frontExp (c : ℝ) (p : ℝ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  (frontPoint ((c : ℂ) * p.2), Circle.exp p.1)

theorem contMDiff_frontExp (c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) ((𝓡 2).prod (𝓡 1)) ∞ (frontExp c) :=
  (contMDiff_frontPoint.comp (contDiff_const.mul contDiff_snd).contMDiff).prodMk
    (contMDiff_circleExp.comp contDiff_fst.contMDiff)

theorem isOpenMap_frontExp {c : ℝ} (hc : c ≠ 0) : IsOpenMap (frontExp c) := by
  have hm : IsOpenMap fun ξ : ℂ => (c : ℂ) * ξ :=
    (Homeomorph.mulLeft₀ (c : ℂ) (Complex.ofReal_ne_zero.2 hc)).isOpenMap
  have hf : IsOpenMap (frontPoint ∘ fun ξ : ℂ => (c : ℂ) * ξ) :=
    isOpenEmbedding_frontPoint.isOpenMap.comp hm
  have h1 : IsOpenMap (Prod.map (frontPoint ∘ fun ξ : ℂ => (c : ℂ) * ξ) Circle.exp) :=
    hf.prodMap isLocalHomeomorph_circleExp.isOpenMap
  have he : frontExp c =
      Prod.map (frontPoint ∘ fun ξ : ℂ => (c : ℂ) * ξ) Circle.exp ∘ Prod.swap := rfl
  rw [he]
  exact h1.comp (Homeomorph.prodComm ℝ ℂ).isOpenMap

/-- The coordinates `(t, a + b i) ↦ (a, b, t)`. -/
def planeLast : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p.2.re, p.2.im, p.1]
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun a p => by
        ext i
        fin_cases i <;> simp }

theorem planeLast_apply (p : ℝ × ℂ) : planeLast p = !₂[p.2.re, p.2.im, p.1] := rfl

/-- The map `(t, ξ) ↦ (F (c ξ), exp (i t))` carries the orientation of `ℝ × ℂ` to that of
`S² × S¹`. -/
theorem preserves_frontExp {c : ℝ} (hc : c ≠ 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) (frontExp c) := by
  intro p
  have hL : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.euclidean 3) planeLast p := by
    refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
      Manifold3.finrank_real_prod_complex (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
      (Manifold3.realComplexBasis : Module.Basis (Fin 3) ℝ (ℝ × ℂ))
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis :
        Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) ?_ ?_ ?_
    · exact Manifold3.stdOrientationRealComplex_eq
    · exact (Module.Basis.orientation_reindex ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).symm
    · rw [mfderiv_eq_fderiv, planeLast.fderiv]
      have hdet : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i : Fin 3 =>
          planeLast (Manifold3.realComplexBasis i)) = 1 := by
        rw [Module.Basis.det_apply, Matrix.det_fin_three]
        simp [Module.Basis.toMatrix_apply, Manifold3.realComplexBasis_zero,
          Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, planeLast_apply]
      exact lt_of_lt_of_eq one_pos hdet.symm
  have hsplit := Skein.preserves_splitEuclidean (planeLast p)
  have hmap : ((Manifold.Orientation.euclidean 2).prod Manifold3.realLine).Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation)
      (Prod.map (frontPlane c) Circle.exp) :=
    (preserves_frontPlane hc).prodMap Surface.preserves_circleExp
      ((contMDiff_frontPlane c).mdifferentiable (by simp))
      ((contMDiff_circleExp (m := 1)).mdifferentiable one_ne_zero)
  have hfun : frontExp c = Prod.map (frontPlane c) Circle.exp ∘
      (fun q : EuclideanSpace ℝ (Fin 3) =>
        ((!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2)), q 2)) ∘ planeLast := by
    funext q
    simp [frontExp, frontPlane, planeLast_apply]
  rw [hfun]
  have hs := (Skein.hasMFDerivAt_splitEuclidean (planeLast p)).mdifferentiableAt
  have hl : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) planeLast p :=
    planeLast.differentiableAt.mdifferentiableAt
  exact Manifold.Orientation.PreservesAt.comp (hmap _)
    (Manifold.Orientation.PreservesAt.comp hsplit hL hs hl)
    (((contMDiff_frontPlane c).mdifferentiableAt (by simp)).prodMap'
      ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero))
    (hs.comp p hl)

/-- Two parameters with the same image have the same disc coordinate, and their times differ by
a multiple of `2π`. -/
theorem frontExp_injective {c : ℝ} (hc : c ≠ 0) {p q : ℝ × ℂ}
    (h : frontExp c p = frontExp c q) :
    p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi) := by
  have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc)
    (frontPoint_injective (congrArg Prod.fst h))
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
  exact ⟨h1, m, by rw [hm]; ring⟩

open Knot.SphereTube Manifold3.UnknotSurgery

/-- The map `(z, w) ↦ (F (z / (2 |w|)), w / |w|)` of the 3-sphere to `S² × S¹`; it matters off
the great circle `w = 0` only. -/
def axisProd (x : S3) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  (frontPoint (((1 / 2 : ℝ) : ℂ) * (zCoord (x : EuclideanSpace ℝ (Fin 4)) /
    (‖wCoord (x : EuclideanSpace ℝ (Fin 4))‖ : ℂ))),
    Circle.exp (Complex.arg (wCoord (x : EuclideanSpace ℝ (Fin 4)))))

/-- In the parametrization `(t, ξ) ↦ (ξ, e^{it}) / √(1 + |ξ|²)` of the complement of the great
circle the map is `(t, ξ) ↦ (F (ξ / 2), exp (i t))`. -/
theorem axisProd_complMap (p : ℝ × ℂ) :
    axisProd (complMap p : S3) = frontExp (1 / 2) p := by
  have hρ := inv_pos.2 (rho_pos p)
  have hρc : (((rho p)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hc : ((complMap p : greatCircle.complement) : S3).1 = swapFun (tubeFun 0 p) := rfl
  refine Prod.ext ?_ ?_
  · show frontPoint _ = frontPoint _
    congr 2
    rw [hc, swapFun, zCoord_ofCoords, wCoord_ofCoords, norm_zCoord_tubeFun, wCoord_tubeFun,
      twist_zero]
    exact mul_div_cancel_left₀ _ hρc
  · show Circle.exp _ = Circle.exp _
    have hw : wCoord ((complMap p : greatCircle.complement) : S3).1 =
        (((rho p)⁻¹ : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I) := by
      rw [hc, swapFun, wCoord_ofCoords, zCoord_tubeFun]
    apply Circle.ext
    rw [Circle.coe_exp, Circle.coe_exp, ← phase_eq_exp_arg (wCoord_ne_zero _), hw,
      phase_real_mul hρ]
    simp [phase, Complex.norm_exp_ofReal_mul_I]

/-- Off the great circle the map is smooth. -/
theorem contMDiff_axisProd :
    ContMDiff (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ fun y : greatCircle.complement => axisProd y := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun y : greatCircle.complement => ((y : S3) : EuclideanSpace ℝ (Fin 4))) :=
    (contMDiff_coe_sphere (n := 3) (m := ∞)).comp contMDiff_subtype_val
  have hq : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 4) =>
      ((1 / 2 : ℝ) : ℂ) * (zCoord v / (‖wCoord v‖ : ℂ))) {v | wCoord v ≠ 0} := by
    intro v hv
    have hn : ContDiffAt ℝ ∞ (fun v => ((‖wCoord v‖ : ℝ) : ℂ)) v :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp v
        ((contDiffAt_norm ℝ hv).comp v contDiff_wCoord.contDiffAt)
    have hn0 : ((‖wCoord v‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
    simp only [div_eq_mul_inv]
    exact (contDiffAt_const.mul (contDiff_zCoord.contDiffAt.mul (hn.inv hn0))).contDiffWithinAt
  have hp : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 4) => phase (wCoord v))
      {v | wCoord v ≠ 0} := fun v hv =>
    ((contDiffAt_phase hv).comp v contDiff_wCoord.contDiffAt).contDiffWithinAt
  have hmem : ∀ y : greatCircle.complement,
      phase (wCoord ((y : S3) : EuclideanSpace ℝ (Fin 4))) ∈ sphere (0 : ℂ) 1 := fun y =>
    mem_sphere_zero_iff_norm.2 (norm_phase (wCoord_ne_zero y))
  have h2 := (hp.contMDiffOn.comp_contMDiff hι wCoord_ne_zero).codRestrict_sphere (n := 1) hmem
  refine (contMDiff_frontPoint.comp
    (hq.contMDiffOn.comp_contMDiff hι wCoord_ne_zero)).prodMk ?_
  refine ContMDiff.congr h2 fun y => ?_
  exact Circle.ext (by
    rw [Circle.coe_exp, ← phase_eq_exp_arg (wCoord_ne_zero y)]
    rfl)

/-- Two points off the great circle with the same image are equal. -/
theorem injective_axisProd :
    Function.Injective fun y : greatCircle.complement => axisProd y := by
  intro x y h
  obtain ⟨p, rfl⟩ := surjective_complMap x
  obtain ⟨q, rfl⟩ := surjective_complMap y
  have h' : frontExp (1 / 2) p = frontExp (1 / 2) q := by
    rw [← axisProd_complMap, ← axisProd_complMap]
    exact h
  obtain ⟨hw, k, hk⟩ := frontExp_injective (by norm_num) h'
  have hp : p = (q.1 + k * (2 * Real.pi), q.2) := Prod.ext (by linarith) hw
  have htube : tubeFun 0 p = tubeFun 0 q := by
    rw [hp]
    unfold tubeFun Knot.SphereTube.twist rho
    simp [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact Subtype.ext (Subtype.ext (congrArg swapFun htube))

/-- Off the great circle the map is an open embedding. -/
theorem isOpenEmbedding_axisProd :
    Topology.IsOpenEmbedding fun y : greatCircle.complement => axisProd y := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    contMDiff_axisProd.continuous injective_axisProd fun U hU => ?_
  rw [← Set.image_preimage_eq U surjective_complMap, Set.image_image]
  have h : (fun p => axisProd (complMap p : S3)) = frontExp (1 / 2) := funext axisProd_complMap
  rw [h]
  exact isOpenMap_frontExp (by norm_num) _ (hU.preimage continuous_complMap)

/-- Off the great circle the map preserves orientation. -/
theorem preservesAt_axisProd {x : S3} (hx : x ∈ greatCircle.complement) :
    (Manifold.sphereOrientation 3).PreservesAt
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) axisProd x := by
  obtain ⟨p, hp⟩ := surjective_complMap ⟨x, hx⟩
  have hxp : ((complMap p : greatCircle.complement) : S3) = x := congrArg Subtype.val hp
  set j : ℝ × ℂ → S3 := fun q => Kirby.swapDiffeomorph (tube 0 0 q) with hjdef
  have hq : ∀ q, j q = ((complMap q : greatCircle.complement) : S3) := fun q => by
    refine Subtype.ext ?_
    change Manifold.swapPairs (tubeFun 0 q) = swapFun (tubeFun 0 q)
    rw [Manifold.swapPairs_apply]
    ext i
    fin_cases i <;> simp [swapFun, ofCoords, zCoord, wCoord]
  have htd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (tube 0 0) p :=
    ((tube 0).contMDiff_self 0).mdifferentiableAt (by simp)
  have hjd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) j p :=
    (Kirby.swapDiffeomorph.mdifferentiable (by simp) _).comp p htd
  have hj : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.sphereOrientation 3) j p :=
    Manifold.Orientation.PreservesAt.comp (Kirby.preserves_swapDiffeomorph _)
      (preserves_sphereOrientation 0 0 p) (Kirby.swapDiffeomorph.mdifferentiable (by simp) _) htd
  have hψj : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) (axisProd ∘ j) p := by
    have h : axisProd ∘ j = frontExp (1 / 2) := by
      funext q
      rw [Function.comp_apply, hq, axisProd_complMap]
    rw [h]
    exact preserves_frontExp (by norm_num) p
  have hjp : j p = x := (hq p).trans hxp
  have hψd : MDifferentiableAt (𝓡 3) ((𝓡 2).prod (𝓡 1)) axisProd (j p) := by
    rw [hjp]
    exact (contMDiffAt_subtype_iff.1
      (contMDiff_axisProd.contMDiffAt (x := ⟨x, hx⟩))).mdifferentiableAt (by simp)
  rw [← hjp]
  exact Manifold.Orientation.PreservesAt.of_comp_right hj hψj hψd hjd

/-- The exchange of the two sides of `S² × S¹`: the reflection of the sphere in the plane
`y = 0` and the inversion of the circle. -/
def flipProd :
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), (𝓡 2).prod (𝓡 1)⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
  (sphereIsometry (axisReflection 1)).prodCongr Manifold.circleInversion

/-- The exchange of the two sides preserves orientation. -/
theorem preserves_flipProd :
    ((Manifold.sphereOrientation 2).prod Surface.circleOrientation).Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) flipProd := by
  have h1 : (Manifold.sphereOrientation 2).Preserves (-Manifold.sphereOrientation 2)
      (sphereIsometry (axisReflection 1)) :=
    (reverses_sphereIsometry_iff _).2 (by rw [det_axisReflection]; norm_num)
  have h := h1.prodMap Surface.reverses_circleOrientation_inv
    ((sphereIsometry (axisReflection 1)).mdifferentiable (by simp))
    (Manifold.circleInversion.mdifferentiable (by simp))
  rw [Manifold.Orientation.neg_prod_neg] at h
  exact h

/-- The solid torus `(t, ζ) ↦ (F (1 / conj (c ζ)), exp (- i t))` of `S² × S¹` around the circle
over the point `(0, 1, 0)`. -/
def backExp (c : ℝ) (p : ℝ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  flipProd (frontExp c p)

theorem contMDiff_backExp (c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) ((𝓡 2).prod (𝓡 1)) ∞ (backExp c) :=
  flipProd.contMDiff.comp (contMDiff_frontExp c)

theorem preserves_backExp {c : ℝ} (hc : c ≠ 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) (backExp c) := fun p =>
  Manifold.Orientation.PreservesAt.comp (preserves_flipProd _) (preserves_frontExp hc p)
    (flipProd.mdifferentiable (by simp) _)
    ((contMDiff_frontExp c).mdifferentiableAt (by simp))

theorem axisReflection_one_apply (v : EuclideanSpace ℝ (Fin 3)) :
    axisReflection 1 v = !₂[v 0, -v 1, v 2] := by
  have hv : v = EuclideanSpace.single 0 (v 0) + EuclideanSpace.single 1 (v 1) +
      EuclideanSpace.single 2 (v 2) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_add, axisReflection_single_of_ne (by decide),
    axisReflection_single_self, axisReflection_single_of_ne (by decide)]
  ext i
  fin_cases i <;> simp

/-- Off the core the solid torus is the map `F` at the inverse conjugate. -/
theorem backExp_of_ne_zero {c : ℝ} (hc : c ≠ 0) (t : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    backExp c (t, ζ) =
      (frontPoint ((starRingEnd ℂ ((c : ℂ) * ζ))⁻¹), Circle.exp (-t)) := by
  refine Prod.ext ?_ ?_
  · show sphereIsometry (axisReflection 1) (frontPoint ((c : ℂ) * ζ)) = _
    apply Subtype.ext
    rw [coe_sphereIsometry, coe_frontPoint, coe_frontPoint, axisReflection_one_apply]
    set a := (c : ℂ) * ζ with ha
    have hn : 0 < Complex.normSq a :=
      Complex.normSq_pos.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 hc) hζ)
    have hre : ((starRingEnd ℂ a)⁻¹).re = a.re / Complex.normSq a := by simp
    have him : ((starRingEnd ℂ a)⁻¹).im = a.im / Complex.normSq a := by simp
    have hsq : Complex.normSq ((starRingEnd ℂ a)⁻¹) = (Complex.normSq a)⁻¹ := by simp
    ext i
    fin_cases i <;>
      simp only [frontVector_apply_zero, frontVector_apply_one, frontVector_apply_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, hre, him, hsq] <;>
      field_simp <;> ring
  · show (Circle.exp t)⁻¹ = _
    rw [Circle.exp_neg]

/-- The core of the solid torus lies over `(0, 1, 0)`. -/
theorem backExp_zero_apply_one (c t : ℝ) :
    ((backExp c (t, 0)).1 : EuclideanSpace ℝ (Fin 3)) 1 = 1 := by
  show (sphereIsometry (axisReflection 1) (frontPoint ((c : ℂ) * 0)) :
    EuclideanSpace ℝ (Fin 3)) 1 = 1
  rw [coe_sphereIsometry, coe_frontPoint, axisReflection_one_apply]
  simp [frontVector_apply_one]

theorem backExp_injective {c : ℝ} (hc : c ≠ 0) {p q : ℝ × ℂ} (h : backExp c p = backExp c q) :
    p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi) :=
  frontExp_injective hc (flipProd.injective h)

/-- The image of the complement of the great circle and the solid torus cover `S² × S¹`. -/
theorem range_axisProd_union_range_backExp (c : ℝ) :
    range (fun y : greatCircle.complement => axisProd y) ∪ range (backExp c) = univ := by
  refine eq_univ_of_forall fun q => ?_
  by_cases hq : (q.1 : EuclideanSpace ℝ (Fin 3)) 1 = 1
  · obtain ⟨t, ht⟩ := Circle.exp_surjective (q.2)⁻¹
    refine Or.inr ⟨(t, 0), Prod.ext ?_ ?_⟩
    · show sphereIsometry (axisReflection 1) (frontPoint ((c : ℂ) * 0)) = q.1
      have hn : ‖(q.1 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by simp
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simp only [Real.norm_eq_abs, sq_abs, hq] at hn
      have h0 : (q.1 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
        nlinarith [sq_nonneg ((q.1 : EuclideanSpace ℝ (Fin 3)) 2)]
      have h2 : (q.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
        nlinarith [sq_nonneg ((q.1 : EuclideanSpace ℝ (Fin 3)) 0)]
      apply Subtype.ext
      rw [coe_sphereIsometry, coe_frontPoint, axisReflection_one_apply]
      ext i
      fin_cases i <;>
        simp [frontVector_apply_zero, frontVector_apply_one, frontVector_apply_two, hq, h0, h2]
    · show (Circle.exp t)⁻¹ = q.2
      rw [ht, inv_inv]
  · obtain ⟨t, ht⟩ := Circle.exp_surjective q.2
    refine Or.inl ⟨complMap (t, 2 * frontProj q.1), ?_⟩
    show axisProd _ = q
    rw [axisProd_complMap]
    refine Prod.ext ?_ ht
    show frontPoint (((1 / 2 : ℝ) : ℂ) * (2 * frontProj q.1)) = q.1
    rw [show ((1 / 2 : ℝ) : ℂ) * (2 * frontProj q.1) = frontProj q.1 by push_cast; ring]
    exact frontPoint_frontProj hq

end CGP
