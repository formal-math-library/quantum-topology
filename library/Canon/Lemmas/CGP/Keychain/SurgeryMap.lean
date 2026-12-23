/-
The surgery map of the round circle of the cube onto `S² × S¹`.
-/
import Canon.Lemmas.CGP.Keychain.FrontMap
import Canon.Lemmas.CGP.Keychain.Model
import Canon.Lemmas.CGP.Keychain.TubeShear
import Canon.Manifold3.SurgeryMap

/-!
# The surgery on the round circle of the cube, onto `S² × S¹`

In the straightened great-circle coordinates of `CGP.Keychain.straighten` the map
`(z, w) ↦ (F (z / (2 |w|)), w / |w|)` exhibits `S² × S¹` as the surgery on the round circle of
the cube along the zero-framed tube `CGP.Keychain.tube`.  The circle of slope `ρ ≤ 4` in the
half-plane of parameter `θ`, the preimage of `F (ρ / 2 · e^{2πiθ}) × S¹`, is given in closed
form.

## Main definitions and results

* `CGP.Keychain.surgeryMap`, `CGP.Keychain.isSurgeryMap_surgeryMap`.
* `CGP.Keychain.winding_surgeryMap_of_axis`: the winding on the axis of the round circle.
* `CGP.Keychain.surgeryMap_sphereChart_slope`: the map on the circles in the half-planes.

This file contains lemmas and the auxiliary objects they are about.
-/

open Set Metric RibbonGraphB Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

namespace Keychain

open Knot.SphereTube Manifold3.UnknotSurgery

/-- The identification of `S² × S¹` with `Keychain.Space` preserves orientation. -/
theorem preserves_ofProd :
    ((Manifold.sphereOrientation 2).prod Surface.circleOrientation).Preserves orientation
      ofProd := by
  intro p
  have h1 : ((Manifold.sphereOrientation 2).prod Surface.circleOrientation).PreservesAt
      ((Manifold.sphereOrientation 2).prod
        (OverHalfSpace.orientation 1 Surface.circleOrientation))
      (Prod.map (id : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _)
        (OverHalfSpace.diffeomorph 1 Circle ∞)) p :=
    Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ p.1)
      (ModelChange.preserves_equiv _ _ _ p.2) mdifferentiableAt_id
      ((OverHalfSpace.diffeomorph 1 Circle ∞).mdifferentiable (by simp) p.2)
  have h2 : ((Manifold.sphereOrientation 2).prod
      (OverHalfSpace.orientation 1 Surface.circleOrientation)).Preserves orientation
      (EuclideanProdOverHalfSpace.diffeomorph coord coord_inr_zero
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × OverHalfSpace 1 Circle) ∞) :=
    ModelChange.preserves_equiv _ _ _
  exact Manifold.Orientation.PreservesAt.comp
    (o' := (Manifold.sphereOrientation 2).prod
      (OverHalfSpace.orientation 1 Surface.circleOrientation))
    (g := EuclideanProdOverHalfSpace.diffeomorph coord coord_inr_zero
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × OverHalfSpace 1 Circle) ∞)
    (f := Prod.map (id : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _)
      (OverHalfSpace.diffeomorph 1 Circle ∞)) (h2 _) h1
    ((EuclideanProdOverHalfSpace.diffeomorph coord coord_inr_zero
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × OverHalfSpace 1 Circle) ∞).mdifferentiable
      (by simp) _)
    (mdifferentiableAt_id.prodMap'
      ((OverHalfSpace.diffeomorph 1 Circle ∞).mdifferentiable (by simp) p.2))

/-- The surgery map onto `S² × S¹`: the map `(z, w) ↦ (F (z / (2 |w|)), w / |w|)` in the
straightened great-circle coordinates.  Its values on the round link play no role. -/
def surgeryMap (y : S3) : Space :=
  ofProd (axisProd (straighten y))

theorem surgeryMap_comp_val :
    (fun y : roundLink.complement => surgeryMap y) =
      ofProd ∘ (fun y : greatCircle.complement => axisProd y) ∘ straightenComplement := rfl

/-- The solid torus glued in: around the circle over `(0, 1, 0)`, run backwards. -/
def newTorus (p : ℝ × ℂ) : Space :=
  ofProd (backExp (2 * shearScale) p)

theorem two_mul_shearScale_ne_zero : 2 * shearScale ≠ 0 :=
  mul_ne_zero two_ne_zero shearScale_pos.ne'

theorem contMDiffAt_surgeryMap {y : S3} (hy : y ∈ roundLink.complement) :
    ContMDiffAt (𝓡 3) (𝓡∂ 3) ∞ surgeryMap y := by
  have hm := straighten_mem_complement_iff.2 hy
  have h1 : ContMDiffAt (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ axisProd (straighten y) :=
    contMDiffAt_subtype_iff.1 (contMDiff_axisProd.contMDiffAt (x := ⟨straighten y, hm⟩))
  exact ofProd.contMDiff.contMDiffAt.comp y (h1.comp y straighten.contMDiff.contMDiffAt)

theorem preservesAt_surgeryMap {y : S3} (hy : y ∈ roundLink.complement) :
    (Manifold.sphereOrientation 3).PreservesAt orientation surgeryMap y := by
  have hm := straighten_mem_complement_iff.2 hy
  have h1 : MDifferentiableAt (𝓡 3) ((𝓡 2).prod (𝓡 1)) axisProd (straighten y) :=
    (contMDiffAt_subtype_iff.1 (contMDiff_axisProd.contMDiffAt
      (x := ⟨straighten y, hm⟩))).mdifferentiableAt (by simp)
  exact Manifold.Orientation.PreservesAt.comp (preserves_ofProd _)
    (Manifold.Orientation.PreservesAt.comp (preservesAt_axisProd hm) (preserves_straighten y) h1
      (straighten.mdifferentiable (by simp) y))
    (ofProd.mdifferentiable (by simp) _) (h1.comp y (straighten.mdifferentiable (by simp) y))

/-- On the punctured tube the map is the new solid torus, with the angles exchanged. -/
theorem surgeryMap_tube (t u θ : ℝ) :
    surgeryMap (tube 0 (θ, Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))) =
      newTorus (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  set v : ℂ := (shearScale : ℂ) * Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) with hv
  have hδ : (shearScale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 shearScale_pos.ne'
  have hρ := inv_pos.2 (rho_pos (θ, v))
  have hρc : (((rho (θ, v))⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hnv : ‖v‖ = shearScale * Real.exp u := by
    rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg shearScale_pos.le, Complex.norm_exp]
    simp
  have hz : zCoord ((tubeMap 0 (θ, v) : S3) : EuclideanSpace ℝ (Fin 4)) =
      (((rho (θ, v))⁻¹ : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := zCoord_tubeFun 0 _
  have hw : wCoord ((tubeMap 0 (θ, v) : S3) : EuclideanSpace ℝ (Fin 4)) =
      (((rho (θ, v))⁻¹ : ℝ) : ℂ) * v := by
    rw [coe_tubeMap, wCoord_tubeFun, twist_zero]
  rw [surgeryMap, straighten_tube, newTorus, backExp_of_ne_zero two_mul_shearScale_ne_zero t
    (Complex.exp_ne_zero _)]
  refine congrArg ofProd (Prod.ext ?_ ?_)
  · show frontPoint _ = frontPoint _
    congr 1
    rw [← hv, hz, hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, hnv, map_mul,
      Complex.conj_ofReal, ← Complex.exp_conj, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I, Complex.exp_add, mul_neg, Complex.exp_neg]
    push_cast
    field_simp
    exact div_self (Complex.ofReal_ne_zero.2 (rho_pos _).ne')
  · show Circle.exp _ = Circle.exp (-t)
    have hne : (((rho (θ, v))⁻¹ : ℝ) : ℂ) * v ≠ 0 :=
      mul_ne_zero hρc (mul_ne_zero hδ (Complex.exp_ne_zero _))
    apply Circle.ext
    rw [← hv, Circle.coe_exp, Circle.coe_exp, hw, ← phase_eq_exp_arg hne, phase_real_mul hρ, hv,
      phase_real_mul shearScale_pos, phase_exp]

/-- **The surgery on the round circle with its vertical framing gives `S² × S¹`.** -/
theorem isSurgeryMap_surgeryMap :
    Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) tube 0 1 orientation surgeryMap := by
  have hne := two_mul_shearScale_ne_zero
  refine ⟨inferInstance, preservesOrientation_tube, fun _ => newTorus, fun _ => -1, fun _ => 0,
    ?_, fun y => ?_, ⟨(Manifold.sphereOrientation 3).restrictOpens _,
      Manifold.Orientation.restrictOpens_preserves _ _, fun y => ?_⟩,
    fun _ => ofProd.contMDiff.comp (contMDiff_backExp _), fun _ p => ?_, ?_, fun _ => by simp,
    ?_, ?_, ?_⟩
  · rw [surgeryMap_comp_val]
    exact ofProd.toHomeomorph.isOpenEmbedding.comp
      (isOpenEmbedding_axisProd.comp straightenComplement.isOpenEmbedding)
  · exact (contMDiffAt_surgeryMap y.2).comp y contMDiff_subtype_val.contMDiffAt
  · exact Manifold.Orientation.PreservesAt.comp (g := surgeryMap)
      (f := (Subtype.val : roundLink.complement → S3)) (preservesAt_surgeryMap y.2)
      (Manifold.Orientation.restrictOpens_preserves _ _ y)
      ((contMDiffAt_surgeryMap y.2).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  · exact Manifold.Orientation.PreservesAt.comp (preserves_ofProd _) (preserves_backExp hne p)
      (ofProd.mdifferentiable (by simp) _) ((contMDiff_backExp _).mdifferentiableAt (by simp))
  · refine eq_univ_of_forall fun x => ?_
    have hx := mem_univ (ofProd.symm x)
    rw [← range_axisProd_union_range_backExp (2 * shearScale)] at hx
    rcases hx with ⟨q, hq⟩ | ⟨p, hp⟩
    · refine Or.inl ⟨straightenComplement.symm q, ?_⟩
      rw [surgeryMap_comp_val, Function.comp_apply, Function.comp_apply,
        straightenComplement.apply_symm_apply]
      exact (congrArg ofProd hq).trans (ofProd.apply_symm_apply x)
    · exact Or.inr (mem_iUnion.2
        ⟨0, p, (congrArg ofProd hp).trans (ofProd.apply_symm_apply x)⟩)
  · intro i y t u θ hy
    obtain rfl : i = 0 := Subsingleton.elim i 0
    show surgeryMap (y : S3) = newTorus _
    rw [hy, ← surgeryMap_tube t u θ]
    simp only [Pi.one_apply, Pi.zero_apply]
    congr 2
    push_cast
    refine Prod.ext (by ring) (congrArg Complex.exp (by ring))
  · intro i j t t' w w' h
    exact ⟨Subsingleton.elim _ _, backExp_injective hne (ofProd.injective h)⟩
  · rintro i t ⟨y, hy⟩
    have h := congrArg (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
      (q.1 : EuclideanSpace ℝ (Fin 3)) 1) (ofProd.injective hy)
    rw [backExp_zero_apply_one] at h
    exact frontVector_one_ne_one _ h

/-- The winding of the image of a point is the direction of the second coordinate of the
straightened point. -/
theorem winding_surgeryMap (y : S3) :
    winding (surgeryMap y) =
      Circle.exp (Complex.arg (wCoord (straighten y : EuclideanSpace ℝ (Fin 4)))) :=
  congrArg Prod.snd (ofProd.symm_apply_apply (axisProd (straighten y)))

/-- On the circle around which the round circle runs, which the round similarity reads as
`(0, 0, cos θ, sin θ)`, the winding is `θ`. -/
theorem winding_surgeryMap_of_axis {y : S3} {θ : ℝ}
    (hy : (roundSimilarity y : EuclideanSpace ℝ (Fin 4)) =
      !₂[0, 0, Real.cos θ, Real.sin θ]) :
    winding (surgeryMap y) = Circle.exp θ := by
  have hz : zCoord (roundSimilarity y : EuclideanSpace ℝ (Fin 4)) = 0 := by
    rw [hy]
    apply Complex.ext <;> simp [zCoord]
  have hw : wCoord (roundSimilarity y : EuclideanSpace ℝ (Fin 4)) =
      Complex.exp (θ * Complex.I) := by
    rw [hy]
    apply Complex.ext <;>
      simp [wCoord, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hs : straighten y = roundSimilarity y :=
    straighten_eq_roundSimilarity (by rw [hz, norm_zero]; positivity)
  rw [winding_surgeryMap, hs, hw]
  apply Circle.ext
  rw [Circle.coe_exp, Circle.coe_exp, ← phase_eq_exp_arg (Complex.exp_ne_zero _)]
  simp [phase, Complex.norm_exp_ofReal_mul_I]

/-- The great-circle coordinates of the points of the circle of slope `ρ` in the half-plane of
parameter `θ`. -/
theorem roundChart_slope {ρ : ℝ} (hρ : 0 < ρ) (θ u : ℝ) :
    ∃ k : ℝ, 0 < k ∧
      zCoord (roundChart
        (1 / 2 + ρ / (4 * (Real.sqrt (1 + ρ ^ 2) - Real.sin u)) * Real.cos (2 * Real.pi * θ),
          1 / 2 + ρ / (4 * (Real.sqrt (1 + ρ ^ 2) - Real.sin u)) * Real.sin (2 * Real.pi * θ),
          1 / 2 + Real.cos u / (4 * (Real.sqrt (1 + ρ ^ 2) - Real.sin u))) :
            EuclideanSpace ℝ (Fin 4)) =
        ((k * ρ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) ∧
      wCoord (roundChart
        (1 / 2 + ρ / (4 * (Real.sqrt (1 + ρ ^ 2) - Real.sin u)) * Real.cos (2 * Real.pi * θ),
          1 / 2 + ρ / (4 * (Real.sqrt (1 + ρ ^ 2) - Real.sin u)) * Real.sin (2 * Real.pi * θ),
          1 / 2 + Real.cos u / (4 * (Real.sqrt (1 + ρ ^ 2) - Real.sin u))) :
            EuclideanSpace ℝ (Fin 4)) =
        (k : ℂ) * Complex.exp ((u : ℂ) * Complex.I) := by
  set R := Real.sqrt (1 + ρ ^ 2)
  have hR : R ^ 2 = 1 + ρ ^ 2 := Real.sq_sqrt (by positivity)
  have hR1 : 1 < R := by
    rw [Real.lt_sqrt zero_le_one]
    nlinarith
  have hN : 0 < R - Real.sin u := by linarith [Real.sin_le_one u]
  set N := R - Real.sin u with hNdef
  set P := (ρ ^ 2 + Real.cos u ^ 2) / N ^ 2 with hP
  set p : ℝ × ℝ × ℝ := (1 / 2 + ρ / (4 * N) * Real.cos (2 * Real.pi * θ),
    1 / 2 + ρ / (4 * N) * Real.sin (2 * Real.pi * θ), 1 / 2 + Real.cos u / (4 * N)) with hp
  have h0 : roundScale p 0 = ρ / N * Real.cos (2 * Real.pi * θ) := by
    rw [roundScale, Skein.ofCoords3_apply, hp]
    simp
    field_simp
  have h1 : roundScale p 1 = ρ / N * Real.sin (2 * Real.pi * θ) := by
    rw [roundScale, Skein.ofCoords3_apply, hp]
    simp
    field_simp
  have h2 : roundScale p 2 = Real.cos u / N := by
    rw [roundScale, Skein.ofCoords3_apply, hp]
    simp
    field_simp
  have hn : ‖roundScale p‖ ^ 2 = P := by
    rw [Knot.norm_sq_eq_sum_three, h0, h1, h2, hP]
    field_simp
    linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq (2 * Real.pi * θ)
  have hP1 : 0 < P + 1 := by
    rw [hP]
    positivity
  have hPsub : P - 1 = 2 * Real.sin u / N := by
    rw [hP]
    field_simp
    rw [hNdef]
    linear_combination Real.cos_sq_add_sin_sq u - hR
  refine ⟨2 / (N * (P + 1)), by positivity, ?_, ?_⟩
  · apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      show (Knot.stereoInv (roundScale p) : EuclideanSpace ℝ (Fin 4)) 0 = _
      rw [Knot.stereoInv_apply, hn]
      simp [h0]
      field_simp
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      show (Knot.stereoInv (roundScale p) : EuclideanSpace ℝ (Fin 4)) 1 = _
      rw [Knot.stereoInv_apply, hn]
      simp [h1]
      field_simp
  · apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      show (Knot.stereoInv (roundScale p) : EuclideanSpace ℝ (Fin 4)) 2 = _
      rw [Knot.stereoInv_apply, hn]
      simp [h2]
      field_simp
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      show (Knot.stereoInv (roundScale p) : EuclideanSpace ℝ (Fin 4)) 3 = _
      rw [Knot.stereoInv_apply, hn]
      simp [hPsub]
      field_simp

/-- **The map on the circles in the half-planes.**  The point of parameter `u` of the circle of
slope `ρ ≤ 4` in the half-plane of parameter `θ` goes to `(F (ρ / 2 · e^{2πiθ}), exp (i u))`. -/
theorem surgeryMap_sphereChart_slope {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 4) (θ u : ℝ) :
    surgeryMap (sphereChart
        (1 / 2 + ρ / (4 * (Real.sqrt (1 + ρ ^ 2) - Real.sin u)) * Real.cos (2 * Real.pi * θ),
          1 / 2 + ρ / (4 * (Real.sqrt (1 + ρ ^ 2) - Real.sin u)) * Real.sin (2 * Real.pi * θ),
          1 / 2 + Real.cos u / (4 * (Real.sqrt (1 + ρ ^ 2) - Real.sin u)))) =
      ofProd (frontPoint (((ρ / 2 : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)), Circle.exp u) := by
  obtain ⟨k, hk, hz, hw⟩ := roundChart_slope hρ θ u
  set p : ℝ × ℝ × ℝ := (1 / 2 + ρ / (4 * (Real.sqrt (1 + ρ ^ 2) - Real.sin u)) *
      Real.cos (2 * Real.pi * θ),
    1 / 2 + ρ / (4 * (Real.sqrt (1 + ρ ^ 2) - Real.sin u)) * Real.sin (2 * Real.pi * θ),
    1 / 2 + Real.cos u / (4 * (Real.sqrt (1 + ρ ^ 2) - Real.sin u)))
  have hr : roundSimilarity (sphereChart p) = roundChart p := roundSimilarity_stereoInv p
  have hs : straighten (sphereChart p) = roundChart p := by
    rw [straighten_eq_roundSimilarity, hr]
    rw [hr, hz, hw, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hk.le]
    nlinarith
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  rw [surgeryMap, hs, axisProd]
  refine congrArg ofProd (Prod.ext ?_ ?_)
  · show frontPoint _ = frontPoint _
    congr 1
    rw [hz, hw, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
      Real.norm_of_nonneg hk.le, mul_one]
    push_cast
    field_simp
  · show Circle.exp _ = Circle.exp u
    apply Circle.ext
    rw [hw, Circle.coe_exp, Circle.coe_exp,
      ← phase_eq_exp_arg (mul_ne_zero hkc (Complex.exp_ne_zero _)), phase_real_mul hk]
    simp [phase, Complex.norm_exp_ofReal_mul_I]

end Keychain

end CGP
