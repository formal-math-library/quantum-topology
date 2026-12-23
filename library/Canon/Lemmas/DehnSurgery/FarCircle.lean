/-
A round circle far from the great circle of the 3-sphere, seen through a surgery on the great
circle: it becomes a zero-framed knot of the result.
-/
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Kirby.BallUnknot
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed

/-!
# A far circle and a surgery on the great circle

The link `DehnSurgery.farLink` of the 3-sphere has two components: the image of the round
circle of radius `1` with centre `(6, 0, 0)` of `ℝ³`, and the great circle.  Its tube
`DehnSurgery.farLinkTube k` is the exponential tube of radius `1 / 2` around the far circle and
the `k` times twisted solid torus around the great circle.  The parallel of the far circle bounds
a dome over the plane of the circle, which misses both components; so every surgery along the
solid torus of the great circle carries the far tube to a zero-framed tube.

## Main results

* `DehnSurgery.isAlgebraicallySplit_farLink`: the two circles have linking number `0`.
* `DehnSurgery.sphereLinkingNumber_corePair_farLinkTube_zero`,
  `DehnSurgery.sphereLinkingNumber_corePair_farLinkTube_one`: the parallels of the tube have the
  linking numbers `0` and `k` with their components.
* `DehnSurgery.exists_isSurgeryMap_farLinkTube`: for coprime `p`, `q` there is a surgery map
  with coefficient `p / q` along the solid torus of the great circle which carries the far tube
  to a zero-framed tube.
-/

open scoped Manifold ContDiff
open Metric Set Knot.SphereTube

noncomputable section

namespace DehnSurgery

open Kirby Manifold3.UnknotSurgery

/-- The image in the 3-sphere of the round circle with centre `(6, 0, 0)` of the plane `z = 0`
of `ℝ³`, together with the great circle: the images of the third and of the first component of
the trivial link with three components of `ℝ³`, in this order. -/
def farLink : Knot.Link (𝓡 3) S3 2 :=
  ((Knot.unlink 3).sublink ⟨![2, 0], by decide⟩).toSphere

/-- The first component of `farLink` is the image of the round circle with centre `(6, 0, 0)`. -/
theorem farLink_zero (t : ℝ) : farLink 0 t = Knot.stereoInv (Knot.xyCircle 6 t) := by
  show Knot.stereoInv (Knot.unlinkCurve ((2 : Fin 3) : ℕ) t) = _
  rw [Knot.unlinkCurve_eq_xyCircle]
  norm_num

/-- The second component of `farLink` is the great circle. -/
theorem farLink_one (t : ℝ) : farLink 1 t = greatCircle 0 t := by
  rw [greatCircle_eq_unlink_one_toSphere]
  rfl

/-- The sublink of `farLink` without its first component is the great circle. -/
theorem sublink_succEmb_farLink : farLink.sublink (Fin.succEmb 1) = greatCircle :=
  Knot.Link.ext fun i t => by
    rw [Fin.fin_one_eq_zero i]
    exact farLink_one t

/-- The two components of `farLink` have linking number `0`. -/
theorem isAlgebraicallySplit_farLink : farLink.IsAlgebraicallySplit := by
  rw [farLink, Knot.Link.isAlgebraicallySplit_toSphere]
  intro i j _
  rw [Knot.Link.linkingNumber_sublink, Knot.Link.linkingNumber_unlink]

/-- The tube of the link `farLink` whose first solid torus is the image of the far tube and
whose second solid torus is the first solid torus of the Hopf tube, the `k` times twisted solid
torus around the great circle. -/
def farLinkTube (k : ℤ) : Knot.Tube farLink where
  toFun i := if i = 0 then farTube.toSphere 0 else hopfTube k 0
  contMDiff' i := by
    split_ifs
    · exact farTube.toSphere.contMDiff 0
    · exact (hopfTube k).contMDiff 0
  periodic' i t w := by
    split_ifs
    · exact farTube.toSphere.periodic 0 t w
    · exact (hopfTube k).periodic 0 t w
  mfderiv_injective' i x := by
    by_cases hi : i = 0
    · have h : (if i = 0 then farTube.toSphere 0 else hopfTube k 0) = farTube.toSphere 0 :=
        if_pos hi
      rw [h]
      exact farTube.toSphere.mfderiv_injective 0 x
    · have h : (if i = 0 then farTube.toSphere 0 else hopfTube k 0) = hopfTube k 0 := if_neg hi
      rw [h]
      exact (hopfTube k).mfderiv_injective 0 x
  injective' i j s t w w' h := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · rw [if_pos hi, if_pos hj] at h
      exact ⟨hi.trans hj.symm, (farTube.toSphere.injective h).2⟩
    · rw [if_pos hi, if_neg hj] at h
      exact absurd h.symm (hopfTube_zero_ne_stereoInv_farTube k _ _)
    · rw [if_neg hi, if_pos hj] at h
      exact absurd h (hopfTube_zero_ne_stereoInv_farTube k _ _)
    · rw [if_neg hi, if_neg hj] at h
      refine ⟨?_, ((hopfTube k).injective h).2⟩
      omega
  core' i t := by
    by_cases hi : i = 0
    · subst hi
      rw [if_pos rfl]
      exact farTube.toSphere.core 0 t
    · have h1 : i = 1 := by omega
      subst h1
      rw [if_neg hi, (hopfTube k).core, complexHopf_zero, greatCircle_eq_unlink_one_toSphere]
      rfl

/-- The first solid torus of `farLinkTube k` is the image of the far tube. -/
theorem farLinkTube_zero (k : ℤ) (x : ℝ × ℂ) :
    farLinkTube k 0 x = Knot.stereoInv (farTube 0 x) := rfl

/-- The second solid torus of `farLinkTube k` is the first solid torus of the Hopf tube. -/
theorem farLinkTube_one (k : ℤ) (x : ℝ × ℂ) : farLinkTube k 1 x = hopfTube k 0 x := rfl

/-- The far circle and its parallel with respect to `farLinkTube k` have linking number `0`. -/
theorem sphereLinkingNumber_corePair_farLinkTube_zero (k : ℤ) :
    ((farLinkTube k).corePair 0).sphereLinkingNumber 0 1 = 0 := by
  have h : (farLinkTube k).corePair 0 = farPairTube.corePair 1 := Knot.Link.ext fun j t => rfl
  rw [h, sphereLinkingNumber_corePair_farPairTube_one]

/-- The great circle and its parallel with respect to `farLinkTube k` have linking number `k`. -/
theorem sphereLinkingNumber_corePair_farLinkTube_one (k : ℤ) :
    ((farLinkTube k).corePair 1).sphereLinkingNumber 0 1 = k := by
  have h : (farLinkTube k).corePair 1 = (hopfTube k).corePair 0 := Knot.Link.ext fun j t => rfl
  rw [h, corePair_hopfTube, sphereLinkingNumber_corePair_tube]

/-- The standard diffeomorphism of `ℂ` onto the disc of radius `√2` fixes the unit circle. -/
theorem univBall_sqrt_two_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w = w := by
  have h : (0 : ℝ) < √2 := by positivity
  have e : OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w =
      (OpenPartialHomeomorph.unitBallBall (0 : ℂ) (√2) h)
        (OpenPartialHomeomorph.univUnitBall w) := by
    unfold OpenPartialHomeomorph.univBall
    rw [dif_pos h]
    rfl
  rw [e, OpenPartialHomeomorph.unitBallBall_apply, OpenPartialHomeomorph.univUnitBall_apply]
  simp only [hw, one_pow, vadd_eq_add, add_zero, Complex.real_smul, Complex.ofReal_inv]
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h2, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast h.ne'), one_mul]

/-- The solid torus of `farLinkTube k` around the great circle preserves the standard
orientation of the 3-sphere: its meridian is the meridian of the `k` times twisted tube of the
great circle. -/
theorem preservesOrientation_sublink_farLinkTube (k : ℤ) :
    ((farLinkTube k).sublink (Fin.succEmb 1)).PreservesOrientation
      (Manifold.sphereOrientation 3) := by
  rw [Knot.Tube.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair]
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have h : ((farLinkTube k).sublink (Fin.succEmb 1)).meridianPair 0 =
      (tube k).meridianPair 0 := by
    refine Knot.Link.ext fun j t => ?_
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact farLink_one t
    · show hopfTube k 0 (0, Complex.exp (t * Complex.I)) = tube k 0 (0, Complex.exp (t * Complex.I))
      rw [hopfTube_zero_apply,
        univBall_sqrt_two_of_norm_eq_one (Complex.norm_exp_ofReal_mul_I t)]
  rw [h, sphereLinkingNumber_meridianPair_tube]

/-- The radius of the parallel of the far tube: the exponential of the image of `1` under the
standard diffeomorphism of `ℂ` onto the disc of radius `1 / 2`. -/
def farRadius : ℝ := Real.exp (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) 1).re

/-- The parallel of the far tube is a circle of radius larger than `1`. -/
theorem one_lt_farRadius : 1 < farRadius :=
  Real.one_lt_exp_iff.2 re_univBall_half_one_pos

/-- The parallel of the far tube is a circle of radius smaller than `2`. -/
theorem farRadius_lt_two : farRadius < 2 := by
  have hvn : ‖OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) 1‖ < 1 / 2 :=
    norm_univBall_lt (by norm_num) 1
  have hre : (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) 1).re < 1 / 2 :=
    lt_of_le_of_lt (Complex.re_le_norm _) hvn
  have hhalf : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h1 : farRadius < Real.exp (1 / 2) := Real.exp_lt_exp.2 hre
  nlinarith [Real.exp_pos (1 / 2), Real.exp_one_lt_three]

/-- The image of `1` under the standard diffeomorphism of `ℂ` onto the disc of radius `1 / 2`
is real. -/
theorem im_univBall_half_one : (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) 1).im = 0 := by
  have h : (0 : ℝ) < 1 / 2 := by norm_num
  have e : OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) 1 =
      (OpenPartialHomeomorph.unitBallBall (0 : ℂ) (1 / 2) h)
        (OpenPartialHomeomorph.univUnitBall (1 : ℂ)) := by
    unfold OpenPartialHomeomorph.univBall
    rw [dif_pos h]
    rfl
  rw [e, OpenPartialHomeomorph.unitBallBall_apply, OpenPartialHomeomorph.univUnitBall_apply]
  simp

/-- The dome over the far circle, in `ℝ³`: the point `w` of the plane goes to the point
`(6 + R x, R y, 1 - x² - y²)`, where `w = x + i y` and `R` is the radius of the parallel of the
far tube. -/
def farDomePoint (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[6 + farRadius * w.re, farRadius * w.im, 1 - (w.re ^ 2 + w.im ^ 2)]

/-- The dome over the far circle, in the 3-sphere. -/
def farDome (w : ℂ) : S3 := Knot.stereoInv (farDomePoint w)

/-- The dome is continuous. -/
theorem continuous_farDome : Continuous farDome := by
  have h : Continuous farDomePoint := by
    unfold farDomePoint
    fun_prop
  exact Knot.continuous_stereoInv.comp h

/-- The first coordinate of the points of the dome over the closed unit disc is larger than
`4`. -/
theorem four_lt_farDomePoint {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) : 4 < farDomePoint w 0 := by
  have h1 : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw)
  have h2 := abs_le.1 h1
  have h0 : farDomePoint w 0 = 6 + farRadius * w.re := rfl
  rw [h0]
  nlinarith [one_lt_farRadius, farRadius_lt_two]

/-- The boundary of the dome is the parallel of the far tube. -/
theorem farDome_exp (k : ℤ) (t : ℝ) :
    farDome (Complex.exp (t * Complex.I)) = farLinkTube k 0 (t, 1) := by
  rw [farLinkTube_zero, farTube_apply]
  refine congrArg Knot.stereoInv ?_
  have hv := im_univBall_half_one
  ext j
  fin_cases j
  · show 6 + farRadius * (Complex.exp (t * Complex.I)).re = farRadius * Real.cos t + 6
    rw [Complex.exp_ofReal_mul_I_re]
    ring
  · show farRadius * (Complex.exp (t * Complex.I)).im = farRadius * Real.sin t + 0
    rw [Complex.exp_ofReal_mul_I_im]
    ring
  · show 1 - ((Complex.exp (t * Complex.I)).re ^ 2 + (Complex.exp (t * Complex.I)).im ^ 2) =
      (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) 1).im + 0
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hv, Real.cos_sq_add_sin_sq]
    ring

/-- The dome over the closed unit disc misses the great circle. -/
theorem farDome_mem_complement {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    farDome w ∈ (farLink.sublink (Fin.succEmb 1)).complement := by
  rw [sublink_succEmb_farLink]
  exact stereoInv_mem_complement_of_four_lt (four_lt_farDomePoint hw)

/-- The dome misses the far circle: it meets the plane of the circle along the parallel. -/
theorem farDome_notMem_range (w : ℂ) : farDome w ∉ range (farCircle.toSphere 0) := by
  rintro ⟨t, ht⟩
  have h : Knot.xyCircle 6 t = farDomePoint w := by
    rw [← farCircle_apply]
    exact Knot.stereoInv_injective ht
  have h0 : 6 + Real.cos t = 6 + farRadius * w.re :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 : Real.sin t = farRadius * w.im :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 : (0 : ℝ) = 1 - (w.re ^ 2 + w.im ^ 2) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  have h3 : farRadius ^ 2 = 1 := by
    have hcs := Real.cos_sq_add_sin_sq t
    have hc : Real.cos t = farRadius * w.re := by linarith
    rw [hc, h1] at hcs
    nlinarith
  nlinarith [one_lt_farRadius]

/-- **A far circle under a surgery on the great circle.**  For coprime `p` and `q` there are an
oriented smooth 3-manifold `(M, oM)` and a map `φ` of the 3-sphere to `M` which exhibits
`(M, oM)` as the result of the surgery with coefficient `p / q` along the solid torus of
`farLinkTube k` around the great circle, and which carries the solid torus around the far
circle to a zero-framed tube of a knot of `M`. -/
theorem exists_isSurgeryMap_farLinkTube (k : ℤ) {p q : Fin 1 → ℤ}
    (hpq : IsCoprime (p 0) (q 0)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M) (φ : S3 → M)
      (K₁ : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K₁),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3)
        ((farLinkTube k).sublink (Fin.succEmb 1)) p q oM φ ∧
      (∀ x, TK 0 x = φ (farLinkTube k 0 x)) ∧ TK.IsZeroFramed := by
  obtain ⟨r, s, hdet⟩ := Manifold3.exists_det_eq_one_of_isCoprime (p := p) (q := q) fun i => by
    rw [Subsingleton.elim i 0]
    exact hpq
  obtain ⟨oM, hs⟩ := Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) _
    (preservesOrientation_sublink_farLinkTube k) hdet
  obtain ⟨φ, hφ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ p q oM).1 hs
  obtain ⟨K₁, TK, hTK, hz⟩ := hφ.exists_isZeroFramed_tube farTube.toSphere
    (fun x => by
      rw [sublink_succEmb_farLink]
      exact stereoInv_mem_complement_of_four_lt (four_lt_farTube_apply_zero 0 x))
    farDome continuous_farDome.continuousOn (farDome_exp k)
    (fun w hw => farDome_mem_complement hw) fun w _ => farDome_notMem_range w
  exact ⟨_, inferInstance, inferInstance, inferInstance, oM, φ, K₁, TK, hφ, hTK, hz⟩

end DehnSurgery
