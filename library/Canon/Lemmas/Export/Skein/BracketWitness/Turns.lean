import Canon.Lemmas.Export.Skein.BracketWitness.Moebius
import Canon.Lemmas.Export.Skein.FramingCount

/-!
# Bands round the unit circle with any number of half turns

The band round the unit circle which makes `k` right-handed half turns against the plane is an
annulus for even `k` and a Möbius band for odd `k`.  It has `k` half twists.

## Main definitions

* `Export.BracketWitness.circleTube`: coordinates of space along the unit circle.

## Main results

* `Export.BracketWitness.isFramingHalfTwists_circleTube`: the number of half twists.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Export.BracketWitness

open Skein Skein.Fibred Real

/-- Coordinates of space along the unit circle: the first one runs once round the circle, the second
one points outwards and the third one down. -/
def circleTube (q : Space) : Space :=
  !₂[(1 + q 1) * cos (2 * π * q 0), (1 + q 1) * sin (2 * π * q 0), -q 2]

/-- The coordinates along the circle are smooth. -/
theorem contDiff_circleTube : ContDiff ℝ ∞ circleTube := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [circleTube] <;> fun_prop

/-- The coordinates along the circle are positively oriented on it. -/
theorem isTube_circleTube : IsTube spaceOrientation fun _ : Fin 1 => circleTube := by
  refine ⟨fun _ => contMDiff_iff_contDiff.2 contDiff_circleTube, fun _ s => ?_, fun _ => .inl
    fun s x y => ?_⟩
  · have hd {j : Fin 3} {v : Space} (h : HasDerivAt
        (fun t : ℝ => circleTube (!₂[s, 0, 0] + t • EuclideanSpace.single j 1)) v 0) :
        fderiv ℝ circleTube !₂[s, 0, 0] (EuclideanSpace.single j 1) = v :=
      (contDiff_circleTube.differentiable (by simp) _).lineDeriv_eq_fderiv.symm.trans h.deriv
    have h0 : HasDerivAt (fun t : ℝ => 2 * π * (s + t)) (2 * π) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add s).const_mul (2 * π)
    have h1 (c : ℝ) : HasDerivAt (fun t : ℝ => (1 + t) * c) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const c
    have e0 := hd (j := 0) (by
      simpa [circleTube] using hasDerivAt_vec h0.cos h0.sin (hasDerivAt_const 0 0))
    have e1 := hd (j := 1) (by
      simpa [circleTube] using hasDerivAt_vec (h1 (cos (2 * π * s))) (h1 (sin (2 * π * s)))
        (hasDerivAt_const 0 0))
    have e2 := hd (j := 2) (by
      simpa [circleTube] using hasDerivAt_vec (hasDerivAt_const 0 (cos (2 * π * s)))
        (hasDerivAt_const 0 (sin (2 * π * s))) (hasDerivAt_neg 0))
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
      Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, e0, e1, e2]
    simp
    nlinarith [sin_sq_add_cos_sq (2 * π * s), pi_pos]
  · have h : 2 * π * (s + 1) = 2 * π * s + 2 * π := by ring
    simp [circleTube, h]

/-- **The band round the unit circle with `k` right-handed half turns has `k` half twists.** -/
theorem isFramingHalfTwists_circleTube (k : ℤ) :
    IsFramingHalfTwists spaceOrientation proj
      (tubeBand (fun _ : Fin 1 => circleTube) fun _ s => k * π * s) k := by
  have hc : (fun (_ : Fin 1) s => circleTube !₂[s, 0, 0]) =
      fun i s => bands circleCurve halfTurning 1 i (s, 0) := by
    funext i s
    rw [bands_core]
    simp [circleTube, circleCurve]
  have hv (s y : ℝ) : proj (circleTube !₂[s, 0, y]) = proj (circleTube !₂[s, 0, 0]) := by
    simp [proj, circleTube]
  have h := isFramingHalfTwists_tubeBand (k := fun _ => k) (θ := fun _ s => k * π * s)
    isSmoothlyFibred_proj.isVerticallyFibred isTube_circleTube (hc ▸ isCoreSystem_moebius 1)
    (hasRegularShadows_of_vertical isTube_circleTube
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun _ => hv)
      fun i j s s' h => ⟨Subsingleton.elim _ _, ?_⟩) (fun _ => hv) (fun _ => by fun_prop)
    fun _ s => by ring
  · simpa using h
  · have h' := congrArg logChart h
    simp only [logChart_proj] at h'
    obtain ⟨m, hm⟩ := exists_sub_eq
      (by simpa [circleTube] using congrArg (fun v : Plane => v 0) h')
      (by simpa [circleTube] using congrArg (fun v : Plane => v 1) h')
    refine ⟨-m, mul_left_cancel₀ two_pi_pos.ne' ?_⟩
    push_cast
    linear_combination -hm

end Export.BracketWitness
