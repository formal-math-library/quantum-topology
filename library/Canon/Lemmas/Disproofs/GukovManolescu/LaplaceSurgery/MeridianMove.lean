import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Manifold3.SlamDunk.MeridianUnique
import Canon.Lemmas.Manifold3.SolidTorusOrientation

/-!
# Moving one meridian circle onto another

A meridian circle of an oriented tube in the 3-sphere lies in a ball inside the solid torus.  Any
two such balls correspond under a diffeomorphism of the sphere that preserves orientation, so any
two meridian circles do, whatever the knots are.

## Main results

* `Disproofs.GukovManolescu.exists_diffeomorph_meridian`

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff
open Metric Set Knot

noncomputable section

namespace Disproofs.GukovManolescu

/-- A coordinate of Euclidean space. -/
abbrev coord (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i

/-- The last two coordinates as a complex number. -/
def planePart : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((coord 1).prod (coord 2))

/-- Euclidean space as a ball in the solid torus: the first coordinate is bent into an arc of the
core circle. -/
def torusBall (v : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ := (Real.arctan (coord 0 v), planePart v)

/-- The ball is differentiable, and the first coordinate is scaled by a positive number. -/
theorem hasFDerivAt_torusBall (v : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt torusBall (((1 / (1 + coord 0 v ^ 2)) • coord 0).prod planePart) v :=
  HasFDerivAt.prodMk ((Real.hasDerivAt_arctan (coord 0 v)).comp_hasFDerivAt v
    (coord 0).hasFDerivAt) planePart.hasFDerivAt

/-- The ball is smooth. -/
theorem contDiff_torusBall : ContDiff ℝ ∞ torusBall :=
  (Real.contDiff_arctan.comp (coord 0).contDiff).prodMk planePart.contDiff

/-- The ball preserves orientation. -/
theorem preservesAt_torusBall (v : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      torusBall v := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_euclideanSpace_fin
    Manifold3.finrank_real_prod_complex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    Manifold3.realComplexBasis (Module.Basis.orientation_reindex _ _).symm
    Manifold3.stdOrientationRealComplex_eq ?_
  have key : 0 < Manifold3.realComplexBasis.det fun i =>
      (((1 / (1 + coord 0 v ^ 2)) • coord 0).prod planePart) (EuclideanSpace.single i (1 : ℝ)) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    have : (0 : ℝ) < 1 / (1 + coord 0 v ^ 2) := by positivity
    simpa [Module.Basis.toMatrix_apply, planePart, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two] using this
  have e : (fun i => mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) torusBall v
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
      fun i => (((1 / (1 + coord 0 v ^ 2)) • coord 0).prod planePart)
        (EuclideanSpace.single i (1 : ℝ)) := by
    funext i
    rw [mfderiv_eq_fderiv, (hasFDerivAt_torusBall v).fderiv, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    rfl
  exact e ▸ key

/-- The ball inside an oriented tube of the 3-sphere. -/
theorem isLocalDiffeomorph_comp_torusBall {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (A : Tube L)
    (hA : A.PreservesOrientation (Manifold.sphereOrientation 3)) (i : Fin n) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (A i ∘ torusBall) ∧ Function.Injective (A i ∘ torusBall) ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3)
        (A i ∘ torusBall) := by
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (A i ∘ torusBall) :=
    (A.contMDiff_self i).comp contDiff_torusBall.contMDiff
  have ho : (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3)
      (A i ∘ torusBall) := fun v =>
    (hA i (torusBall v)).comp (preservesAt_torusBall v)
      ((A.contMDiff_self i).mdifferentiableAt (by simp))
      (contDiff_torusBall.contMDiff.mdifferentiableAt (by simp))
  refine ⟨fun v => ?_, fun v w h => ?_, ho⟩
  · exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall hs)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (ho v))
  · obtain ⟨-, h2, k, hk⟩ := A.injective (s := (torusBall v).1) (w := (torusBall v).2)
      (t := (torusBall w).1) (w' := (torusBall w).2) h
    simp only [torusBall] at h2 hk
    have h1 := Real.arctan_lt_pi_div_two (coord 0 v)
    have h1' := Real.neg_pi_div_two_lt_arctan (coord 0 v)
    have h3 := Real.arctan_lt_pi_div_two (coord 0 w)
    have h3' := Real.neg_pi_div_two_lt_arctan (coord 0 w)
    have hπ := Real.pi_pos
    have hk0 : k = 0 := by
      have a1 : (k : ℝ) < 1 := by nlinarith
      have a2 : (-1 : ℝ) < k := by nlinarith
      have b1 : k < 1 := by exact_mod_cast a1
      have b2 : -1 < k := by exact_mod_cast a2
      omega
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    have e0 := Real.arctan_injective hk
    have e1 := congrArg Complex.re h2
    have e2 := congrArg Complex.im h2
    ext j
    fin_cases j
    exacts [e0, e1, e2]

/-- **Any two meridian circles** of oriented tubes in the 3-sphere correspond under a
diffeomorphism that preserves orientation. -/
theorem exists_diffeomorph_meridian {n m : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (A : Tube L) (B : Tube L')
    (hA : A.PreservesOrientation (Manifold.sphereOrientation 3))
    (hB : B.PreservesOrientation (Manifold.sphereOrientation 3)) (i : Fin n) (j : Fin m) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
      ∀ t : ℝ, Φ (A i (0, Complex.exp (t * Complex.I))) = B j (0, Complex.exp (t * Complex.I)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨a1, a2, a3⟩ := isLocalDiffeomorph_comp_torusBall A hA i
  obtain ⟨b1, b2, b3⟩ := isLocalDiffeomorph_comp_torusBall B hB j
  have hpc : IsPreconnected (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    have := isPreconnected_sphere (E := EuclideanSpace ℝ (Fin 4)) (by
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]; simp) 0 1
    exact (isPreconnected_iff_preconnectedSpace.1 this).isPreconnected_univ
  obtain ⟨Φ, hΦ, -, heq⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    (Manifold.sphereOrientation 3) isOpen_univ hpc
    (fun x _ => BoundarylessManifold.isInteriorPoint) a1 a2 a3 (fun v => mem_univ _) b1 b2 b3
    (fun v => mem_univ _)
  refine ⟨Φ, hΦ _, fun t => ?_⟩
  have hv : torusBall !₂[0, Real.cos t, Real.sin t] = (0, Complex.exp (t * Complex.I)) := by
    refine Prod.ext (by simp [torusBall]) ?_
    apply Complex.ext
    · simp [torusBall, planePart, Complex.exp_ofReal_mul_I_re]
    · simp [torusBall, planePart, Complex.exp_ofReal_mul_I_im]
  have h := heq !₂[0, Real.cos t, Real.sin t] (by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three])
  simpa only [Function.comp_apply, hv] using h

end Disproofs.GukovManolescu

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
