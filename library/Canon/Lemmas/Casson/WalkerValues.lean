import Canon.Casson.Walker
import Canon.Lemmas.Alexander.TorusKnot
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Knot.TorusKnotFraming
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Knot.TubeLoops
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryRationalHomologySphere
import Canon.Lemmas.SingularHomology.HurewiczCyclic

/-!
# The values of Walker's invariant on surgeries in the 3-sphere

On a knot of the 3-sphere with a zero-framed tube the parallel is the rational longitude, of
order one, so every function with the properties of Walker's invariant takes the value
`surgeryJump` on a surgery there. For the unknot `Γ = 0`, and the surgery with slope `p/1` gives
`-s(1, p)`, the value of the lens space, with opposite values for `p` and `-p`.

## Main results

* `Casson.IsWalkerInvariant.eq_surgeryJump_of_isZeroFramed`
* `Casson.IsWalkerInvariant.eq_neg_dedekindSum_of_unknot`
* `Casson.IsWalkerInvariant.eq_neg_of_unknot`
* `Casson.IsWalkerInvariant.exists_isOrientedDehnSurgery_unknot`
-/

noncomputable section

open scoped Manifold LaurentPolynomial
open Knot LaurentPolynomial

namespace Casson.IsWalkerInvariant

variable {lam : ∀ M : BordismB.ClosedOrientedManifold 3,
  Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ℚ}

/-- The parallel of a zero-framed tube is a longitude of order one. -/
theorem isLongitude_of_isZeroFramed
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : T.IsZeroFramed) : IsLongitude (torusClass T) (1, 0) (0, 1) 1 := by
  have hpar : Abelianization.of (T.parallelClass 0) = 1 :=
    (T.isZeroFramed_iff_abelianization_of_eq_one (T.torusLoop 0 0 1)
      fun s => by simp [Knot.Tube.torusLoop]).1 hT
  refine ⟨by simp [bracket], one_pos, ?_⟩
  rw [show torusClass T (0, 1) = 0 by simp [torusClass, hpar], addOrderOf_zero]

/-- **The value on a surgery on a knot of the 3-sphere** is the jump of the surgery formula. -/
theorem eq_surgeryJump_of_isZeroFramed (h : IsWalkerInvariant lam)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : T.IsZeroFramed) (φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) {Δ : AddMonoidAlgebra ℤ ℤ}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.Module φ hφ) Δ) (b : ℤ × ℤ)
    (N : BordismB.ClosedOrientedManifold 3) (hN)
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => b.1)
      (fun _ => b.2) N.orientation) :
    lam N hN = surgeryJump (1, 0) (0, 1) b 1 (gamma Δ) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hS : Manifold3.IsRationalHomologySphere (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
      haveI := Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
        (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
      Finite.of_subsingleton⟩
  have e := h.2.2.1
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
    N hS hN K T b (1, 0) (0, 1) 1 φ hφ Δ hs (isLongitude_of_isZeroFramed hT) hΔ
  rwa [h.2.1 (Manifold.sphereOrientation 3) hS, sub_zero] at e

/-- **The lens spaces**: on the surgery with slope `p/1` on the unknot, taken as the torus knot of
type `(1, 1)`, the value is `-s(1, p)`. -/
theorem eq_neg_dedekindSum_of_unknot (h : IsWalkerInvariant lam) (h11 : Int.gcd 1 1 = 1) (p : ℤ)
    (N : BordismB.ClosedOrientedManifold 3) (hN)
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      (Knot.TorusKnotTube.tube 1 1 h11 (-(1 * 1))) (fun _ => p) (fun _ => 1) N.orientation) :
    lam N hN = -signedDedekindSum 1 p := by
  have hΔ : Alexander.IsAlexanderPolynomial ↥(Knot.torusKnot 1 1 h11).complement 1 :=
    (Alexander.isAlexanderPolynomial_torusKnot_complement_iff 1 1 h11 one_ne_zero one_ne_zero
      1).2 (by rw [one_mul, one_mul])
  obtain ⟨φ, hφ, -, hord⟩ := hΔ.forall_basepoint
    ((Knot.TorusKnotTube.tube 1 1 h11 (-(1 * 1))).basePoint 0)
  rw [eq_surgeryJump_of_isZeroFramed h (Knot.TorusKnotTube.isZeroFramed_tube 1 1 h11) φ hφ hord
    (p, 1) N hN hs]
  have hg : gamma 1 = 0 := by
    rw [gamma, AddMonoidAlgebra.one_def]
    simp only [AddMonoidAlgebra.coeff_single]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp)]
    norm_num
  rw [hg]
  simp [surgeryJump, bracket, signedDedekindSum, dedekindSum, Int.sign_neg]

/-- Opposite slopes on the unknot, which give a lens space with its two orientations, have
opposite values. -/
theorem eq_neg_of_unknot (h : IsWalkerInvariant lam) (h11 : Int.gcd 1 1 = 1) (p : ℤ)
    (M N : BordismB.ClosedOrientedManifold 3) (hM) (hN)
    (hMs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      (Knot.TorusKnotTube.tube 1 1 h11 (-(1 * 1))) (fun _ => p) (fun _ => 1) M.orientation)
    (hNs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      (Knot.TorusKnotTube.tube 1 1 h11 (-(1 * 1))) (fun _ => -p) (fun _ => 1) N.orientation) :
    lam N hN = -lam M hM := by
  rw [eq_neg_dedekindSum_of_unknot h h11 p M hM hMs,
    eq_neg_dedekindSum_of_unknot h h11 (-p) N hN hNs]
  simp [signedDedekindSum, Int.sign_neg]

/-- For `p ≠ 0` the surgery with slope `p/1` on the unknot is a rational homology sphere. -/
theorem exists_isOrientedDehnSurgery_unknot (h11 : Int.gcd 1 1 = 1) {p : ℤ} (hp : p ≠ 0) :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
        (Knot.TorusKnotTube.tube 1 1 h11 (-(1 * 1))) (fun _ => p) (fun _ => 1) N.orientation ∧
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
    (Knot.TorusKnotTube.tube 1 1 h11 (-(1 * 1)))
    (Knot.TorusKnotTube.preservesOrientation_tube 1 1 h11 _) (p := fun _ => p) (q := fun _ => 1)
    fun _ => isCoprime_one_right
  exact ⟨N, hN, hN.isRationalHomologySphere (Knot.TorusKnotTube.isZeroFramed_tube 1 1 h11) hp⟩

end Casson.IsWalkerInvariant
