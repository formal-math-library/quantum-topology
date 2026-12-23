/-
Integral homology spheres have the same classes up to homeomorphism and up to diffeomorphism.
-/
import Canon.Bridge.Proofs.Manifold.HomotopicOrientation
import Canon.HomologySphere.HomeoClass
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Manifold3.FiniteType
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# The set of integral homology spheres

The set of oriented integral homology 3-spheres consists of classes up to homeomorphism, and
`Manifold3.HomologySphereClass` of classes up to diffeomorphism.  A homeomorphism of smooth closed
3-manifolds is homotopic to a diffeomorphism, by the theorem of Munkres and Whitehead, and
homotopic homeomorphisms preserve orientation alike, so the two sets are the same.

## Main results

* `Checks.HomologySphereClass.diffeomorphic_iff`
* `Checks.HomologySphereClass.existsUnique_equiv_homeoClass`
-/

open Set
open scoped Manifold ContDiff

namespace Checks.HomologySphereClass

open Manifold3 HomologySphere

/-- Closed connected oriented 3-manifolds are diffeomorphic with their orientations exactly when
they are homeomorphic with their orientations. -/
theorem diffeomorphic_iff {M N : BordismB.ClosedOrientedManifold 3}
    [PreconnectedSpace M.carrier] : M.orientation.Diffeomorphic N.orientation ↔
      ∃ f : M.carrier ≃ₜ N.carrier, M.orientation.HomeomorphPreserves N.orientation f := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact ⟨Φ.toHomeomorph, Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => Φ.contMDiff.mdifferentiableAt (by simp)) fun x _ => hΦ x⟩
  · rintro ⟨f, hf⟩
    obtain ⟨Φ, -, hΦ⟩ := SmoothUniqueness.exists_diffeomorph_eqOn_homotopic f isClosed_empty
      (empty_subset _)
    have h := hf.of_homotopic (m := 2) (by norm_num) hΦ.symm
    exact ⟨Φ, fun x => (M.orientation.preservesAt_iff_other N.orientation Φ x).2
      (((M.orientation.homeomorphPreserves_toOther_iff N.orientation _).2 h).preservesOrientation
        (Φ.contMDiff.mdifferentiableAt (by simp))
        (Φ.mfderivToContinuousLinearEquiv (by simp) x).bijective)⟩

/-- **The set of homeomorphism classes of oriented integral homology 3-spheres.**  Exactly one
bijection with the set of classes up to homeomorphism carries the class of each homology sphere to
its class. -/
theorem existsUnique_equiv_homeoClass : ∃! e : Manifold3.HomologySphereClass ≃ HomeoClass,
    ∀ M h, e (HomologySphereClass.mk M h) = HomeoClass.mk M h := by
  have key : ∀ a b : {M : BordismB.ClosedOrientedManifold 3 //
      IsIntegralHomologySphere (𝓡 3) M.carrier},
      a.1.orientation.Diffeomorphic b.1.orientation ↔
        ∃ f : a.1.carrier ≃ₜ b.1.carrier,
          a.1.orientation.HomeomorphPreserves b.1.orientation f := fun a b =>
    have := a.2.2.2.2.2.1
    diffeomorphic_iff
  refine ⟨Quot.congrRight key, fun M h => rfl, fun e he => Equiv.ext fun c => ?_⟩
  induction c using Quot.ind with
  | mk a => exact he a.1 a.2

end Checks.HomologySphereClass
