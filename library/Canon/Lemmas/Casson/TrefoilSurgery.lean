/-
The Casson invariant of the surgery with coefficient one on the trefoil.
-/
import Canon.Casson.Basic
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Lemmas.Kirby.SurgeryIsotopy
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.TrefoilTorusKnot
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Manifold3.SurgeryHomologySphere

/-!
# The Casson invariant of a surgery on the trefoil

The left-handed trefoil is the torus knot `T(-3, 2)`, with the normalised Alexander polynomial
`T - 1 + T⁻¹`, so the surgery formula gives the Casson invariant `1` for the surgery with
coefficient `1`.

## Main results

* `Casson.isIntegralHomologySphere_sphere`: the 3-sphere is an integral homology sphere.
* `Casson.exists_trefoil_surgery`: the surgery and its invariant.
-/

open scoped Manifold ContDiff LaurentPolynomial

namespace Casson

/-- The 3-sphere is an integral homology sphere. -/
theorem isIntegralHomologySphere_sphere :
    Manifold3.IsIntegralHomologySphere (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  haveI : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv⟩

/-- Surgery on the left-handed trefoil with framing `1` gives an integral homology sphere on which
every Casson invariant takes the value `1`. -/
theorem exists_trefoil_surgery :
    ∃ (M : BordismB.ClosedOrientedManifold 3)
      (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier),
      Kirby.IsSurgery (Knot.IntFramedLink.toSphere ⟨Knot.leftTrefoil, fun _ => 1⟩) M.carrier
        M.orientation ∧
      ∀ lam : ∀ (N : Type) [TopologicalSpace N] [T2Space N]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
        Manifold.Orientation (𝓡 3) N → Manifold3.IsIntegralHomologySphere (𝓡 3) N → ℤ,
        IsCassonInvariant lam → lam M.carrier M.orientation hM = 1 := by
  have h : Int.gcd (-3) 2 = 1 := rfl
  have h0 := Knot.TorusKnotTube.isZeroFramed_tube (-3) 2 h
  have hT := Knot.TorusKnotTube.preservesOrientation_tube (-3) 2 h (-(-3 * 2))
  obtain ⟨N, _, _, _, _, oN, hs, hN⟩ :=
    Manifold3.exists_isOrientedDehnSurgery_torusKnot_and_isIntegralHomologySphere (-3) 2 h 1
  have : CompactSpace N := hN.2.2.1
  refine ⟨⟨N, oN⟩, hN, ?_, fun lam hlam => ?_⟩
  · obtain ⟨e, g, h1, h2, h3⟩ :=
      Kirby.Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery hs
    have hS : Kirby.IsSurgery (⟨Knot.torusKnot (-3) 2 h, fun _ => 1⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) N oN :=
      ⟨inferInstance, (Knot.TorusKnotTube.tube (-3) 2 h (-(-3 * 2))).twist fun _ => 1,
        fun i => by
          rw [Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hT,
            (Knot.Tube.abelianization_parallel_eq_one_iff _ i
              (Knot.Tube.parallelLoop _ i) fun _ => rfl).1 (h0 i), zero_add],
        e, g, h1, h2, h3⟩
    exact hS.of_isotopicB ⟨Equiv.refl _, fun _ => false,
      (Knot.TrefoilTorus.leftTrefoil_toSphere_isotopic_torusKnot h).symm, fun _ => rfl⟩
  · have hΔ := (Alexander.isAlexanderPolynomial_torusKnot_neg_three_two_and_isConwayNormalized_iff h
      (LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1))).2 rfl
    have e := hlam.2.2 _ (Manifold.sphereOrientation 3) isIntegralHomologySphere_sphere _ _
      1 0 N oN hN _ (Manifold.sphereOrientation 3) isIntegralHomologySphere_sphere _
      h0 rfl hs (Manifold3.isOrientedDehnSurgery_one_zero _ _ hT) hΔ
    rw [IsCassonInvariant.IsSurgeryJump,
      hlam.2.1 (Manifold.sphereOrientation 3) isIntegralHomologySphere_sphere] at e
    simpa [LaurentPolynomial.derivative_TB, LaurentPolynomial.derivative_one, map_ofNat] using e

end Casson
