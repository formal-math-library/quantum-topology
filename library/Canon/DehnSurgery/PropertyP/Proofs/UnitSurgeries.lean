/-
Surgeries of slope 1 and -1 on non-trivial knots have non-abelian representations in SU(2): proof.
-/
import Canon.DehnSurgery.PropertyP.Statements
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.VisibleNumbers
import Canon.Lemmas.FurtherProofs.PropertyP.Count.SolutionLaw
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.SmallSlopes

/-!
# Surgeries of slope one on non-trivial knots

* `DehnSurgery.exists_su2_nonabelian_of_unit_proved`: surgeries of slope `1` and `-1` have
  representations in `SU(2)` with non-abelian image.
-/

open scoped Manifold ContDiff

namespace DehnSurgery

open FurtherProofs.PropertyP

/-- The proof of `DehnSurgery.exists_su2_nonabelian_of_unit`.

Route: Kronheimer and Mrowka's argument by holonomy perturbations, for the slopes `1` and `-1`; they
give it beside Floer's exact triangle, which is not used here. Floer's description of the critical
points by representations on a graph is `FurtherProofs.PropertyP.exists_loopLayer_closed`, the
choice of the graph is `LowDimensionalTopology.exists_su2_nonabelian_unit_of_forall_curve`, Uhlenbeck's gauge
fixing is `FurtherProofs.PropertyP.Local.exists_coulomb_gauge`, and the stretching argument, which
stands for the gluing in Fukaya–Floer homology, is
`FurtherProofs.PropertyP.CountsSolutions.not_isVisible`. Departures: numbers of anti-self-dual
connections with insertions (`FurtherProofs.PropertyP.isInvariant_number`) stand for Donaldson's
invariants. That they do not vanish is shown along a hierarchy of the exterior of a Seifert surface
(`FurtherProofs.PropertyP.IsInductive.closedAngle`,
`FurtherProofs.PropertyP.isVisibility_isVisible`); this replaces Gabai's taut foliation, the
contact structures of Eliashberg and Thurston, Eliashberg's concave fillings, Taubes' theorem on
symplectic four-manifolds and the case of Witten's conjecture due to Feehan and Leness. -/
theorem exists_su2_nonabelian_of_unit_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (T : Knot.Tube K)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (hM : IsKnotFilling T 1 ε M) (x : M) :
    ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ a b, ρ a * ρ b ≠ ρ b * ρ a :=
  let ⟨_, h, hv⟩ := exists_isVisibility_number
  countsSolutions_number.exists_su2_nonabelian_unit isInvariant_number h hv hK hε hM x

end DehnSurgery
