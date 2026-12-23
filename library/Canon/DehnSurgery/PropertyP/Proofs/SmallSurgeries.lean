/-
Small surgeries on non-trivial knots have non-abelian representations in SU(2): proof.
-/
import Canon.DehnSurgery.PropertyP.Statements
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.VisibleNumbers
import Canon.Lemmas.FurtherProofs.PropertyP.Count.SolutionLaw
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.SmallSlopes

/-!
# Small surgeries on non-trivial knots

* `DehnSurgery.exists_su2_nonabelian_of_abs_le_two_proved`: surgeries of slope at most `2` in
  absolute value have representations in `SU(2)` with non-abelian image.
-/

open scoped Manifold ContDiff

namespace DehnSurgery

open FurtherProofs.PropertyP

/-- The proof of `DehnSurgery.exists_su2_nonabelian_of_abs_le_two`.

Route: Kronheimer and Mrowka's argument by holonomy perturbations.  Floer's description of the
critical points by representations on a graph is
`FurtherProofs.PropertyP.exists_loopLayer_closed`, the choice of the graph is
`LowDimensionalTopology.exists_su2_nonabelian_of_forall_curve`, Uhlenbeck's gauge fixing is
`FurtherProofs.PropertyP.Local.exists_coulomb_gauge`, and the stretching argument is
`FurtherProofs.PropertyP.CountsSolutions.not_isVisible`.  The slope `0` is
`FurtherProofs.PropertyP.CountsSolutions.exists_su2_nonabelian_zero`.
Departure: numbers of anti-self-dual connections with insertions
(`FurtherProofs.PropertyP.isInvariant_number`) stand for Donaldson's invariants. That they do not
vanish is shown along a hierarchy of the exterior of a Seifert surface
(`FurtherProofs.PropertyP.IsInductive.closedAngle`,
`FurtherProofs.PropertyP.isVisibility_isVisible`); this replaces Gabai's taut foliation, the
embedding in a symplectic four-manifold (Eliashberg and Thurston), Witten's conjecture for it
(Feehan and Leness) and Taubes' theorem on its Seiberg–Witten invariants. -/
theorem exists_su2_nonabelian_of_abs_le_two_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (T : Knot.Tube K)
    (p q : ℤ) (hq : 0 < q) (hr : |(p : ℚ) / q| ≤ 2)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (hM : IsKnotFilling T p q M) (x : M) :
    ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ a b, ρ a * ρ b ≠ ρ b * ρ a :=
  let ⟨_, h, hv⟩ := exists_isVisibility_number
  countsSolutions_number.exists_su2_nonabelian isInvariant_number h hv hK hq hr hM x

end DehnSurgery
