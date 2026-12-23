import Canon.Export.CGP.ClosedFormulaTwo.Statements
import Canon.Bridge.Proofs.Export.CGP.ReducedConwayFormula
import Canon.Bridge.Proofs.Export.CGP.TubeMeridianValue

/-!
# Proof of the closed formula for the invariant at `r = 2`

A value comes from a presentation by a link with a component, whose coloured value is the formula
in the Conway potential; the colours are the values of the class on the meridians of the tube.
-/

open scoped Manifold ContDiff Real
open AlgebraicTopology QuantumGroup UnrolledSl2

namespace Export

/-- A value of the renormalised invariant at `r = 2` of a closed manifold with the empty graph is
the closed formula in the Conway potential of a surgery link.

Route: the source identifies the coloured value of a computable presentation at `r = 2` with the
multivariable Alexander invariant of the link.  Here that identification is the older
`Canon.SurgeryRibbonDiagram.Depicts.exists_isAlexanderConwayFunction`, moved to presentations by
`Export.exists_conwayFunction_of_isColouredValue`; the Alexander–Conway function is the potential
of a numbered diagram (`Export.exists_conwayPotential_of_isReducedValue`), and the colour of a
component is the value of the class on the meridian of the tube
(`Export.exists_tube_meridian_evalLoop_eq`). -/
theorem exists_closedFormula_of_isReducedValue_proved (M : BordismB.ClosedOrientedManifold 3)
    (w : singularCohomologyB ℤ M.carrier (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (T : RibbonGraphB.InManifold (WeightModuleB 2) M.orientation) (hT : T.support = ∅) (z : ℂ)
    (hz : CGP.IsReducedValue T
      (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        ⟨Subtype.val, continuous_subtype_val⟩ w) z) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L.toLink) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier)
      (a : Fin n → ℂ) (P : Diagram.PD) (oP : P.Orientation) (e : P.Component ≃ Fin n),
      n ≠ 0 ∧ IsSurgeryAlong L Tb M.orientation φ ∧
      (∀ j, ∃ μ : C(Circle, M.carrier), (∀ u : Circle, μ u = φ (Tb j (0, (u : ℂ)))) ∧
        loopValue w μ = (a j : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
      (∀ j, ∀ m : ℤ, a j ≠ 2 * m) ∧
      P.IsNumberedDiagramOfSphere oP L.toLink e ∧
      z = 1 / 2 *
          Complex.I ^
            ((((L.toLink.linkingMatrix L.framing).map
                (Int.cast : ℤ → ℝ)).negInertia : ℤ) -
              ((L.toLink.linkingMatrix L.framing).map
                (Int.cast : ℤ → ℝ)).posInertia) *
          (∏ j, CGP.modifiedDim 2 (a j + 1) / 2) *
          (-2 * Complex.I *
            LinkPoly.conwayPotential P oP
              (fun c => Units.mk0 (Complex.exp (π * Complex.I / 2 * (1 - (a (e c) + 1))))
                (Complex.exp_ne_zero _)) *
            Complex.exp (π * Complex.I / 2 * ∑ i, ∑ j, ((a i + 1) * (a j + 1) - 1) / 2 *
              (L.toLink.linkingMatrix L.framing i j : ℂ))) := by
  obtain ⟨n, L, Tb, φ, Λ, κ, g, a, P, oP, e, hn, hcol, hg, ha, hP, hval⟩ :=
    exists_conwayPotential_of_isReducedValue hT hz
  refine ⟨n, ⟨L, fun i => (Tb.corePair i).sphereLinkingNumber 0 1⟩, Tb, φ, a, P, oP, e, hn,
    ⟨fun _ => rfl, hcol.1.1⟩, fun j => ?_, ha, hP, hval⟩
  obtain ⟨μ, hμ, hμv⟩ := exists_tube_meridian_evalLoop_eq hT hcol j
  exact ⟨μ, hμ, hμv.trans (hg j)⟩

end Export
