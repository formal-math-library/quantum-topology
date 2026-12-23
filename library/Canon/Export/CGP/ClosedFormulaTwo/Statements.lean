import Canon.Bordism.Basic
import Canon.CGP.ReducedInvariant
import Canon.Diagram.NumberedDiagram
import Canon.Export.CGP.SurgeryData
import Canon.LinkPoly.ConwayPotential

/-!
# The closed formula for the invariant at `r = 2`

Statement that a value of the renormalised invariant at `r = 2` of a closed manifold with a class
is given, on some surgery link, by the Conway potential function of the link.
-/

open scoped Manifold ContDiff Real
open AlgebraicTopology QuantumGroup UnrolledSl2

namespace Export

/-- **Closed formula at `r = 2`.** Let `M` be a closed oriented 3-manifold
(`BordismB.ClosedOrientedManifold 3`), `ω` a class of
`H¹(M; ℂ/2ℤ)` and `z` a value of the renormalised invariant `Z₂(M, ω)` of `M` with the empty
graph (`CGP.IsReducedValue`).  Then `M` is integral surgery on the 3-sphere along a framed link
`L` with `n ≥ 1` components, given with a tube whose parallels are the framing, and there are
complex numbers `a j`, none an even integer, `a j` lifting the value of `ω` on the meridian
`θ ↦ Tb j (0, e^{iθ})` carried to `M`, such that, with `∇` the Conway potential function of `L`,

`z = ½ i^(σ₋-σ₊) ∏_j (d(a_j+1)/2) · (-2i) ∇_L((i^(1-(a_j+1)))_j) ·
  e^((πi/2) ∑_{i,j} ((a_i+1)(a_j+1)-1)/2 · lk_ij)`,

where `lk` is the linking matrix with the framings on the diagonal, `σ±` are the numbers of its
positive and negative eigenvalues and `d` is the modified dimension at `r = 2`.

Convention: the function `f` of the logarithmic variables is the potential `LinkPoly.conwayPotential` of a numbered diagram of `L`, taken at their exponentials; the empty graph is any graph without points.
Catalogue: qt-thm-w-export-isrenormalizedtwo-exists-closedformula -/
theorem exists_closedFormula_of_isReducedValue (M : BordismB.ClosedOrientedManifold 3)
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
              (L.toLink.linkingMatrix L.framing i j : ℂ))) :=
  sorry

end Export
