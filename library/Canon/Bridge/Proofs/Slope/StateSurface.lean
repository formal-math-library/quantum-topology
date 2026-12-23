import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Diagram.Adequate
import Canon.Lemmas.Knot.TrivialLink
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Orientation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateKnotSlopes

/-!
# Crossings of diagrams of knots in the 3-sphere

The crossing counts on which the slopes of the state surfaces of an adequate diagram depend agree
with those of the code of the other part of the library, and a diagram of a non-trivial knot has crossings.

## Main results

* `Diagram.PD.numNegative_toLinkDiagram`, `Diagram.PD.numPositive_toLinkDiagram`.
* `Diagram.PD.IsDiagramOfSphere.numCrossings_pos`: diagrams of non-trivial knots have crossings.
-/

noncomputable section

open scoped Manifold

namespace Diagram.PD

variable (P : PD) (o : P.Orientation)

/-- The negative crossings of the translation are those of sign `-1`. -/
theorem numNegative_toLinkDiagram :
    (P.toLinkDiagram o).numNegative =
      ((Finset.univ : Finset (Fin P.numCrossings)).filter fun c => P.sign o c = -1).card := by
  have h : ∀ c : P.Crossing, P.isPositiveAt o c = false ↔ P.sign o c = -1 := fun c => by
    rw [sign_eq_ite_isPositiveAt]
    cases P.isPositiveAt o c <;> simp
  refine Finset.card_bij' (fun c _ => c) (fun c _ => c) ?_ ?_ (fun _ _ => rfl) fun _ _ => rfl
  · exact fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, (h c).1 (Finset.mem_filter.1 hc).2⟩
  · exact fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, (h c).2 (Finset.mem_filter.1 hc).2⟩

/-- The positive crossings of the translation are those of sign `1`. -/
theorem numPositive_toLinkDiagram :
    (P.toLinkDiagram o).numPositive =
      ((Finset.univ : Finset (Fin P.numCrossings)).filter fun c => P.sign o c = 1).card := by
  have h : ∀ c : P.Crossing, P.isPositiveAt o c = true ↔ P.sign o c = 1 := fun c => by
    rw [sign_eq_ite_isPositiveAt]
    cases P.isPositiveAt o c <;> simp
  refine Finset.card_bij' (fun c _ => c) (fun c _ => c) ?_ ?_ (fun _ _ => rfl) fun _ _ => rfl
  · exact fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, (h c).1 (Finset.mem_filter.1 hc).2⟩
  · exact fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, (h c).2 (Finset.mem_filter.1 hc).2⟩

/-- The crossings of a code are positive or negative. -/
theorem card_sign_eq_one_add_card_sign_eq_neg_one :
    (Finset.univ.filter fun c : Fin P.numCrossings => P.sign o c = 1).card +
      (Finset.univ.filter fun c : Fin P.numCrossings => P.sign o c = -1).card =
        P.numCrossings := by
  rw [← numPositive_toLinkDiagram, ← numNegative_toLinkDiagram]
  exact (P.toLinkDiagram o).numPositive_add_numNegative

variable {P o} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A diagram of a knot that is not isotopic to the unknot has crossings. -/
theorem IsDiagramOfSphere.numCrossings_pos (h : P.IsDiagramOfSphere o K)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) : 0 < P.numCrossings := by
  obtain ⟨L, hL, hrep⟩ := isDiagramOfSphere_iff_represents.1 h
  refine Canon.LinkDiagram.Represents.numCrossings_pos hrep rfl fun hu => hK ?_
  exact hL.trans (Knot.Link.isUnknot_toPeriodOne_iff.1 hu).toSphere

end Diagram.PD

end
