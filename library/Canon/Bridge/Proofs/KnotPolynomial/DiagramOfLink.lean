/-
The coloured Jones polynomials of a link of the sphere from any oriented code of it.
-/
import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.KnotPolynomial.ColoredJones
import Canon.Bridge.Proofs.KnotPolynomial.KnotJones
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Links3.Proofs.KnotPolynomial.ColouredJonesValue

/-!
# Coloured Jones polynomials of a link from a code

The cabling formula on any oriented code of a link of the 3-sphere gives the quantum integer
times `ColoredJones.ofLink`, the polynomial that the R-matrix of the irreducible representation of
quantum `sl₂` attaches to the link.

* `ColoredJones.coloredJones_eq_bracketQInt_mul_ofLink_of_isDiagramOfSphere`.
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold

namespace ColoredJones

/-- The cabled coloured Jones polynomial of a code of a link of the sphere with at least one
component, all components with the same colour, is the quantum integer times the coloured Jones
polynomial of the link. -/
theorem coloredJones_eq_bracketQInt_mul_ofLink_of_isDiagramOfSphere {k : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    {D : Diagram.PD} {o : D.Orientation} (hD : D.IsDiagramOfSphere o L) (n : ℕ) :
    LinkPoly.coloredJones D o n = Canon.bracketQInt n * ofLink L n := by
  obtain ⟨L₀, hL, hrep⟩ := Diagram.PD.isDiagramOfSphere_iff_represents.1 hD
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk L₀
  have hcard : Fintype.card D.Component = k + 1 := D.card_component.trans hD.numComponents_eq
  rcases n with _ | N
  · obtain ⟨i⟩ : Nonempty D.Component := Fintype.card_pos_iff.1 (hcard ▸ k.succ_pos)
    have h0 : Fintype.piFinset (fun _ : D.Component => (∅ : Finset ℕ)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun m hm => by simpa using Fintype.mem_piFinset.1 hm i
    simp [LinkPoly.coloredJones, LinkPoly.coloredJonesAt_eq_multiBracketAt,
      LinkPoly.multiBracketAt, h0, Canon.bracketQInt, Canon.qInt, Canon.qNat]
  · have hr := hw.closureDiagram_represents
    have hs := Published3.Links.negOnePow_strands w (N : ℤ)
    rw [hr.numComponents_eq, show L₀.toPeriodOne.numComponents = k + 1 from rfl] at hs
    -- the signs of the two formulas cancel
    have hsign : ((((((N + 1 : ℕ) : ℤ) - 1) * (Fintype.card D.Component + 1)).negOnePow : ℤˣ) :
        ℤ) * (((((N + 1 : ℕ) : ℤ) - 1) * (1 + wordExponent w + m)).negOnePow : ℤˣ) = 1 := by
      rw [show ((N + 1 : ℕ) : ℤ) - 1 = N by push_cast; ring, ← hs, hcard, ← Units.val_mul,
        ← Int.negOnePow_add, Int.negOnePow_even _ ⟨(N : ℤ) * (k + 1), ?_⟩, Units.val_one]
      push_cast
      ring
    rw [(LinkPoly.cableBracketsAgree_toLinkDiagram D o).coloredJones_eq
        (D.writhe_toLinkDiagram o).symm N.succ_pos,
      Published3.Links.coloredJones_eq_of_represents hr hrep,
      Published3.Links.coloredJones_closureDiagram, ofLink_eq_invert_normalized hw hL.symm,
      unnormalized_of_ne_zero _ (Nat.one_le_iff_ne_zero.1 (one_le_of_isClosure hw)), map_mul,
      invert_qInt, Canon.bracketQInt, QuantumGroup.otherQInt_eq, ← mul_assoc, ← map_mul, hsign,
      map_one, one_mul]
    congr 2
    exact Units.ext rfl

end ColoredJones

end
