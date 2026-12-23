/-
Montesinos links have bridge positions with as many maxima as tangles.
-/
import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Montesinos.DrawnBridge
import Canon.Bridge.Proofs.Montesinos.RowCode
import Canon.Knot.MontesinosLink
import Canon.Lemmas.Diagram.Presents

/-!
# Bridge positions of Montesinos links

The standard diagram of a Montesinos link `M(e; r₁, …, rₖ)` is drawn by a closed row of tangle
words with a band, and for `k ≥ 2` this row is a word with `k` maxima.

## Main results

* `Knot.IsMontesinosLink.exists_draws`: the link is drawn by a closed row.
* `Knot.IsMontesinosLink.exists_isMorse_encard_eq_length`
-/

open scoped Manifold
open Canon

namespace Knot

variable {n : ℕ} {e : ℤ} {r : List ℚ}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- A Montesinos link in space is drawn by a closed row of tangle words of its fractions and a
band. -/
theorem IsMontesinosLink.exists_draws (hL : IsMontesinosLink e r L.toSphere) :
    ∃ A, UnorientedWord.IsRowOf (r ++ [(e : ℚ)]) A ∧
      UnorientedWord.Draws (UnorientedWord.closeWord A) L.toPeriodOne := by
  obtain ⟨-, hden, o, ho⟩ := hL
  obtain ⟨T, A, hA, hT, hi⟩ := UnorientedWord.exists_drawsTangle_montesinosOfRat e hden
  obtain ⟨d, hd⟩ := UnorientedWord.exists_lift
    (UnorientedWord.isPath_closeWord hA.isPath)
  have hrep : d.linkDiagram.toUnorientedDiagram.Represents L.toPeriodOne :=
    (Diagram.PD.exists_isDiagramOf_iff_represents.1
      ⟨o, Diagram.PD.isDiagramOfSphere_toSphere_iff.1 ho⟩).of_isIso
      (hi.symm.trans (hT.isIso_linkDiagram d hd))
  obtain ⟨E, hE, s, hs⟩ := hrep
  obtain ⟨L', hL', hiso⟩ := UnorientedWord.exists_represents_of_isIso hs hE
  refine ⟨A, hA, d, L', hd, hL', Canon.Link.IsIsotopicUnoriented.trans ?_ hiso⟩
  exact ⟨s, Canon.Link.isIsotopic_refl _⟩

/-- A Montesinos link `M(e; r₁, …, rₖ)` with `k ≥ 2` is isotopic to a Morse link with `k`
maxima. -/
theorem IsMontesinosLink.exists_isMorse_encard_eq_length (hL : IsMontesinosLink e r L.toSphere)
    (hr : 2 ≤ r.length) :
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB L' ∧
      L'.IsMorse ∧ (⋃ i, heightMaxima (L'.component i)).encard = r.length := by
  have hden : ∀ x ∈ r, x.den ≠ 1 := fun x hx => by have := hL.2.1 x hx; omega
  obtain ⟨A, hA, hd⟩ := hL.exists_draws
  obtain ⟨As, hAs, rfl⟩ := hA
  obtain ⟨As₁, As₂, h₁, h₂, rfl⟩ : ∃ As₁ As₂, List.Forall₂ UnorientedWord.IsTangleOf r As₁ ∧
      List.Forall₂ UnorientedWord.IsTangleOf [(e : ℚ)] As₂ ∧ As = As₁ ++ As₂ :=
    ⟨As.take r.length, As.drop r.length, by simpa using List.forall₂_take r.length hAs,
      by simpa using List.forall₂_drop r.length hAs, (List.take_append_drop _ _).symm⟩
  have pI := UnorientedWord.isPath_bandWord e
  have hB : UnorientedWord.IsRowOf [(e : ℚ)]
      (UnorientedWord.addWord (UnorientedWord.bandWord e) (UnorientedWord.platOf [])) :=
    UnorientedWord.IsRowOf.cons (UnorientedWord.isTangleOf_bandWord e) UnorientedWord.isRowOf_nil
  obtain ⟨C, hC, hCs⟩ := UnorientedWord.IsRowOf.append (r := r) ⟨As₁, h₁, rfl⟩ hB
  obtain ⟨W, hW, hreach, hcount⟩ :=
    UnorientedWord.exists_bridgeWord hr hden (A := UnorientedWord.rowWord As₁) ⟨As₁, h₁, rfl⟩ e
  have hsame : UnorientedWord.Same 4 (UnorientedWord.rowWord (As₁ ++ As₂))
      (UnorientedWord.addWord (UnorientedWord.rowWord As₁) (UnorientedWord.bandWord e)) :=
    (UnorientedWord.IsRowOf.same ⟨_, hAs, rfl⟩ hC).trans (hCs.symm.trans
      (UnorientedWord.Same.addWord (.refl _ _) (UnorientedWord.same_addWord_right_zero pI)
        (UnorientedWord.isPath_rowWord h₁) (hB.isPath)))
  rw [← hcount]
  exact exists_isMorse_of_draws L hreach (((hsame.closeWord.trans hW).draws _).1 hd)

end Knot
