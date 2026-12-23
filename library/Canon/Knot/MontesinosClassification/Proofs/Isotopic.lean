import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Montesinos.BridgeLower
import Canon.Bridge.Proofs.Montesinos.BridgeUpper
import Canon.Bridge.Proofs.Montesinos.Classification.Positive
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.Knot.CoreStraightening.LinkSmoothDiagrams
import Canon.Bridge.Proofs.Montesinos.RowCode
import Canon.Bridge.Proofs.Montesinos.Small.Classification
import Canon.Knot.MontesinosClassification.Statements
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# The proof of `Knot.IsMontesinosLink.ambientIsotopic_of_invariants_eq_proved`

## Main results

* `Knot.IsMontesinosLink.ambientIsotopic_of_invariants_eq_proved`
-/

open scoped Manifold

namespace Canon.UnorientedWord

/-- A closed word draws every link with a diagram of the code that it draws. -/
theorem DrawsTangle.draws {T : UnorientedVirtualTangleDiagram 4}
    {A : List UnorientedSlice} (hA : DrawsTangle T A) {P : Diagram.PD}
    (hT : T.numeratorClosure.IsIso P.toUnoriented) {o : P.Orientation} {L : Link}
    (hr : (P.toLinkDiagram o).Represents L) : Draws (closeWord A) L := by
  obtain ⟨d, hd⟩ := exists_lift (isPath_closeWord hA.1)
  obtain ⟨L', hr', hL⟩ := exists_represents_of_isIso hr
    (((Diagram.PD.isIso_toLinkDiagram_toUnoriented P o).trans hT.symm).trans
      (hA.isIso_linkDiagram d hd))
  exact ⟨d, L', hd, hr', hL⟩

/-- Two links drawn by one closed word are isotopic as unoriented links. -/
theorem Draws.isIsotopicUnoriented {w : List UnorientedSlice} {L L' : Link} (h : Draws w L)
    (h' : Draws w L') : L.IsIsotopicUnoriented L' := by
  obtain ⟨d, M, hd, hr, hL⟩ := h
  obtain ⟨d', M', hd', hr', hL'⟩ := h'
  obtain ⟨N, hN, hMN⟩ := exists_represents_of_isIso hr (isIso_linkDiagram_of_samePicture d d'
    (SamePicture.of_threads (by rw [hd, hd']) fun K _ _ C _ => by rw [hd, hd']))
  exact hL.trans (hMN.trans ((hN.isIsotopic hr').isIsotopicUnoriented.trans hL'.symm))

end Canon.UnorientedWord

namespace Knot

open Canon.UnorientedWord

/-- **Montesinos links with matching invariants are isotopic.**

Route: this half of the classification, for which the source cites Bonahon and Siebenmann, comes
from the symmetries of the diagrams that it describes.
* The standard diagram is the numerator closure of a code drawn by a row of rational tangle words
  (`Canon.UnorientedWord.exists_drawsTangle_montesinosOfRat`), and Conway's theorem, that rational
  tangle words of one fraction are equivalent, is `Canon.UnorientedWord.IsRational.same`.
* Integral parts are pushed into the band (`Canon.UnorientedWord.IsRowOf.exists_fract`), which moves
  through the row by flypes (`Canon.UnorientedWord.IsRowOf.comm_band`).
* The closed row is shifted cyclically (`Canon.UnorientedWord.same_closeWord_rotate`) and read
  backwards (`Canon.UnorientedWord.same_closeWord_reverse`), as a half turn does not change a
  rational tangle (`Canon.UnorientedWord.IsRational.turnWord`).

So rows of equal invariants close up to equivalent words
(`Canon.UnorientedWord.same_closeWord_rows`), and these draw the same unoriented links
(`Canon.UnorientedWord.Draws.isIsotopicUnoriented`). -/
theorem IsMontesinosLink.ambientIsotopic_of_invariants_eq_proved {n n' : ℕ} {e e' : ℤ}
    {r r' : List ℚ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
    (hL : IsMontesinosLink e r L) (hL' : IsMontesinosLink e' r' L') (_hr : 3 ≤ r.length)
    (hsum : (e : ℚ) + r.sum = (e' : ℚ) + r'.sum)
    (hσ : (r.map Int.fract).IsRotated (r'.map Int.fract) ∨
      (r.map Int.fract).reverse.IsRotated (r'.map Int.fract)) :
    AmbientIsotopic L.carrier L'.carrier := by
  obtain ⟨-, hden, o, ho⟩ := hL
  obtain ⟨-, hden', o', ho'⟩ := hL'
  obtain ⟨L₀, h₀, hr₀⟩ := Diagram.PD.isDiagramOfSphere_iff_represents.1 ho
  obtain ⟨L₁, h₁, hr₁⟩ := Diagram.PD.isDiagramOfSphere_iff_represents.1 ho'
  obtain ⟨T, A, hA, hT, hi⟩ := exists_drawsTangle_montesinosOfRat e hden
  obtain ⟨T', A', hA', hT', hi'⟩ := exists_drawsTangle_montesinosOfRat e' hden'
  have hu : L₀.toPeriodOne.IsIsotopicUnoriented L₁.toPeriodOne :=
    Draws.isIsotopicUnoriented
      (((same_closeWord_rows hA hA' hsum hσ).draws _).1 (hT.draws hi hr₀)) (hT'.draws hi' hr₁)
  obtain rfl : n = n' := hu.numComponents_eq
  exact (h₀.equivalent.unorientedEquivalent.trans ((Link.unorientedEquivalent_toSphere_iff.2
    (Link.isIsotopicUnoriented_toPeriodOne_iff.1 hu)).trans
      h₁.equivalent.unorientedEquivalent.symm)).ambientIsotopic_carrier

end Knot
