/-
The classification of Montesinos links: proofs.
-/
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
import Canon.Knot.MontesinosClassification.Proofs.BridgeNumber

/-!
# The classification and the bridge number of Montesinos links

The standard diagram of a Montesinos link is drawn by the closed word of a row of rational
tangles, and the closed words of rows with matching invariants are the same unoriented pictures
up to isotopy.  The row can be redrawn with as many maxima as tangles, and colourings by
involutions show that no bridge position has fewer.  Conversely the invariants are read from the
standard code up to Reidemeister equivalence: from the group of its colourings and an orientation
cocycle when the excess is positive, from brackets and finite colourings otherwise.
-/

open scoped Manifold

namespace Knot

open Canon.UnorientedWord

/-- **Bonahon–Siebenmann.**

Route: the page quotes the theorem from Burde and Zieschang (Theorem 12.28) without a proof. The two
standard codes are Reidemeister equivalent, by Reidemeister's theorem for links in the sphere
(`Knot.Link.reidemeisterEquiv_toUnoriented_of_orientationPreservingEquivalent`). For a positive
excess their row groups are isomorphic compatibly with all shadow sums
(`Montesinos.exists_isRowEquiv`), the orientation cocycle gives the excess and the Euler number
(`Montesinos.exists_transported_standard`), and the rigidity of polygon groups gives the classes
modulo one (`Montesinos.exists_conjugacy`); together this is
`Montesinos.invariants_eq_of_excess_pos`. The types without positive excess are told apart by
brackets, colourings by dihedral groups and brackets of marked erasures
(`Montesinos.haveEqualInvariants_of_no_positive_excess`). Departure: the Seifert fibration of the
twofold branched covering, on which the published proofs rest, is not used; the row group is the
link group with squared meridians, read off the code. -/
theorem IsMontesinosLink.invariants_eq_of_equivalent_proved {n n' : ℕ} {e e' : ℤ} {r r' : List ℚ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
    (hL : IsMontesinosLink e r L) (hL' : IsMontesinosLink e' r' L') (hr : 3 ≤ r.length)
    (hr' : 3 ≤ r'.length) (h : OrientationPreservingEquivalent L.carrier L'.carrier) :
    r.length = r'.length ∧ (e : ℚ) + r.sum = (e' : ℚ) + r'.sum ∧
      ((r.map Int.fract).IsRotated (r'.map Int.fract) ∨
        (r.map Int.fract).reverse.IsRotated (r'.map Int.fract)) := by
  obtain ⟨-, hden, o, ho⟩ := hL
  obtain ⟨-, hden', o', ho'⟩ := hL'
  have hR := Link.reidemeisterEquiv_toUnoriented_of_orientationPreservingEquivalent h ho ho'
  rcases lt_or_ge 0 (Montesinos.hyperbolicExcess r) with hA | hA
  · exact Montesinos.invariants_eq_of_excess_pos hr hr' hden hden' hA hR
  rcases lt_or_ge 0 (Montesinos.hyperbolicExcess r') with hA' | hA'
  · exact Montesinos.HaveEqualInvariants.symm
      (Montesinos.invariants_eq_of_excess_pos hr' hr hden' hden hA' hR.symm)
  · exact Montesinos.haveEqualInvariants_of_no_positive_excess hr hr' hden hden' hA hA' hR

end Knot
