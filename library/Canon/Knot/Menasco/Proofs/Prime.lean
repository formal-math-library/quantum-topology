/-
Primeness of links with reduced alternating diagrams: proof.
-/
import Canon.Bridge.Proofs.Knot.Menasco.PrimeDiagramOfLink
import Canon.Bridge.Proofs.Knot.Menasco.TrivialSummand
import Canon.Knot.Menasco.Proofs.NonSplit
import Canon.Knot.Menasco.Statements
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SplitIsotopy
import Canon.Lemmas.Knot.SplitSphere
import Canon.Lemmas.Knot.TrivialLink

/-!
# Primeness is visible in reduced alternating diagrams

The proof of the second of Menasco's theorems.
-/

open scoped Manifold

attribute [local instance 10] TopCat.of.chartedSpace

namespace Knot

/-- The trivial link with two components is split: a plane separates its two circles. -/
theorem isSplitLink_trivialLink_two : (trivialLink 2).IsSplitLink := by
  refine (Link.IsotopicB.isSplitLink_iff (unlink_isotopic_trivialLink 2)).1
    (Link.isSplitLink_of_forall_inner_lt (EuclideanSpace.single 0 1) (3 / 2) {i | (i : ℕ) = 0}
      ⟨0, rfl⟩ ⟨1, by simp⟩ (fun i (hi : (i : ℕ) = 0) t => ?_) fun i (hi : ¬(i : ℕ) = 0) t => ?_)
  · rw [unlink_apply_eq, unlinkCurve, EuclideanSpace.inner_single_left]
    simp [hi]
    linarith [Real.cos_le_one t]
  · rw [unlink_apply_eq, unlinkCurve, EuclideanSpace.inner_single_left,
      show (i : ℕ) = 1 by omega]
    simp
    linarith [Real.neg_one_le_cos t]

/-- **Primeness is visible in reduced alternating diagrams.**

Route: departs from Menasco, who puts a sphere that meets the link twice in normal position, and
from the source, which makes this sphere a meridional annulus (Lemma 11.5) and excludes it by normal
surfaces in a twist-reduced diagram (Lemma 11.12, Proposition 11.18): none of these is used.  A
connected reduced alternating diagram of a prime link is prime, as a summand of the diagram is no
diagram of the unknot by Tait's theorem (`Diagram.PD.IsDiagramOf.isPrime_of_link_isPrime`).  For
the converse the group of a connected sum is an amalgam over a meridian
(`Knot.Link.exists_sumSplit`).  The diagram has constant Fox colourings only modulo some prime, so
the summands have too, and so a longitude is no power of a meridian in a summand that is not a
trivial knot (`Diagram.PD.IsDiagramOf.exists_commute_notMem_zpowers`, which uses the loop theorem
for knots).  Two such longitudes do not commute in the amalgam, while in the group of a prime
alternating diagram the centraliser of a meridian is commutative
(`Knot.DehnGroup.commute_of_commute_meridian`).  Non-splitness is the first of the theorems
(`Knot.not_isSplitLink_of_isConnected_of_isReduced_of_isAlternating_proved`). -/
theorem isPrime_and_not_isSplitLink_iff_isPrime_of_isAlternating_proved {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : Diagram.PD) (o : D.Orientation)
    (hD : D.IsDiagramOf o L) (hc : D.IsConnected) (hr : D.IsReduced) (ha : D.IsAlternating)
    (hx : 0 < D.numCrossings) :
    (L.toSphere.IsPrime ∧ ¬L.IsSplitLink) ↔ D.IsPrime := by
  refine ⟨fun h => hD.isPrime_of_link_isPrime hc hr ha h.1, fun hp =>
    ⟨⟨?_, fun n₁ n₂ L₁ L₂ l hl hsum => ?_⟩,
      not_isSplitLink_of_isConnected_of_isReduced_of_isAlternating_proved L D o hD hc hr ha⟩⟩
  · rintro ⟨h1, h2, h⟩
    rw [Link.unorientedEquivalent_toSphere_iff] at h
    interval_cases n
    · exact hD.not_unorientedEquivalent_trivialLink hc hr ha hx h
    · obtain ⟨o', hD'⟩ := Skein.KauffmanSphere.isDiagramOf_of_unorientedEquivalent hD h
      exact not_isSplitLink_of_isConnected_of_isReduced_of_isAlternating_proved _ D o' hD' hc hr
        ha isSplitLink_trivialLink_two
  · obtain ⟨o', hD'⟩ := Skein.KauffmanSphere.isDiagramOf_of_unorientedEquivalent hD
      (Link.unorientedEquivalent_toSphere_iff.1 hl).symm
    exact hsum.exists_trivial_summand hD' hc ha hp hx

end Knot
