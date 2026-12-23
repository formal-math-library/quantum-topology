/-
Shumakovitch's theorem on 2-torsion in the Khovanov homology of alternating knots and links: proof.
-/
import Canon.Khovanov.Torsion.Proofs.Induction
import Canon.Khovanov.Torsion.Statements
import Canon.Lemmas.Khovanov.Torsion.LinkTorsion
import Canon.Lemmas.Knot.SplitDiagram
import Canon.Lemmas.Knot.Split

/-!
# Proof of Shumakovitch's theorem on 2-torsion

A diagram of the link carries a pairing modulo four, which gives the class of order two, or the
link is the unknot or a Hopf chain.
-/

open scoped Manifold
open Diagram

namespace KhovanovB

/-- A Hopf chain has at least two components. -/
theorem two_le_of_isHopfChain {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsHopfChain) : 2 ≤ n := by
  induction h with
  | hopf _ => exact le_rfl
  | connectedSum _ _ hs _ ih₁ ih₂ =>
    have := hs.card_eq
    omega

/-- **Nontrivial alternating knots have 2-torsion in Khovanov homology.**

Route: departs from Shumakovitch, who compares the rank that Lee's theorem gives for thin links with
the determinant, bounded by Thistlethwaite's theorem on the Jones polynomial, and concludes by his
theorem on the torsion of thin links; none of these is used.  An alternating diagram of a knot is
connected (`Diagram.PD.IsDiagramOf.isConnected_of_not_isSplitLink`).  A prime one with at least
three crossings is adequate and one of its two state graphs has a cycle of length at least three,
which gives a class of order two near an extreme quantum grading, as for Asaeda and Przytycki
(`KhovanovB.exists_hasTwoTorsionPairing_of_isPrime`).  The class passes from a diagrammatic
summand to the connected sum (`KhovanovB.exists_hasTwoTorsionPairing_connectSum_left` and
`KhovanovB.exists_hasTwoTorsionPairing_connectSum_right`).  Without such a class, induction on
the crossings removes curls by first Reidemeister moves and shows that the knot is the unknot
(`KhovanovB.isUnknot_or_isHopfChain`).  Independence of the diagram is the invariance of Khovanov
homology along Reidemeister moves (`KhovanovB.nonempty_khovanovCohomology_addEquiv`).  The cyclic
summand of even order comes from the structure theorem of finitely generated abelian groups
(`AddCommGroup.exists_isCompl_isAddCyclic_even_of_addOrderOf_eq_two`). -/
theorem exists_addOrderOf_eq_two_of_isAlternating_proved
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hA : K.IsAlternating)
    (hK : ¬K.IsUnknot) :
    ∃ i j : ℤ, (∃ x : K.khovanovCohomology i j, addOrderOf x = 2) ∧
      ∃ S T : AddSubgroup (K.khovanovCohomology i j), IsCompl S T ∧ IsAddCyclic S ∧
        0 < Nat.card S ∧ Even (Nat.card S) := by
  obtain ⟨P, o, hP, ha⟩ := hA
  have hc := hP.isConnected_of_not_isSplitLink one_pos
    (Knot.Link.not_isSplitLink_of_le_one K le_rfl)
  by_cases ht : ∃ i j, HasTwoTorsionPairing P i j
  · obtain ⟨i, j, ht⟩ := ht
    exact exists_cyclicSummand_khovanovCohomology K P o hP
      (isMergeSplit_of_isPlanar P.isPlanar) ht
  · rcases isUnknot_or_isHopfChain hP hc ha ht with ⟨h, hU⟩ | hH
    · exact absurd hU hK
    · exact absurd (two_le_of_isHopfChain hH) (by omega)

/-- **Non-split alternating links other than the Hopf chains have 2-torsion.**

Route: departs from Shumakovitch as the result for knots does: no appeal to Lee's theorem, to
Thistlethwaite's on the Jones polynomial or to the torsion of thin links.  A diagram of a non-split
link is connected
(`Diagram.PD.IsDiagramOf.isConnected_of_not_isSplitLink`); either it carries a pairing modulo four,
which gives the class of order two
(`KhovanovB.exists_addOrderOf_eq_two_khovanovCohomology`), or induction on the crossings shows
that the link is a Hopf chain (`KhovanovB.isUnknot_or_isHopfChain`): prime diagrams then have two
crossings and are diagrams of the Hopf link, and a diagrammatic connected sum is a diagram of a
connected sum of links. -/
theorem exists_addOrderOf_eq_two_of_isAlternating_of_not_isHopfChain_proved {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 2 ≤ n) (hA : L.IsAlternating)
    (hS : ¬L.IsSplitLink) (hH : ¬L.IsHopfChain) :
    ∃ i j : ℤ, ∃ x : L.khovanovCohomology i j, addOrderOf x = 2 := by
  obtain ⟨P, o, hP, ha⟩ := hA
  have hc := hP.isConnected_of_not_isSplitLink (by omega) hS
  by_cases ht : ∃ i j, HasTwoTorsionPairing P i j
  · obtain ⟨i, j, ht⟩ := ht
    exact exists_addOrderOf_eq_two_khovanovCohomology L P o hP
      (isMergeSplit_of_isPlanar P.isPlanar) ht
  · rcases isUnknot_or_isHopfChain hP hc ha ht with ⟨h, -⟩ | hC
    · omega
    · exact absurd hC hH

end KhovanovB
