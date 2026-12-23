/-
Sutured Khovanov homology detects braids among all balanced tangles: proof.
-/
import Canon.Khovanov.TangleHomology.Proofs
import Canon.Lemmas.FurtherTheorems.BraidDetection.OrientedClosure
import Canon.Lemmas.FurtherTheorems.BraidDetection.Proofs.Rank
import Canon.FurtherTheorems.TangleHomology.Statements

/-!
# Sutured Khovanov homology detects braids among all balanced tangles: proof

Arcs that return to their end disc and closed components make the rank of the homology even; the
other tangles may be directed upwards, and for them the theorem is known.

## Main results

* `FurtherTheorems.TangleHomology.nonempty_tangleSKh_linearEquiv_iff_proved`: the proof.
-/

namespace FurtherTheorems.TangleHomology

open Knot KhovanovB

-- the way in which the statement finds suprema of submodules
attribute [local instance 10000] ConditionallyCompletePartialOrderSup.toSupSet

/-- **Sutured Khovanov homology distinguishes braids from other tangles.**

Route: braids have rank one by `KhovanovB.finrank_tangleSKh_eq_one_of_isotopic_braid_proved`, the
proposition that the source quotes.  Conversely the source's parity lemma for string links is
`FloerLinks.GrigsbyNi.eq_zero_of_finrank_tangleSKh_eq_one` for closed components and
`FurtherTheorems.BraidDetection.height_ends_ne` for arcs that backtrack.  Departure: instead of
changing crossings, the generators of top annular degree are counted modulo two by the directions of
the components of the closure (`FurtherTheorems.BraidDetection.even_finrank_of_sum_abs_lt`), which turn
too few times about the annulus (`FurtherTheorems.BraidDetection.sum_natAbs_lt`).  The string links
that remain are directed upwards (`FurtherTheorems.BraidDetection.exists_isUpwardOriented`) and are
braids by `FurtherTheory.GrigsbyNi.braidDetection_of_collared`.  Departure there: layered Seifert
surfaces of twisted closures replace the double branched cover, its spectral sequence to sutured
Floer homology, product detection, the Meeks–Scott theorem, the connected sum lemma and unknot
detection.  Not in the source: every tangle is isotopic to one with an oriented closure
(`FurtherTheorems.BraidDetection.exists_isotopic_isOrientedClosureDiagram`). -/
theorem nonempty_tangleSKh_linearEquiv_iff_proved {n c : ℕ} (T : BalancedTangle n c) :
    (∃ (T' : BalancedTangle n c) (A : Diagram.AnnularPD) (o : A.toPD.Orientation),
        T.Isotopic T' ∧ T'.IsOrientedClosureDiagram A o) ∧
      ∀ (T' : BalancedTangle n c) (A : Diagram.AnnularPD) (o : A.toPD.Orientation),
        T.Isotopic T' → ∀ hA : T'.IsOrientedClosureDiagram A o,
          (Nonempty (↥(⨆ p : ℤ × ℤ, tangleSKhPiece (ZMod 2) T' hA p.1 p.2) ≃ₗ[ZMod 2] ZMod 2) ↔
            ∃ B : BalancedTangle n c, B.IsBraid ∧ T.Isotopic B) := by
  refine ⟨BraidDetection.exists_isotopic_isOrientedClosureDiagram T, fun T' A o hT' hA =>
    ⟨fun ⟨e⟩ => ?_, fun ⟨B, hB, hTB⟩ => ?_⟩⟩
  · have h := e.finrank_eq.trans (Module.finrank_self (ZMod 2))
    rw [FurtherTheory.TangleClosure.iSup_tangleSKhPiece_eq] at h
    obtain ⟨B, hB, hTB⟩ := BraidDetection.exists_isBraid_isotopic
      (FurtherTheory.TangleClosure.isClosureDiagram_of_oriented hA) h
    exact ⟨B, hB, hT'.trans _ _ _ hTB⟩
  · have h := (finrank_tangleSKh_eq_one_of_isotopic_braid_proved T B hB hTB).2 T' A o hT' hA
    have := Module.finite_of_finrank_eq_succ h
    exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
      (h.trans (Module.finrank_self (ZMod 2)).symm)

end FurtherTheorems.TangleHomology
