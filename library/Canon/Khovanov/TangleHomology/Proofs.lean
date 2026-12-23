/-
Sutured Khovanov homology of tangles and braids: proofs.
-/
import Canon.Khovanov.TangleHomology.Statements
import Canon.Lemmas.FurtherTheory.TangleClosure.OrientedExists
import Canon.Lemmas.FurtherTheory.TangleClosure.Pieces
import Canon.Lemmas.Khovanov.AnnularBraidLink
import Canon.Lemmas.Knot.TangleClosure.Closing
import Canon.Lemmas.Knot.TangleClosure.Existence
import Canon.Lemmas.Knot.TangleClosure.Seam
import Canon.Lemmas.Knot.TangleClosure.Turning
import Canon.Lemmas.FurtherTheorems.BraidDetection.OrientedClosure

/-!
# Braids have rank-one sutured Khovanov homology: proof

The closure of a tangle that is isotopic to a braid is annularly isotopic to a link turning
monotonically about the axis, and such links have one-dimensional homology in the top degree.
-/

open Set

namespace KhovanovB

open Knot

/-- **Braids have rank-one sutured Khovanov homology.**

Route: the source notes that all resolutions but one of a braid diagram backtrack; here the same
count gives rank one in annular degree `n` for a closed braid diagram
(`KhovanovB.nonempty_skhWeightPiece_linearEquiv_of_isClosedBraidDiagram`), and the invariance of
sutured annular homology, which the source takes from Asaeda-Przytycki-Sikora and Roberts, is
`KhovanovB.planarEquiv_of_annularIsotopic`, through
`KhovanovB.finrank_skhWeightPiece_eq_one_of_annularIsotopic`.  Not in the source: the isotopy
with moving ends is made one family of arcs (`Knot.ArcFamily.exists_of_isMovedTo`), whose ends,
run back to time `0` at the seam, close it to a family of links from the closure to a closed
braid (`Knot.ClosingData.strandFamily`, `Knot.StrandFamily.exists_annularIsotopic`). -/
theorem finrank_tangleSKh_eq_one_of_isotopic_braid_proved {n c : ℕ} (T B : BalancedTangle n c)
    (hB : B.IsBraid) (hT : T.Isotopic B) :
    (∃ (T' : BalancedTangle n c) (A : Diagram.AnnularPD) (o : A.toPD.Orientation),
        T.Isotopic T' ∧ T'.IsOrientedClosureDiagram A o) ∧
      ∀ (T' : BalancedTangle n c) (A : Diagram.AnnularPD) (o : A.toPD.Orientation),
        T.Isotopic T' → ∀ hA : T'.IsOrientedClosureDiagram A o,
          Module.finrank (ZMod 2)
            ↥(⨆ p : ℤ × ℤ, tangleSKhPiece (ZMod 2) T' hA p.1 p.2) = 1 := by
  obtain rfl : c = 0 := hB.circle_isEmpty
  refine ⟨FurtherTheorems.BraidDetection.exists_isotopic_isOrientedClosureDiagram T,
    fun T' A o₀ hT' hA => ?_⟩
  rw [FurtherTheory.TangleClosure.iSup_tangleSKhPiece_eq]
  obtain ⟨m, L, o, ⟨T'', hrel, hcar⟩, hdiag⟩ :=
    FurtherTheory.TangleClosure.isClosureDiagram_of_oriented hA
  obtain ⟨α, hα, hmono⟩ := ArcFamily.exists_of_isMovedTo hB
    (BalancedTangle.Isotopic.eqvGen_isMovedTo (.trans _ _ _ (.symm _ _ hT) hT')) hrel
  obtain ⟨β, k, η, hlin, hβ, hβmono⟩ :=
    (α.comp (fun u => 1 - u) (contDiff_const.sub contDiff_id)).exists_hasLinearEnds
  have hβ0 : β.carrier 0 = T''.carrier := by
    rw [hβ, ← hα]
    simp [ArcFamily.carrier, ArcFamily.comp]
  have hcar' : L.carrier = closureMap '' β.carrier 0 := by rw [hcar, hβ0]
  obtain ⟨σ, hfeet, hseam⟩ := β.exists_seam hlin L hcar'
  obtain ⟨ε, ζ, μ, ν, hmar⟩ := β.exists_margins hlin.zone_pos
  let D : ClosingData n := ⟨β, k, η, ε, ζ, μ, ν, hlin, hmar, σ, hfeet, hseam⟩
  obtain ⟨K, r, S, hiso, hS, hS', hK, hKcar⟩ :=
    D.strandFamily.exists_annularIsotopic (L := L) (hcar'.trans D.image_carrier_zero.symm)
  have hpos := D.deriv_curve_one_pos (hβmono fun i t ht => by
    show 0 < (derivWithin (α.arc (1 - 1) i) (Icc 0 1) t).2
    rw [sub_self]
    exact hmono i t ht)
  refine finrank_skhWeightPiece_eq_one_of_annularIsotopic hiso (fun j t => ?_) ?_ hdiag
  · simp only [hK]
    exact D.strandFamily.planeDet_ne_zero_of_monotone ((hS j).differentiable (by simp) t) (hS' j t)
      (hpos _ _)
  · rw [hKcar]
    exact D.strandFamily.encard_meetings_of_monotone hpos

end KhovanovB
