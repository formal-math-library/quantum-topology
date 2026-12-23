/-
The closed link of a word as a labelled closure of its braid.
-/
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Conjugation
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Isotopy
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Labels
import Canon.Other.Proofs.Lemmas.Braid.Word.Invariance
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy

/-!
# The closed link of a word among the labelled closures

* `Canon.BraidGroup.IsLabelledClosure.exists_closedLink_isIsotopicVia`: the closed link of a word
  is isotopic to every labelled closure of its braid.
-/

noncomputable section

namespace Canon.BraidGroup.IsLabelledClosure

variable {m : ℕ} {w : BraidWord m} {F : SpatialFramedLink} {g : Fin m → Fin F.numComponents}

open BraidWord

/-- The closed link of a word represents every labelled closure of its braid: an isotopy carries
the component through each position to the component that labels it, with its framing. -/
theorem exists_closedLink_isIsotopicVia (h : IsLabelledClosure (ofWord w) F g) :
    ∃ (hg : w.closedLink.IsGeneric)
      (e : Fin w.closedLink.numComponents ≃ Fin F.numComponents),
      (w.closedLink.blackboard hg.immersed).IsIsotopicVia F e ∧
        ∀ p, e (w.componentAt p) = g p := by
  obtain ⟨hg, hC⟩ := w.exists_isLabelledClosure_closedLink
  obtain ⟨e, ψ, r, H, he⟩ := hC.isIsotopicMatching h
  refine ⟨hg, e, SpatialFramedLink.isIsotopicVia_of_framingNumber_eq
    (F := w.closedLink.blackboard hg.immersed) (G := F) e ψ r H fun i => ?_, he⟩
  rw [h.framingNumber_eq_crossingLabelSum, hC.framingNumber_eq_crossingLabelSum]
  congr 1
  funext p
  by_cases hp : g p = e i
  · exact (if_pos hp).trans (if_pos (e.injective ((he p).trans hp))).symm
  · exact (if_neg hp).trans
      (if_neg fun hq => hp ((he p).symm.trans (congrArg e hq))).symm

end Canon.BraidGroup.IsLabelledClosure

end
