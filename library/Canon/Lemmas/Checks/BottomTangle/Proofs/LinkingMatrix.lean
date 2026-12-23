import Canon.Bridge.Proofs.Diagram.ClosureLinkExists
import Canon.Bridge.Proofs.Diagram.ClosureLinkPresentation
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Lemmas.Knot.LinkingNumber

/-!
# The linking matrix of a bottom tangle is that of its closure

The linking matrix of a bottom tangle is by definition the linking matrix of its closure.
`Diagram.Sliced.bottomLinkingMatrix` counts signs of crossings of a word instead. The two agree for
every word that draws a bottom tangle.

## Main results

* `Checks.BottomTangle.linkingMatrix_eq_bottomLinkingMatrix`
* `Checks.BottomTangle.exists_representsFramed_linkingMatrix_eq`
* `Checks.BottomTangle.eq_bottomLinkingMatrix_iff`
-/

noncomputable section

open scoped Manifold ContDiff
open Diagram Diagram.Sliced

namespace Checks.BottomTangle

variable {w : List (List Elementary)} {n : ℕ}
  {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The linking matrix of a bottom tangle word is the linking matrix of the closure: off the
diagonal the linking numbers of the components in the 3-sphere, on it the framings. -/
theorem linkingMatrix_eq_bottomLinkingMatrix (h : IsClosureLink w n K) :
    K.toLink.linkingMatrix K.framing = bottomLinkingMatrix w n := by
  obtain ⟨hfr, o, D, comp, par, L', hm, ⟨L'', hiso', hD'⟩, hiso, hd⟩ := h.2
  obtain ⟨φ, hφ, -, hlk⟩ := h.1.exists_representsFramed_of_isMarking hm hD'
    (fun d i _ hi => (hd d).1 i (Or.inl hi)) (fun d hout => (hd d).2.1 hout) 0
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [Knot.Link.linkingMatrix_apply_self, hfr]
  · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij,
      Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso, hiso'.linkingNumber_eq,
      ← Knot.Link.linkingNumber_toPeriodOne _ hij]
    refine (dif_neg hij).symm.trans ((congrFun₂ hlk i j).trans ?_)
    rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero]

/-- The diagonal entries are self-linking numbers too: the blackboard framed closure of the tangle
draws a framed link in space with linking matrix the linking matrix of the word. -/
theorem exists_representsFramed_linkingMatrix_eq (h : IsClosureLink w n K) :
    ∃ (F : Canon.SpatialFramedLink) (e : Fin n ≃ Fin F.numComponents),
      K.toLink.IsotopicB (Knot.Link.ofPeriodOne F.toLink e).toSphere ∧
        (h.1.toDiagram.framedClosure 0).linkDiagram.toUnorientedDiagram.RepresentsFramed F ∧
        F.linkingMatrix.submatrix e e = bottomLinkingMatrix w n := by
  obtain ⟨-, o, D, comp, par, L', hm, ⟨L'', hiso', hD'⟩, hiso, hd⟩ := h.2
  obtain ⟨φ, hφ, hrep, hlk⟩ := h.1.exists_representsFramed_of_isMarking hm hD'
    (fun d i _ hi => (hd d).1 i (Or.inl hi)) (fun d hout => (hd d).2.1 hout) 0
  refine ⟨⟨L''.toPeriodOne, φ, hφ⟩, Equiv.refl _, ?_, hrep, hlk.trans ?_⟩
  · exact (hiso.trans (Knot.Link.IsotopicB.toSphere hiso')).trans
      (.of_eq (congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne L'').symm))
  · rw [show Matrix.diagonal (0 : Fin n → ℤ) = 0 from Matrix.diagonal_zero, add_zero]

/-- The linking matrix of a bottom tangle word is the one matrix that is the linking matrix of a
closure of the tangle. -/
theorem eq_bottomLinkingMatrix_iff (hw : IsBottomTangle w n) (B : Matrix (Fin n) (Fin n) ℤ) :
    B = bottomLinkingMatrix w n ↔
      ∃ K, IsClosureLink w n K ∧ K.toLink.linkingMatrix K.framing = B := by
  refine ⟨fun h => ?_, fun ⟨K, hK, hB⟩ => hB.symm.trans (linkingMatrix_eq_bottomLinkingMatrix hK)⟩
  obtain ⟨K, hK⟩ := hw.exists_isClosureLink
  exact ⟨K, hK, (linkingMatrix_eq_bottomLinkingMatrix hK).trans h.symm⟩

end Checks.BottomTangle

end
