import Canon.Lemmas.Checks.BottomTangle.Proofs.LinkClosure

/-!
# A bottom tangle has one closure

The closure of a bottom tangle is a framed link with numbered and directed components. A word that
draws a bottom tangle has a closure, and the closures of the word are the framed links isotopic to
this one, with its numbering, its directions and its framings.

## Main results

* `Diagram.Sliced.IsClosureLink.isotopicB`: two closures of one word are isotopic.
* `Diagram.Sliced.IsBottomTangle.exists_isClosureLink_iff`: existence and uniqueness.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon Canon.SlicedTangle

namespace Diagram.Sliced

variable {w : List (List Elementary)} {n : ℕ}
  {K K' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Two closures of one bottom tangle are isotopic, each component to the one with its number and in
its direction. -/
theorem IsClosureLink.isotopicB (h : IsClosureLink w n K) (h' : IsClosureLink w n K') :
    K.toLink.IsotopicB K'.toLink := by
  obtain ⟨hw, -, o, D, comp, par, L, hm, ⟨L₁, hiso₁, hD⟩, hiso, hd⟩ := h
  obtain ⟨-, -, o', D', comp', par', L', hm', ⟨L₁', hiso₁', hD'⟩, hiso', hd'⟩ := h'
  obtain ⟨v, hv, hrec, -, hnum⟩ := Checks.BottomTangle.exists_isNumberedDiagram_closure hw hm hD
    (fun d i _ hi => (hd d).1 i (Or.inl hi)) fun d hout => (hd d).2.1 hout
  obtain ⟨v', hv', hrec', -, hnum'⟩ := Checks.BottomTangle.exists_isNumberedDiagram_closure hw hm'
    hD' (fun d i _ hi => (hd' d).1 i (Or.inl hi)) fun d hout => (hd' d).2.1 hout
  obtain rfl : v = v' := Checks.BottomTangle.eq_of_colourConnected hnum.colourConnected hv hv'
    (hrec.trans hrec'.symm)
  have hp : PlainIsotopic [] []
      ((BottomTangleDiagram.colouredArcs _root_.id 0 ++ v).map
        (Slice.colourStrands (Equiv.refl (Fin n))))
      (BottomTangleDiagram.colouredArcs _root_.id 0 ++ v) := by
    rw [show Slice.colourStrands (Equiv.refl (Fin n)) = _root_.id from
      funext fun x => colourStrands_id x, List.map_id]
    exact .refl ((BottomTangleDiagram.isPath_colouredArcs _root_.id 0).append hv)
  obtain ⟨e, ψ, r, H, he⟩ := hnum.isIsotopicMatching_of_plainIsotopic hnum' (Equiv.refl (Fin n)) hp
  obtain rfl : e = Equiv.refl (Fin n) := Equiv.ext he
  have h := Knot.Link.isotopicB_ofPeriodOne (L := L₁) (M := L₁'.toPeriodOne) (Equiv.refl _) ψ r H
  rw [show Knot.Link.ofPeriodOne L₁'.toPeriodOne (Equiv.refl (Fin n)) = L₁' from
    Knot.Link.ofPeriodOne_toPeriodOne L₁'] at h
  exact (hiso.trans (hiso₁.trans h).toSphere).trans (hiso'.trans hiso₁'.toSphere).symm

/-- **A bottom tangle has one and only one closure**: a word that draws a bottom tangle has a
closure, and its closures are the framed links with the framings of this one whose links are
isotopic to it, with the numbering and the directions of the components. -/
theorem IsBottomTangle.exists_isClosureLink_iff (hw : IsBottomTangle w n) :
    ∃ K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      ∀ K', IsClosureLink w n K' ↔ K.toLink.IsotopicB K'.toLink ∧ K'.framing = K.framing := by
  obtain ⟨K, hK⟩ := hw.exists_isClosureLink
  refine ⟨K, fun K' => ⟨fun h => ⟨hK.isotopicB h, funext fun i => (h.2.1 i).trans (hK.2.1 i).symm⟩,
    fun ⟨h, hf⟩ => ?_⟩⟩
  obtain ⟨-, hfr, o, D, comp, par, L, hm, hD, hiso, hd⟩ := hK
  exact ⟨hw, fun i => (congrFun hf i).trans (hfr i), o, D, comp, par, L, hm, hD,
    h.symm.trans hiso, hd⟩

end Diagram.Sliced

end
