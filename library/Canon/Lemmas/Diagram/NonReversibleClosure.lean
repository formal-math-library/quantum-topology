/-
A bottom tangle whose closure is not isotopic to its reverse.
-/
import Canon.Diagram.BottomClosure
import Canon.Lemmas.Diagram.NonReversibleArc
import Canon.Lemmas.Knot.SphereDiagramReverse

/-!
# A bottom tangle whose closure is not isotopic to its reverse

The closure of the arc `Diagram.Sliced.NonReversible.arc` is the closed braid from which it is cut.

## Main results

* `Diagram.Sliced.NonReversible.isClosureLink`: the closed braid is the closure of the arc.
* `Diagram.Sliced.NonReversible.not_isClosureLink_reverse`: its reverse is not.
* `Diagram.Sliced.NonReversible.not_isotopicB_reverse`: the closure is not isotopic to its reverse.
-/

open scoped Manifold

namespace Diagram.Sliced.NonReversible

open Braid

/-- **The closed braid is the closure of the arc.** -/
theorem isClosureLink
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosedBraid NonReversible.word K) :
    IsClosureLink arc 1 { toLink := K.toSphere, framing := fun _ => -4 } := by
  obtain ⟨o, ho, D, ⟨comp, par, hm⟩, hD⟩ := exists_isDiagramOf h
  have hframing : ∀ i, -4 = bottomLinkingMatrix arc 1 i i := by decide +kernel
  exact ⟨by decide +kernel, hframing, o, D, comp, par, K, hm, hD, Knot.Link.IsotopicB.refl _,
    fun d => ⟨fun _ _ => Subsingleton.elim _ _, ho d⟩⟩

variable {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The reverse of the closure of the arc, whatever its framing, is not the closure of the arc. -/
theorem not_isClosureLink_reverse (h : IsClosureLink arc 1 K) (f : Fin 1 → ℤ) :
    ¬ IsClosureLink arc 1 { toLink := K.toLink.reverse, framing := f } := by
  obtain ⟨-, -, o, D, comp, par, L, hm, hD, hL, hd⟩ := h
  rintro ⟨-, -, o₁, D₁, comp₁, par₁, L₁, hm₁, hD₁, hL₁, hd₁⟩
  have h1 : (toPD (closure arc 1)).IsDiagramOfSphere o K.toLink := ⟨L, hL, D, ⟨comp, par, hm⟩, hD⟩
  obtain ⟨o', ho'⟩ := o.exists_reverse
  refine not_isDiagramOfSphere (fun d => (hd₁ d).2) (fun d => ?_)
    ⟨L₁, hL₁, D₁, ⟨comp₁, par₁, hm₁⟩, hD₁⟩ (h1.reverse ho')
  rw [ho', Bool.eq_iff_iff.2 ((hd d).2.trans (hd₁ d).2.symm)]

/-- **The closure of the arc is not isotopic to its reverse.** -/
theorem not_isotopicB_reverse (h : IsClosureLink arc 1 K) :
    ¬ K.toLink.IsotopicB K.toLink.reverse := fun hK => by
  refine not_isClosureLink_reverse h K.framing ?_
  obtain ⟨hb, hf, o, D, comp, par, L, hm, hD, hL, hd⟩ := h
  exact ⟨hb, hf, o, D, comp, par, L, hm, hD, hK.symm.trans hL, hd⟩

end Diagram.Sliced.NonReversible
