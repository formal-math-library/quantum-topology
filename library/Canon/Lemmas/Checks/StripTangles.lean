/-
Tangle diagrams in the strip as pictures of framed tangles in a box.
-/
import Canon.Lemmas.FurtherNotions.UndirectedTangle.KauffmanRelations

/-!
# Tangles in the strip and framed tangles

A diagram in the strip is a picture of a tangle in a box, framed by the plane of the picture.
Isotopies of the strip and the second and third Reidemeister moves do not change the framed tangle,
and diagrams on top of each other are pictures of tangles on top of each other.  Every framed tangle
has a picture.  Two pictures of it differ by these moves and by the framed first move, which removes
two opposite curls.

## Main results

* `Checks.StripTangles.exists_stripTangle_hom`: the framed tangles of the tangles in the strip.
-/

open Diagram FurtherNotions FurtherNotions.UndirectedTangle

namespace Checks.StripTangles

/-- **Framed tangles are tangles in the strip** up to the framed first Reidemeister move, with the
same product. -/
theorem exists_stripTangle_hom (n : ℕ) :
    letI := StripTangle.instMonoid n
    ∃ φ : StripTangle n →* UndirectedTangle n n, Function.Surjective φ ∧
      ∀ (w w' : List (List Elementary)) (h : IsSliced w n n) (h' : IsSliced w' n n),
        φ (.mk w h) = φ (.mk w' h') ↔
          (Published3.UnorientedSlicedTangle.framedSetoid n n).r ⟨w, h⟩ ⟨w', h'⟩ :=
  ⟨FramedTangleAlgebra.ofRowsHom, fun x => let ⟨w, h, e⟩ := exists_ofRows x; ⟨.mk w h, e⟩,
    fun _ _ h h' => ⟨fun e => (sameFramed_of_ofRows_eq (h := h) (h' := h') e).2.2,
      fun h => congrArg (framedEquiv n n) (Quotient.sound h)⟩⟩

end Checks.StripTangles
