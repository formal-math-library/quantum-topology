/-
The closure of a diagram of a bottom tangle without crossings.
-/
import Canon.Diagram.BottomClosure
import Canon.Lemmas.Diagram.KinkedUnlink

/-!
# The closure of a diagram of a bottom tangle without crossings

* `Diagram.Sliced.isClosureLink_unlink_of_numCrossings_eq_zero`: if the closed word of a bottom
  tangle has no crossings and `n` circles, its closure is the trivial link with `n` components.
* `Diagram.Sliced.isClosureLink_nil`: the closure of the empty bottom tangle is the link without
  components.
-/

open scoped Manifold ContDiff

namespace Diagram.Sliced

/-- If the closed word of a bottom tangle has no crossings and `n` circles, its closure is the
trivial link with `n` components, framed by the diagonal of the linking matrix of the word. -/
theorem isClosureLink_unlink_of_numCrossings_eq_zero {w : List (List Elementary)} {n : ℕ}
    (hb : IsBottomTangle w n) (h0 : (toPD (closure w n)).numCrossings = 0)
    (hl : (toPD (closure w n)).loops = n) :
    IsClosureLink w n
      { toLink := (Knot.unlink n).toSphere, framing := fun i => bottomLinkingMatrix w n i i } := by
  have hd : ∀ d : (toPD (closure w n)).Dart, False := by
    intro d
    have h1 : d.1.val < (toPD (closure w n)).numCrossings := d.1.isLt
    omega
  obtain ⟨D, hD, hc⟩ := Knot.exists_isDiagramOf_unlink_crossingNumber_eq_zero n
  let o : (toPD (closure w n)).Orientation :=
    ⟨fun _ => true, fun d => (hd d).elim, fun d => (hd d).elim, fun _ => true⟩
  obtain ⟨comp, par, hm⟩ := PD.presents_of_numCrossings_eq_zero _ o D h0 hl
    (D.crossingNumber_eq_zero_iff.1 hc)
  exact ⟨hb, fun _ => rfl, o, D, comp, par, Knot.unlink n, hm, hD, Knot.Link.IsotopicB.refl _,
    fun d => (hd d).elim⟩

/-- The closure of the empty bottom tangle is the link without components. -/
theorem isClosureLink_nil :
    IsClosureLink [] 0 { toLink := (Knot.unlink 0).toSphere, framing := fun _ => 0 } := by
  have h := isClosureLink_unlink_of_numCrossings_eq_zero (w := []) (n := 0) (by decide)
    (by decide) (by decide)
  have hf : (fun i : Fin 0 => bottomLinkingMatrix [] 0 i i) = fun _ => 0 :=
    funext fun i => i.elim0
  rwa [hf] at h

end Diagram.Sliced
