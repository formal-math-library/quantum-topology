import Canon.Braid.FramedAlexander.Statements
import Canon.Lemmas.Braid.UprightTwist
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.FramedTwist

/-!
# Alexander's theorem for framed oriented links: proof

Every framed oriented link in `ℝ³` is a closure of a braid, with the blackboard framing.
-/

open scoped Manifold

namespace Braid

/-- Alexander's theorem, framed oriented version: every framed oriented link in `ℝ³`, with any
number `m` of components, is a closure of some braid `β` on some number `n` of strands, with the
blackboard framing.

Route: the link under the framed link is isotopic to a link that winds around the vertical axis,
by Alexander's argument with triangle moves (`Knot.Link.exists_isotopic_braided`), and the
framing is carried along this isotopy (`Knot.FramedLink.exists_isotopic_of_link_isotopic`). On
the braided link the carried field differs from the vertical field by a whole number of twists
along each component (`Knot.FramedLink.exists_isotopic_twist`). Each twist is traded for a kink:
the component is pushed to a thin cylinder around the axis along a helix
(`Braid.IsBraided.exists_kinkWindow`) and the helix is made to wind once more around the axis
(`Braid.IsKinkWindow.exists_kink`), which changes the vertical field by one twist; induction on
the number of twists gives a braided link whose vertical field is the given framing
(`Braid.IsBraided.exists_upright_isotopic_twist`). Finally a braided link with the vertical
field is isotopic, as a framed link, to a closed braid of a word with the vertical field
(`Braid.IsBraided.exists_isClosedBraid_upright_isotopic`). Departure: the source quotes the
statement for framed links without an argument; the kinks are the standard way to adjust the
blackboard framing, here carried out around the braid axis so that the link stays braided. -/
theorem exists_isBlackboardClosure_proved {m : ℕ}
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ (n : ℕ) (β : BraidGroup n), IsBlackboardClosure β L := by
  obtain ⟨L₁, h01, hbr⟩ := L.toLink.exists_isotopic_braided
  obtain ⟨K₁, rfl, hiso₁⟩ := L.exists_isotopic_of_link_isotopic h01
  have hbr₁ : IsBraided K₁.toLink := hbr
  obtain ⟨k, hk⟩ := K₁.exists_isotopic_twist (upright K₁.toLink hbr₁) fun _ _ => rfl
  obtain ⟨K₂, h₂, hiso₂⟩ := hbr₁.exists_upright_isotopic_twist k
  obtain ⟨N, w, C, hC, hw, hiso₃⟩ := h₂.exists_isClosedBraid_upright_isotopic
  exact ⟨N, BraidGroup.mk N (FreeGroup.mk w), w, upright C hC, rfl, hw,
    isBlackboard_upright C hC, (hiso₁.trans (hk.trans (hiso₂.symm.trans hiso₃))).symm⟩

end Braid
