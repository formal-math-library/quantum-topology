/-
Planar codes of links and of tangles without ends.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.ChainTransfer

/-!
# Planar codes

The code of a link is planar when it is planar as the code of a tangle without ends.

## Main results

* `KhRTwo.isPlanar_code`: the comparison.
-/

open Function
open Canon (LinkDiagram VirtualTangleDiagram)

namespace KhRTwo

/-- Conjugate maps reach as many classes. -/
theorem numClassesUnder_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {f g : α → α} {f' g' : β → β} (hf : f' ∘ e = e ∘ f) (hg : g' ∘ e = e ∘ g) :
    Canon.numClassesUnder f' g' = Canon.numClassesUnder f g := by
  have h : Canon.closureUnder f' g' ∘ e = Finset.image e ∘ Canon.closureUnder f g :=
    funext fun x => by
      simp only [Canon.closureUnder, comp_apply, ← Fintype.card_congr e]
      induction Fintype.card α with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply', iterate_succ_apply', ih]
        simp only [Finset.image_union, Finset.image_image, hf, hg]
  rw [Canon.numClassesUnder, ← Finset.image_univ_equiv e, Finset.image_image, h,
    ← Finset.image_image, Finset.card_image_of_injective _ (Finset.image_injective e.injective),
    Canon.numClassesUnder]

/-- A link code is planar if it is as the code of a tangle without ends. -/
theorem isPlanar_code {D : LinkDiagram} (h : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar) :
    D.IsPlanar := by
  have h₁ := numClassesUnder_eq (Equiv.sumEmpty (Fin D.numCrossings × Fin 4) (Fin 0)).symm
    (f := D.edge) (g := D.turn) (f' := (VirtualTangleDiagram.ofLinkDiagram D).edge)
    (g' := (VirtualTangleDiagram.ofLinkDiagram D).turn) rfl rfl
  have h₂ := numClassesUnder_eq (Equiv.sumEmpty (Fin D.numCrossings × Fin 4) (Fin 0)).symm
    (f := fun x => D.turn (D.edge x)) (g := id)
    (f' := fun x => (VirtualTangleDiagram.ofLinkDiagram D).turn
      ((VirtualTangleDiagram.ofLinkDiagram D).edge x)) (g' := id) rfl rfl
  have h' : 2 * D.numFaces + 0 = 2 * D.numCrossings + 0 +
      4 * Canon.numClassesUnder D.edge D.turn := (congrArg (2 * · + 0) h₂).symm.trans
    (h.trans (congrArg (2 * D.numCrossings + 0 + 4 * ·) h₁))
  show D.numFaces = _
  omega

end KhRTwo
