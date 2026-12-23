/-
Rules of surgery extend to all bordism classes.
-/
import Canon.Lemmas.BordismPresentation.Presentation.FaithfulOfRules
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.PieceValue.Realised
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.PieceValue.Slab
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.SurgeryFunctor

/-!
# Rules of surgery extend

The functor of rules of surgery has the values of the pieces of slabs, and every piece is a
translate of one of these, so it has the values of all pieces.

## Main results

* `BordismPresentation.Surgery.Rules.exists_isExtension`: every system of rules has an extension.
-/

open CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Surgery.Rules

universe v u

variable {D : Type u} [Category.{v} D]

/-- **Every system of rules of surgery extends to all bordism classes**: there is a multiplicative
assignment with the values of the diffeomorphisms and of all elementary pieces. -/
theorem exists_isExtension (R : Rules D) :
    ∃ G : ∀ {L M : ClosedOrientedManifold 2}, (L ⟶ M) → (R.obj L ⟶ R.obj M), R.IsExtension G := by
  obtain ⟨G, hcomp, hdiffeo, hslab⟩ := R.exists_slabFunctor
  exact ⟨G, hcomp, hdiffeo, fun P => R.apply_eq_el_of_slabs exists_joinSlab exists_birthSlab @G
    hcomp hdiffeo hslab P⟩

end BordismPresentation.Surgery.Rules
