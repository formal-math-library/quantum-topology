import Canon.AlgebraicGeometry.Spectral.AbelianVariety.Biextension
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.Sheaves
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.Stacks
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.Matrices

/-!
# The isomorphism `elementsIso`
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet

noncomputable section

namespace ComplementaryLemmas.Spectral.FiniteSets

/-- The elements of a finite set are the maps from the set with one element. -/
def elementsIso : coyoneda.obj (op ⟨1⟩) ≅ elements.{u} :=
  NatIso.ofComponents fun X =>
    Equiv.toIso (Equiv.funUnique (ULift.{u} (Fin 1)) (ULift.{u} (Fin X.card)))

instance : PreservesFiniteProducts elements.{u} where
  preserves _ := preservesLimitsOfShape_of_natIso elementsIso

instance (X : FiniteStack.{u}) : Finite (elements.obj X) :=
  inferInstanceAs (Finite (ULift.{u} (Fin X.card)))

variable (Q : ObjectProperty FiniteStack.{u + 1}) [Q.IsClosedUnderIsomorphisms]

variable (k : Type (u + 1)) [Field k]

end ComplementaryLemmas.Spectral.FiniteSets
