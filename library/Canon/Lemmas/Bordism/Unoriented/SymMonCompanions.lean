/-
The symmetric monoidal structure of the unoriented bordism bicategory, as families of squares.
-/
import Canon.Lemmas.Bordism.Unoriented.MonoidalCompanions
import Canon.Lemmas.Bordism.Unoriented.BraidFamily

/-!
# The symmetry of the bordism bicategory

The exchange of the summands of a disjoint union is its own inverse and satisfies the hexagon
equations with the associativity, on manifolds and on bordisms.

## Main definitions

* `Unoriented.CobBicat.symMonCompanions m`: the data of the symmetric monoidal bicategory.
-/

open scoped ContDiff
open CategoryTheory Bicategory

namespace Unoriented

noncomputable section

namespace CobBicat

/-- **The symmetric monoidal structure of the bordism bicategory**: disjoint unions with the
empty manifold, their associativity and the exchange of their summands. -/
def symMonCompanions (m : ℕ) : SymMonCompanions (tensorCompanions m) where
  toMonoidalCompanions := monoidalCompanions m
  braid := braidEquiv m
  braid_canonical φ ψ := braid_canonical φ ψ
  symm_app X Y := (sumComm_symm Y X).symm
  hexR_app _ _ _ := Diffeomorph.ext fun x => by rcases x with (x | x) | x <;> rfl
  hexS_app _ _ _ := Diffeomorph.ext fun x => by rcases x with x | x | x <;> rfl
  symm_core f g := funext fun x => (sumCommBordism_symm g f x).symm
  hexR_core _ _ _ := funext fun x => by rcases x with (x | x) | x <;> rfl
  hexS_core _ _ _ := funext fun x => by rcases x with x | x | x <;> rfl

end CobBicat

end

end Unoriented
