/-
The symmetric monoidal data of the oriented bordism bicategory.
-/
import Canon.Lemmas.Bordism.Oriented.MonoidalCompanions
import Canon.Lemmas.Bordism.Oriented.BraidFamily

/-!
# The symmetric monoidal companions of oriented bordisms

The associativity, unit and exchange families of disjoint unions of oriented manifolds and
bordisms satisfy the two hexagon equations, and exchanging twice is the identity.  So the oriented
bordism bicategory is symmetric monoidal.

## Main definitions

* `Oriented.CobBicat.symMonCompanions m`: the data.
-/

open scoped ContDiff
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Oriented

noncomputable section

open BordismB BordismB.TwoBordism

namespace CobBicat

variable {m : ℕ}

/-- The symmetric monoidal data of the oriented bordism bicategory: disjoint union, the empty
manifold, and the canonical diffeomorphisms of disjoint unions. -/
def symMonCompanions (m : ℕ) : SymMonCompanions (tensorCompanions m) where
  toMonoidalCompanions := monoidalCompanions m
  braid := braidEquiv m
  braid_canonical φ ψ := braid_canonical φ ψ
  symm_app _ _ := ClosedOrientedManifold.OrientedDiffeo.ext fun x => by
    rcases x with x | x <;> rfl
  symm_core _ _ := funext fun x => by rcases x with x | x <;> rfl
  hexR_app _ _ _ := ClosedOrientedManifold.OrientedDiffeo.ext fun x => by
    rcases x with (x | x) | x <;> rfl
  hexS_app _ _ _ := ClosedOrientedManifold.OrientedDiffeo.ext fun x => by
    rcases x with x | x | x <;> rfl
  hexR_core _ _ _ := funext fun x => by rcases x with (x | x) | x <;> rfl
  hexS_core _ _ _ := funext fun x => by rcases x with x | x | x <;> rfl

end CobBicat

end

end Oriented
