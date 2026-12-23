import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.RightAdjointValueAt
import Canon.InfinityCat.UnitVertex

/-!
# The value at the unit of a right adjoint

For a map over pointed finite sets, thought of as a pullback functor between symmetric monoidal
infinity-categories, the value of its right adjoint at a unit is the object of sections of the
unit; for quasi-coherent sheaves it is the pushforward of the structure sheaf.

## Main definitions

* `InfinityCat.IsUnitAdjointValue F h s`: `s` is the value at a unit of a right adjoint of `F`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {C D : SSet.{u}} {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}}

/-- An object `s` of the underlying infinity-category of `p` *is the pushforward of the unit*
along `F : C ⟶ D` over pointed finite sets if it is the value, at some unit object of `q`, of a
right adjoint of the functor of underlying infinity-categories of `F`.  For `F` the pullback of
quasi-coherent sheaves along `f : X → S` this is `f_* O_X`, the global sections `Γ(X, O_X)` as a
sheaf on `S`.

See more: ben-zvi-francis-nadler-integral-transforms p.17 ; ben-zvi-francis-nadler-integral-transforms p.43
Convention: pushforward is the right adjoint of pullback, read at one object, so no adjoint is asked at the other objects; the unit stands for the structure sheaf, and any map over pointed finite sets is allowed, the source's case being pullback. -/
def IsUnitAdjointValue (F : C ⟶ D) (h : F ≫ q = p) (s : (underlying p : SSet.{u}) _⦋0⦌) : Prop :=
  ∃ O : (underlying q : SSet.{u}) _⦋0⦌, IsUnitVertex q O.1 ∧
    IsRightAdjointValueAt (fibreMap F h (NFin.pt 1)) O s

end InfinityCat
