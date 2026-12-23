/-
The dual of a morphism of the oriented bordism category.
-/
import Canon.Bordism.Category
import Canon.Lemmas.Bordism.Reverse

/-!
# The dual of a class of bordisms

A morphism of the bordism category is a class of bordisms from `M` to `N`.  Reversing the
orientation of a bordism in the class gives a bordism from `N` to `M` (`BordismB.reverse`), and
equivalent bordisms have equivalent reverses (`BordismB.Equiv.reverse`), so this is an operation
on morphisms which turns them around and leaves the objects alone.

## Main definitions

* `BordismB.Hom.reverse f`: the dual of the class `f`, the class of the reversed bordisms.
-/

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

namespace Hom

/-- The dual, or adjoint, of a morphism `f` from `M` to `N` of the bordism category: the class,
from `N` to `M`, of the bordisms of `f` with the opposite orientation.  A bordism and its reverse
are the same manifold; the two ends keep their orientations and exchange their roles.

See more: sawin-direct-sum-indecomposable-tqft p.3
See more: sawin-direct-sum-indecomposable-tqft p.2
See more: sawin-direct-sum-indecomposable-tqft p.3 -/
def reverse (f : Hom M N) : Hom N M :=
  Quotient.map BordismB.reverse (fun _ _ h => Equiv.reverse h) f

end Hom

end BordismB
