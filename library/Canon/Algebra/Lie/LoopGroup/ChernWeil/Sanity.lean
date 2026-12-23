import Canon.Algebra.Lie.LoopGroup.ChernWeil
import Canon.Lemmas.ComplementaryLemmas.Clutching.Uniqueness

/-!
# Tests: characteristic classes on the group of based loops

For the circle the classes exist. In the lowest degree there is only one, minus the degree of loops
for the first Chern form.
-/

namespace LoopGroupChernWeilSanity

open scoped Manifold
open FurtherTheory.FirstChernClass (chernForm)

/-- For the circle the data exist, and the classes of the invariant polynomials of higher degree
vanish.
Catalogue: rt-con-maps-c-c-g-g-prim-d-c-g. -/
theorem exists_loopGroupChernWeil : ∃ D : Representation.LoopGroupChernWeil (𝓡 1) Circle,
    ∀ d P, D.transgression (d + 1) P = 0 :=
  ⟨ComplementaryLemmas.Clutching.circleChernWeil, fun _ _ => rfl⟩

/-- For the circle the class of the first Chern form is minus the degree of loops, since the Hopf
bundle has total curvature minus one.
Catalogue: rt-con-maps-c-c-g-g-prim-d-c-g. -/
theorem transgression_chernForm (D : Representation.LoopGroupChernWeil (𝓡 1) Circle) :
    D.transgression 0 chernForm = -ComplementaryLemmas.Clutching.degreeClass :=
  ComplementaryLemmas.Clutching.transgression_chernForm D

/-- The map is not zero.
Catalogue: rt-con-maps-c-c-g-g-prim-d-c-g. -/
theorem transgression_chernForm_ne_zero (D : Representation.LoopGroupChernWeil (𝓡 1) Circle) :
    D.transgression 0 chernForm ≠ 0 :=
  ComplementaryLemmas.Clutching.transgression_chernForm_ne_zero D

end LoopGroupChernWeilSanity
