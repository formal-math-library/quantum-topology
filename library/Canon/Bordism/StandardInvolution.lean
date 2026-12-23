/-
The involution of the state space of the standard surface of genus g.
-/
import Canon.Lemmas.Bordism.StandardSurfaceObj

/-!
# The involution on the state spaces of the standard surfaces

In a three-dimensional theory every genus has one standard surface, a row of tori, and so one
state space.  Juhász places the row in space symmetrically about the vertical axis through its
middle; the rotation by half a turn about this axis reverses the order of the tori and turns
each of them by half a turn about its own vertical axis.  Its mapping cylinder gives an
involution of the state space.

## Main definition

* `BordismB.TQFT.involution F g`: the involution of the state space of the surface of genus `g`.

## Implementation notes

No embedding of the surfaces in space is used: in the angles of the tori the rotation is the
map which sends `(z, w)` on torus `i` to `(-z, w)` on torus `g + 1 - i`, the first angle being
the one about the vertical axis, in whose direction the two points of the connected sums are
opposite.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace BordismB.TQFT

/-- The **involution** `*_g` of the state space `A_g = F(Σ_g)` of the standard surface of genus
`g` in a theory `F` of dimension `2 + 1`: the linear map `F(c_ι)` of the mapping cylinder of the
rotation `ι` of `Σ_g` by half a turn about the vertical axis through the middle of the row of
tori, which exchanges torus `i` with torus `g + 1 - i`.

See more: juhasz-tqft-via-surgery p.37
See more: juhasz-tqft-via-surgery p.37
Convention: the rotation is written in angles, `(z, w)` on torus `i` going to `(-z, w)` on torus `g + 1 - i`; in the embedded row the first angle turns about the vertical axis of each torus, so this is the half turn about the middle vertical axis; for `g = 0` it exchanges the two discs. -/
def involution {k : Type u} [Field k] (F : TQFT 2 (ModuleCat.{u} k)) (g : ℕ) :
    F.obj (StandardSurface.bordismObj g) →ₗ[k] F.obj (StandardSurface.bordismObj g) :=
  F.inducedMap (StandardSurface.halfTurn g) (StandardSurface.preserves_halfTurn g)

end BordismB.TQFT
