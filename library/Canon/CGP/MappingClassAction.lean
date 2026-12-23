/-
The operators of diffeomorphisms, and so of mapping classes, on the graded vector spaces of
decorated surfaces.
-/
import Canon.CGP.GradedStateSpace
import Canon.Surface.MappingClassGroup

/-!
# The action of mapping classes on the graded vector spaces of decorated surfaces

A diffeomorphism `f` of a decorated surface `S` which keeps the decoration, the Lagrangian
subspace excepted, has a mapping cylinder `M_f`, a decorated cobordism from `S` to itself, and
the graded theory turns it into an endomorphism `𝕍(M_f)` of the graded vector space `𝕍(S)`.
It depends only on the isotopy class of `f` relative to the decoration, so the mapping classes
act through their representatives which keep the decoration.

A mapping class of `Surface.Mod` remembers the marked points as a set, and neither their framings
nor the base points: two such representatives of one class may have different operators, which
is why the operator is attached to the diffeomorphism.

## Main definitions

* `CGP.IsDiffeomorphismOperator S f L`: the endomorphism `L` of `𝕍(S)` is the operator of the
  diffeomorphism `f`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory

namespace CGP

variable {r : ℕ} [NeZero r]

/-- The endomorphism `L` of the graded vector space `𝕍(S)` is the **operator of the
diffeomorphism** `f` of the decorated surface `S`: the map `𝕍(M_f)` induced by a mapping cylinder
`M_f` of `f` from `S` to itself.  Having one makes `f` preserve the orientation, the marked
points with their framings up to positive factors, the base points and the class of `S`.

As `CGP.DecoratedCobordism.IsMappingCylinder` does not compare Lagrangian subspaces, `M_f` is
also the composite of the cylinder of `f` which ends at the Lagrangian subspace `f_*(L)` and of
the cylinder from `f_*(L)` back to `L`: so this is the endomorphism `N_f` of the source.

Mapping cylinders of one diffeomorphism are diffeomorphic, so `f` has at most one operator, and
isotopic diffeomorphisms relative to the decoration have the same one: it is the operator of
this mapping class.

See more: bcgp-non-semisimple-tqft p.13
See more: bcgp-non-semisimple-tqft p.56
Convention: f is a representative; L depends only on its isotopy class rel decoration (§3.3.1), for ω = 0 and no marks on its class in Mod(Σ): this is f ↦ N_f. Lagrangians are not compared: the cylinder back to L is built in. Graded theory (degree 0: V(S ⊔ Ŝ_0)), any ω and marks. -/
def IsDiffeomorphismOperator (S : DecoratedSurface r)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (L : GradedStateSpace S ⟶ GradedStateSpace S) : Prop :=
  ∃ M : DecoratedCobordism S S, M.IsMappingCylinder f ∧ IsGradedStateMap M L

end CGP
