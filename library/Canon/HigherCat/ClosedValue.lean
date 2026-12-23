/-
The value of a homotopy coherent symmetric monoidal functor on a closed cell.
-/
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.ClosedCellsUnit
import Canon.Lemmas.HigherCat.Strictification

/-!
# The value of a symmetric monoidal functor on a closed cell

A closed manifold of dimension `k` is a bordism from the empty manifold to itself, and so on
down to dimension zero: a `k`-dimensional endomorphism of the unit of the bordism category. A
field theory preserves units, so it sends the manifold to a `k`-dimensional endomorphism of
the unit of its target; for vector spaces this is a number, the invariant of the manifold
given by the theory.

Here the categories are functors from Segal's category `Γ` to multi-simplicial spaces and a
symmetric monoidal functor is a homotopy coherent map `Z` of such functors
(`HigherCat.symmMonoidalFun`). The endomorphisms of the unit are the closed cells
(`HigherCat.closedCells`): cells of the value at `⟨1⟩` with all faces in the image of the value
at `⟨0⟩`, through chosen paths. The map `Z` respects faces and the maps from the values at
`⟨0⟩` only up to the paths that it carries, so it does not send closed cells to closed cells
on the nose. It does after strictification: the target `A` has a resolution `R` with a
levelwise weak homotopy equivalence `A ⟶ R`, and `Z` gives a natural transformation into `R`
(`HigherCat.symmMonoidalFun.strictify`); both act on closed cells, and the value of `Z` at a
closed cell is the closed cell of `A` with the same image in the closed cells of `R`, up to
equivalence.

## Main definitions

* `HigherCat.symmMonoidalFun.IsClosedValue k Z c ω`: the closed cell `ω` of the target is the
  value of `Z` at the closed cell `c` of the source.
* `HigherCat.symmMonoidalFun.IsLoopValue k Z p e ℓ`: the `k`-fold loop `ℓ` at the image of the
  object `e` of the unit part of the target is the value of `Z` at the `k`-morphism `p` of the
  source, a closed one.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- The closed cell `ω` of `A` is the value at the closed cell `c` of `F` of the homotopy
coherent map `Z` of functors from Segal's category `Γ` to (n+k)-uple simplicial spaces, a
symmetric monoidal functor from `F` to `A`.

A closed cell of dimension `k` of `F` is an object of the n-uple simplicial space of the cells
of dimension `k` of `F⟨1⟩` all of whose faces lie in `F⟨0⟩`, the unit part, through chosen
paths: a `k`-dimensional endomorphism of the unit, as a closed `k`-manifold is in a bordism
category. The map `Z` has a strict model, a natural transformation from `F` to the resolution
of `A`, and `A` maps to its resolution by a natural transformation that is a weak homotopy
equivalence in every level; each of the two induces a map of closed cells. The relation says
that the image of `c` under the first and the image of `ω` under the second are equivalent
objects of the closed cells of the resolution. For `n = 0`, where the closed cells form a
space, this says that the two images lie in one path component.

See more: lurie-classification-tft-cobordism-hypothesis p.103
See more: lurie-classification-tft-cobordism-hypothesis p.4
See more: dsps-dualizable-tensor-categories p.9
Convention: the sources' case is a bordism category to a symmetric monoidal target, whose closed cells are up to equivalence the loops `Ωⁿ C` at the unit; generally both are any functors from `Γ`, the value is a closed cell, unique up to equivalence for Kan levels, compared in the target's resolution. -/
def symmMonoidalFun.IsClosedValue (k : ℕ) {n : ℕ}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (Z : (symmMonoidalFun F A).Obj)
    (c : (closedCells k F).Obj) (ω : (closedCells k A).Obj) : Prop :=
  IsEquivalentObj (closedCells k (symmMonoidalFun.resolution A))
    (objMap (closedCellsMap k (symmMonoidalFun.strictify Z)) c)
    (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A)) ω)

/-- The `k`-fold loop `ℓ` of `A⟨1⟩` at the image of the object `e` of `A⟨0⟩` is the value at the
`k`-morphism `p` of `F⟨1⟩` of the homotopy coherent map `Z` of functors from Segal's category
`Γ` to (n+k)-uple simplicial spaces, a symmetric monoidal functor from `F` to `A`.

Here `p` is a vertex of the level `(1, …, 1, 0, …, 0)` of `F⟨1⟩`, with `k` entries `1`, the
object `e` of the unit part `A⟨0⟩` has as image a unit object of `A⟨1⟩`, and `ℓ` is an object
of the `k`-fold looping of `A⟨1⟩` at it: a `k`-dimensional endomorphism of the iterated
identities of the unit. The relation says two things. First, `p` is closed: in each of its
`k` directions its source and its target, and all its faces there, are those of the unit
cell under it, the image of `p` under the maps `F⟨1⟩ ⟶ F⟨0⟩ ⟶ F⟨1⟩` of the morphisms
`⟨1⟩ ⟶ ⟨0⟩ ⟶ ⟨1⟩` of `Γ`; so a closed manifold is a bordism from the empty manifold to
itself. Second, the value of `Z` at the closed cell on `p`, which is `p` with the cells of
the unit part on its faces and constant paths, is the closed cell of `A` given by the loop
`ℓ`.

See more: lurie-classification-tft-cobordism-hypothesis p.103
See more: lurie-classification-tft-cobordism-hypothesis p.4
See more: dsps-dualizable-tensor-categories p.9
Convention: false when `p` is not closed; closed is meant on the nose, the faces of `p` being equal, not only equivalent, to those of the unit cell under it, as the faces of the bordism of a closed manifold are empty bordisms, so that no path to the unit part is chosen; the source is any functor from `Γ`, a bordism category in the sources, and the unit `e` is an argument, the sources taking the loops `Ωⁿ C` at the unit object of the target. -/
def symmMonoidalFun.IsLoopValue (k : ℕ) {n : ℕ}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (Z : (symmMonoidalFun F A).Obj)
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex n)))) _⦋0⦌) (e : (A.obj (0 : ℕ)).Obj)
    (ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) : Prop :=
  ∃ h : closedCells.HasUnitFaces k F (zeroIndex n) p,
    symmMonoidalFun.IsClosedValue k Z (closedCells.ofCell k F (zeroIndex n) p h)
      (objMap (closedCells.ofLoop k A e) ℓ)

end HigherCat
