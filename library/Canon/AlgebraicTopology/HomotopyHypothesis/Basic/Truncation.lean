/-
The realisation of the singular set and the Postnikov truncations of a pointed space.
-/
import Canon.AlgebraicTopology.LoopSpace.Basic
import Canon.Lemmas.AlgebraicTopology.KanRealization.PointedMaps
import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
import Mathlib.AlgebraicTopology.SingularSet

/-!
# CW replacement and Postnikov truncation of pointed spaces

* `ComplementaryLemmas.singularRealization`: the functor `X ↦ |Sing X|` on pointed spaces.
* `ComplementaryLemmas.postnikovTruncation m`: the functor that kills the homotopy groups above degree `m`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite

namespace ComplementaryLemmas

/-- The vertex of the singular set of a pointed space at the basepoint. -/
def singularVertex (X : PointedTopCat.{u}) : (TopCat.toSSet.obj X.right) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm X.pt

/-- A pointed map sends the vertex at the basepoint to the vertex at the basepoint. -/
theorem toSSet_map_singularVertex {X Y : PointedTopCat.{u}} (f : X ⟶ Y) :
    (TopCat.toSSet.map f.right).app (op ⦋0⦌) (singularVertex X) = singularVertex Y :=
  congrArg TopCat.toSSetObj₀Equiv.symm
    (ConcreteCategory.congr_hom (Under.w f) PUnit.unit : f.right.hom X.pt = Y.pt)

/-- The functor `X ↦ |G (Sing X)|` on pointed spaces, for a functor `G` on simplicial sets with a
natural map `K ⟶ G K`, which carries the basepoint along. -/
def singularRealizationAlong {G : SSet.{u} ⥤ SSet.{u}} (η : 𝟭 SSet.{u} ⟶ G) :
    PointedTopCat.{u} ⥤ PointedTopCat.{u} where
  obj X := SSet.pointedRealization ((η.app (TopCat.toSSet.obj X.right)).app (op ⦋0⦌)
    (singularVertex X))
  map {X Y} f := Under.homMk (SSet.toTop.map (G.map (TopCat.toSSet.map f.right))) (by
    ext
    refine (SSet.toTop_map_realizationPoint _ _).trans (congrArg SSet.realizationPoint ?_)
    rw [← toSSet_map_singularVertex f]
    exact (ConcreteCategory.congr_hom (congr_app (η.naturality (TopCat.toSSet.map f.right))
      (op ⦋0⦌)) (singularVertex X)).symm)
  map_id X := Under.UnderMorphism.ext (((TopCat.toSSet ⋙ G) ⋙ SSet.toTop).map_id X.right)
  map_comp f g := Under.UnderMorphism.ext
    (((TopCat.toSSet ⋙ G) ⋙ SSet.toTop).map_comp f.right g.right)

/-- The functor `X ↦ |Sing X|` on pointed spaces: it replaces a space by a CW complex with the same
homotopy groups. -/
abbrev singularRealization : PointedTopCat.{u} ⥤ PointedTopCat.{u} :=
  singularRealizationAlong (𝟙 (𝟭 SSet.{u}))

/-- The `m`-th Postnikov truncation of a pointed space, the realisation of the `(m + 1)`-coskeleton
of its singular set: its homotopy groups up to degree `m` are those of the space, the others are
trivial. -/
abbrev postnikovTruncation (m : ℕ) : PointedTopCat.{u} ⥤ PointedTopCat.{u} :=
  singularRealizationAlong (SimplicialObject.coskAdj (m + 1)).unit

end ComplementaryLemmas
