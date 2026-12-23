import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The nerve of Segal's category of pointed finite sets

The base simplicial set over which symmetric monoidal infinity-categories are defined.  The
category of pointed finite sets is given in a skeletal form, in an arbitrary universe, so that
its nerve lives in the same category `SSet.{w}` as the simplicial sets mapping to it.
-/

universe w

open CategoryTheory Simplicial

namespace InfinityCat

/-- The objects of Segal's category of pointed finite sets: the pointed set `{*, 1, …, n}` is
recorded by the natural number `n`, lifted to the universe `w`. -/
def FinPtd : Type w := ULift.{w} ℕ

namespace FinPtd

/-- The object `{*, 1, …, n}` of the category of pointed finite sets. -/
abbrev of (n : ℕ) : FinPtd.{w} := ULift.up n

/-- The number of points of an object other than its base point. -/
abbrev card (m : FinPtd.{w}) : ℕ := ULift.down m

/-- The category structure on pointed finite sets.  A base-point preserving map from
`{*, 1, …, m}` to `{*, 1, …, n}` is stored as a function `Fin m → Option (Fin n)`: the value
`none` stands for the base point, and the base point is always sent to the base point.  The
composite of `f` and `g` sends `i` to the base point if `f i` is the base point and to
`g (f i)` otherwise. -/
instance category : Category.{0} FinPtd.{w} where
  Hom m n := Fin m.card → Option (Fin n.card)
  id _ := some
  comp f g := fun i => (f i).bind g
  id_comp f := by funext i; rfl
  comp_id f := by funext i; simp
  assoc f g h := by funext i; simp [Option.bind_assoc]

end FinPtd

/-- The nerve of Segal's category of pointed finite sets.  Its vertices are the pointed sets
`{*, 1, …, n}` for natural numbers `n`, an edge is a map of sets preserving the base point,
and an `m`-simplex is a chain of `m` composable such maps.

Convention: a pointed map from `{*, 1, …, m}` to `{*, 1, …, n}` is stored as a function `Fin m → Option (Fin n)` (`none` is the base point); points other than the base point are numbered from 0.

See more: lurie-ha p.165 ; lurie-ha p.166 -/
def NFin : SSet.{w} := nerve FinPtd.{w}

namespace NFin

/-- The vertex `{*, 1, …, n}` of the nerve of the category of pointed finite sets. -/
def pt (n : ℕ) : NFin.{w} _⦋0⦌ := nerveEquiv.symm (FinPtd.of n)

end NFin

end InfinityCat
