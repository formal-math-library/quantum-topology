import Canon.HigherCat.HoCat

/-!
# The first two directions of a triple simplicial space

A triple simplicial space, restricted along one of its first two indices, is a simplicial object
of simplicial spaces; operators of the two directions commute.

## Main definitions

* `HigherFusion.firstDirection Y b`, `HigherFusion.secondDirection Y a`: the simplicial objects
  of simplicial spaces got from `Y` by fixing one of the first two indices.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace HigherFusion

open HigherCat

/-- The simplicial object `a ↦ Y_{a, b, •}` of simplicial spaces, for a fixed second index `b`.  For
a braided monoidal category delooped twice it is the direction along which objects are tensored:
`HigherFusion.exists_tensor_iso_firstDirection`.

See more: lurie-classification-tft-cobordism-hypothesis p.107
Convention: a braided monoidal category is read as its iterated delooping, the data (2′), so its tensor product is composition in the first direction of a triple simplicial space; stated for every such space and every value of the second index. -/
def firstDirection (Y : NUpleSimplicialSpace.{u} (2 + 1)) (b : SimplexCategory) :
    SimplicialObject (NUpleSimplicialSpace.{u} 1) :=
  Y.curry ⋙ (Functor.whiskeringLeft _ _ _).obj
    ((Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ (consFunctor 1).op)).obj (op b))

/-- The simplicial object `b ↦ Y_{a, b, •}` of simplicial spaces, for a fixed first index
`a`. -/
def secondDirection (Y : NUpleSimplicialSpace.{u} (2 + 1)) (a : SimplexCategory) :
    SimplicialObject (NUpleSimplicialSpace.{u} 1) :=
  NUpleSimplicialSpace.curry (n := 1) (Y.curry.obj (op a))

/-- The two directions commute: an operator of the first index followed by one of the second is
the same as the one of the second followed by the one of the first. -/
theorem firstDirection_map_comm (Y : NUpleSimplicialSpace.{u} (2 + 1)) {a a' b b' : SimplexCategory}
    (f : a' ⟶ a) (g : b' ⟶ b) :
    (firstDirection Y b).map f.op ≫ (secondDirection Y a').map g.op =
      (secondDirection Y a).map g.op ≫ (firstDirection Y b').map f.op := by
  ext k : 2
  exact ((Y.curry.map f.op).naturality
    (((Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ (consFunctor 1).op)).map
      g.op).app k)).symm

end HigherFusion

end
