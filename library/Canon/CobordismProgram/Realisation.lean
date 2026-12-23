import Canon.HigherCat.NUple

/-!
# The realisation of an n-uple simplicial space

The geometric realisation of an n-uple simplicial space, taken in simplicial sets: the diagonal,
whose `q`-simplices are the `q`-simplices of the level `([q], …, [q])`.

For an `(∞, n)`-category presented by such a diagram it is the source's model of the groupoid
completion; the universal property of that completion is not stated here.

## Main definitions

* `CobordismProgram.realisation n`: the diagonal, as a functor from n-uple simplicial spaces to
  simplicial sets.
-/

universe u

open CategoryTheory Opposite

namespace CobordismProgram

open HigherCat

/-- The diagonal multi-index `[q] ↦ ([q], …, [q])`, as a functor. -/
abbrev diagonalIndex (n : ℕ) : SimplexCategory ⥤ (Fin n → SimplexCategory) :=
  Functor.pi' fun _ => 𝟭 SimplexCategory

/-- The **geometric realisation** `|X|` of an n-uple simplicial space `X`, as a functor: the
diagonal simplicial set, whose set of `q`-simplices is the set of `q`-simplices of the space at
the multi-index `([q], …, [q])`, an operator acting in all the directions and in the space at
once.

See more: schommer-pries-invertible-tft p.12
See more: schommer-pries-invertible-tft p.37
See more: dugger-hocolim-primer p.105
Convention: the realisation is formed in simplicial sets, where that of a simplicial diagram of simplicial sets is its diagonal; its topological realisation is the realisation of the n-uple simplicial space. For n = 0 it is the space at the empty multi-index. -/
def realisation (n : ℕ) : NUpleSimplicialSpace.{u} n ⥤ SSet.{u} where
  obj X :=
    { obj := fun q => (X.obj ((diagonalIndex n).op.obj q)).obj q
      map := fun {q q'} f =>
        (X.obj ((diagonalIndex n).op.obj q)).map f ≫ (X.map ((diagonalIndex n).op.map f)).app q'
      map_id := fun q => by
        simp
      map_comp := fun {q q' q''} f g => by
        simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
        rw [NatTrans.naturality_assoc] }
  map φ :=
    { app := fun q => (φ.app ((diagonalIndex n).op.obj q)).app q
      naturality := fun q q' f => by
        dsimp only
        rw [Category.assoc, ← NatTrans.comp_app, φ.naturality, NatTrans.comp_app,
          NatTrans.naturality_assoc] }
  map_id _ := rfl
  map_comp _ _ := rfl

end CobordismProgram
