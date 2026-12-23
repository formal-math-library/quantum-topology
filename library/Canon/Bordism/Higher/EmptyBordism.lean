import Canon.Bordism.Higher.Gamma
import Canon.Lemmas.Bordism.Higher.Box

/-!
# The empty bordism

Every space of embedded bordisms has a distinguished object, the empty manifold with the unit
interval in every direction. In the `Γ`-object of tuples of disjoint bordisms it appears in each
value as the tuple of empty manifolds; these are the units of the symmetric monoidal structure
given by disjoint union, and the objects at which the bordism categories are looped.

## Main definitions

* `HigherBord.PBordGamma.empty n d m`: the `m`-tuple of empty bordisms, an object of the value
  at `⟨m⟩` of the `Γ`-object of bordisms.
-/

open CategoryTheory

namespace HigherBord

/-- The `m`-tuple of empty bordisms: the object of the value at `⟨m⟩` of the `Γ`-object of
`n`-dimensional bordisms cut along `d` directions all of whose `m` entries are the empty
manifold, with the interval from `0` to `1` in each of the `d` directions. For `m = 1` this is
the empty bordism, the distinguished object of the space of bordisms; for `m = 0` it is the
empty tuple, whose images in the other values are these tuples.

See more: calaque-scheimbauer-infinity-n-cobordisms p.52
Convention: stated in every value of the `Γ`-object, the source's object being the entry of the value at `⟨1⟩`; the intervals are those of the source, from `0` to `1` in every direction, read as the closed intervals of this model. -/
def PBordGamma.empty (n d m : ℕ) :
    HigherCat.NUpleSimplicialSpace.Obj ((PBordGamma n d).obj m) :=
  ⟨(fun _ => IntSimplex.unitFamily 0 0, fun _ => ∅),
    ⟨0, fun _ => ⟨PBordSimplex.empty 0 n fun _ => IntSimplex.unitFamily 0 0, rfl,
      Set.image_empty _⟩⟩,
    fun _ _ _ => Set.disjoint_empty _⟩

end HigherBord
