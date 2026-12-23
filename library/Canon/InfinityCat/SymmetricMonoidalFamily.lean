import Canon.InfinityCat.SymmetricMonoidal

/-!
# CoCartesian families of symmetric monoidal infinity-categories

A coCartesian family of symmetric monoidal infinity-categories over a simplicial set `S` is a
coCartesian fibration over `S × N(Fin_*)` each of whose fibres over a vertex of `S` is a
symmetric monoidal infinity-category.

## Main definitions

* `InfinityCat.IsCoCartesianFamily q`;
* `InfinityCat.familyFibreProj q s`: the structure map of the fibre over a vertex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {X S : SSet.{u}}

/-- The fibre over a vertex `s` of `S` of a map to `S × N(Fin_*)`, with its map to `N(Fin_*)`. -/
abbrev familyFibreProj (q : X ⟶ S ⊗ NFin.{u}) (s : S _⦋0⦌) :
    (fibre (q ≫ fst S NFin.{u}) s : SSet.{u}) ⟶ NFin.{u} :=
  (fibre (q ≫ fst S NFin.{u}) s).ι ≫ q ≫ snd S NFin.{u}

/-- A map `q : X ⟶ S × N(Fin_*)` is a *coCartesian `S`-family of symmetric monoidal
infinity-categories* if it is a coCartesian fibration and, for every vertex `s` of `S`, the map
from the fibre over `s` to `N(Fin_*)` is a symmetric monoidal infinity-category.

See more: lurie-ha p.724 ; lurie-ha p.169
Convention: the source's definition for the commutative operad, with the parameter as the first factor of the product; a coCartesian fibration of infinity-operads over it is a symmetric monoidal infinity-category in the sense of the second page. -/
def IsCoCartesianFamily (q : X ⟶ S ⊗ NFin.{u}) : Prop :=
  IsCoCartesianFibration q ∧ ∀ s : S _⦋0⦌, IsSymmetricMonoidal (familyFibreProj q s)

end InfinityCat
