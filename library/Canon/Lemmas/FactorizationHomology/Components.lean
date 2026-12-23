import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Canon.FactorizationHomology.Manifold

/-!
# The functor of connected components

The set of connected components of a manifold is a functor of embeddings, with values in
types: `FactorizationHomology.Mfld.components n`.
-/

universe u

open CategoryTheory

namespace FactorizationHomology

variable {n : ℕ}

/-- The functor of connected components, from finitary manifolds of dimension `n` and
embeddings to types: a manifold goes to its set of connected components, an embedding to the
map that sends the component of a point to the component of its image. -/
def Mfld.components (n : ℕ) : Mfld.{u} n ⥤ Type u where
  obj M := ConnectedComponents M
  map {M N} g := ↾(g.1.continuous.connectedComponentsMap)
  map_id M := by
    ext x
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rfl
  map_comp g g' := by
    ext x
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rfl

/-- The functor of connected components sends an embedding to the map of components. -/
theorem Mfld.components_map_mk {M N : Mfld.{u} n} (g : M ⟶ N) (x : M) :
    (Mfld.components n).map g (ConnectedComponents.mk x) = ConnectedComponents.mk (g.1 x) :=
  rfl

end FactorizationHomology
