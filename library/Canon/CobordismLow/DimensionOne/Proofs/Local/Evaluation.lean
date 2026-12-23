import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Canon.CobordismLow.Structured.Proofs.Local.Evaluation

/-!
# The index maps in one direction

The index maps of `CobordismLow.Local` in one direction, taken at a map of ordinals.

## Main definitions

* `CobordismLow.DimensionOne.segalIndex`, `vertexIndex`: the index maps of a Segal morphism and of
  a map of ordinals.
* `CobordismLow.DimensionOne.constIndex`: an ordinal as an index in one direction.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne

open Local

variable {k q : ℕ}

/-- The index map of a Segal morphism. -/
abbrev segalIndex (r k : ℕ) (β : Fin r) : Index.mk r k ⟶ Index.mk 1 k :=
  Local.segalIndex r (fun _ : Fin 1 ↦ SimplexCategory.mk k) β

/-- The index map of a map of ordinals. -/
abbrev vertexIndex (r : ℕ) (g : (⦋q⦌ : SimplexCategory) ⟶ ⦋k⦌) : Index.mk r k ⟶ Index.mk r q :=
  Local.vertexIndex r fun _ : Fin 1 ↦ g

/-- Index maps of maps of ordinals compose. -/
theorem vertexIndex_comp (r : ℕ) {j : ℕ} (g : (⦋q⦌ : SimplexCategory) ⟶ ⦋k⦌)
    (g' : (⦋j⦌ : SimplexCategory) ⟶ ⦋q⦌) :
    vertexIndex r g ≫ vertexIndex r g' = vertexIndex r (g' ≫ g) :=
  Local.vertexIndex_comp r _ _

/-- The index `[k] ↦ (fun _ ↦ [k])`, through which a simplicial space in one variable gives its
levels. -/
def constIndex : SimplexCategory ⥤ (Fin 1 → SimplexCategory) :=
  Functor.pi' fun _ ↦ 𝟭 SimplexCategory

end CobordismLow.DimensionOne
