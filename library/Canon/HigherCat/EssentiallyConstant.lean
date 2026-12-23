import Canon.HigherCat.Core
import Canon.HigherCat.WeakEquivalence

/-!
# Essentially constant n-uple simplicial spaces, through the constant diagram

The degeneracy maps of an n-uple simplicial space `X` assemble into a map to `X` from the
constant n-uple simplicial space on its level `(0, …, 0)`. The space `X` is essentially constant
when this map is a weak equivalence of n-uple simplicial spaces, that is, a weak homotopy
equivalence at every level.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.constCoreMap X`: the map `c(X_{0, …, 0}) ⟶ X`.
* `HigherCat.IsEssentiallyConstantDiagram X`: this map is a levelwise weak equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-- The map `c(X_{0, …, 0}) ⟶ X` from the constant n-uple simplicial space on the level
`(0, …, 0)` of `X`, all of whose structure maps are identities, to `X`: its component at a
multi-index `k` is the degeneracy map `X_{0, …, 0} ⟶ X_k` induced by the unique morphism from
`k` to `(0, …, 0)`. -/
def NUpleSimplicialSpace.constCoreMap (X : NUpleSimplicialSpace.{u} n) :
    NUpleSimplicialSpace.const n X.core ⟶ X where
  app k := X.map (toZero k.unop).op
  naturality k k' h := by
    change 𝟙 (X.obj (op (zeroIndex n))) ≫ X.map (toZero k'.unop).op =
      X.map (toZero k.unop).op ≫ X.map h
    rw [Category.id_comp, ← X.map_comp]
    exact congrArg X.map (Quiver.Hom.unop_inj
      (funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _))

/-- An n-uple simplicial space `X` is essentially constant when the map `c(X_{0, …, 0}) ⟶ X`
from the constant n-uple simplicial space on its level `(0, …, 0)`, given by the degeneracy
maps, is a weak equivalence of n-uple simplicial spaces: a weak homotopy equivalence at every
multi-index.

See more: calaque-scheimbauer-infinity-n-cobordisms p.12
See more: schommer-pries-invertible-tft p.33
See more: lurie-classification-tft-cobordism-hypothesis p.33
See more: calaque-scheimbauer-infinity-n-cobordisms p.12
Convention: spaces are simplicial sets and weak homotopy equivalences are those of the Kan–Quillen model structure, as in the source of Calaque and Scheimbauer; the levels are arbitrary simplicial sets, where that source takes Kan complexes. -/
def IsEssentiallyConstantDiagram (X : NUpleSimplicialSpace.{u} n) : Prop :=
  ∀ k : (Fin n → SimplexCategory)ᵒᵖ, IsWeakEquivalence (X.constCoreMap.app k)

end HigherCat
