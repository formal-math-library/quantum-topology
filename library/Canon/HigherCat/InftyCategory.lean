import Canon.HigherCat.NFold

/-!
# `(∞, n)`-categories

An `(∞, n)`-category is modelled by an n-fold complete Segal space: a diagram of spaces indexed
by `n` simplices that composes in each of its `n` directions, is globular, and whose invertible
morphisms of every dimension are already seen by the spaces of morphisms of lower dimension.

## Main definitions

* `HigherCat.IsInftyNCategory X`: the n-uple simplicial space `X` is an `(∞, n)`-category.
-/

universe u

namespace HigherCat

/-- An `(∞, n)`-category: an n-uple simplicial space `X` that is an n-fold complete Segal space.
First, `X` is an n-fold Segal space: in every direction it satisfies the Segal condition, with
homotopy fibre products, and behind an index `0` it is essentially constant, that is, the maps
of the diagram `X_{k_1, …, k_{i-1}, 0, •, …, •}` are weak homotopy equivalences. Second, `X` is
complete: for every direction `i` and all values `k_1, …, k_{i-1}` of the earlier indices, the
simplicial space `k ↦ X_{k_1, …, k_{i-1}, k, 0, …, 0}` is a complete Segal space.

See more: lurie-classification-tft-cobordism-hypothesis p.34
See more: lurie-classification-tft-cobordism-hypothesis p.33
See more: lurie-classification-tft-cobordism-hypothesis p.33
Convention: all levels are Kan complexes, the source's meaning of a space; with no direction, outside the source's `n ≥ 1`, the condition says that the single level is a Kan complex. -/
def IsInftyNCategory {n : ℕ} (X : NUpleSimplicialSpace.{u} n) : Prop :=
  IsCompleteNFoldSegal X

end HigherCat
