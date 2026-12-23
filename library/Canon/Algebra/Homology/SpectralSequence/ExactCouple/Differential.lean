/-
The differential of an exact couple.
-/
import Canon.Algebra.Homology.SpectralSequence.ExactCouple.Defs

/-!
# The differential of an exact couple

For an exact couple `⟨D, E; i, j, k⟩` the composite `d = j ∘ k : E → E` is a differential on `E`:
`d ∘ d = j ∘ (k ∘ j) ∘ k = 0`, because `k ∘ j = 0`.  The complex `E ⟶ E ⟶ E` that it gives is in
`Canon.Algebra.Homology.SpectralSequence.ExactCouple.ShortComplex`; the derived couple, whose
module `E'` is the homology of `E` with respect to `d`, is in
`Canon.Algebra.Homology.SpectralSequence.ExactCouple`.

## Main definitions

* `ExactCouple.differential C`: the map `d = j ∘ k : E ⟶ E`.

## Main statements

* `ExactCouple.differential_comp_differential`: `d ∘ d = 0`.
-/

open CategoryTheory

universe u v

namespace ExactCouple

variable {R : Type u} [Ring R] (C : ExactCouple.{u, v} R)

/-- The differential `d = j ∘ k : E → E` of an exact couple `⟨D, E; i, j, k⟩`: the map
`k : E → D` followed by `j : D → E`.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.508.
See more: Stacks Project, Tag 011R; Miller, Lectures on Algebraic Topology, Definition 63.1; Cohen,
Bundles, Homotopy, and Manifolds, Definition 2.1 -/
def differential : C.E ⟶ C.E := C.k ≫ C.j

/-- `d ∘ d = j k j k = 0`, as `k ∘ j = 0`. -/
theorem differential_comp_differential : C.differential ≫ C.differential = 0 := by
  ext x
  exact (congrArg C.j.hom (C.exact_jk.apply_apply_eq_zero (C.k.hom x))).trans (map_zero _)

end ExactCouple
