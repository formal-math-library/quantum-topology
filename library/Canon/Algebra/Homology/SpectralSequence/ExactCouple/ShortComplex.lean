/-
The complex `E ⟶ E ⟶ E` of an exact couple.
-/
import Canon.Algebra.Homology.SpectralSequence.ExactCouple.Differential
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The short complex of an exact couple

The differential `d = j ∘ k` of an exact couple `⟨D, E; i, j, k⟩` makes `E ⟶ E ⟶ E` a complex.
Its homology `Ker d / Im d` is the module `E'` of the derived couple, which is in
`Canon.Algebra.Homology.SpectralSequence.ExactCouple`.

## Main definitions

* `ExactCouple.shortComplex C`: the complex `E ⟶ E ⟶ E` with both maps `d`.
-/

open CategoryTheory

universe u v

namespace ExactCouple

variable {R : Type u} [Ring R] (C : ExactCouple.{u, v} R)

/-- The short complex `E ⟶ E ⟶ E` of an exact couple `⟨D, E; i, j, k⟩`, both of whose maps are
the differential `d = j ∘ k`; it is a complex because `d ∘ d = 0`.  Its homology is
`H(E; d) = Ker d / Im d`, the module `E'` of the derived couple.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.508.
See more: Stacks Project, Tag 011R; Miller, Lectures on Algebraic Topology, Definition 63.1; Cohen,
Bundles, Homotopy, and Manifolds, Definition 2.1 -/
abbrev shortComplex : ShortComplex (ModuleCat.{v} R) :=
  .mk C.differential C.differential C.differential_comp_differential

end ExactCouple
