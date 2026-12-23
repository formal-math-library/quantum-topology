/-
Bounded, bounded below, free, projective, finite and acyclic chain complexes of modules.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Adjectives for chain complexes of modules

A chain complex `C` of modules over a ring `R`, indexed by the integers, is called

* *bounded* when `C_n = 0` for all `n` of large absolute value,
* *bounded below* when `C_n = 0` for all sufficiently negative `n`,
* *free* when every `C_n` is a free module,
* *projective* when every `C_n` is a projective module,
* *finite* when the direct sum of all the `C_n` is a finitely generated module,
* *acyclic* when all its homology modules vanish.

## Main definitions

* `ChainComplex.HasProperty C i`: the chain complex `C` of `R`-modules has the `i`-th of these
  six properties, numbered from `0` in the order above.
-/

universe v u

open CategoryTheory CategoryTheory.Limits DirectSum

namespace ChainComplex

/-- The chain complex `C = (C_n, ∂_n)`, `n ∈ ℤ`, of modules over the ring `R` has the property
number `i`, where the six properties are numbered from `0` to `5`:

* `0`, bounded: there is an integer `N` such that `C_n = 0` for every integer `n` with
  `|n| ≥ N`;
* `1`, bounded below: there is an integer `N` such that `C_n = 0` for every integer `n ≤ N`;
* `2`, free: each `C_n` is a free `R`-module;
* `3`, projective: each `C_n` is a projective `R`-module;
* `4`, finite: the direct sum of the modules `C_n` over all `n ∈ ℤ` is a finitely generated
  `R`-module;
* `5`, acyclic: the homology modules `H_n(C)` are zero for all `n ∈ ℤ`.

See more: Sharifi, Homological Algebra, Definition 2.7.6
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.349.
See more: Sharifi, Homological Algebra, Definition 2.7.6
Convention: one relation between a complex and the number `i` of an adjective: `0` bounded, `1` bounded below, `2` free, `3` projective, `4` finite, `5` acyclic, in this order; bounded means `C_n = 0` for `|n| ≥ N`, bounded below `C_n = 0` for `n ≤ N`; a module is zero when it is a zero object. -/
def HasProperty {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{v} R) ℤ) : Fin 6 → Prop
  | 0 => ∃ N : ℤ, ∀ n : ℤ, N ≤ |n| → IsZero (C.X n)
  | 1 => ∃ N : ℤ, ∀ n : ℤ, n ≤ N → IsZero (C.X n)
  | 2 => ∀ n : ℤ, Module.Free R (C.X n)
  | 3 => ∀ n : ℤ, Module.Projective R (C.X n)
  | 4 => Module.Finite R (⨁ n : ℤ, C.X n)
  | 5 => ∀ n : ℤ, IsZero (C.homology n)

end ChainComplex
