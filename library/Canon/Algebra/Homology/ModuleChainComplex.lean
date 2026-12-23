import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Chain complexes over a ring

A chain complex over a ring `R` is a family of `R`-modules indexed by the integers with
differentials that lower the degree by one and square to zero.  This is Mathlib's
`ChainComplex (ModuleCat R) ℤ`; this file records the name.

## Main definition

* `ModuleChainComplex R`: the type of chain complexes of left `R`-modules, indexed by `ℤ`.
-/

universe v u

/-- A chain complex over the ring `R`: a left `R`-module `X i` for every integer `i`, with
`R`-linear differentials that lower the degree by one, from `X i` to `X (i - 1)`, such that two
successive differentials compose to zero.  The ring need not be commutative, and the modules in
negative degrees need not vanish.

It is Mathlib's `ChainComplex (ModuleCat R) ℤ` under another name.  There the differentials
form a family `d i j : X i ⟶ X j` over all pairs of integers, which is zero unless `j + 1 = i`,
and `d i j ≫ d j k = 0`.  The universe `v` is that of the modules.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.12.
See more: Stacks Project, Tag 010V; May, A Concise Course in Algebraic Topology -/
abbrev ModuleChainComplex (R : Type u) [Ring R] : Type max u (v + 1) :=
  ChainComplex (ModuleCat.{v} R) ℤ
