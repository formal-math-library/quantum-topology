/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.ClosedSubfunctor
import Mathlib.Topology.KrullDimension

/-!
# The dimension of a set of rational points

## Main definitions

* `AlgebraicGeometry.pointsDimension`: the Krull dimension of a set of `k`-points of a functor on
  `k`-algebras in its Zariski topology.
-/

noncomputable section

universe u w

open CategoryTheory

namespace AlgebraicGeometry

/-- The **dimension** of a set `s` of `k`-points of `F`: the supremum of the lengths of chains of
irreducible closed subsets of `s` in the topology induced from the Zariski topology of `F(k)`, with
`⊥` for the empty set.

See more: standard textbooks
Convention: any domain `k` and functor `F` are allowed, the default being the dimension of the space of `k`-points alone; for `k` algebraically closed and `F` the points of a scheme locally of finite type, all `k`-points together have the dimension of the scheme. -/
def pointsDimension {k : Type u} [CommRing k] [IsDomain k] (F : CommAlgCat.{u} k ⥤ Type w)
    (s : Set (F.obj (CommAlgCat.of k k))) : WithBot ℕ∞ :=
  letI := zariskiTopologyPoints F
  topologicalKrullDim s

end AlgebraicGeometry

end
