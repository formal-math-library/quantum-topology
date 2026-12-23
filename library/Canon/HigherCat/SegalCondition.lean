import Canon.AlgebraicTopology.LoopSpace.Recognition
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Segal spaces

A simplicial space is a simplicial object `X` in topological spaces, with levels `X_n`.  For
`n > 0` the `n`-th Segal map sends a point of `X_n`, a simplex, to the chain of its `n`
consecutive edges, a point of the iterated homotopy fibre product
`X_1 ×ʰ_{X_0} ⋯ ×ʰ_{X_0} X_1` of `n` copies of `X_1`.  The Segal condition asks every Segal map
to be a weak homotopy equivalence; a simplicial space that satisfies it is a Segal space.

## Main definitions

* `HigherCat.SatisfiesSegalCondition.ChainSpace X m`: the iterated homotopy fibre product of `m + 1`
  copies of `X_1` over `X_0`, the space of chains of `m + 1` arrows in which every arrow is
  joined to the next one by a path in `X_0`.
* `HigherCat.SatisfiesSegalCondition.segalMap X m`: the Segal map of level `m + 1`.
* `HigherCat.SatisfiesSegalCondition X`: the Segal condition.

## Implementation notes

The homotopy fibre product of two maps `f : A → C` and `g : B → C` is taken in its path-space
model, the space of triples `(a, γ, b)` with `γ` a path in `C` from `f a` to `g b`.  Iterating
it over the target and the source map `X_1 → X_0` gives the space of chains
`(f_0, γ_0, f_1, …, γ_{m-1}, f_m)` of `ChainSpace X m`, which is defined in one step, with no
choice of a bracketing.
-/

universe u

open CategoryTheory Simplicial Opposite
open scoped unitInterval

namespace HigherCat

namespace SatisfiesSegalCondition

variable (X : SimplicialObject TopCat.{u})

/-- The source of an arrow of a simplicial space `X`: the map `X_1 → X_0` that restricts a
`1`-simplex to its vertex `0`. -/
def source : C(X _⦋1⦌, X _⦋0⦌) :=
  (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).hom

/-- The target of an arrow of a simplicial space `X`: the map `X_1 → X_0` that restricts a
`1`-simplex to its vertex `1`. -/
def target : C(X _⦋1⦌, X _⦋0⦌) :=
  (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).hom

/-- The iterated homotopy fibre product `X_1 ×ʰ_{X_0} ⋯ ×ʰ_{X_0} X_1` of `m + 1` copies of `X_1`,
glued over `X_0` through the target and the source map: the space of chains
`(f_0, γ_0, f_1, …, γ_{m-1}, f_m)` of `m + 1` arrows `f_i`, points of `X_1`, and `m` paths `γ_i`
in `X_0`, where `γ_i` runs from the target of `f_i` to the source of `f_{i+1}`.  It is a
subspace of the product of `m + 1` copies of `X_1` and `m` copies of the space of paths in `X_0`
with the compact-open topology. -/
def ChainSpace (m : ℕ) : Type u :=
  {c : (Fin (m + 1) → X _⦋1⦌) × (Fin m → C(I, X _⦋0⦌)) //
    ∀ i : Fin m, c.2 i 0 = target X (c.1 i.castSucc) ∧ c.2 i 1 = source X (c.1 i.succ)}

/-- The space of chains carries the subspace topology of the product. -/
instance (m : ℕ) : TopologicalSpace (ChainSpace X m) :=
  instTopologicalSpaceSubtype

/-- The Segal map of level `m + 1` of a simplicial space `X`, from `X_{m+1}` to the iterated
homotopy fibre product of `m + 1` copies of `X_1` over `X_0`: it sends a simplex to the chain of
its consecutive edges `{0, 1}`, …, `{m, m + 1}`, the edge `{i, i + 1}` being joined to the edge
`{i + 1, i + 2}` by the constant path at the vertex `i + 1` of the simplex. -/
def segalMap (m : ℕ) : C(X _⦋m + 1⦌, ChainSpace X m) where
  toFun x := ⟨(fun i => (X.map (SimplexCategory.mkOfSucc i).op).hom x,
    fun i => ContinuousMap.const I
      ((X.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ i.succ.castSucc).op).hom x)), fun i =>
      ⟨congrArg (fun f : X _⦋m + 1⦌ ⟶ X _⦋0⦌ => f.hom x)
        (X.map_comp (SimplexCategory.mkOfSucc i.castSucc).op
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op),
      congrArg (fun f : X _⦋m + 1⦌ ⟶ X _⦋0⦌ => f.hom x)
        (X.map_comp (SimplexCategory.mkOfSucc i.succ).op
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.prodMk
      (continuous_pi fun i => (X.map (SimplexCategory.mkOfSucc i).op).hom.continuous)
      (continuous_pi fun i : Fin m => ContinuousMap.continuous_const'.comp
        (X.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ i.succ.castSucc).op).hom.continuous)) _

end SatisfiesSegalCondition

/-- A simplicial space `X`, a simplicial object in topological spaces, satisfies the Segal
condition, and is then called a Segal space, when for every `n ≥ 1` the `n`-th Segal map from
`X_n` to the iterated homotopy fibre product `X_1 ×ʰ_{X_0} ⋯ ×ʰ_{X_0} X_1` of `n` copies of
`X_1`, which sends a simplex to the chain of its `n` consecutive edges, is a weak homotopy
equivalence.

See more: schommer-pries-invertible-tft p.32
See more: schommer-pries-invertible-tft p.31
Convention: the levels are any topological spaces, Δ-generated or not; the homotopy fibre product is its path-space model, not made Δ-generated: chains of `n` arrows, each joined to the next by a path in `X_0` from its target to the source of the next; the `n`-th Segal map is `segalMap X (n - 1)`. -/
def SatisfiesSegalCondition (X : SimplicialObject TopCat.{u}) : Prop :=
  ∀ m : ℕ, (SatisfiesSegalCondition.segalMap X m).IsWeakHomotopyEquiv

end HigherCat
