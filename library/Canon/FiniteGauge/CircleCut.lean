/-
Cutting a space with parametrised boundary circles along circles into two pieces.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Cutting a space along parametrised circles into two pieces

A surface `Y` with parametrised boundary is cut along a closed one-dimensional submanifold `S`
of its interior, a family of disjoint circles, into two surfaces `Y₁` and `Y₂` with parametrised
boundary.  Each component of `S` has a copy in the boundary of `Y₁` and a copy in the boundary
of `Y₂`, parametrised by the circle, the first with the sign `+` and the second with the sign
`-`; `Y` is `Y₁` and `Y₂` glued along these copies, and its boundary components are the other
boundary components of `Y₁` and `Y₂`.  The parametrised boundary of a space is given here by a
family of maps from the circle, each with a sign.

## Main definitions

* `FiniteGauge.IsCircleCut φ₁ ε₁ φ₂ ε₂ φ ε inl inr left right index`: the maps `inl` and `inr`
  cut the space with the parametrised circles `φ`, of signs `ε`, into two pieces with the
  parametrised circles `φ₁` and `φ₂`, of signs `ε₁` and `ε₂`.
-/

universe u w

namespace FiniteGauge

/-- A cut of a space `Y` along a family of disjoint circles into two pieces.  The space `Y` has
the parametrised circles `φ j`, with the signs `ε j`, and the pieces `Y₁` and `Y₂` have the
parametrised circles `φ₁ i` and `φ₂ i`, with the signs `ε₁ i` and `ε₂ i`.  The pieces are closed
subspaces of `Y` which cover it, by the maps `inl` and `inr`, and they meet exactly in the
circles of the cut, indexed by `S`: the circle `s` has the copy `φ₁ (left s)` in `Y₁`, of sign
`+`, and the copy `φ₂ (right s)` in `Y₂`, of sign `-`, these copies are embedded and pairwise
disjoint, and a point of `Y₁` and a point of `Y₂` have the same image in `Y` exactly when they
are the points of the two copies of one circle with the same parameter.  The parametrised
circles of `Y` are the remaining parametrised circles of `Y₁` and `Y₂`, with their signs:
`index` numbers them. -/
def IsCircleCut {Y₁ Y₂ Y : Type u} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [TopologicalSpace Y] {ι₁ ι₂ ι S : Type w} (φ₁ : ι₁ → C(Circle, Y₁)) (ε₁ : ι₁ → ℤˣ)
    (φ₂ : ι₂ → C(Circle, Y₂)) (ε₂ : ι₂ → ℤˣ) (φ : ι → C(Circle, Y)) (ε : ι → ℤˣ)
    (inl : C(Y₁, Y)) (inr : C(Y₂, Y)) (left : S → ι₁) (right : S → ι₂)
    (index : ι → ι₁ ⊕ ι₂) : Prop :=
  Topology.IsClosedEmbedding inl ∧ Topology.IsClosedEmbedding inr ∧
    Set.range inl ∪ Set.range inr = Set.univ ∧
    (∀ a b, inl a = inr b ↔ ∃ s z, φ₁ (left s) z = a ∧ φ₂ (right s) z = b) ∧
    (Function.Injective fun q : S × Circle => φ₁ (left q.1) q.2) ∧
    (∀ s, ε₁ (left s) = 1 ∧ ε₂ (right s) = -1) ∧
    Function.Injective index ∧
    Set.range index = {k | ∀ s, k ≠ Sum.inl (left s) ∧ k ≠ Sum.inr (right s)} ∧
    ∀ j, φ j = Sum.elim (fun i => inl.comp (φ₁ i)) (fun i => inr.comp (φ₂ i)) (index j) ∧
      ε j = Sum.elim ε₁ ε₂ (index j)

end FiniteGauge
