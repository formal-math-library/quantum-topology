/-
Fusion and braiding statistics of the particles at the ends of strings.
-/
import Canon.FusionTheory.Braiding
import Mathlib.Algebra.Algebra.Defs

/-!
# Fusion and braiding statistics of the ends of strings

A string operator makes a particle at each end of a string. As for the ribbon operators of the
quantum double, the statistics of the particles can be read off from the products of the strings.
Strings along one path have a multiplication rule, which says how the particles fuse. Strings that
start at one place have a commutation rule, which says how the particles at their other ends are
interchanged.

A string with the label `s` starts and ends on edges of a lattice. A vector of `T.V s x y` attaches
it to an edge that has the label `x` without the string and `y` with it.

## Main definitions

* `FurtherTheorems.WalkerWang.HasFusionStatistics`: the particles fuse as in a fusion theory.
* `FurtherTheorems.WalkerWang.HasBraidStatistics`: they are interchanged as by a braiding of it.
-/

namespace FurtherTheorems.WalkerWang

variable {M A : Type*} [Fintype M] [DecidableEq M] {T : FusionTheory M} [Ring A] [Algebra ℂ A]

/-- The product `W' * W` of two strings that start at one place, with the labels `t` and `s`, if
they are joined there in the state `ν` of total charge `p`. This charge is attached in the state `χ`
to an edge with the label `x`, whose new label is `u`.

The operators `W` and `W'` lay their strings in a given state at this edge. So the F-symbols turn
the tree of `ν` and `χ` into those in which the strings are attached one after the other, and `y` is
the label that the edge has in between. -/
def joinedOp {t s p x u : M} (W' : (Σ x y, T.V t x y) → A) (W : (Σ x y, T.V s x y) → A)
    (ν : T.V t s p) (χ : T.V p x u) : A :=
  ∑ r : Σ y, T.V t y u × T.V s x y,
    T.F t s x u ⟨p, ν, χ⟩ r • (W' ⟨r.1, u, r.2.1⟩ * W ⟨x, r.1, r.2.2⟩)

/-- The particles at the ends of the strings `W` have the **fusion statistics** of the fusion theory
`T`. Here `W s κ ι` lays a string with the label `s` along a given path, which starts in the state
`ι` and ends in the state `κ`.

If two strings with the labels `t` and `s` along the path are joined in the state `ν` of total
charge `p` where they start, then they are one string with the label `p`, which splits in the same
state `ν` where they end.

See more: standard notion (two parallel string operators of a string-net fuse into one by F-moves at both ends)
See more: kitaev-fault-tolerant-quantum p.25 ; kitaev-anyons p.68 ; kbs-three-dimensional-topological p.35
Convention: strings of a fusion theory take the place of the ribbons of the quantum double. -/
def HasFusionStatistics (W : (s : M) → (Σ x y, T.V s x y) → (Σ x y, T.V s x y) → A) : Prop :=
  ∀ ⦃t s p x u : M⦄ (ν : T.V t s p) (χ : T.V p x u) ⦃x' y' u' : M⦄ (k : T.V t y' u')
    (j : T.V s x' y'),
    joinedOp (W t ⟨y', u', k⟩) (W s ⟨x', y', j⟩) ν χ =
      ∑ χ' : T.V p x' u', T.F t s x' u' ⟨p, ν, χ'⟩ ⟨y', k, j⟩ • W p ⟨x', u', χ'⟩ ⟨x, u, χ⟩

/-- The particles at the ends of the strings `W` and `W'` have the **braiding statistics** of the
braiding `B`. The strings have the labels `s` and `t`. They start at one place, that of `W'` on the
right of that of `W`, and end apart.

Strings are laid from the right to the left, in the product `W * W'`. Now take a particle `t` on the
left and a particle `s` on the right, in the state `ν` of total charge `p`, and interchange them
counterclockwise. Then their strings change places, but `t` is still laid last: this is the product
`W' * W` with the state `ν`. It is the product `W * W'` with the image of `ν` under the braiding.

See more: standard notion (exchange relations of charged operators with the R-symbols: Fredenhagen, Rehren and Schroer, Superselection sectors with braid group statistics and exchange algebras, 1989)
See more: kitaev-fault-tolerant-quantum p.24 ; kitaev-anyons p.80 ; kbs-three-dimensional-topological p.35
Convention: strings of a fusion theory take the place of the ribbons of the quantum double. -/
def HasBraidStatistics (B : T.Braiding) {s t : M} (W : (Σ x y, T.V s x y) → A)
    (W' : (Σ x y, T.V t x y) → A) : Prop :=
  ∀ ⦃p x u : M⦄ (ν : T.V t s p) (χ : T.V p x u),
    joinedOp W' W ν χ = ∑ ν' : T.V s t p, B.R t s p ν ν' • joinedOp W W' ν' χ

end FurtherTheorems.WalkerWang
