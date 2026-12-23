import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.SetTheory.Cardinal.Finite

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The simple reflections of a Coxeter system `(W, S)`: the set `S` viewed as a subset of `W`,
that is, the image `Set.range cs.simple` of the index type `B` under `cs.simple`. Its elements
are called the simple reflections.

Regime: any Coxeter system `cs : CoxeterSystem M W`, with `B` and `W` in independent universes.
The source takes `S` finite (§1.1); no finiteness of `B` is assumed here.

Not claimed here: that `cs.simple` is injective, so that `S` is in bijection with `B`. The source
identifies `S` with its image by Proposition 1.3(b); that is a result, not stated in this module.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.4, unnumbered, p. 12.
Catalogue: rt-def-simple-reflections-coxeter-group. -/
def simpleReflections : Set W := Set.range cs.simple

/-- The rank of a Coxeter system `(W, S)`: the cardinality of the set `S` of simple reflections
(`cs.simpleReflections`, a subset of `W`), as an element of `ℕ∞`.

Regime: any Coxeter system, with `B` and `W` in independent universes. The source takes `S`
finite, so its rank is a natural number; here an infinite `S` has rank `⊤`, and an empty index
type gives rank `0`.

Not claimed here: that `cs.rank = ENat.card B`. This needs the injectivity of `cs.simple`, a
result not stated in this module.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §2.1, unnumbered, p. 3.
Catalogue: rt-def-rank-coxeter-system. -/
noncomputable def rank : ℕ∞ := ENat.card cs.simpleReflections

/-- The support `S_w` of an element `w ∈ W`: the set of simple reflections `s₁, …, s_q` occurring
in a reduced expression `w = s₁ s₂ ⋯ s_q`, as a subset of `W` (a subset of `S`, not of the index
type `B`). It is defined here as the set of simple reflections occurring in some reduced
expression of `w`, so no reduced expression is chosen; `S_1 = ∅`.

Regime: any Coxeter system and any `w : W`, with `B` and `W` in independent universes. The source
takes `S` finite (§1.1); no finiteness is assumed here. The weight function of the source's
standing setup (§3.1) plays no part.

Not claimed here: that every reduced expression of `w` involves the same simple reflections, so
that `S_w` is the set of letters of any one of them.The source obtains this from Theorem 1.9; it
is a result, not stated in this module.
See more: Lusztig, *Hecke algebras with unequal parameters*, §9.2, p. 39.
Catalogue: rt-def-support-element. -/
def support (w : W) : Set W :=
  {t | ∃ ω : List B, cs.IsReduced ω ∧ cs.wordProd ω = w ∧ ∃ i ∈ ω, cs.simple i = t}

end CoxeterSystem

namespace CoxeterMatrix

/-- The Coxeter matrix of the dihedral Coxeter group `I₂(n)`, for `n ≥ 2`: the matrix on `Fin 2`
with diagonal entries `1` and off-diagonal entries `n`. Its Coxeter group `(dihedral n hn).Group`
is the group `⟨s, r | s² = r² = e, (sr)ⁿ = e⟩` presenting `I₂(n)` (not proved here), with
Coxeter system `(dihedral n hn).toCoxeterSystem`. The index is the field's: Mathlib's `CoxeterMatrix.I m` is
`dihedral (m + 2)`.

Regime: every `n ≥ 2`. The source's `I₂(n)` is the symmetry group of a regular `n`-sided polygon
(`n ≥ 3`); `n = 2`, which the polygon does not cover, gives the presentation
`⟨s, r | s² = r² = e, (sr)² = e⟩`. The cases `n = 0, 1` are excluded by `hn`: an off-diagonal
entry `1` is not allowed in a Coxeter matrix (it would force `s = r`), and the entry `0` is
Mathlib's encoding of `∞`, which is `infiniteDihedral`.

Not claimed here: that `(dihedral n hn).Group` is isomorphic to the symmetry group of a regular
`n`-gon (Mathlib's `DihedralGroup n`), that it is finite of order `2n`, that `sr` has order
exactly `n`, and that the Coxeter system has rank 2. These are results, not stated in this module.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, Example (C), §2.3, p. 4.
Catalogue: rt-def-dihedral-group-i2. -/
def dihedral (n : ℕ) (hn : 2 ≤ n) : CoxeterMatrix (Fin 2) where
  M := Matrix.of fun i j => if i = j then 1 else n
  isSymm := by unfold Matrix.IsSymm; aesop
  diagonal := by simp only [Matrix.of_apply, ↓reduceIte, implies_true]
  off_diagonal := by
    intro i j h
    simp only [Matrix.of_apply, h, if_false]
    omega

/-- The Coxeter matrix of the infinite dihedral group `U₂ = ⟨s, r | s² = r² = e⟩`: the matrix on
`Fin 2` with diagonal entries `1` and off-diagonal entries `0`, Mathlib's encoding of `∞`, so that
no relation is imposed on `sr`. Its Coxeter group `infiniteDihedral.Group` is `U₂`, with Coxeter
system `infiniteDihedral.toCoxeterSystem`. The source calls `U₂` the limit as `n → ∞` of the
groups `I₂(n)`: its presentation is that of `I₂(n)` with the relation `(sr)ⁿ = e` dropped.

Not claimed here: that `U₂` is infinite, that `sr` has infinite order, and the realisations of
`U₂` as the symmetry group of `(ℝ, ℤ)` or as Mathlib's `DihedralGroup 0`. These are results, not
stated in this module.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §2.3, unnumbered, p. 5.
Catalogue: rt-def-infinite-dihedral-group. -/
def infiniteDihedral : CoxeterMatrix (Fin 2) where
  M := Matrix.of fun i j => if i = j then 1 else 0
  isSymm := by unfold Matrix.IsSymm; aesop
  diagonal := by simp only [Matrix.of_apply, ↓reduceIte, implies_true]
  off_diagonal := by
    intro i j h
    simp only [Matrix.of_apply, h, ↓reduceIte, ne_eq, zero_ne_one, not_false_eq_true]

end CoxeterMatrix

/-- The Weyl group of type `A_{n-1}`, as a Coxeter group: the group with generators
`s₁, …, s_{n-1}` and relations `sᵢ² = e`, `sᵢ sⱼ = sⱼ sᵢ` for `|i - j| ≥ 2`,
`sᵢ sⱼ sᵢ = sⱼ sᵢ sⱼ` for `|i - j| = 1`; that is, the Coxeter group of Mathlib's matrix
`CoxeterMatrix.A (n - 1)`. It is an `abbrev`: its group structure is that of
`(CoxeterMatrix.A (n - 1)).Group`, found by instance search, and its Coxeter system is
`(CoxeterMatrix.A (n - 1)).toCoxeterSystem`, the source's `sᵢ` being the generator of index
`i - 1 : Fin (n - 1)`. It is indexed, as in the source, by the `n` of the symmetric group `Sₙ`.

Regime: every `n : ℕ`. The subtraction is truncated, so `WeylGroupA 0` and `WeylGroupA 1` are the
same type, the Coxeter group on no generators, which is trivial, as `S₀` and `S₁` are.

Not claimed here: the source defines the group as the symmetric group `Sₙ` (equivalently, the
symmetries of a simplex) and gives the presentation as a property of it. That `WeylGroupA n` is
isomorphic to `Equiv.Perm (Fin n)` by `sᵢ ↦ (i, i+1)`, and so has order `n!`, is a result, not
stated in this module; no map to `Equiv.Perm (Fin n)` is declared.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §2.5 (1), p. 9.
Catalogue: rt-def-weyl-group-type. -/
abbrev WeylGroupA (n : ℕ) : Type := (CoxeterMatrix.A (n - 1)).Group
