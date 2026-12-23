import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Formal sums over a set

For a set `L`, `IntFormalSum L` is the free abelian group `ℤ{L}` on the symbols `{l}`, `l ∈ L`,
and `PosFormalSum L` is the free abelian monoid `ℤ₊{L}` on the same symbols, inside `ℤ{L}`. A
formal finite sum `∑ᵢ nᵢ {lᵢ}` is kept as the function `L → ℤ` of its coefficients, which vanishes
outside a finite set (Mathlib's `Finsupp`); sums are added coefficientwise. The generator `{l}` is
`IntFormalSum.gen l`.
-/

/-- The free abelian group `ℤ{L}` on a set `L`: the formal finite sums `∑ᵢ nᵢ {lᵢ}` of symbols
`{l}`, `l ∈ L`, with coefficients in `ℤ`, added coefficientwise. A sum is the function of its
coefficients, which vanishes outside a finite subset of `L`.

See more: fock-goncharov-cluster-ensembles p.39 -/
abbrev IntFormalSum (L : Type*) : Type _ :=
  L →₀ ℤ

/-- The generator `{l}` of `ℤ{L}`: the sum with coefficient `1` at `l` and `0` elsewhere. -/
noncomputable def IntFormalSum.gen {L : Type*} (l : L) : IntFormalSum L :=
  Finsupp.single l 1

/-- The free abelian monoid `ℤ₊{L}` on a set `L`, as the submonoid of `ℤ{L}` that the generators
`{l}`, `l ∈ L`, generate: its elements are the formal finite sums `∑ᵢ nᵢ {lᵢ}` whose coefficients
are natural numbers.

See more: fock-goncharov-cluster-ensembles p.39 -/
noncomputable def PosFormalSum (L : Type*) : AddSubmonoid (IntFormalSum L) :=
  AddSubmonoid.closure (Set.range IntFormalSum.gen)
