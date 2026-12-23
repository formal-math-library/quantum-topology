import Canon.GroupTheory.FreeGroup.LieClass
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# The Milnor map

A string link on the strings `X` has one zero-framed longitude for each string; it is a word in
the meridians of an end, an element of the free group `F` on `X`, known modulo the terms of the
lower central series `F = F_1 ⊇ F_2 ⊇ ⋯`. When all the longitudes lie in `F_k`, their classes
`ℓ_j` in `F_k / F_{k+1}`, read in the part `L_k(H)` of degree `k` of the free Lie algebra on `X`,
are put together in the element `μ_k = ∑_j a_j ⊗ ℓ_j` of `H ⊗ L_k(H)`, where `H` is the free
module on `X` with basis `a_j`. This element is the value of the Milnor map on the string link;
it records the first Milnor invariants of the string link that do not vanish.

## Main definitions

* `FreeGroup.milnorMap K k w`: the element `∑_j a_j ⊗ ℓ_j` made of the classes of the `w j`.
-/

open TensorProduct

/-- The element `μ_k = ∑_j a_j ⊗ ℓ_j` of `H ⊗ L(H)` made of a family `w j` of elements of the
free group on `X`, one for each generator `j`: here `H` is the free module on `X` over `K` with
basis `a_j`, `L(H)` is the free Lie algebra on `X`, and `ℓ_j` is the class of `w j` in the part
of degree `k` of `L(H)`, under the identification of `F_k / F_{k+1}` tensored with `K` and that
part which sends the generators of the group to the generators of the Lie algebra. When the
`w j` are the zero-framed longitudes of a string link on the strings `X`, written in the
meridians of an end and known modulo `F_{k+1}`, and all of them lie in `F_k`, this is the value
`μ_k` of the Milnor map on the string link, which encodes its Milnor invariants of length
`k + 1`.

See more: Habegger–Masbaum, The Kontsevich integral and Milnor's invariants
Convention: defined for every family of elements of the free group, one per generator; it is the Milnor map of a string link when the family represents its zero-framed longitudes and lies in `F_k` (Mathlib's `lowerCentralSeries` of index `k - 1`). The generator `j` gives the left tensor factor. -/
noncomputable def FreeGroup.milnorMap (K : Type*) [Field K] [CharZero K] {X : Type*}
    [Fintype X] (k : ℕ) (w : X → FreeGroup X) : (X →₀ K) ⊗[K] FreeLieAlgebra K X :=
  ∑ j, Finsupp.single j (1 : K) ⊗ₜ[K] FreeGroup.lieClass K k (w j)
