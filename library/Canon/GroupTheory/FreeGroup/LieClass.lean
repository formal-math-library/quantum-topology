import Canon.Algebra.Lie.FreeGraded
import Canon.GroupTheory.MagnusExpansion

/-!
# The lower central series of a free group and the free Lie algebra

For the free group `F` on a set `X` with lower central series `F = F_1 ⊇ F_2 ⊇ ⋯`, the quotient
`F_k / F_{k+1}`, tensored with a field `K` of characteristic zero, is the homogeneous part of
degree `k` of the free Lie algebra on `X` over `K`: generators go to generators and commutators
to brackets. The class of an element of `F_k` is read off from its Magnus expansion, which is
`1 + (terms of degree ≥ k)`: the term of degree `k` is a Lie polynomial.

## Main definitions

* `FreeGroup.lieClass K k g`: the class of `g ∈ F_k` in the part of degree `k` of the free Lie
  algebra.
-/

open Classical in
/-- The class in the homogeneous part `L_k` of degree `k` of the free Lie algebra on `X` of an
element `g` of the `k`-th term `F_k` of the lower central series of the free group on `X`,
under the identification of `F_k / F_{k+1}` tensored with `K` and `L_k` that sends each
generator of the group to the same generator of the Lie algebra and commutators to brackets. It
is the Lie element of degree `k` whose noncommutative polynomial, with the bracket read as the
commutator, is the term of degree `k` of the Magnus expansion of `g`; for `g` in `F_k` the
Magnus expansion is `1` plus terms of degree at least `k`.

Original citation: Magnus, Karrass, Solitar, Combinatorial Group Theory.
See more: Wade, The lower central series of a right-angled Artin group, arXiv:1109.1722, Lemma 6.2 and
Theorem 6.3; Morita, Structure of the mapping class groups of surfaces, arXiv:math/9911258; Satoh, A
survey of the Johnson homomorphisms, arXiv:1204.0876, Definition 3.2
Convention: `F_1` is the whole group, so `F_k` is Mathlib's `lowerCentralSeries` of index `k - 1`; for `g` outside `F_k`, and for `k = 0`, the value is still the Lie element of degree `k` with that noncommutative polynomial if there is one and zero otherwise, and has no meaning. -/
noncomputable def FreeGroup.lieClass (K : Type*) [Field K] [CharZero K] {X : Type*} (k : ℕ)
    (g : FreeGroup X) : FreeLieAlgebra K X :=
  if h : ∃ ℓ ∈ FreeLieAlgebra.gradedPart K X k, FreeLieAlgebra.toFreeAlgebra K X ℓ =
      GradedCompletion.component (FreeAlgebra.gradedPart K X) k
        (FreeGroup.magnus K X g : (GradedCompletion (FreeAlgebra.gradedPart K X))ˣ)
  then h.choose else 0
