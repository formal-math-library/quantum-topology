import Canon.LambdaLattice.Basic

/-!
# Standard λ-lattices and their isomorphisms

A λ-lattice is standard when its algebras with disjoint ranges of indices commute. Standard
λ-lattices are the abstract form of the lattices of higher relative commutants of subfactors of
finite index, and two of them are compared by isomorphisms: compatible families of
`*`-isomorphisms of the algebras that preserve the traces and the Jones projections.

## Main definitions

* `StandardLambdaLattice 𝔄`: a standard λ-lattice whose union is the star-algebra `𝔄`, that is,
  a `LambdaLattice 𝔄` with the standard condition `LambdaLattice.IsStandard`.
* `StandardLambdaLattice.Iso A B`: the isomorphisms from `A` to `B`, as families of
  `*`-isomorphisms `A i j ≃ B i j`.

The tests show that such a family is the same as one star-algebra isomorphism of the unions that
carries the first lattice to the second, which is `LambdaLattice.Isomorphic`.
-/

/-- A *standard λ-lattice*, inside its union `𝔄`: a tracial λ-lattice of commuting squares
(finite-dimensional algebras `A i j` for `i ≤ j`, increasing in `j` and decreasing in `i`, with
`A i i = ℂ`, a faithful tracial state on their union, the conditional expectations that preserve
it, a modulus `d > 0` and Jones projections `e 1, e 2, …`, subject to the commuting square,
Temperley–Lieb–Jones and Markov laws of `LambdaLattice`) that obeys the standard condition: for
`i ≤ j ≤ k ≤ l` every element of `A i j` commutes with every element of `A k l`.

See more: chen-standard-lambda-lattices p.8
See more: chen-standard-lambda-lattices p.9
Convention: the data and laws (a) to (c2) are those of `LambdaLattice`, with its conventions (`alg i j = ℂ` for `j ≤ i`, `e 0 = 0`, one family `cond i j` of expectations of the union onto `alg i j` that restricts to the horizontal and to the vertical ones). -/
structure StandardLambdaLattice (𝔄 : Type*) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] extends LambdaLattice 𝔄 where
  /-- The standard condition (s): `A i j` and `A k l` commute for `i ≤ j ≤ k ≤ l`. -/
  isStandard : toLambdaLattice.IsStandard

namespace StandardLambdaLattice

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-- An *isomorphism* from the standard λ-lattice `A` to the standard λ-lattice `B`: a family of
`*`-isomorphisms `map i j` of the algebra `A i j` onto the algebra `B i j` such that each of them
preserves the trace, `map k l` restricts to `map i j` on `A i j` whenever `k ≤ i` and `j ≤ l`,
and every Jones projection `e n` of `A`, seen in any algebra `A i j` that contains it, goes to
the Jones projection with the same index of `B`.

See more: standard textbooks
Convention: the family is indexed by all pairs `i j`, where `A i j = ℂ = B i j` for `j ≤ i`; equality of the parameters `λ` is not asked: it follows from the clause on the Jones projections, so lattices with different parameters have no isomorphism. -/
structure Iso (A : StandardLambdaLattice 𝔄) (B : StandardLambdaLattice 𝔅) where
  /-- The `*`-isomorphism `φ i j` of `A i j` onto `B i j`. -/
  map : ∀ i j, A.alg i j ≃⋆ₐ[ℂ] B.alg i j
  /-- Each `φ i j` preserves the trace. -/
  tr_map : ∀ i j (x : A.alg i j), B.tr (map i j x) = A.tr x
  /-- For `k ≤ i` and `j ≤ l` the restriction of `φ k l` to `A i j` is `φ i j`. -/
  map_of_le : ∀ i j k l (hki : k ≤ i) (hjl : j ≤ l) (x : A.alg i j),
    (map k l ⟨x, A.alg_mono i j k l hki hjl x.2⟩ : 𝔅) = map i j x
  /-- Jones projections go to Jones projections. -/
  map_e : ∀ n i j (h : A.e n ∈ A.alg i j), 1 ≤ n → (map i j ⟨A.e n, h⟩ : 𝔅) = B.e n

end StandardLambdaLattice
