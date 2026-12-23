import Canon.LambdaLattice.CommutingSquares

/-!
# The dual of a λ-lattice

The λ-lattice of `M ⊆ M₁` sits inside that of `N ⊆ M` one step up: its algebra `A i j` is the
algebra `A (i + 1) (j + 1)` of the latter, with the Jones projections and expectations shifted
accordingly.

## Main definition

* `CommutingSquareLattice.IsDual L L'`: the λ-lattice `L'` is the dual of `L`.
-/

namespace CommutingSquareLattice

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-- The λ-lattice of commuting squares `L'` is the dual of `L`: some injective
star-homomorphism of the union of `L'` into that of `L` carries each algebra `A i j` of `L'` onto
the algebra `A (i + 1) (j + 1)` of `L`, the Jones projection `e j` of `L'` to `e (j + 1)` of `L`
for `j ≥ 1`, and the expectations of `L'` to those of `L` one step up.

See more: jones-morrison-snyder-index-5 p.21
Convention: the dual of the standard invariant of `N ⊆ M` is that of `M ⊆ M₁`, whose relative commutants are those of the tower of `N ⊆ M` one step up; it is a relation, fixed up to isomorphism. -/
def IsDual (L : CommutingSquareLattice 𝔄) (L' : CommutingSquareLattice 𝔅) : Prop :=
  ∃ ψ : 𝔅 →⋆ₐ[ℂ] 𝔄, Function.Injective ψ ∧
    (∀ i j x, x ∈ L'.alg i j ↔ ψ x ∈ L.alg (i + 1) (j + 1)) ∧
    (∀ i j, ∀ y ∈ L.alg (i + 1) (j + 1), ∃ x, ψ x = y) ∧
    (∀ j, 1 ≤ j → ψ (L'.e j) = L.e (j + 1)) ∧
    (∀ i j (x : L'.alg i (j + 1)) (y : L.alg (i + 1) (j + 1 + 1)), ψ x = y →
      ψ (L'.condR i j x) = L.condR (i + 1) (j + 1) y) ∧
    ∀ i j (x : L'.alg i j) (y : L.alg (i + 1) (j + 1)), ψ x = y →
      ψ (L'.condL i j x) = L.condL (i + 1) (j + 1) y

end CommutingSquareLattice
