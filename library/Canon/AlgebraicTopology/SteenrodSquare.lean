import Canon.AlgebraicTopology.CochainCupI
import Canon.AlgebraicTopology.RelativeCohomology
import Canon.Lemmas.AlgebraicTopology.CupI.Singular
import Mathlib.Algebra.Module.ZMod

/-!
# The Steenrod squares

The Steenrod squares `Sqⁱ : Hⁿ(X, S; ℤ/2) → Hⁿ⁺ⁱ(X, S; ℤ/2)` of a pair of spaces, by Steenrod's
construction: the square `Sqⁱ` of the class of a relative cocycle `u` of degree `n` is the class
of the cup-`(n - i)` product `u ⌣ₙ₋ᵢ u` (`AlgebraicTopology.cochainCupI`), a cochain of degree
`n + n - (n - i) = n + i`.  The coboundary formula for the cup-`i` products
(`Canon.Lemmas.AlgebraicTopology.CupI.Singular`) shows that `u ⌣ₙ₋ᵢ u` is a relative cocycle,
that its class depends only on the class of `u`, and that it is additive in `u`.

## Main definitions

* `AlgebraicTopology.cupISquareClass k S n m`: the class in degree `m` of the cup-`k` square of a
  relative `n`-cocycle, additive in the cocycle.
* `AlgebraicTopology.steenrodSq i S h`, for `h : n + i = m`: the linear map
  `Sqⁱ : Hⁿ(X, S; ℤ/2) → Hᵐ(X, S; ℤ/2)`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The class in degree `m` of the cup-`k` square `u ⌣ₖ u` of a relative `n`-cocycle `u` modulo 2
of the pair `(X, S)`, as an additive map on the relative cocycles: `u ⌣ₖ u` is a relative
cocycle, and `(u + v) ⌣ₖ (u + v)` differs from `u ⌣ₖ u + v ⌣ₖ v` by the relative coboundary
`u ⌣ₖ v + v ⌣ₖ u`. -/
noncomputable def cupISquareClass (k : ℕ) (S : Set X) (n m : ℕ) :
    relativeCocycles (ZMod 2) X (ZMod 2) S n →+ relativeCohomology (ZMod 2) X (ZMod 2) S m where
  toFun u := Submodule.Quotient.mk
    ⟨cochainCupI k n n m u.1 u.1, cochainCupI_self_mem_relativeCocycles k m u.2⟩
  map_zero' := by
    rw [Submodule.Quotient.mk_eq_zero]
    change cochainCupI k n n m (0 : singularCochain X (ZMod 2) n) 0 ∈
      relativeCoboundaries (ZMod 2) X (ZMod 2) S m
    rw [map_zero]
    exact Submodule.zero_mem _
  map_add' u v := by
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
    change cochainCupI k n n m (u.1 + v.1) (u.1 + v.1) -
        (cochainCupI k n n m u.1 u.1 + cochainCupI k n n m v.1 v.1) ∈
      relativeCoboundaries (ZMod 2) X (ZMod 2) S m
    have h : cochainCupI k n n m (u.1 + v.1) (u.1 + v.1) -
        (cochainCupI k n n m u.1 u.1 + cochainCupI k n n m v.1 v.1) =
        cochainCupI k n n m u.1 v.1 + cochainCupI k n n m v.1 u.1 := by
      simp only [map_add, LinearMap.add_apply]
      abel
    rw [h]
    exact cochainCupI_add_swap_mem_relativeCoboundaries k m u.2 v.2

/-- The **Steenrod square** `Sqⁱ : Hⁿ(X, S; ℤ/2) → Hᵐ(X, S; ℤ/2)`, `m = n + i`, on the singular
cohomology modulo 2 of a space `X` relative to a subset `S` (the cohomology of `X` for `S = ∅`,
the reduced cohomology of a pointed space for `S` the base point).  On the cohomology of spaces the
squares are the only operations with their seven characteristic properties
(`AlgebraicTopology.isSteenrodSquares_iff`): they are natural, additive and stable, satisfy the
Cartan formula, `Sqⁱ` is the cup square on the classes of degree `i` and zero on those of smaller
degree, `Sq⁰` is the identity and `Sq¹` is the Bockstein homomorphism.

The square is given by Steenrod's construction: it is the `ℤ/2`-linear map that sends the class of a
relative cocycle `u` of degree `n` to the class of the cup-`(n - i)` product `u ⌣ₙ₋ᵢ u` of `u` with
itself, a cochain of degree `n + i`.

See more: standard textbooks
See more: lipshitz-sarkar-steenrod-square p.2
Convention: Steenrod's construction by cup-`(n - i)` squares of cocycles, not the properties that determine them; for `i > n` the square is zero, as the source requires (`n - i` is then `0` and the cup-`0` square has degree `2 n ≠ n + i`); relative to a subset, `∅` giving the space; `m = n + i` is an argument. -/
noncomputable def steenrodSq (i : ℕ) (S : Set X) {n m : ℕ} (_h : n + i = m) :
    relativeCohomology (ZMod 2) X (ZMod 2) S n →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) X (ZMod 2) S m :=
  Submodule.liftQ _ ((cupISquareClass (n - i) S n m).toZModLinearMap 2) <| by
    rintro ⟨φ, hφ⟩ hb
    change φ ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) S n at hb
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact cochainCupI_self_mem_relativeCoboundaries (n - i) m hb

end AlgebraicTopology
