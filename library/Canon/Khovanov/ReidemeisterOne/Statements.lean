/-
Invariance of Khovanov homology under the first Reidemeister move: statement.
-/
import Canon.Diagram.Reidemeister
import Canon.Khovanov.Resolution
import Canon.Khovanov.CircleTensor

/-!
# Khovanov homology and the first Reidemeister move

Let `D'` be a diagram with a kink at its last crossing `a`: smoothing `a` by `1` removes the kink
and gives a diagram `D`, and smoothing `a` by `0` gives `D` together with a small circle.  Lee's
proof of the invariance of Khovanov homology under the move splits the complex of `D'` into two
subcomplexes, one acyclic and the other isomorphic to the complex of `D` with the degree shifted
by one.

The chains of the two smoothings of `a` lie in the chains of `D'` by `KhovanovB.resolveIncl`, and
the chains of `D` with a circle added are the chains of `D` tensor the algebra `A`, with basis
`1` and `x = ε`, by `KhovanovB.circleTensor`.
-/

open Diagram TensorProduct

namespace KhovanovB

/-- **Invariance of Khovanov homology under the first Reidemeister move.**  Let `D'` be a planar
diagram code, `a` its last crossing and `D = D'.resolve a true` the `1`-smoothing of `a`.  Suppose
that `D'` is obtained from `D` by a first Reidemeister move, `D'` being `D` with a curl added, and
that the curl is of the type for which the `0`-smoothing of `a` is `D` together with a disjoint
circle.  Write `y ⊗ 1 + z ⊗ x` for the chain of `D'` supported on the `0`-smoothing of `a` that
the tensor `y ⊗ 1 + z ⊗ ε` of chains `y`, `z` of `D` gives.  Then:

* the chains of `D'` are the direct sum of the chains of the `0`-smoothing of `a`, with the same
  height and degree, and of the chains of the `1`-smoothing of `a`, with the height and the
  degree raised by one, in every height and degree: a chain of `D'` of height `i` and degree `j`
  is the sum of a chain of the `0`-smoothing of height `i` and degree `j` and of a chain of the
  `1`-smoothing of height `i - 1` and degree `j - 1`;
* the differential of `D'` is the differential of the `1`-smoothing on the chains of the
  `1`-smoothing, and on the chains of the `0`-smoothing it is the differential of the
  `0`-smoothing plus a component with values in the chains of the `1`-smoothing;
* the chains of the `0`-smoothing are the chains of `D` tensor `A`: the map
  `KhovanovB.circleTensor`, transported along the equality of the two diagrams, is a bijection
  from the tensor product onto them.

Moreover there are submodules `X₁`, `X₂` of the chains of `D'` and a linear map `ρ` to the chains
of `D` such that:

* `X₁` consists of the chains supported on the `0`-smoothing of `a` whose differential has no
  component on the `1`-smoothing of `a`, and `X₂` of the sums of a chain `y ⊗ 1` and a chain
  supported on the `1`-smoothing of `a`;
* `X₁` and `X₂` are stable under the differential and the chains of `D'` are their direct sum, in
  every height and degree;
* `X₂` is acyclic: a cycle of `X₂` of height `i` and degree `j` is the differential of an element
  of `X₂` of height `i - 1` and degree `j`;
* every element of `X₁` is of the form `y ⊗ 1 + z ⊗ x`, and `ρ` sends `y ⊗ 1 + z ⊗ x` to `z`;
* on `X₁` the map `ρ` commutes with the differentials, is injective, and maps the part of height
  `i` and degree `j` onto the chains of `D` of height `i` and degree `j + 1`;
* for all `i` and `j` there is an isomorphism from the homology of the bracket of `D'` in height
  `i` and degree `j` onto that of `D` in height `i` and degree `j + 1` which sends the class of a
  cycle `z` in `X₁` to the class of `ρ z`.

Catalogue: qt-prop-invariance-of-khovanov-homology-under-reidemeister-move-i

First proved or stated (we believe): Khovanov (2000), A categorification of the Jones polynomial.
See more: Lee, An endomorphism of the Khovanov invariant (2005), §2.2.2 Type I

Convention: the coefficients are any commutative ring; `C`, `H` are the complex of the cube and its homology before the shift by the numbers of positive and negative crossings; the shifts are Khovanov's: a shift by `n` lowers the height or degree by `n`, so `H(D){1}` in degree `j` is `H(D)` in degree `j + 1`.
-/
theorem exists_reidemeisterOne_decomposition (R : Type*) [CommRing R] (D' : PD)
    (a : Fin D'.numCrossings) (ha : ∀ c, c ≤ a) (pos : Bool)
    (hm : PD.AddsCurl pos (D'.resolve a true) D')
    (h : D'.resolve a false = (D'.resolve a true).addLoop) :
    (Function.Injective (resolveIncl R D' a false) ∧
      Function.Injective (resolveIncl R D' a true) ∧
      IsCompl (LinearMap.range (resolveIncl R D' a false))
        (LinearMap.range (resolveIncl R D' a true)) ∧
      (∀ (i j : ℤ) y, resolveIncl R D' a false y ∈ bracketPiece R D' i j ↔
        y ∈ bracketPiece R (D'.resolve a false) i j) ∧
      (∀ (i j : ℤ) z, resolveIncl R D' a true z ∈ bracketPiece R D' (i + 1) (j + 1) ↔
        z ∈ bracketPiece R (D'.resolve a true) i j) ∧
      (∀ i j : ℤ, bracketPiece R D' i j ≤
        (bracketPiece R (D'.resolve a false) i j).map (resolveIncl R D' a false) ⊔
          (bracketPiece R (D'.resolve a true) (i - 1) (j - 1)).map (resolveIncl R D' a true)) ∧
      (∀ y, differential R D' (resolveIncl R D' a false y) -
          resolveIncl R D' a false (differential R (D'.resolve a false) y) ∈
        LinearMap.range (resolveIncl R D' a true)) ∧
      (∀ z, differential R D' (resolveIncl R D' a true z) =
        resolveIncl R D' a true (differential R (D'.resolve a true) z)) ∧
      Function.Bijective fun t : (EnhancedState (D'.resolve a true) → R) ⊗[R] DualNumber R =>
        (h ▸ circleTensor R (D'.resolve a true) t : EnhancedState (D'.resolve a false) → R)) ∧
    ∃ (X₁ X₂ : Submodule R (EnhancedState D' → R))
      (ρ : (EnhancedState D' → R) →ₗ[R] (EnhancedState (D'.resolve a true) → R)),
      (∀ x, x ∈ X₁ ↔ x ∈ LinearMap.range (resolveIncl R D' a false) ∧
          ∀ S : EnhancedState D', S.state a = true → differential R D' x S = 0) ∧
      (∀ x, x ∈ X₂ ↔ ∃ y z, x =
          resolveIncl R D' a false (h ▸ circleTensor R (D'.resolve a true) (y ⊗ₜ[R] 1)) +
            resolveIncl R D' a true z) ∧
      (∀ x ∈ X₁, differential R D' x ∈ X₁) ∧ (∀ x ∈ X₂, differential R D' x ∈ X₂) ∧
      IsCompl X₁ X₂ ∧
      (∀ i j : ℤ, bracketPiece R D' i j ≤
          X₁ ⊓ bracketPiece R D' i j ⊔ X₂ ⊓ bracketPiece R D' i j) ∧
      (∀ i j : ℤ, ∀ x ∈ X₂ ⊓ bracketPiece R D' i j, differential R D' x = 0 →
          ∃ y ∈ X₂ ⊓ bracketPiece R D' (i - 1) j, differential R D' y = x) ∧
      (∀ x ∈ X₁, ∃ y z, x = resolveIncl R D' a false
          (h ▸ circleTensor R (D'.resolve a true) (y ⊗ₜ[R] 1 + z ⊗ₜ[R] DualNumber.eps))) ∧
      (∀ y z, ρ (resolveIncl R D' a false
          (h ▸ circleTensor R (D'.resolve a true) (y ⊗ₜ[R] 1 + z ⊗ₜ[R] DualNumber.eps))) = z) ∧
      (∀ x ∈ X₁, ρ (differential R D' x) = differential R (D'.resolve a true) (ρ x)) ∧
      (∀ x ∈ X₁, ρ x = 0 → x = 0) ∧
      (∀ i j : ℤ, ∀ x ∈ X₁ ⊓ bracketPiece R D' i j,
          ρ x ∈ bracketPiece R (D'.resolve a true) i (j + 1)) ∧
      (∀ i j : ℤ, ∀ w ∈ bracketPiece R (D'.resolve a true) i (j + 1),
          ∃ x ∈ X₁ ⊓ bracketPiece R D' i j, ρ x = w) ∧
      ∀ i j : ℤ, ∃ e : bracketHomology R D' i j ≃ₗ[R]
          bracketHomology R (D'.resolve a true) i (j + 1),
        ∀ (z : ↥(LinearMap.ker (differential R D') ⊓ bracketPiece R D' i j))
          (hz : ρ z.1 ∈ LinearMap.ker (differential R (D'.resolve a true)) ⊓
            bracketPiece R (D'.resolve a true) i (j + 1)),
          z.1 ∈ X₁ → e (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨ρ z.1, hz⟩ :=
  sorry

end KhovanovB
