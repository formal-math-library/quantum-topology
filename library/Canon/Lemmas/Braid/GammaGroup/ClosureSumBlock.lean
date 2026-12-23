/-
The functional of a knot invariant on the group rings of the braid groups is additive on two
blocks of strands joined by one crossing.
-/
import Canon.Lemmas.Braid.GammaGroup.ClosureSum
import Canon.Lemmas.Braid.ClosedBraid.BlockCrossingSum

/-!
# Additivity of the closure functional on two blocks

For an invariant `v` of knots that is additive under connected sums, the functional
`Braid.closureSum v` is additive on two blocks of `N` strands joined by one crossing
(`Braid.closureSum_block`): the closure of `(β₁ ⊗ β₂) σ_{N-1}` is a connected sum of the
closures of `β₁` and `β₂` (`Braid.isConnectedSum_of_isClosure_blockCrossing`).
-/

open scoped Manifold

namespace Braid

variable {A : Type*} [AddCommGroup A] {N : ℕ}

/-- **Additivity on two blocks.**  Let `v` be an isotopy invariant of knots that is additive
under connected sums, and let `β₁`, `β₂` be braids on `N ≥ 1` strands whose permutations are
one cycle.  Then the functional of `v` takes on the braid `(β₁ ⊗ β₂) σ_{N-1}` on `N + N`
strands, the two braids side by side followed by the crossing of the last strand of the first
block with the first strand of the second, the sum of its values on `β₁` and on `β₂`. -/
theorem closureSum_block
    (v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A)
    (hv : ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' → v K = v K')
    (hadd : ∀ K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Knot.IsConnectedSum K₁ K₂ K → v K = v K₁ + v K₂)
    (hN : 1 ≤ N) (β₁ β₂ : BraidGroup N)
    (h₁ : ∀ i j : Fin N, (BraidGroup.toPerm N β₁).SameCycle i j)
    (h₂ : ∀ i j : Fin N, (BraidGroup.toPerm N β₂).SameCycle i j) :
    closureSum v (N + N) (MonoidAlgebra.of ℤ _
      (BraidGroup.shiftHom 0 (n := N) (by omega) β₁ *
        BraidGroup.shiftHom N (n := N) (by omega) β₂ * BraidGroup.σNat (N + N) (N - 1))) =
      closureSum v N (MonoidAlgebra.of ℤ _ β₁) + closureSum v N (MonoidAlgebra.of ℤ _ β₂) :=
  closureSum_block_of v hv hadd
    (fun _ w₁ w₂ _ _ _ a b c => isConnectedSum_of_isClosure_blockCrossing w₁ w₂ true a b c)
    hN β₁ β₂ h₁ h₂

end Braid
