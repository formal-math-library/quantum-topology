import Canon.Lemmas.ComplementaryLemmas.OrthogonalPairing.Symmetry
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Blocks
import Canon.Lemmas.ComplementaryLemmas.RingSmash.Functoriality

/-!
# Commutative ring spectra are central in their smash products

For a commutative ring spectrum `E` the elements of `E` commute with all elements of `E ∧ Y`.  If
`E` has no homotopy groups of odd degree, then `π_*E` is central in `π_*(E ∧ Y)`.

## Main results

* `ComplementaryLemmas.RingSmashProduct.commuting_inl`
* `ComplementaryLemmas.RingSmashProduct.homotopyRingHom_mul_comm`
-/

open CategoryTheory DirectSum FurtherTheory Matrix OrthogonalSpectrum FurtherNotions
open ComplementaryLemmas.OrthogonalPairing (mk_pairing_comm_of_odd naiveMap naiveMap_id)
open ComplementaryLemmas.OrthogonalSmash

noncomputable section

namespace ComplementaryLemmas.RingSmashProduct

variable {E Y : OrthogonalRing}

/-- The elements of a commutative ring spectrum `E` commute with all elements of `E ∧ Y`. -/
theorem commuting_inl (P : RingSmashProduct E Y) (hE : IsCommutativeRing E) :
    Commuting P.inl (𝟙 P.ring) := fun n m k h h' x z => by
  obtain ⟨a, b, h₁, C, x', y, rfl⟩ := exists_eq_act_mul P.convenient P.inl P.inr P.universal z
  have e₁ : n + a = a + n := Nat.add_comm n a
  have e₂ : a + n + b = k := by omega
  have h2 := P.ring.μ_equivariant n m k h 1 C (blockSum h 1 C) rfl (P.inl.f n x)
    (P.ring.μ a b m h₁ (P.inl.f a x') (P.inr.f b y))
  have h3 := P.ring.μ_equivariant m n k h' C 1 (blockSum h' C 1) rfl
    (P.ring.μ a b m h₁ (P.inl.f a x') (P.inr.f b y)) (P.inl.f n x)
  have h4 := P.ring.μ_equivariant (a + n) b k e₂ (blockSwap a n (a + n) rfl) 1
    (blockSum e₂ (blockSwap a n (a + n) rfl) 1) rfl
    (P.ring.μ n a (a + n) e₁ (P.inl.f n x) (P.inl.f a x')) (P.inr.f b y)
  rw [P.ring.act_one] at h2 h3 h4
  have h5 : P.ring.μ a n (a + n) rfl (P.inl.f a x') (P.inl.f n x) =
      P.ring.act (a + n) (blockSwap a n (a + n) rfl)
        (P.ring.μ n a (a + n) e₁ (P.inl.f n x) (P.inl.f a x')) := by
    rw [← P.inl.f_μ, ← P.inl.f_μ, ← P.inl.f_act, hE a n (a + n) rfl e₁]
  have h6 := mul_mul_right_comm (show a + (b + n) = k by omega) rfl e₂ h₁ h' (P.inl.f a x')
    (P.inr.f b y) (P.inl.f n x) (commute_symm P.commuting _ _ _ _ _ _ _)
  have h7 : P.ring.μ (a + n) b k e₂ (P.ring.μ n a (a + n) e₁ (P.inl.f n x) (P.inl.f a x'))
      (P.inr.f b y) = P.ring.μ n m k h (P.inl.f n x)
        (P.ring.μ a b m h₁ (P.inl.f a x') (P.inr.f b y)) := by
    subst h₁
    exact P.ring.μ_assoc ..
  change P.ring.μ n m k h _ (P.ring.act m C _) = P.ring.act k _ (P.ring.μ m n k h'
    (P.ring.act m C _) _)
  rw [h2, h3, h6, h5, h4, h7, ← P.ring.act_mul, ← P.ring.act_mul, ← P.ring.act_mul,
    permutationMatrix_swapBehind, blockSwap_eq_exchange, blockSwap_eq_exchange]
  refine congrArg (P.ring.act k · _) (orthogonal_ext fun w => ?_)
  obtain ⟨u, v, rfl⟩ := exists_join h w
  obtain ⟨v, v', rfl⟩ := exists_join h₁ v
  rw [blockSum_join, OneMemClass.coe_one, one_mulVec, mul_mulVec, mul_mulVec, mul_mulVec,
    ← join_join e₁ e₂ h₁ h, blockSum_join, exchange_zero_join e₁ rfl, OneMemClass.coe_one,
    one_mulVec, exchange_join rfl e₂ h₁ h', blockSum_join, OneMemClass.coe_one, one_mulVec,
    exchange_zero_join h' h]

/-- If a commutative ring spectrum `E` has no homotopy groups of odd degree, then `π_*E` is
**central** in `π_*(E ∧ Y)`. -/
theorem homotopyRingHom_mul_comm (P : RingSmashProduct E Y) (hE : IsCommutativeRing E)
    (hodd : ∀ k, Odd k → Subsingleton (HomotopyPiece E k)) (a : ⨁ k, HomotopyPiece E k)
    (b : ⨁ k, HomotopyPiece P.ring k) :
    homotopyRingHom P.inl a * b = b * homotopyRingHom P.inl a := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, zero_mul, mul_zero]
  | add a a' h h' => rw [map_add, add_mul, mul_add, h, h']
  | of k x =>
    induction b using DirectSum.induction_on with
    | zero => rw [zero_mul, mul_zero]
    | add b b' h h' => rw [mul_add, add_mul, h, h']
    | of l y =>
      have h := mk_pairing_comm_of_odd P.inl (𝟙 P.ring) (P.commuting_inl hE) hodd x y
      have h1 : naiveMap (𝟙 P.ring : P.ring ⟶ P.ring).toHom l y = y := naiveMap_id y
      rw [h1] at h
      rw [homotopyRingHom_of]
      exact (of_mul_of _ _).trans ((of_eq_of_gradedMonoid_eq h).trans (of_mul_of _ _).symm)

end ComplementaryLemmas.RingSmashProduct
