/-
Two blocks of strands with one strand in common.
-/
import Canon.Lemmas.Braid.ClosedBraid.BlockCrossingSum
import Canon.Lemmas.Braid.GammaGroup.CycleBraid

/-!
# Two blocks of strands with one strand in common

Let `x` be a braid on `k + 1` strands and `y` one on `l + 1` strands.  The braid on `k + l + 1`
strands that performs `x` on the strands `0, …, k` and `y` on the strands `k, …, k + l` is Markov
equivalent to the braid `(x ⊗ y) σ_k` on `k + 1 + (l + 1)` strands: conjugation by the cycle
braid on the last `l + 1` strands makes the crossing the last generator, which occurs once and
is removed by a destabilisation.  Hence knots that close `x`, `y` and the overlapping product are
two summands and their connected sum.

## Main results

* `Braid.markovEquiv_blockSum`: the block sum of two words is Markov equivalent to the two words
  side by side followed by one crossing.
* `Braid.isConnectedSum_of_isClosure_blockSum`: the closure of a block sum is the connected sum
  of the closures of the two words.
-/

open scoped Manifold

namespace Braid

open BraidGroup

/-- The cycle braid moves a braid on the first strands one place to the right. -/
theorem cycleBraid_mul_inclSucc (n : ℕ) (y : BraidGroup (n + 1)) :
    cycleBraid (n + 2) * inclSucc (n + 1) y =
      shiftHom 1 (by omega : 1 + (n + 1) ≤ n + 2) y * cycleBraid (n + 2) := by
  induction y using BraidGroup.induction_σ with
  | one => simp
  | gen i =>
    have hi := i.isLt
    rw [inclSucc_σ, shiftHom_σ, cycleBraid_eq_ascProd,
      ← σNat_of_lt (show i.val < n + 2 - 1 by omega),
      ← σNat_of_lt (show 1 + i.val < n + 2 - 1 by omega),
      add_comm 1 i.val, (artinFamily_σNat (n + 2)).mul_ascProd (by omega) le_rfl]
  | mul x z hx hz => rw [map_mul, map_mul, ← mul_assoc, hx, mul_assoc, hz, mul_assoc]
  | inv x hx =>
    rw [map_inv, map_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hx, mul_inv_cancel_right]

/-- **Two blocks joined by one crossing are two blocks with one strand in common.** -/
theorem markovEquiv_shiftHom_overlap (k l : ℕ) (x : BraidGroup (k + 1)) (y : BraidGroup (l + 1))
    {N : ℕ} (hN : N = k + l + 2) :
    MarkovEquiv ⟨N, shiftHom 0 (by omega : 0 + (k + 1) ≤ N) x *
        shiftHom (k + 1) (by omega : k + 1 + (l + 1) ≤ N) y * σ ⟨k, by omega⟩⟩
      ⟨k + l + 1, shiftHom 0 (by omega : 0 + (k + 1) ≤ k + l + 1) x *
        shiftHom k (by omega : k + (l + 1) ≤ k + l + 1) y⟩ := by
  subst hN
  set C := cycleBraid (l + 2) with hC
  set D := cycleBraid (l + 1)
  have hh : k + (l + 2) ≤ k + l + 2 := by omega
  have h1 : 1 + (l + 1) ≤ l + 2 := by omega
  have hC₁ : C = σ ⟨0, by omega⟩ * shiftHom 1 h1 D := by
    have hasc : ∀ (s : ℕ → BraidGroup (l + 2)) (j : ℕ),
        ((List.range (j + 1)).map s).prod = s 0 * ((List.range j).map fun i => s (1 + i)).prod := by
      intro s j
      rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
      simp [Function.comp_def, add_comm]
    rw [shiftHom_cycleBraid, hC, cycleBraid,
      ← σNat_of_lt (show 0 < l + 2 - 1 by omega)]
    exact hasc _ l
  have hC₂ : C = inclSucc (l + 1) D * σ (n := l + 2) (Fin.last l) := cycleBraid_add_two l
  -- the identity inside the last `l + 2` strands
  have hkey : (shiftHom 1 h1 D)⁻¹ * (shiftHom 1 h1 y * σ ⟨0, by omega⟩) * shiftHom 1 h1 D =
      inclSucc (l + 1) D * σ (n := l + 2) (Fin.last l) * inclSucc (l + 1) (D⁻¹ * y) := by
    calc (shiftHom 1 h1 D)⁻¹ * (shiftHom 1 h1 y * σ ⟨0, by omega⟩) * shiftHom 1 h1 D
        = (shiftHom 1 h1 D)⁻¹ * (shiftHom 1 h1 y * C) := by rw [hC₁]; group
      _ = (shiftHom 1 h1 D)⁻¹ * C * inclSucc (l + 1) y := by
          rw [hC, ← cycleBraid_mul_inclSucc l y, mul_assoc]
      _ = C * inclSucc (l + 1) (D⁻¹ * y) := by
          rw [map_mul, map_inv, ← mul_assoc]
          congr 1
          rw [eq_comm, mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]
          exact (cycleBraid_mul_inclSucc l D).symm
      _ = _ := by rw [hC₂]
  -- carried to the strands `k, …, k + l + 1`
  set X : BraidGroup (k + l + 2) := shiftHom 0 (by omega) x
  set α := shiftHom k hh (shiftHom 1 h1 D) with hα
  have hcomm : Commute X α := by
    rw [hα, shiftHom_shiftHom]
    exact commute_shiftHom _ _ (by omega) _ _
  have hY : ∀ z : BraidGroup (l + 1), shiftHom k hh (inclSucc (l + 1) z) =
      inclSucc (k + l + 1) (shiftHom k (by omega : k + (l + 1) ≤ k + l + 1) z) := fun z => by
    rw [shiftHom_inclSucc, inclSucc_shiftHom]
  have hgen : shiftHom k hh (σ (n := l + 2) (Fin.last l)) =
      σ (n := k + l + 2) (Fin.last (k + l)) := by
    rw [shiftHom_σ]
    exact congrArg σ (Fin.ext (by simp))
  have hsig : shiftHom k hh (σ (n := l + 2) ⟨0, by omega⟩) = σ ⟨k, by omega⟩ := by
    rw [shiftHom_σ]
    exact congrArg σ (Fin.ext (by simp))
  have hY₁ : shiftHom (k + 1) (by omega : k + 1 + (l + 1) ≤ k + l + 2) y =
      shiftHom k hh (shiftHom 1 h1 y) := by rw [shiftHom_shiftHom]
  set x' := shiftHom 0 (by omega : 0 + (k + 1) ≤ k + l + 1) x with hx'
  set y' := shiftHom k (by omega : k + (l + 1) ≤ k + l + 1) y with hy'
  set d := shiftHom k (by omega : k + (l + 1) ≤ k + l + 1) D with hd
  have hX : X = inclSucc (k + l + 1) x' := by
    rw [hx', inclSucc_shiftHom]
  have e : α⁻¹ * (X * shiftHom (k + 1) (by omega : k + 1 + (l + 1) ≤ k + l + 2) y *
      σ ⟨k, by omega⟩) * α =
      inclSucc (k + l + 1) (x' * d) * σ (n := k + l + 2) (Fin.last (k + l)) *
        inclSucc (k + l + 1) (d⁻¹ * y') := by
    have := congrArg (shiftHom k hh) hkey
    simp only [map_mul, map_inv, hY, hgen, hsig, ← hY₁] at this
    rw [← hα] at this
    calc α⁻¹ * (X * shiftHom (k + 1) (by omega : k + 1 + (l + 1) ≤ k + l + 2) y *
          σ ⟨k, by omega⟩) * α
        = X * (α⁻¹ * (shiftHom (k + 1) (by omega : k + 1 + (l + 1) ≤ k + l + 2) y *
            σ ⟨k, by omega⟩) * α) := by
          simp only [← mul_assoc, ← hcomm.inv_right.eq]
      _ = _ := by rw [this, hX, map_mul, map_mul, map_inv]; simp only [mul_assoc, hd, hy']
  refine (MarkovEquiv.conj α _).trans ?_
  rw [e]
  refine (MarkovEquiv.of_move (MarkovMove.mul_comm _ _)).trans ?_
  rw [← mul_assoc, ← map_mul]
  refine (MarkovEquiv.stab (n := k + l) _).symm.trans ?_
  rw [show d⁻¹ * y' * (x' * d) = d⁻¹ * (y' * x') * d by group]
  exact (MarkovEquiv.conj d _).symm.trans (MarkovEquiv.of_move (MarkovMove.mul_comm _ _))

/-- **The block sum of two words is Markov equivalent to the two words side by side followed by
one crossing.** -/
theorem markovEquiv_blockSum {k l : ℕ} (w₁ : List (Fin (k + 1 - 1) × Bool))
    (w₂ : List (Fin (l + 1 - 1) × Bool)) :
    MarkovEquiv ⟨k + l + 1, mk (k + l + 1) (FreeGroup.mk (blockSum w₁ w₂))⟩
      ⟨k + 1 + (l + 1), mk (k + 1 + (l + 1)) (FreeGroup.mk
        (w₁.map (shiftLetter 0 (by omega)) ++ w₂.map (shiftLetter (k + 1) (by omega)) ++
          [((⟨k, by omega⟩ : Fin (k + 1 + (l + 1) - 1)), true)]))⟩ := by
  simp only [blockSum, ← FreeGroup.mul_mk, map_mul, mk_map_shiftLetter, mk_mk_singleton,
    if_true]
  exact (markovEquiv_shiftHom_overlap k l _ _ (by omega)).symm

/-- **The closure of a block sum is the connected sum of the closures of the two words.** -/
theorem isConnectedSum_of_isClosure_blockSum {k l : ℕ}
    (w₁ : List (Fin (k + 1 - 1) × Bool)) (w₂ : List (Fin (l + 1 - 1) × Bool))
    {K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsClosure (mk (k + 1) (FreeGroup.mk w₁)) K₁)
    (h₂ : IsClosure (mk (l + 1) (FreeGroup.mk w₂)) K₂)
    (h : IsClosure (mk (k + l + 1) (FreeGroup.mk (blockSum w₁ w₂))) K) :
    Knot.IsConnectedSum K₁ K₂ K :=
  isConnectedSum_of_isClosure_blockCrossing w₁ w₂ true h₁ h₂
    ((markovEquiv_blockSum w₁ w₂).isClosure_iff.1 h)

end Braid
