/-
The last generator of the stabiliser of a nonseparating curve from the lantern.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.Lantern

/-!
# The twist round the second and third holes

In Wajnryb's relations the conjugate of the zeroth twist by the square of the product up the
chain is the twist round the holes `c 3` and `c 5` of the lantern.  So a subgroup with the twists
of that lantern which miss `c 2` and with the twist round its three holes contains it.

## Main results

* `BordismPresentation.Nonseparating.upWord_sq_conj_zero`: the conjugate is a twist of the lantern.
* `BordismPresentation.Nonseparating.upWord_sq_conj_zero_mem`: the subgroup contains it.
-/

noncomputable section

open Surface Surface.Wajnryb

namespace BordismPresentation.Nonseparating

variable {G : Type*} [Group G] {g : ℕ} {x : ℕ → G} (R : Relations g x)
include R

/-- The square of the product up the chain moves the zeroth twist to the twist round `c 3` and
`c 5`. -/
theorem upWord_sq_conj_zero :
    upWord g x * upWord g x * x 0 * (upWord g x * upWord g x)⁻¹ = lanternWord x 0 := by
  have hg := R.three_le
  set Q := ((List.range' 6 (2 * g - 5)).map x).prod with hQ
  have hU : upWord g x = x 1 * x 2 * x 3 * x 4 * x 5 * Q := by
    rw [upWord, show 2 * g = 5 + (2 * g - 5) by omega, ← List.range'_append_1, List.map_append,
      List.prod_append, hQ]
    simp [List.range', mul_assoc]
  have hQc : ∀ y, (∀ i, 6 ≤ i → i ≤ 2 * g → Commute y (x i)) → Commute Q y := fun y hy =>
    Commute.list_prod_left _ _ fun z hz => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
      rw [List.mem_range'_1] at hi
      exact (hy i (by omega) (by omega)).symm
  have h0 : Commute Q (x 0) := hQc _ fun i hi hi' => R.comm_zero i (by omega) (by omega) hi'
  have hj : ∀ j, 1 ≤ j → j ≤ 4 → Commute Q (x j) := fun j hj hj4 =>
    hQc _ fun i hi hi' => R.comm j i hj (by omega) hi'
  have hQ4 : Commute Q (x 1 * x 2 * x 3 * x 4) :=
    (((hj 1 le_rfl (by omega)).mul_right (hj 2 (by omega) (by omega))).mul_right
      (hj 3 (by omega) (by omega))).mul_right (hj 4 (by omega) le_rfl)
  have h5 : x 5 * x 0 = x 0 * x 5 := (R.comm_zero 5 (by omega) (by omega) (by omega)).eq.symm
  have c13 : x 1 * x 3 = x 3 * x 1 := (R.comm 1 3 le_rfl (by omega) (by omega)).eq
  have c35 : x 3 * x 5 = x 5 * x 3 := (R.comm 3 5 (by omega) (by omega) (by omega)).eq
  have c14 : x 4 * x 1 = x 1 * x 4 := (R.comm 1 4 le_rfl (by omega) (by omega)).eq.symm
  have c15 : x 5 * x 1 = x 1 * x 5 := (R.comm 1 5 le_rfl (by omega) (by omega)).eq.symm
  have c24 : x 4 * x 2 = x 2 * x 4 := (R.comm 2 4 (by omega) (by omega) (by omega)).eq.symm
  have c25 : x 5 * x 2 = x 2 * x 5 := (R.comm 2 5 (by omega) (by omega) (by omega)).eq.symm
  have b12 : x 1 * x 2 * x 1 = x 2 * x 1 * x 2 := R.braid 1 le_rfl (by omega)
  have b23 : x 2 * x 3 * x 2 = x 3 * x 2 * x 3 := R.braid 2 (by omega) (by omega)
  have b34 : x 3 * x 4 * x 3 = x 4 * x 3 * x 4 := R.braid 3 (by omega) (by omega)
  have b45 : x 4 * x 5 * x 4 = x 5 * x 4 * x 5 := R.braid 4 (by omega) (by omega)
  have hP : x 1 * x 2 * x 3 * x 4 * x 5 * (x 1 * x 2 * x 3 * x 4) = shiftMover x * x 5 :=
    calc x 1 * x 2 * x 3 * x 4 * x 5 * (x 1 * x 2 * x 3 * x 4)
        = x 1 * x 2 * x 3 * x 4 * (x 5 * x 1) * x 2 * x 3 * x 4 := by group
      _ = x 1 * x 2 * x 3 * (x 4 * x 1) * (x 5 * x 2) * x 3 * x 4 := by rw [c15]; group
      _ = x 1 * x 2 * (x 3 * x 1) * (x 4 * x 2) * (x 5 * x 3) * x 4 := by rw [c14, c25]; group
      _ = x 1 * x 2 * x 1 * (x 3 * x 2) * (x 4 * x 3) * (x 5 * x 4) := by
          rw [← c13, c24, ← c35]; group
      _ = x 2 * x 1 * (x 2 * x 3 * x 2) * (x 4 * x 3) * (x 5 * x 4) := by rw [b12]; group
      _ = x 2 * x 1 * x 3 * x 2 * (x 3 * x 4 * x 3) * (x 5 * x 4) := by rw [b23]; group
      _ = x 2 * (x 1 * x 3) * x 2 * x 4 * x 3 * (x 4 * x 5 * x 4) := by rw [b34]; group
      _ = x 2 * (x 3 * x 1) * x 2 * x 4 * (x 3 * x 5) * x 4 * x 5 := by rw [b45, c13]; group
      _ = shiftMover x * x 5 := by rw [c35]; simp [shiftMover, skipMover, mul_assoc]
  show _ = shiftMover x * x 0 * (shiftMover x)⁻¹
  calc upWord g x * upWord g x * x 0 * (upWord g x * upWord g x)⁻¹
      = x 1 * x 2 * x 3 * x 4 * x 5 * (Q * (x 1 * x 2 * x 3 * x 4)) *
          (x 5 * (Q * x 0 * Q⁻¹) * (x 5)⁻¹) *
          (x 1 * x 2 * x 3 * x 4 * x 5 * (Q * (x 1 * x 2 * x 3 * x 4)))⁻¹ := by rw [hU]; group
    _ = x 1 * x 2 * x 3 * x 4 * x 5 * (x 1 * x 2 * x 3 * x 4 * Q) * x 0 *
          (x 1 * x 2 * x 3 * x 4 * x 5 * (x 1 * x 2 * x 3 * x 4 * Q))⁻¹ := by
        rw [h0.eq, mul_inv_cancel_right, h5, mul_inv_cancel_right, hQ4.eq]
    _ = x 1 * x 2 * x 3 * x 4 * x 5 * (x 1 * x 2 * x 3 * x 4) * (Q * x 0 * Q⁻¹) *
          (x 1 * x 2 * x 3 * x 4 * x 5 * (x 1 * x 2 * x 3 * x 4))⁻¹ := by group
    _ = shiftMover x * (x 5 * x 0) * (shiftMover x * x 5)⁻¹ := by
        rw [h0.eq, mul_inv_cancel_right, hP]; group
    _ = shiftMover x * x 0 * (shiftMover x)⁻¹ := by rw [h5]; group

/-- **A subgroup with the twists of the lantern which miss `c 2` and the twist round its three
holes contains the conjugate.** -/
theorem upWord_sq_conj_zero_mem (K : Subgroup G) (hK : ∀ i, i ≤ 5 → i ≠ 2 → x i ∈ K)
    (hw : lanternWord x 2 ∈ K) :
    upWord g x * upWord g x * x 0 * (upWord g x * upWord g x)⁻¹ ∈ K := by
  rw [upWord_sq_conj_zero R, show lanternWord x 0 = (x 0 * lanternWord x 1)⁻¹ *
      (x 1 * x 3 * x 5 * lanternWord x 2) by rw [← R.lantern]; group]
  have h1 : lanternWord x 1 ∈ K := by
    show skipMover x * x 0 * (skipMover x)⁻¹ ∈ K
    have hs : skipMover x ∈ K := mul_mem (mul_mem (mul_mem (hK 4 (by omega) (by omega))
      (hK 5 le_rfl (by omega))) (hK 3 (by omega) (by omega))) (hK 4 (by omega) (by omega))
    exact mul_mem (mul_mem hs (hK 0 (by omega) (by omega))) (inv_mem hs)
  exact mul_mem (inv_mem (mul_mem (hK 0 (by omega) (by omega)) h1))
    (mul_mem (mul_mem (mul_mem (hK 1 (by omega) (by omega)) (hK 3 (by omega) (by omega)))
      (hK 5 le_rfl (by omega))) hw)

end BordismPresentation.Nonseparating
