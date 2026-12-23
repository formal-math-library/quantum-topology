/-
The moves at the first handle in every genus.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.EdgeIdentities
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.Window

/-!
# The moves at the first handle

The quarter turn of a handle, its braid relation, and the elements that commute with the exchange
of the first two handles or are carried by it, in every genus.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.turn`: the quarter turn.
* `FiniteTypeFoundations.JohnsonKernel.commute_tail`,
  `FiniteTypeFoundations.JohnsonKernel.commute_exchange_tail`: elements with disjoint supports.
* `FiniteTypeFoundations.JohnsonKernel.exchange_mul_first`: the exchange moves the twists of the
  first handle to the second.
-/

noncomputable section

open scoped commutatorElement

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer genA genB)
open MoritaCore (Aut blockTwist)

variable {g n : ℕ}

/-- The quarter turn of a handle. -/
def turn (i : Fin g) : wordStabilizer g := beta i * (alpha i)⁻¹ * beta i

/-- The first handle as a window. -/
theorem window_one_first (n : ℕ) :
    window (p := 0) (by omega : 0 + 1 ≤ n + 1) (alpha 0) = alpha 0 ∧
      window (p := 0) (by omega : 0 + 1 ≤ n + 1) (beta 0) = beta 0 := by
  have e : placeHandle (p := 0) (by omega : 0 + 1 ≤ n + 1) 0 = 0 := Fin.ext rfl
  exact ⟨by rw [(window_alpha_beta _ _).1, e], by rw [(window_alpha_beta _ _).2, e]⟩

/-- The braid relation of the twists of the first handle. -/
theorem turn_eq (n : ℕ) :
    turn (0 : Fin (n + 1)) = (alpha 0)⁻¹ * beta 0 * (alpha 0)⁻¹ := by
  have h := congrArg (window (p := 0) (by omega : 0 + 1 ≤ n + 1))
    (prod_eq_prod (l := [beta (0 : Fin 1), (alpha 0)⁻¹, beta 0])
      (r := [(alpha 0)⁻¹, beta 0, (alpha 0)⁻¹]) (by decide +kernel))
  simpa [turn, map_mul, map_inv, window_one_first, mul_assoc] using h

/-- The second twist of the first handle from the turn. -/
theorem beta_zero_eq (n : ℕ) :
    beta (0 : Fin (n + 1)) = alpha 0 * turn 0 * alpha 0 := by
  rw [turn_eq]; group

/-- Twice the quarter turn commutes with the twist `alpha 0`. -/
theorem commute_turn_sq_alpha (n : ℕ) :
    Commute (turn (0 : Fin (n + 1)) * turn 0) (alpha 0) := by
  have h1 : turn (0 : Fin (n + 1)) * alpha 0 = (beta 0)⁻¹ * turn 0 := by
    conv_lhs => rw [turn_eq]
    rw [turn]; group
  have h2 : turn (0 : Fin (n + 1)) * (beta 0)⁻¹ = alpha 0 * turn 0 := by
    conv_rhs => rw [turn_eq]
    rw [turn]; group
  show _ * _ = _ * _
  rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]

/-- Four quarter turns are the twist about the handle. -/
theorem turn_pow_four (n : ℕ) :
    turn (0 : Fin (n + 1)) * turn 0 * (turn 0 * turn 0) = blockTwist 0 1 (by omega) := by
  have h := congrArg (window (p := 0) (by omega : 0 + 1 ≤ n + 1))
    (prod_eq_prod (l := [beta (0 : Fin 1), (alpha 0)⁻¹, beta 0, beta 0, (alpha 0)⁻¹, beta 0,
        beta 0, (alpha 0)⁻¹, beta 0, beta 0, (alpha 0)⁻¹, beta 0])
      (r := [blockTwist 0 1 le_rfl]) (by decide +kernel))
  simpa [turn, map_mul, map_inv, window_one_first, window_blockTwist, mul_assoc] using h

/-- The elements behind the first handle commute with its twists. -/
theorem commute_tail (φ : wordStabilizer n) :
    Commute (tail n φ) (alpha 0) ∧ Commute (tail n φ) (beta 0) := by
  have hα : ∀ x, (alpha (0 : Fin (n + 1)) : Aut (n + 1)) (FreeGroup.map (behind n) x) =
      FreeGroup.map (behind n) x := fun x => DFunLike.congr_fun
    (FreeGroup.ext_hom ((alpha (0 : Fin (n + 1)) : Aut (n + 1)).toMonoidHom.comp
      (FreeGroup.map (behind n))) (FreeGroup.map (behind n)) fun a => by
      rcases a with i | i <;> simp [alpha, behind, Fin.succ_ne_zero]) x
  have hβ : ∀ x, (beta (0 : Fin (n + 1)) : Aut (n + 1)) (FreeGroup.map (behind n) x) =
      FreeGroup.map (behind n) x := fun x => DFunLike.congr_fun
    (FreeGroup.ext_hom ((beta (0 : Fin (n + 1)) : Aut (n + 1)).toMonoidHom.comp
      (FreeGroup.map (behind n))) (FreeGroup.map (behind n)) fun a => by
      rcases a with i | i <;> simp [beta, behind, Fin.succ_ne_zero]) x
  constructor <;> refine ext_gen (fun j => ?_) fun j => ?_ <;>
    induction j using Fin.cases with
    | zero => simp [alpha_beta_gen]
    | succ i => simp [alpha_beta_gen, tail_gen_succ, hα, hβ, Fin.succ_ne_zero]

/-- The turns of the first handle commute with the elements behind it. -/
theorem commute_tail_turn (φ : wordStabilizer n) : Commute (tail n φ) (turn 0) :=
  ((commute_tail φ).2.mul_right (commute_tail φ).1.inv_right).mul_right (commute_tail φ).2

/-- The exchange of the first two handles commutes with the elements behind them. -/
theorem commute_exchange_tail (φ : wordStabilizer n) :
    Commute (exchange (0 : Fin (n + 1))) (tail (n + 1) (tail n φ)) := by
  have h : ∀ x, (exchange (0 : Fin (n + 1)) : Aut (n + 2))
      (FreeGroup.map (behind (n + 1)) (FreeGroup.map (behind n) x)) =
        FreeGroup.map (behind (n + 1)) (FreeGroup.map (behind n) x) := fun x => DFunLike.congr_fun
    (FreeGroup.ext_hom ((exchange (0 : Fin (n + 1)) : Aut (n + 2)).toMonoidHom.comp
      ((FreeGroup.map (behind (n + 1))).comp (FreeGroup.map (behind n))))
      ((FreeGroup.map (behind (n + 1))).comp (FreeGroup.map (behind n))) fun a => by
      rcases a with i | i <;>
        simp [exchange_gen, exchangeImages, behind, Fin.succ_ne_zero, Fin.succ_succ_ne_one,
          genA, genB]) x
  have h0 := tail_gen_zero (tail n φ)
  have h1 : (tail (n + 1) (tail n φ) : Aut (n + 2)) (genA (Fin.succ 0)) = genA (Fin.succ 0) ∧
      (tail (n + 1) (tail n φ) : Aut (n + 2)) (genB (Fin.succ 0)) = genB (Fin.succ 0) := by
    rw [(tail_gen_succ _ 0).1, (tail_gen_succ _ 0).2, (tail_gen_zero φ).1, (tail_gen_zero φ).2]
    simp [behind, genA, genB]
  simp only [genA, genB, Fin.succ_zero_eq_one] at h0 h1
  refine ext_gen (fun j => ?_) fun j => ?_ <;>
    induction j using Fin.cases with
    | zero => simp [exchange_gen, exchangeImages, genA, genB, h0, h1, map_commutatorElement]
    | succ i =>
      induction i using Fin.cases with
      | zero => simp [exchange_gen, exchangeImages, genA, genB, h0, h1]
      | succ k =>
        simp only [Subgroup.coe_mul, MulAut.mul_apply, tail_gen_succ, h]
        simp [exchange_gen, exchangeImages, genA, genB, Fin.succ_ne_zero, Fin.succ_succ_ne_one,
          ← tail_gen_succ]

/-- **The exchange moves the twists of the first two handles to each other.** -/
theorem exchange_mul_first (n : ℕ) :
    exchange (0 : Fin (n + 1)) * alpha 0 = alpha 1 * exchange 0 ∧
      exchange (0 : Fin (n + 1)) * alpha 1 = alpha 0 * exchange 0 ∧
      exchange (0 : Fin (n + 1)) * turn 0 = turn 1 * exchange 0 ∧
      exchange (0 : Fin (n + 1)) * turn 1 = turn 0 * exchange 0 := by
  have h : 0 + (1 + 1) ≤ n + 1 + 1 := by omega
  have e0 : placeHandle h (0 : Fin 2) = 0 := Fin.ext rfl
  have e1 : placeHandle h (1 : Fin 2) = 1 := Fin.ext (by simp)
  have eE : window h (exchange (0 : Fin 1)) = exchange 0 := by
    rw [window_exchange]; exact congrArg _ (Fin.ext rfl)
  obtain ⟨a0, a1, b0, b1⟩ := exchange_mul_alpha_beta
  replace a0 := congrArg (window h) a0
  replace a1 := congrArg (window h) a1
  replace b0 := congrArg (window h) b0
  replace b1 := congrArg (window h) b1
  simp only [map_mul, (window_alpha_beta h _).1, (window_alpha_beta h _).2, e0, e1, eE]
    at a0 a1 b0 b1
  have hconj : ∀ {x y u v : wordStabilizer (n + 2)},
      exchange 0 * x = u * exchange 0 → exchange 0 * y = v * exchange 0 →
      exchange 0 * (y * x⁻¹ * y) = v * u⁻¹ * v * exchange 0 := fun {x y u v} hx hy => by
    have hx' := SemiconjBy.inv_right (show SemiconjBy (exchange 0) x u from hx)
    exact ((SemiconjBy.mul_right (show SemiconjBy (exchange 0) y v from hy) hx').mul_right hy :)
  exact ⟨a0, a1, hconj a0 b0, hconj a1 b1⟩

end FiniteTypeFoundations.JohnsonKernel

end
