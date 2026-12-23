/-
Long range order on the torus and the annuli around a face.
-/
import Canon.Lemmas.FerromagneticPoint.Boxes
import Canon.Lemmas.FerromagneticPoint.Series
import Canon.Lemmas.FerromagneticPoint.TorusMagnetisation
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Long range order and annuli

If the magnetisation of a large torus is not small, then among many annuli around a face, each
inside the next, one tells the relative sign of its two sides.

## Main definitions

* `ComparisonTheorems.RandomBond.radius`: the distance from the face `0`.

## Main results

* `ComparisonTheorems.RandomBond.exists_tells_annulus`: some annulus tells the relative sign of its sides.
-/

open Finset

namespace ComparisonTheorems.RandomBond

variable {L : ℕ} [NeZero L]

/-- The distance of a face of the torus from the face `0`, in the larger coordinate. -/
def radius (v : ZMod L × ZMod L) : ℕ := max v.1.valMinAbs.natAbs v.2.valMinAbs.natAbs

/-- Neighbours have almost the same distance from a face. -/
theorem radius_edgeFaces (f : ZMod L × ZMod L) (e : ZMod L × ZMod L × Fin 2) :
    radius ((ToricCode.edgeFaces L e).1 - f) ≤ radius ((ToricCode.edgeFaces L e).2 - f) + 1 ∧
      radius ((ToricCode.edgeFaces L e).2 - f) ≤
        radius ((ToricCode.edgeFaces L e).1 - f) + 1 := by
  have h1 : (1 : ZMod L).valMinAbs.natAbs ≤ 1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans ((ZMod.val_one_eq_one_mod L).trans_le (Nat.mod_le 1 L))
  have hadd : ∀ b c : ZMod L, c.valMinAbs.natAbs ≤ 1 →
      (b + c).valMinAbs.natAbs ≤ b.valMinAbs.natAbs + 1 := fun b c hc =>
    (ZMod.natAbs_valMinAbs_add_le b c).trans ((Int.natAbs_add_le _ _).trans (by omega))
  have hsub : ∀ b c : ZMod L, (b - 1 - c).valMinAbs.natAbs ≤ (b - c).valMinAbs.natAbs + 1 ∧
      (b - c).valMinAbs.natAbs ≤ (b - 1 - c).valMinAbs.natAbs + 1 := fun b c => by
    have h₁ := hadd (b - c) (-1) (by rwa [ZMod.natAbs_valMinAbs_neg])
    have h₂ := hadd (b - 1 - c) 1 h1
    rw [show b - c + -1 = b - 1 - c by ring] at h₁
    rw [show b - 1 - c + 1 = b - c by ring] at h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨x, y, b⟩ := e
  have hx := hsub x f.1
  have hy := hsub y f.2
  revert b
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
    simp only [ToricCode.edgeFaces, radius, Prod.fst_sub, Prod.snd_sub] <;> omega

/-- There are few faces near the face `0`. -/
theorem card_radius_lt (M : ℕ) : #{v : ZMod L × ZMod L | radius v < M} ≤ (2 * M) ^ 2 := by
  have h : #{a : ZMod L | a.valMinAbs.natAbs < M} ≤ 2 * M := by
    refine (card_le_card_of_injOn (t := Ioo (-M : ℤ) M) ZMod.valMinAbs (fun a ha => ?_)
      (ZMod.injective_valMinAbs.injOn)).trans ?_
    · have := (mem_filter.1 ha).2
      rw [mem_coe, mem_Ioo]
      omega
    · rw [Int.card_Ioo]
      omega
  refine (card_le_card (t := ({a : ZMod L | a.valMinAbs.natAbs < M} : Finset _) ×ˢ
    ({a : ZMod L | a.valMinAbs.natAbs < M} : Finset _)) fun v hv => ?_).trans ?_
  · simpa only [mem_product, mem_filter, mem_univ, true_and, radius, max_lt_iff] using hv
  · rw [card_product, pow_two]
    exact Nat.mul_le_mul h h

/-- **Long range order.** If the mean squared magnetisation of a large torus is at least `δ`, then
among many disjoint annuli around the face `0` one tells the relative sign of its two sides. -/
theorem exists_tells_annulus {p δ ε : ℝ} (h0 : 0 < p) (h1 : p < 1)
    (hδ : δ ≤ meanSquaredMagnetisation L (ToricCode.nishimoriCoupling p) p) {M : ℕ}
    (hM : (2 * M : ℝ) ^ 2 ≤ δ / 2 * L ^ 2) {ι : Type*} [Fintype ι] {r R : ι → ℕ}
    (hr : ∀ i, r i < R i) (hrR : ∀ i j, i ≠ j → R i ≤ r j ∨ R j ≤ r i) (hR : ∀ i, R i ≤ M)
    (hε : (1 - 2 * ε) ^ Fintype.card ι < δ / 2) :
    ∃ i, Tells (ToricCode.edgeFaces L) (fun _ => p) {v | r i ≤ radius v ∧ radius v ≤ R i}
      {v | radius v = r i} {v | radius v = R i} ε := by
  by_contra! hT₀
  have hT : ∀ (f : ZMod L × ZMod L) i, ¬Tells (ToricCode.edgeFaces L) (fun _ => p)
      {v | r i ≤ radius (v - f) ∧ radius (v - f) ≤ R i} {v | radius (v - f) = r i}
      {v | radius (v - f) = R i} ε := fun f i h => hT₀ i <| h.add (-f)
    (fun v hv => by simpa only [Set.mem_ofPred_eq, sub_eq_add_neg] using hv)
    (fun v hv => by simpa only [Set.mem_ofPred_eq, sub_eq_add_neg] using hv)
    fun v hv => by simpa only [Set.mem_ofPred_eq, sub_eq_add_neg] using hv
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hp : ∀ _ : ZMod L × ZMod L × Fin 2, 0 < p ∧ p < 1 := fun _ => ⟨h0, h1⟩
  have hε' : 0 ≤ (1 - 2 * ε) ^ Fintype.card ι := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · simp
    · refine pow_nonneg ?_ _
      by_contra hε'
      exact hT₀ i (tells_of_half_le _ _ _ (by linarith))
  have hc : ∀ f g : ZMod L × ZMod L, 1 - 2 * signError (ToricCode.edgeFaces L) (fun _ => p) f g ≤
      (if radius (g - f) < M then 1 else 0) + (1 - 2 * ε) ^ Fintype.card ι := fun f g => by
    split_ifs with hg
    · have := signError_nonneg (ToricCode.edgeFaces L) (fun e => (hp e).1.le)
        (fun e => (hp e).2.le) f g
      linarith
    · rw [zero_add]
      exact one_sub_signError_le_pow (N := fun v => radius (v - f)) hp (radius_edgeFaces f) hr hrR
        (fun i => by simp [radius]) (fun i => (hR i).trans (not_lt.1 hg)) (hT f)
  have hrow : ∀ f : ZMod L × ZMod L,
      ∑ g, (1 - 2 * signError (ToricCode.edgeFaces L) (fun _ => p) f g) ≤
        (2 * M) ^ 2 + (1 - 2 * ε) ^ Fintype.card ι * L ^ 2 := fun f => by
    refine (sum_le_sum fun g _ => hc f g).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    have h₁ : ∑ g : ZMod L × ZMod L, (if radius (g - f) < M then (1 : ℝ) else 0) =
        #{v : ZMod L × ZMod L | radius v < M} := by
      rw [← sum_boole]
      exact Equiv.sum_comp (Equiv.subRight f) fun g => if radius g < M then (1 : ℝ) else 0
    have h₂ : (#{v : ZMod L × ZMod L | radius v < M} : ℝ) ≤ (2 * M) ^ 2 := by
      exact_mod_cast card_radius_lt M
    rw [h₁]
    push_cast
    nlinarith
  rw [meanSquaredMagnetisation_eq h0 h1, le_div_iff₀ (by positivity)] at hδ
  have h₁ := sum_le_sum fun f (_ : f ∈ univ) => hrow f
  rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul] at h₁
  push_cast at h₁
  have h₂ := mul_lt_mul_of_pos_right hε (pow_pos hL 2)
  have h₃ : (2 * M : ℝ) ^ 2 + (1 - 2 * ε) ^ Fintype.card ι * L ^ 2 < δ * L ^ 2 := by linarith
  have h₄ := mul_lt_mul_of_pos_left h₃ (mul_pos hL hL)
  linarith

end ComparisonTheorems.RandomBond
