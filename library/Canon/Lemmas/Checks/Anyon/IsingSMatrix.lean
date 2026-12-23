/-
The topological S-matrix of the Ising anyons and the protected space of several vortices.
-/
import Canon.Lemmas.Anyon.Ising.Spin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The Ising sectors: topological S-matrix and protected space

The topological `S`-matrix of the Ising anyons, computed from the exchanges and the quantum
dimensions, has the entries of Kitaev's table of the non-abelian phases, and it gives the fusion
rules back by Verlinde's formula. The trees that fuse `2n` vortices one after another number `2ⁿ`,
half of them with the vacuum as total charge.

## Main results

* `Checks.Ising.sum_exchange`: the entries of the `S`-matrix.
* `Checks.Ising.verlinde`: the fusion rules from the `S`-matrix.
* `Checks.Ising.card_trees_even`, `Checks.Ising.card_trees_even_one`: the dimension of the protected
  space of `2n` vortices.
-/

open Anyon Anyon.Ising Finset

noncomputable section

namespace Checks.Ising

/-- The entries of the topological `S`-matrix in the table of the non-abelian phases. -/
def tableS : Ising → Ising → ℝ
  | σ, σ => 0
  | σ, ε => -(√2)⁻¹
  | ε, σ => -(√2)⁻¹
  | σ, one => (√2)⁻¹
  | one, σ => (√2)⁻¹
  | _, _ => 1 / 2

/-- **The topological `S`-matrix of the Ising anyons.** The exchanges of the sectors `a` and `b` in
both orders, summed over the outcomes `c` of their fusion with the quantum dimension of `c` as
weight and divided by the total dimension `2`, give the entry of the table. -/
theorem sum_exchange {θ α κ : ℂ} (hα : α ^ 2 = 1) (hκ : κ ^ 2 = 1)
    (hR : Hexagon fusion (kitaevF κ) (kitaevR θ α κ)) (a b : Ising) :
    (1 / 2 : ℂ) * ∑ c, (if fusion a b c then (quantumDim fusion (kitaevF κ) one id c : ℂ) *
      (kitaevR θ α κ b a c * kitaevR θ α κ a b c) else 0) = tableS a b := by
  have hs := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  have hI := Complex.I_mul_I
  have hθ := (hexagon_kitaevR_iff hα hκ).1 hR
  have hθ0 := ne_zero_of_sq_eq hα hκ hθ
  have hθ8 : θ ^ 8 = -1 := by
    have h4 : θ ^ 4 = Complex.I * α := by
      rw [show θ ^ 4 = (θ ^ 2) ^ 2 by ring, hθ]
      field_simp
      grind
    rw [show θ ^ 8 = (θ ^ 4) ^ 2 by ring, h4]
    grind
  cases a <;> cases b <;>
    simp only [sum_univ, fusion, kitaevR, tableS, quantumDim_one hκ, quantumDim_ε hκ,
      quantumDim_σ hκ] <;> simp <;> field_simp <;> grind

/-- **Verlinde's formula for the Ising anyons.** The topological `S`-matrix determines the fusion
rules: the sum over the sectors `x` of `S a x * S b x * S c x / S 1 x` is `1` when `c` occurs in
`a × b` and `0` otherwise. -/
theorem verlinde (a b c : Ising) :
    ∑ x, tableS a x * tableS b x * tableS c x / tableS one x = if fusion a b c then 1 else 0 := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  cases a <;> cases b <;> cases c <;> simp [sum_univ, tableS, fusion] <;> field_simp <;> grind

/-- The trees that fuse `m` vortices one after another to the total charge `c`: the entry `x i` is
the charge of the first `i` vortices. -/
def trees (m : ℕ) (c : Ising) : Finset (Fin (m + 1) → Ising) :=
  {x | x 0 = one ∧ (∀ i : Fin m, fusion (x i.castSucc) σ (x i.succ)) ∧ x (Fin.last m) = c}

/-- One more vortex: a tree with total charge `d` is a tree of the first vortices, with a total
charge that fuses with a vortex to `d`. -/
theorem card_trees_succ (m : ℕ) (d : Ising) :
    #(trees (m + 1) d) = ∑ c, if fusion c σ d then #(trees m c) else 0 := by
  rw [card_eq_sum_card_fiberwise (f := fun x => x (Fin.last m).castSucc) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))]
  refine sum_congr rfl fun c _ => ?_
  split_ifs with h
  · refine card_nbij' (fun x => Fin.init x) (fun x => Fin.snoc x d) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [trees, mem_filter, mem_univ, true_and, mem_coe] at hx ⊢
      exact ⟨hx.1.1, fun i => hx.1.2.1 i.castSucc, hx.2⟩
    · intro x hx
      simp only [trees, mem_filter, mem_univ, true_and, mem_coe] at hx ⊢
      refine ⟨⟨by simpa using hx.1, fun i => ?_, by simp⟩, by simpa using hx.2.2⟩
      induction i using Fin.lastCases with
      | last => simpa [hx.2.2] using h
      | cast i => simpa [← Fin.castSucc_succ] using hx.2.1 i
    · intro x hx
      simp only [trees, mem_filter, mem_univ, true_and, mem_coe] at hx
      simp [← hx.1.2.2]
    · intro x _
      simp
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro x hx hc
    simp only [trees, mem_filter, mem_univ, true_and] at hx
    exact h (hc ▸ hx.2.2 ▸ hx.2.1 (Fin.last m))

/-- Two more vortices: each of the total charges `1` and `ε` is reached from both of them, and a
vortex only from a vortex. -/
theorem card_trees_add_two (m : ℕ) :
    #(trees (m + 2) one) = #(trees m one) + #(trees m ε) ∧
      #(trees (m + 2) ε) = #(trees m one) + #(trees m ε) ∧
      #(trees (m + 2) σ) = #(trees m σ) + #(trees m σ) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [card_trees_succ, sum_univ, fusion]

/-- An even number `2n` of vortices fuses to the vacuum or the fermion, by `2ⁿ` trees in all. -/
theorem card_trees_two_mul (n : ℕ) :
    #(trees (2 * n) one) + #(trees (2 * n) ε) = 2 ^ n ∧ #(trees (2 * n) σ) = 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := card_trees_add_two (2 * n)
    rw [mul_add, mul_one, h1, h2, h3, ih.1, ih.2]
    exact ⟨by ring, rfl⟩

/-- **The protected space of `2n` vortices** has dimension `2ⁿ`: this is the number of trees that
fuse them one after another, with any total charge. -/
theorem card_trees_even (n : ℕ) : ∑ c, #(trees (2 * n) c) = 2 ^ n := by
  rw [sum_univ, (card_trees_two_mul n).1, (card_trees_two_mul n).2, add_zero]

/-- With the vacuum as total charge the protected space of `2(n + 1)` vortices has half of that
dimension, `2ⁿ`. -/
theorem card_trees_even_one (n : ℕ) : #(trees (2 * (n + 1)) one) = 2 ^ n := by
  rw [mul_add, mul_one, (card_trees_add_two (2 * n)).1, (card_trees_two_mul n).1]

end Checks.Ising
