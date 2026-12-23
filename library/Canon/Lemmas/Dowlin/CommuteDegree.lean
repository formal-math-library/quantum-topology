/-
The degrees of the pentagon and hexagon maps of a commutation of weighted grid complexes.
-/
import Canon.Lemmas.Dowlin.CommuteRow
import Canon.Lemmas.Grid.CommutationDegree

/-!
# Degrees of the maps of a weighted commutation

Give every cell `p` of the torus a degree `c p`, the number of variables in its weight, and call
`γ` a grading of the states for `c` if across every empty rectangle `r` it drops by
`2 - 2 c(r)`, where `c(r)` is the degree of the 2-chain of `r`: for a grid diagram with `c` the
count of marks, `2 M - 2 A` is one.  Let the adjacent columns `i`, `j` have the same total degree.

* `Grid.pentDegree`, `Grid.pentDegree_tgt`, `Grid.pentDegree_tgt_of_pentCond`: an explicit grading
  for the exchanged degrees, across which every pentagon through the bottom of `ra` has degree
  zero.
-/

open Finset Equiv

namespace Grid

variable {n : ℕ} (c : Fin n × Fin n → ℤ)

/-- The degree of a 2-chain for the degrees `c` of the cells. -/
def cellDegree (C : Fin n × Fin n → ℤ) : ℤ :=
  ∑ p, c p * C p

/-- The difference of the degrees of the columns `j` and `i` over the rows from `a` to `b`. -/
def arcDegree (i j a b : Fin n) : ℤ :=
  ∑ ρ, (c (j, ρ) - c (i, ρ)) * arcInd a b ρ

/-- The grading of the exchanged degrees that makes the pentagons through the bottom of the row
`ra` homogeneous of degree zero. -/
def pentDegree (i j ra : Fin n) (γ : Equiv.Perm (Fin n) → ℤ) (x : Equiv.Perm (Fin n)) : ℤ :=
  γ x + 2 + 2 * arcDegree c i j (x j) ra

variable {c} {i j : Fin n}

/-- The degree of a 2-chain for the exchanged degrees is that of the exchanged 2-chain. -/
theorem cellDegree_swapWeight (i j : Fin n) (C : Fin n × Fin n → ℤ) :
    cellDegree (swapWeight i j c) C = cellDegree c fun p => C (swap i j p.1, p.2) := by
  refine Fintype.sum_equiv ((swap i j).prodCongr (Equiv.refl _)) _ _ fun p => ?_
  simp [swapWeight, Prod.map]

/-- Two 2-chains that differ in two columns only. -/
theorem cellDegree_sub (hne : i ≠ j) {C D : Fin n × Fin n → ℤ}
    (h : ∀ l ρ, l ≠ i → l ≠ j → C (l, ρ) = D (l, ρ)) :
    cellDegree c C - cellDegree c D =
      ∑ ρ, (c (i, ρ) * (C (i, ρ) - D (i, ρ)) + c (j, ρ) * (C (j, ρ) - D (j, ρ))) := by
  unfold cellDegree
  rw [← sum_sub_distrib, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [Fintype.sum_eq_add i j hne fun l hl => by rw [h l ρ hl.1 hl.2, sub_self]]
  ring

/-- With equal totals in the two columns, the difference over an arc is additive. -/
theorem arcDegree_add (hbal : ∑ ρ, c (i, ρ) = ∑ ρ, c (j, ρ)) (a b d : Fin n) :
    arcDegree c i j a b + arcDegree c i j b d = arcDegree c i j a d := by
  have hD : ∑ ρ, (c (j, ρ) - c (i, ρ)) = 0 := by rw [sum_sub_distrib, hbal, sub_self]
  have hs : ∀ a b ρ : Fin n, arcInd a b ρ =
      (if a ≤ ρ then 1 else 0) - (if b ≤ ρ then 1 else 0) + if b < a then (1 : ℤ) else 0 := by
    intro a b ρ
    unfold arcInd InArc
    simp only [Fin.le_def, Fin.lt_def]
    split_ifs <;> omega
  have ha : ∀ a b : Fin n, arcDegree c i j a b = (∑ ρ, (c (j, ρ) - c (i, ρ)) *
      if a ≤ ρ then 1 else 0) - ∑ ρ, (c (j, ρ) - c (i, ρ)) * if b ≤ ρ then 1 else 0 := by
    intro a b
    unfold arcDegree
    simp only [hs a b, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul]
    rw [← sum_sub_distrib, ← sum_sub_distrib, hD]
    simp
  simp only [ha]
  ring

/-- The degree of a pentagon, from that of the exchanged rectangle. -/
theorem cellDegree_pentChain (hij : (i : ℕ) + 1 = j) (hbal : ∑ ρ, c (i, ρ) = ∑ ρ, c (j, ρ))
    {ra : Fin n} (r : EmptyRectB n) (hr : PentCond j ra r.rect) :
    cellDegree c (pentChain j i ra r.rect) =
      cellDegree (swapWeight i j c) r.rect.chain + arcDegree c i j (r.src j) ra := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  obtain ⟨ε, hε⟩ := r.exists_pentChain_eq hij hr
  rw [cellDegree_swapWeight, ← sub_eq_iff_eq_add', cellDegree_sub hne fun l ρ hl1 hl2 => by
    rw [swap_apply_of_ne_of_ne hl1 hl2]
    simp [pentChain, hl1, hl2]]
  have hD : ∑ ρ, (c (j, ρ) - c (i, ρ)) * ε = 0 := by
    rw [← sum_mul, sum_sub_distrib, hbal, sub_self, zero_mul]
  rw [← sub_zero (arcDegree c i j (r.src j) ra), ← hD, arcDegree, ← sum_sub_distrib]
  refine sum_congr rfl fun ρ _ => ?_
  simp only [swap_apply_left, swap_apply_right, (hε ρ).1, (hε ρ).2]
  ring

variable {γ : Equiv.Perm (Fin n) → ℤ}

/-- **The grading of the exchanged degrees.** -/
theorem pentDegree_tgt (hij : (i : ℕ) + 1 = j) (hbal : ∑ ρ, c (i, ρ) = ∑ ρ, c (j, ρ))
    (hγ : ∀ r : EmptyRectB n, γ r.tgt = γ r.src - 2 + 2 * cellDegree c r.rect.chain) (ra : Fin n)
    (r : EmptyRectB n) :
    pentDegree c i j ra γ r.tgt =
      pentDegree c i j ra γ r.src - 2 + 2 * cellDegree (swapWeight i j c) r.rect.chain := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hside : cellDegree (swapWeight i j c) r.rect.chain - cellDegree c r.rect.chain =
      ∑ ρ, (c (j, ρ) - c (i, ρ)) * sideChain i j r.rect ρ := by
    rw [cellDegree_swapWeight, cellDegree_sub hne fun l ρ hl1 hl2 => by
      rw [swap_apply_of_ne_of_ne hl1 hl2]]
    refine sum_congr rfl fun ρ _ => ?_
    simp only [swap_apply_left, swap_apply_right, sideChain]
    ring
  have key : arcDegree c i j (r.tgt j) ra - arcDegree c i j (r.src j) ra =
      ∑ ρ, (c (j, ρ) - c (i, ρ)) * sideChain i j r.rect ρ := by
    rw [← arcDegree_add hbal (r.tgt j) (r.src j) ra, add_sub_cancel_right]
    rcases r.side_cases j with ⟨h1, -, h2, h3, -⟩ | ⟨h1, -, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · rw [sideChain_of_right hij.symm h1, h2, h3]
      rfl
    · rw [sideChain_of_left hij.symm h1, h2, h3]
      have hc := arcDegree_add hbal (r.tgt j) (r.src j) (r.tgt j)
      have hz : arcDegree c i j (r.tgt j) (r.tgt j) = 0 := by
        have := arcDegree_add hbal (r.tgt j) (r.tgt j) (r.tgt j)
        linarith
      simp only [mul_neg, sum_neg_distrib]
      change _ = -arcDegree c i j (r.src j) (r.tgt j)
      linarith
    · rw [sideChain_of_ne hij.symm h1 h2, h3]
      have := arcDegree_add hbal (r.src j) (r.src j) (r.src j)
      simp only [Pi.zero_apply, mul_zero, sum_const_zero]
      linarith
  unfold pentDegree
  rw [hγ r]
  linarith

/-- **A pentagon through the bottom of `ra` has degree zero.** -/
theorem pentDegree_tgt_of_pentCond (hij : (i : ℕ) + 1 = j)
    (hbal : ∑ ρ, c (i, ρ) = ∑ ρ, c (j, ρ))
    (hγ : ∀ r : EmptyRectB n, γ r.tgt = γ r.src - 2 + 2 * cellDegree c r.rect.chain)
    {ra : Fin n} (r : EmptyRectB n) (hr : PentCond j ra r.rect) :
    pentDegree c i j ra γ r.tgt = γ r.src + 2 * cellDegree c (pentChain j i ra r.rect) := by
  rw [pentDegree_tgt hij hbal hγ, cellDegree_pentChain hij hbal r hr, pentDegree]
  ring

end Grid
