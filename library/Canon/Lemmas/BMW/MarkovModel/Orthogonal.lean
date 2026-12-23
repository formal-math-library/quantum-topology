import Canon.Lemmas.BMW.MarkovModel.OrthogonalSteps

/-!
# The walk graph of the orthogonal series

For `q = exp (π i / l)`, `r = q ^ (m - 1)` and `3 ≤ m < l`, the diagrams of `O(m)` in the alcove
form a walk graph.  With `v = q ^ (2 - m)`, a step that moves the entry `i` of the highest weight
has the eigenvalue `v exp (± π i L / l)` for the shifted row `L`, and a step in the middle row
has the eigenvalue `v exp (-π i / l)`.

## Main definitions

* `BMW.Orthogonal.walkGraph`: the walk graph.
* `BMW.Orthogonal.isPositive_walkGraph`: its positivity.
-/

open Filter Topology Finset

namespace BMW

namespace Orthogonal

open Residues DiagramRule

variable {m l : ℕ} {r q : ℂˣ}

/-- The scale `q ^ (2 - m)` of the eigenvalues. -/
noncomputable def scale (m l : ℕ) : ℂ :=
  phase (Real.pi / l) (2 - m)

/-- The phases are periodic in the argument with period `2 l`. -/
theorem phase_add_period (hl : l ≠ 0) (x : ℝ) :
    phase (Real.pi / l) (x + 2 * l) = phase (Real.pi / l) x := by
  have h : phase (Real.pi / (l : ℝ)) (2 * l) = 1 := by
    have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl
    rw [phase, show Real.pi / (l : ℝ) * (2 * l) = 2 * Real.pi by field_simp]
    push_cast
    exact Complex.exp_two_pi_mul_I
  rw [phase_add, h, mul_one]

section Steps

variable (hm : 3 ≤ m) (hl : m + 1 ≤ l)
variable (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I))
variable (hr : (r : ℂ) = (q : ℂ) ^ (m - 1))
variable (a : (rule m l hm hl).Vertex)

include hq in
/-- The eigenvalue of a step up. -/
theorem val_addBox {b : (rule m l hm hl).Vertex} {w : Fin m} (hb : b.1 = addBox a.1 w) :
    (rule m l hm hl).val r q a b = phase (Real.pi / l) (2 * ((a.1 w : ℝ) - (w : ℕ))) := by
  rw [val_of_up _ r q hb, zpow_eq_phase hq]
  push_cast
  rfl

include hq hr in
/-- The eigenvalue of a step down. -/
theorem val_removeBox {b : (rule m l hm hl).Vertex} {w : Fin m} (hpos : 0 < a.1 w)
    (hb : b.1 = removeBox a.1 w) :
    (rule m l hm hl).val r q a b =
      phase (Real.pi / l) (2 * ((w : ℕ) : ℝ) - 2 * (a.1 w : ℝ) + 4 - 2 * m) := by
  have hr2 : ((r : ℂ) ^ 2)⁻¹ = (q : ℂ) ^ (-(2 * ((m : ℤ) - 1))) := by
    rw [hr, ← pow_mul, zpow_neg, ← zpow_natCast]
    congr 2
    push_cast [Nat.cast_sub (show 1 ≤ m by omega)]
    ring
  rw [val_of_down _ r q (a := a) (b := b) (i := w) (by rw [hb, addBox_removeBox hpos]), hr2,
    ← zpow_add₀ q.ne_zero, zpow_eq_phase hq, hb, removeBox_same, Nat.cast_sub hpos]
  congr 1
  push_cast
  ring

/-- The value of the test function at a step, counted with the weight. -/
noncomputable def stepTerm (r q : ℂˣ) (ψ : ℂ → ℂ) (g : Fin m → ℕ) : ℂ :=
  open scoped Classical in
  if h : Allowed m l g then
    (weight l (weightRow g) : ℂ) * ψ ((rule m l hm hl).val r q a ⟨g, h⟩)
  else 0

open scoped Classical in
include hq hr in
/-- The steps that raise the entry `i`. -/
theorem plus_slot (ψ : ℂ → ℂ) (i : Fin (m / 2)) :
    (if Allowed m l (addBox a.1 (lo i)) ∧ Edge m l a.1 (addBox a.1 (lo i)) then
        stepTerm hm hl a r q ψ (addBox a.1 (lo i)) else 0) +
      (if 0 < a.1 (lo i).rev ∧ Allowed m l (removeBox a.1 (lo i).rev) ∧
          Edge m l (removeBox a.1 (lo i).rev) a.1 then
        stepTerm hm hl a r q ψ (removeBox a.1 (lo i).rev) else 0) =
      (weight l (weightRow a.1) : ℂ) *
        ((weylRatio (Real.pi / l) (rootFactor m l) (rows (weightRow a.1)) i
              (rows (weightRow a.1) i) : ℂ) * (if AtWall (weightRow a.1) i then 2 else 1) *
            ψ (scale m l * phase (Real.pi / l) (rows (weightRow a.1) i)) +
          (if m = 3 ∧ weightRow a.1 i + 1 = l then 1 else 0) *
            ψ (scale m l * phase (Real.pi / l) (-1))) := by
  have hf : Allowed m l a.1 := a.2
  have ha := inAlcove_of_allowed hf
  set μ := weightRow a.1 with hμ
  have hnode : ∀ (g : Fin m → ℕ) (hg : Allowed m l g),
      (g = addBox a.1 (lo i) ∧ a.1 (lo i).rev = 0 ∨
        g = removeBox a.1 (lo i).rev ∧ a.1 (lo i).rev = 1) →
      (rule m l hm hl).val r q a ⟨g, hg⟩ =
        scale m l * phase (Real.pi / l) (rows μ i) := by
    intro g hg hcase
    rw [scale, ← phase_add]
    rcases hcase with ⟨rfl, h0⟩ | ⟨rfl, h1⟩
    · rw [val_addBox hm hl hq a (b := ⟨_, hg⟩) rfl]
      congr 1
      rw [rows, hμ, weightRow, if_pos h0, val_lo]
      ring
    · rw [val_removeBox hm hl hq hr a (b := ⟨_, hg⟩) (by omega) rfl]
      congr 1
      have hi := i.2
      rw [rows, hμ, weightRow_eq_zero (by omega), h1, Fin.val_rev, val_lo,
        Nat.cast_sub (by omega)]
      push_cast
      ring
  by_cases hU : InAlcove m l (Function.update μ i (μ i + 1))
  · have htop : ¬(m = 3 ∧ μ i + 1 = l) := fun h => by
      have := hU.2.2 i
      rw [Function.update_self] at this
      omega
    rw [if_neg htop, zero_mul, add_zero, show (weight l μ : ℂ) *
        ((weylRatio (Real.pi / l) (rootFactor m l) (rows μ) i (rows μ i) : ℂ) *
          (if AtWall μ i then 2 else 1) * ψ (scale m l * phase (Real.pi / l) (rows μ i))) =
        (weight l (Function.update μ i (μ i + 1)) : ℂ) *
          ψ (scale m l * phase (Real.pi / l) (rows μ i)) by
      rw [weight_up hm hl ha i]
      split_ifs <;> push_cast <;> ring]
    rcases Nat.eq_zero_or_pos (a.1 (lo i).rev) with h0 | h0
    · have hP : Allowed m l (addBox a.1 (lo i)) := (up_lo_iff hf i).2 ⟨h0, hU⟩
      rw [if_pos ⟨hP, edge_of_weightRow_ne (i := i) (by
          rw [weightRow_up_lo h0, Function.update_self]; omega)⟩,
        if_neg (fun h => by omega), add_zero, stepTerm, dif_pos hP,
        hnode _ hP (Or.inl ⟨rfl, h0⟩), weightRow_up_lo h0]
    · have h1 : a.1 (lo i).rev = 1 := by have := rev_le_one hf i; omega
      have hP : Allowed m l (removeBox a.1 (lo i).rev) := ((down_rev_iff hf i).2 ⟨h1, hU⟩).2
      rw [if_neg (fun h => by have := ((up_lo_iff hf i).1 h.1).1; omega),
        if_pos ⟨h0, hP, edge_of_weightRow_ne (i := i) (by
          rw [weightRow_down_rev hf h1, Function.update_self]; omega)⟩,
        zero_add, stepTerm, dif_pos hP, hnode _ hP (Or.inr ⟨rfl, h1⟩), weightRow_down_rev hf h1]
  · rw [if_neg (fun h => hU ((up_lo_iff hf i).1 h.1).2),
      if_neg (fun h => hU ((down_rev_iff hf i).1 ⟨h.1, h.2.1⟩).2), add_zero,
      ratio_up_of_not hm hl ha i hU]
    split_ifs with htop hwall <;> push_cast
    · exact absurd hwall.1 (by rw [htop.1]; decide)
    · have hrow : rows μ i = -1 + 2 * (l : ℝ) := by
        have h1 : (μ i : ℝ) + 1 = l := by exact_mod_cast htop.2
        have h2 : (i : ℕ) = 0 := by have := i.2; omega
        rw [rows, h2, ← h1, htop.1]
        push_cast
        ring
      rw [hrow, phase_add_period (by omega)]
      ring
    · ring
    · ring

open scoped Classical in
include hq hr in
/-- The steps that lower the entry `i`. -/
theorem minus_slot (ψ : ℂ → ℂ) (i : Fin (m / 2)) :
    (if 0 < a.1 (lo i) ∧ Allowed m l (removeBox a.1 (lo i)) ∧
          Edge m l (removeBox a.1 (lo i)) a.1 then
        stepTerm hm hl a r q ψ (removeBox a.1 (lo i)) else 0) +
      (if Allowed m l (addBox a.1 (lo i).rev) ∧ Edge m l a.1 (addBox a.1 (lo i).rev) then
        stepTerm hm hl a r q ψ (addBox a.1 (lo i).rev) else 0) =
      (weight l (weightRow a.1) : ℂ) *
        ((weylRatio (Real.pi / l) (rootFactor m l) (rows (weightRow a.1)) i
              (-rows (weightRow a.1) i) : ℂ) *
            ψ (scale m l * phase (Real.pi / l) (-rows (weightRow a.1) i)) -
          (weylRatio (Real.pi / l) (rootFactor m l) (rows (weightRow a.1)) i
              (rows (weightRow a.1) i) : ℂ) * (if AtWall (weightRow a.1) i then 1 else 0) *
            ψ (scale m l * phase (Real.pi / l) (rows (weightRow a.1) i)) +
          (if Odd m ∧ (i : ℕ) + 1 = m / 2 ∧ weightRow a.1 i = 0 then 1 else 0) *
            ψ (scale m l * phase (Real.pi / l) (-1))) := by
  have hf : Allowed m l a.1 := a.2
  have ha := inAlcove_of_allowed hf
  set μ := weightRow a.1 with hμ
  by_cases hD : 0 < μ i ∧ InAlcove m l (Function.update μ i (μ i - 1))
  · obtain ⟨h0, he⟩ := eq_of_weightRow_ne_zero (f := a.1) (i := i) (by rw [← hμ]; omega)
    rw [← hμ] at he
    have hwall : ¬AtWall μ i := fun h => by have := h.2.2; omega
    rw [if_neg hwall, if_neg (fun h : Odd m ∧ (i : ℕ) + 1 = m / 2 ∧ μ i = 0 => by omega),
      mul_zero, zero_mul, sub_zero, zero_mul, add_zero, ← mul_assoc, ← Complex.ofReal_mul,
      ← weight_down hm hl ha hD.1, ← down_count hf hD.1 hD.2]
    have hA : ∀ hg : Allowed m l (removeBox a.1 (lo i)),
        stepTerm hm hl a r q ψ (removeBox a.1 (lo i)) =
          (weight l (Function.update μ i (μ i - 1)) : ℂ) *
            ψ (scale m l * phase (Real.pi / l) (-rows μ i)) := fun hg => by
      rw [stepTerm, dif_pos hg, (weightRow_down_lo hf (by omega) hg).2, ← hμ,
        val_removeBox hm hl hq hr a (b := ⟨_, hg⟩) (by omega) rfl, scale, ← phase_add]
      congr 3
      rw [rows, he, val_lo]
      ring
    have hB : ∀ hg : Allowed m l (addBox a.1 (lo i).rev),
        stepTerm hm hl a r q ψ (addBox a.1 (lo i).rev) =
          (weight l (Function.update μ i (μ i - 1)) : ℂ) *
            ψ (scale m l * phase (Real.pi / l) (-rows μ i)) := fun hg => by
      obtain ⟨h1, -, h2⟩ := weightRow_up_rev hg
      rw [stepTerm, dif_pos hg, h2, ← hμ, val_addBox hm hl hq a (b := ⟨_, hg⟩) rfl, scale,
        ← phase_add]
      congr 3
      have hi := i.2
      rw [rows, hμ, h1, h0, Fin.val_rev, val_lo, Nat.cast_sub (by omega)]
      push_cast
      ring
    have hEA : Allowed m l (removeBox a.1 (lo i)) → Edge m l (removeBox a.1 (lo i)) a.1 :=
      fun hg => edge_of_weightRow_ne (i := i) (by
        rw [(weightRow_down_lo hf (by omega) hg).2, Function.update_self, ← hμ]; omega)
    have hEB : Allowed m l (addBox a.1 (lo i).rev) → Edge m l a.1 (addBox a.1 (lo i).rev) :=
      fun hg => edge_of_weightRow_ne (i := i) (by
        rw [(weightRow_up_rev hg).2.2, Function.update_self, ← hμ]; omega)
    by_cases hP : Allowed m l (removeBox a.1 (lo i)) <;>
      by_cases hQ : Allowed m l (addBox a.1 (lo i).rev)
    · rw [if_pos ⟨by omega, hP, hEA hP⟩, if_pos ⟨hQ, hEB hQ⟩, hA hP, hB hQ,
        if_pos (show 0 < a.1 (lo i) ∧ _ from ⟨by omega, hP⟩), if_pos hQ]
      push_cast
      ring
    · rw [if_pos ⟨by omega, hP, hEA hP⟩, if_neg (fun h => hQ h.1), hA hP,
        if_pos (show 0 < a.1 (lo i) ∧ _ from ⟨by omega, hP⟩), if_neg hQ]
      push_cast
      ring
    · rw [if_neg (fun h => hP h.2.1), if_pos ⟨hQ, hEB hQ⟩, hB hQ, if_neg (fun h => hP h.2),
        if_pos hQ]
      push_cast
      ring
    · rw [if_neg (fun h => hP h.2.1), if_neg (fun h => hQ h.1), if_neg (fun h => hP h.2),
        if_neg hQ]
      push_cast
      ring
  · have hA : ¬(0 < a.1 (lo i) ∧ Allowed m l (removeBox a.1 (lo i))) := fun ⟨hp, hg⟩ => by
      obtain ⟨h1, h2⟩ := weightRow_down_lo hf hp hg
      exact hD ⟨h1, by rw [hμ, ← h2]; exact inAlcove_of_allowed hg⟩
    have hB : ¬Allowed m l (addBox a.1 (lo i).rev) := fun hg => by
      obtain ⟨h1, -, h2⟩ := weightRow_up_rev hg
      exact hD ⟨by rw [hμ, h1]; exact one_pos, by rw [hμ, ← h2]; exact inAlcove_of_allowed hg⟩
    rw [if_neg (fun h : 0 < a.1 (lo i) ∧ _ => hA ⟨h.1, h.2.1⟩),
      if_neg (fun h : Allowed m l (addBox a.1 (lo i).rev) ∧ _ => hB h.1),
      add_zero, ratio_down_of_not hm hl ha i hD]
    by_cases hlast : (i : ℕ) + 1 = m / 2 ∧ μ i = 0
    · rw [if_pos hlast]
      by_cases ho : Odd m
      · rw [if_pos ho, if_neg (fun h : AtWall μ i => Nat.not_even_iff_odd.2 ho h.1),
          if_pos ⟨ho, hlast⟩]
        have hrow : -rows μ i = -1 := by
          have hlast' := hlast.1
          obtain ⟨k, hk⟩ := ho
          have h2 : (m : ℝ) = 2 * ((i : ℕ) : ℝ) + 3 := by
            exact_mod_cast (show m = 2 * (i : ℕ) + 3 by omega)
          rw [rows, hlast.2, h2, Nat.cast_zero]
          ring
        rw [hrow]
        push_cast
        ring
      · rw [if_neg ho, if_pos (show AtWall μ i from ⟨Nat.not_odd_iff_even.1 ho, hlast⟩),
          if_neg (fun h => ho h.1)]
        have hrow : rows μ i = 0 := by
          have hlast' := hlast.1
          obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 ho
          have h2 : (m : ℝ) = 2 * ((i : ℕ) : ℝ) + 2 := by
            exact_mod_cast (show m = 2 * (i : ℕ) + 2 by omega)
          rw [rows, hlast.2, h2, Nat.cast_zero]
          ring
        rw [hrow, neg_zero]
        ring
    · rw [if_neg hlast, if_neg (fun h : AtWall μ i => hlast h.2), if_neg (fun h => hlast h.2)]
      push_cast
      ring

open scoped Classical in
include hq hr in
/-- The steps in the middle row. -/
theorem middle_slot (ψ : ℂ → ℂ) (j : Fin (m % 2)) {i : Fin (m / 2)}
    (hlast : (i : ℕ) + 1 = m / 2) :
    (if Allowed m l (addBox a.1 (mid j)) ∧ Edge m l a.1 (addBox a.1 (mid j)) then
        stepTerm hm hl a r q ψ (addBox a.1 (mid j)) else 0) +
      (if 0 < a.1 (mid j) ∧ Allowed m l (removeBox a.1 (mid j)) ∧
          Edge m l (removeBox a.1 (mid j)) a.1 then
        stepTerm hm hl a r q ψ (removeBox a.1 (mid j)) else 0) =
      (weight l (weightRow a.1) : ℂ) *
        ((if weightRow a.1 i = 0 ∨ (m = 3 ∧ weightRow a.1 i + 1 = l) then 0 else 1) *
          ψ (scale m l * phase (Real.pi / l) (-1))) := by
  have hf : Allowed m l a.1 := a.2
  obtain ⟨h1, h2⟩ := weightRow_mid (f := a.1) j
  have hj := j.2
  have hmid : (m : ℝ) = 2 * ((mid j : Fin m) : ℕ) + 1 := by
    exact_mod_cast (show m = 2 * (m / 2) + 1 by omega)
  rw [edge_of_weightRow_eq h1 i, edge_of_weightRow_eq h2.symm i, h2]
  by_cases htop : m = 3 ∧ weightRow a.1 i + 1 = l
  · rw [if_neg (fun h => h.2 htop), if_neg (fun h => h.2.2 htop), if_pos (Or.inr htop)]
    ring
  have hA : ∀ hg : Allowed m l (addBox a.1 (mid j)), a.1 (mid j) = 0 →
      stepTerm hm hl a r q ψ (addBox a.1 (mid j)) =
        (weight l (weightRow a.1) : ℂ) * ψ (scale m l * phase (Real.pi / l) (-1)) :=
    fun hg h0 => by
      rw [stepTerm, dif_pos hg, h1, val_addBox hm hl hq a (b := ⟨_, hg⟩) rfl, scale, ← phase_add]
      congr 3
      rw [h0, hmid]
      push_cast
      ring
  have hB : ∀ hg : Allowed m l (removeBox a.1 (mid j)), a.1 (mid j) = 1 →
      stepTerm hm hl a r q ψ (removeBox a.1 (mid j)) =
        (weight l (weightRow a.1) : ℂ) * ψ (scale m l * phase (Real.pi / l) (-1)) :=
    fun hg h0 => by
      rw [stepTerm, dif_pos hg, h2,
        val_removeBox hm hl hq hr a (b := ⟨_, hg⟩) (by omega) rfl, scale, ← phase_add]
      congr 3
      rw [h0, hmid]
      push_cast
      ring
  have hle : ∀ g, Allowed m l g → g (mid j) ≤ 1 := fun g hg => by
    by_contra hc
    have h3 := hg.2.1 (mid j) (by omega)
    rw [rev_mid] at h3
    omega
  have hcount := congrArg (fun x : ℝ => (x : ℂ)) (middle_count hf j hlast)
  simp only [htop, or_false, not_false_eq_true, and_true] at hcount ⊢
  by_cases hP : Allowed m l (addBox a.1 (mid j)) <;>
    by_cases hQ : 0 < a.1 (mid j) ∧ Allowed m l (removeBox a.1 (mid j))
  · have := hle _ hP
    rw [addBox_same] at this
    omega
  · have h0 : a.1 (mid j) = 0 := by have := hle _ hP; rw [addBox_same] at this; omega
    rw [if_pos hP, if_neg hQ] at hcount ⊢
    rw [hA hP h0]
    push_cast [apply_ite Complex.ofReal] at hcount
    linear_combination (weight l (weightRow a.1) : ℂ) *
      ψ (scale m l * phase (Real.pi / l) (-1)) * hcount
  · have h0 : a.1 (mid j) = 1 := by have := hle _ hf; omega
    rw [if_neg hP, if_pos hQ] at hcount ⊢
    rw [hB hQ.2 h0]
    push_cast [apply_ite Complex.ofReal] at hcount
    linear_combination (weight l (weightRow a.1) : ℂ) *
      ψ (scale m l * phase (Real.pi / l) (-1)) * hcount
  · rw [if_neg hP, if_neg hQ] at hcount ⊢
    push_cast [apply_ite Complex.ofReal] at hcount
    linear_combination (weight l (weightRow a.1) : ℂ) *
      ψ (scale m l * phase (Real.pi / l) (-1)) * hcount

include hq hr in
/-- A weighted sum over the neighbours as a sum over the entries of the weight. -/
theorem sum_weight (ψ : ℂ → ℂ) :
    ∑ b ∈ (rule m l hm hl).nbr a,
        (weight l (weightRow b.1) : ℂ) * ψ ((rule m l hm hl).val r q a b) =
      (weight l (weightRow a.1) : ℂ) *
        (∑ i, ((weylRatio (Real.pi / l) (rootFactor m l) (rows (weightRow a.1)) i
                (rows (weightRow a.1) i) : ℂ) *
              ψ (scale m l * phase (Real.pi / l) (rows (weightRow a.1) i)) +
            (weylRatio (Real.pi / l) (rootFactor m l) (rows (weightRow a.1)) i
                (-rows (weightRow a.1) i) : ℂ) *
              ψ (scale m l * phase (Real.pi / l) (-rows (weightRow a.1) i))) +
          ((m % 2 : ℕ) : ℂ) * ψ (scale m l * phase (Real.pi / l) (-1))) := by
  classical
  set μ := weightRow a.1 with hμ
  have hφ : ∀ b ∈ (rule m l hm hl).nbr a,
      (weight l (weightRow b.1) : ℂ) * ψ ((rule m l hm hl).val r q a b) =
        stepTerm hm hl a r q ψ b.1 := fun b _ => by
    rw [stepTerm, dif_pos (show Allowed m l b.1 from b.2)]
  rw [sum_congr rfl hφ, (rule m l hm hl).sum_nbr a (stepTerm hm hl a r q ψ), ← sum_add_distrib,
    sum_rows]
  let last : Fin (m / 2) := ⟨m / 2 - 1, by omega⟩
  have hlast : (last : ℕ) + 1 = m / 2 := show m / 2 - 1 + 1 = m / 2 by omega
  have hpair := fun i : Fin (m / 2) => congrArg₂ (· + ·) (plus_slot hm hl hq hr a ψ i)
    (minus_slot hm hl hq hr a ψ i)
  have hmid := fun j : Fin (m % 2) => middle_slot hm hl hq hr a ψ j hlast
  simp only [← hμ] at hpair hmid
  set s := ψ (scale m l * phase (Real.pi / l) (-1))
  set W := (weight l μ : ℂ)
  trans (∑ i : Fin (m / 2), (W * ((weylRatio (Real.pi / l) (rootFactor m l) (rows μ) i
              (rows μ i) : ℂ) * ψ (scale m l * phase (Real.pi / l) (rows μ i)) +
            (weylRatio (Real.pi / l) (rootFactor m l) (rows μ) i (-rows μ i) : ℂ) *
              ψ (scale m l * phase (Real.pi / l) (-rows μ i))) +
          W * s * ((if m = 3 ∧ μ i + 1 = l then 1 else 0) +
            (if Odd m ∧ (i : ℕ) + 1 = m / 2 ∧ μ i = 0 then 1 else 0))) +
      ∑ _j : Fin (m % 2), W * ((if μ last = 0 ∨ (m = 3 ∧ μ last + 1 = l) then 0 else 1) * s))
  · refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun j _ => hmid j)
    refine ((congrArg₂ (· + ·) rfl (add_comm _ _)).trans (add_add_add_comm _ _ _ _)).trans
      ((hpair i).trans ?_)
    split_ifs <;> ring
  rw [sum_add_distrib, ← mul_sum, add_assoc, mul_add W]
  congr 1
  rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.mod_two_eq_zero_or_one m with he | ho
  · rw [he, sum_eq_zero fun i _ => ?_]
    · ring
    · rw [if_neg (fun h => by omega),
        if_neg (fun h => by obtain ⟨⟨k, hk⟩, -⟩ := h; omega), add_zero]
  · rw [ho, sum_eq_single_of_mem last (mem_univ _) fun i _ hi => ?_]
    · have hodd : Odd m := Nat.odd_iff.2 ho
      by_cases hz : μ last = 0
      · rw [if_neg (fun h => by omega), if_pos ⟨hodd, hlast, hz⟩, if_pos (Or.inl hz)]
        push_cast
        ring
      · rw [if_neg (show ¬(Odd m ∧ (last : ℕ) + 1 = m / 2 ∧ μ last = 0) from fun h => hz h.2.2)]
        by_cases htop : m = 3 ∧ μ last + 1 = l
        · rw [if_pos htop, if_pos (Or.inr htop)]
          push_cast
          ring
        · rw [if_neg htop, if_neg (fun h => h.elim hz htop)]
          push_cast
          ring
    · have hne : (i : ℕ) + 1 ≠ m / 2 := fun h => hi (Fin.ext (show (i : ℕ) = m / 2 - 1 by omega))
      rw [if_neg (fun h => by have := i.2; omega), if_neg (fun h => hne h.2.1), add_zero]

end Steps

/-- The residue sum at a highest weight: the ratios in both directions of every entry and the
middle row. -/
noncomputable def ratioSum (l : ℕ) (μ : Fin (m / 2) → ℕ) : ℝ :=
  ∑ i, (weylRatio (Real.pi / l) (rootFactor m l) (rows μ) i (rows μ i) +
    weylRatio (Real.pi / l) (rootFactor m l) (rows μ) i (-rows μ i)) + (m % 2 : ℕ)

/-- The root factor is continuous. -/
theorem continuous_rootFactor (m l : ℕ) : Continuous (rootFactor m l) := by
  unfold rootFactor
  split_ifs <;> fun_prop

/-- The constants of the partial fraction decomposition at `r = q ^ (m - 1)`. -/
theorem constants (hm : 3 ≤ m) (hp1 : (1 : ℂ) - ((q : ℂ) ^ 2)⁻¹ ≠ 0)
    (hr : (r : ℂ) = (q : ℂ) ^ (m - 1)) :
    (r : ℂ) / ((q : ℂ) - (q : ℂ)⁻¹) * ((if Odd m then (q : ℂ)⁻¹ else 1) *
        (1 - ((q : ℂ) ^ 2)⁻¹) * ((q : ℂ) ^ 2)⁻¹ ^ (m / 2 - 1)) = 1 ∧
    (r : ℂ) / ((q : ℂ) - (q : ℂ)⁻¹) *
        (-(if Odd m then -((q : ℂ) ^ 2)⁻¹ else -1) / ((q : ℂ) ^ 2)⁻¹ *
          ((q : ℂ) ^ 2)⁻¹ ^ (2 * (m / 2))) = (r : ℂ)⁻¹ / ((q : ℂ) - (q : ℂ)⁻¹) ∧
    (r : ℂ) / ((q : ℂ) - (q : ℂ)⁻¹) *
        ((((q : ℂ) ^ 2)⁻¹ + (if Odd m then 1 - ((q : ℂ) ^ 2)⁻¹ else 0) * (q : ℂ)⁻¹ +
            (if Odd m then -((q : ℂ) ^ 2)⁻¹ else -1)) / (2 * ((q : ℂ) ^ 2)⁻¹) *
          ((q : ℂ) ^ 2)⁻¹ ^ (m / 2)) = ((m % 2 : ℕ) : ℂ) - 1 / 2 ∧
    (r : ℂ) / ((q : ℂ) - (q : ℂ)⁻¹) *
        ((((q : ℂ) ^ 2)⁻¹ - (if Odd m then 1 - ((q : ℂ) ^ 2)⁻¹ else 0) * (q : ℂ)⁻¹ +
            (if Odd m then -((q : ℂ) ^ 2)⁻¹ else -1)) / (2 * ((q : ℂ) ^ 2)⁻¹) *
          ((q : ℂ) ^ 2)⁻¹ ^ (m / 2)) = -1 / 2 := by
  have hq0 := q.ne_zero
  have hz : (q : ℂ) - (q : ℂ)⁻¹ = (q : ℂ) * (1 - ((q : ℂ) ^ 2)⁻¹) := by field_simp
  obtain ⟨i, hi⟩ : ∃ i, m / 2 = i + 1 := ⟨m / 2 - 1, by omega⟩
  have hA : (q : ℂ) ^ (2 * i) ≠ 0 := pow_ne_zero _ hq0
  have hB : ((q : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ hq0
  have e1 : ((q : ℂ) ^ 2)⁻¹ ^ i = ((q : ℂ) ^ (2 * i))⁻¹ := by rw [inv_pow, ← pow_mul]
  rw [hi, Nat.add_sub_cancel, pow_succ ((q : ℂ) ^ 2)⁻¹ i, show 2 * (i + 1) = i + i + 2 by ring,
    pow_add, pow_add, e1, hz]
  by_cases ho : Odd m
  · obtain ⟨k, hk⟩ := ho
    rw [show m % 2 = 1 by omega, hr, show m - 1 = 2 * i + 2 by omega, pow_add]
    simp only [if_pos (show Odd m from ⟨k, hk⟩)]
    generalize (q : ℂ) ^ (2 * i) = A at hA ⊢
    generalize hP : (1 : ℂ) - ((q : ℂ) ^ 2)⁻¹ = P at hp1 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> field_simp <;> ring
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 ho
    rw [show m % 2 = 0 by omega, hr, show m - 1 = 2 * i + 1 by omega, pow_succ (q : ℂ) (2 * i)]
    simp only [if_neg ho]
    generalize (q : ℂ) ^ (2 * i) = A at hA ⊢
    have hP : ((q : ℂ) ^ 2)⁻¹ + -1 = -(1 - ((q : ℂ) ^ 2)⁻¹) := by ring
    simp only [zero_mul, add_zero, sub_zero, hP]
    generalize (1 : ℂ) - ((q : ℂ) ^ 2)⁻¹ = P at hp1 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> field_simp
    norm_num

/-- `q ^ (-2)` is not one. -/
theorem one_sub_inv_sq_ne_zero (hl : 2 ≤ l)
    (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I)) :
    (1 : ℂ) - ((q : ℂ) ^ 2)⁻¹ ≠ 0 := by
  rw [← phase_neg_two hq, ← phase_zero (Real.pi / (l : ℝ)), sub_ne_zero]
  intro e
  have h := sin_eq_zero_of_phase_eq e
  have h2l : (2 : ℝ) ≤ l := by exact_mod_cast hl
  rw [show Real.pi / (l : ℝ) * (0 - -2) / 2 = Real.pi / l by ring] at h
  refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne' h
  rw [div_lt_iff₀ (by positivity)]
  exact lt_mul_of_one_lt_right Real.pi_pos (by linarith)

/-- `exp (-π i / l)` is `q⁻¹`. -/
theorem phase_neg_one (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I)) :
    phase (Real.pi / l) (-1) = (q : ℂ)⁻¹ := by
  rw [← zpow_neg_one, zpow_eq_phase hq]
  norm_num

/-- The ratios at every highest weight sum to the loop value. -/
theorem ratioSum_eq (hm : 3 ≤ m) (hl : m + 1 ≤ l)
    (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I))
    (hr : (r : ℂ) = (q : ℂ) ^ (m - 1)) {μ : Fin (m / 2) → ℕ} (hμ : InAlcove m l μ) :
    BWMAlgebra.loopValue (r : ℂ) q = (ratioSum l μ : ℂ) := by
  obtain ⟨h1, h2, h3, h4⟩ := constants hm (one_sub_inv_sq_ne_zero (by omega) hq) hr
  have hθ : Real.pi / (l : ℝ) ≠ 0 :=
    div_ne_zero Real.pi_ne_zero (by exact_mod_cast (by omega : l ≠ 0))
  have h := sum_weylRatio hθ (continuous_rootFactor m l) (fun i j h => cos_ne hm hl hμ h)
    (fun x hx _ => root_identity m l x hx) (rootFactor_ne hm hl hμ)
  simp only [phase_neg_two hq, phase_neg_one hq] at h
  have hS : (ratioSum l μ : ℂ) = ∑ i,
      ((weylRatio (Real.pi / l) (rootFactor m l) (rows μ) i (rows μ i) : ℂ) +
        (weylRatio (Real.pi / l) (rootFactor m l) (rows μ) i (-rows μ i) : ℂ)) +
          ((m % 2 : ℕ) : ℂ) := by
    rw [ratioSum, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_natCast]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => Complex.ofReal_add _ _) rfl
  rw [hS, BWMAlgebra.loopValue, sub_div, ← h2]
  linear_combination (-(r : ℂ) / ((q : ℂ) - (q : ℂ)⁻¹)) * h +
    (∑ i, ((weylRatio (Real.pi / l) (rootFactor m l) (rows μ) i (rows μ i) : ℂ) +
        (weylRatio (Real.pi / l) (rootFactor m l) (rows μ) i (-rows μ i) : ℂ))) * h1 + h3 + h4

variable (hm : 3 ≤ m) (hl : m + 1 ≤ l)
variable (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I))
variable (hr : (r : ℂ) = (q : ℂ) ^ (m - 1))

include hq hr in
/-- The loop value is positive and the weights are an eigenvector for it. -/
theorem loopValue_facts (a : (rule m l hm hl).Vertex) :
    ∑ b ∈ (rule m l hm hl).nbr a, weight l (weightRow b.1) =
        ‖BWMAlgebra.loopValue (r : ℂ) q‖ * weight l (weightRow a.1) ∧
      BWMAlgebra.loopValue (r : ℂ) q = (‖BWMAlgebra.loopValue (r : ℂ) q‖ : ℂ) ∧
      0 < ‖BWMAlgebra.loopValue (r : ℂ) q‖ := by
  have hμ := inAlcove_of_allowed (show Allowed m l a.1 from a.2)
  have hT := ratioSum_eq hm hl hq hr hμ
  have hs : ∑ b ∈ (rule m l hm hl).nbr a, weight l (weightRow b.1) =
      weight l (weightRow a.1) * ratioSum l (weightRow a.1) := by
    have h1 := sum_weight hm hl hq hr a fun _ => 1
    simp only [mul_one] at h1
    rw [ratioSum]
    exact_mod_cast h1
  have hne : ((rule m l hm hl).nbr a).Nonempty := by
    rcases eq_or_ne a.1 0 with h0 | h0
    · let o : Fin (m / 2) := ⟨0, by omega⟩
      have hw : weightRow a.1 = 0 := funext fun u => by simp [h0, weightRow]
      have hU : InAlcove m l (Function.update (weightRow a.1) o (weightRow a.1 o + 1)) := by
        rw [hw, Pi.zero_apply, zero_add]
        refine ⟨fun u v huv => ?_, fun u v huv => ?_, fun u => ?_⟩ <;>
          simp only [Function.update_apply, Pi.zero_apply]
        · split_ifs with hv hu <;> first | rfl | exact Nat.zero_le _ | skip
          rw [hv] at huv
          exact absurd (Fin.ext (Nat.eq_zero_of_le_zero (show (u : ℕ) ≤ 0 from huv))) hu
        · split_ifs with hu hv <;> first | exact absurd (hu.trans hv.symm) huv | omega
        · split_ifs <;> omega
      have hP : Allowed m l (addBox a.1 (lo o)) :=
        (up_lo_iff a.2 o).2 ⟨by simp [h0], hU⟩
      exact ⟨⟨_, hP⟩, (rule m l hm hl).mem_nbr.2 (Or.inl ⟨_, rfl, edge_of_weightRow_ne (i := o)
        (by rw [weightRow_up_lo (by simp [h0]), Function.update_self]; omega)⟩)⟩
    · obtain ⟨f, i, hf, hg, hE⟩ := (rule m l hm hl).exists_lower a.2 h0
      exact ⟨⟨f, hf⟩, (rule m l hm hl).mem_nbr.2 (Or.inr ⟨i, hg, hE⟩)⟩
  have hTpos : 0 < ratioSum l (weightRow a.1) :=
    (mul_pos_iff_of_pos_left (weight_pos hm hl hμ)).1
      (hs ▸ sum_pos (fun b _ => weight_pos hm hl (inAlcove_of_allowed b.2)) hne)
  have hn : ‖BWMAlgebra.loopValue (r : ℂ) q‖ = ratioSum l (weightRow a.1) := by
    rw [hT, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTpos]
  exact ⟨by rw [hn, hs, mul_comm], by rw [hn]; exact hT, hn ▸ hTpos⟩

include hm hq hr in
/-- The scale satisfies `r² v² = q²`. -/
theorem scale_sq : (r : ℂ) ^ 2 * scale m l ^ 2 = (q : ℂ) ^ 2 := by
  have e : ∀ (c : ℕ), (q : ℂ) ^ c = phase (Real.pi / l) c := fun c => by
    rw [← zpow_natCast, zpow_eq_phase hq]
    norm_num
  rw [hr, ← mul_pow, scale, e (m - 1), ← phase_add, ← pow_one (q : ℂ), e 1]
  congr 2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

include hq hr in
/-- The generating function at a diagram plus the shift is a fixed function times the product of
the row factors. -/
theorem gen_eq (a : (rule m l hm hl).Vertex) :
    ∀ᶠ u : ℂ in cofinite,
      BWMAlgebra.loopValue (r : ℂ) q /
            (‖BWMAlgebra.loopValue (r : ℂ) q‖ * weight l (weightRow a.1)) *
          (∑ c ∈ (rule m l hm hl).nbr a,
            (weight l (weightRow c.1) : ℂ) / (u - (rule m l hm hl).val r q a c)) +
          murphyShift r q u =
        (r : ℂ) / ((q : ℂ) - (q : ℂ)⁻¹) *
          (((u / scale m l) ^ 2 + (if Odd m then 1 - ((q : ℂ) ^ 2)⁻¹ else 0) * (u / scale m l) +
              (if Odd m then -((q : ℂ) ^ 2)⁻¹ else -1)) /
            ((u / scale m l) * ((u / scale m l) ^ 2 - ((q : ℂ) ^ 2)⁻¹))) / scale m l *
          rowsProd (Real.pi / l) (rows (weightRow a.1)) (u / scale m l) := by
  classical
  obtain ⟨-, hxeq, hxpos⟩ := loopValue_facts hm hl hq hr a
  have hμ := inAlcove_of_allowed (show Allowed m l a.1 from a.2)
  obtain ⟨hCk, hC0, hC1, hC2⟩ := constants hm (one_sub_inv_sq_ne_zero (by omega) hq) hr
  have hθ : Real.pi / (l : ℝ) ≠ 0 :=
    div_ne_zero Real.pi_ne_zero (by exact_mod_cast (by omega : l ≠ 0))
  have hrv := scale_sq hm hq hr
  have hv0 : scale m l ≠ 0 := phase_ne_zero _ _
  set μ := weightRow a.1
  set v := scale m l with hvdef
  filter_upwards [eventually_div_ne v hv0
    (univ.image (node (Real.pi / (l : ℝ)) (rows μ)))] with u hu
  obtain ⟨y, rfl⟩ : ∃ y, u = v * y := ⟨u / v, (mul_div_cancel₀ u hv0).symm⟩
  rw [mul_div_cancel_left₀ y hv0] at hu ⊢
  have hy : ∀ c, y ≠ node (Real.pi / (l : ℝ)) (rows μ) c :=
    fun c => hu _ (mem_image_of_mem _ (mem_univ c))
  have hpf := partial_fraction hθ (continuous_rootFactor m l) (fun i j h => cos_ne hm hl hμ h)
    (fun x hx _ => root_identity m l x hx) (rootFactor_ne hm hl hμ) hy
  simp only [phase_neg_two hq, phase_neg_one hq] at hpf
  have hy1 : y ≠ (q : ℂ)⁻¹ := by rw [← phase_neg_one hq]; exact hy (Sum.inr 1)
  have hy2 : y ≠ -(q : ℂ)⁻¹ := by rw [← phase_neg_one hq]; exact hy (Sum.inr 2)
  have hh := half_add_half (inv_pow (q : ℂ) 2) hy1 hy2
  have hw' : (weight l μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos hm hl hμ).ne'
  have hn : (‖BWMAlgebra.loopValue (r : ℂ) q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hxpos.ne'
  have hsum := sum_weight hm hl hq hr a fun w => (v * y - w)⁻¹
  simp only [← div_eq_mul_inv, ← hvdef, phase_neg_one hq] at hsum
  generalize hSdef : (∑ i, ((weylRatio (Real.pi / l) (rootFactor m l) (rows μ) i (rows μ i) : ℂ) /
          (y - phase (Real.pi / l) (rows μ i)) +
        (weylRatio (Real.pi / l) (rootFactor m l) (rows μ) i (-rows μ i) : ℂ) /
          (y - phase (Real.pi / l) (-rows μ i)))) = S at hpf
  have hterm : v * (BWMAlgebra.loopValue (r : ℂ) q /
        ((‖BWMAlgebra.loopValue (r : ℂ) q‖ : ℂ) * (weight l μ : ℂ)) *
      ∑ c ∈ (rule m l hm hl).nbr a,
        (weight l (weightRow c.1) : ℂ) / (v * y - (rule m l hm hl).val r q a c)) =
      S + ((m % 2 : ℕ) : ℂ) / (y - (q : ℂ)⁻¹) := by
    rw [hsum, ← hSdef]
    nth_rewrite 1 [hxeq]
    simp only [← mul_sub, mul_add, mul_sum, show weightRow a.1 = μ from rfl]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      field_simp
    · field_simp
  apply mul_left_cancel₀ hv0
  rw [mul_add, hterm, murphyShift_mul r q hrv y]
  rw [show v * ((r : ℂ) / ((q : ℂ) - (q : ℂ)⁻¹) *
      ((y ^ 2 + (if Odd m then 1 - ((q : ℂ) ^ 2)⁻¹ else 0) * y +
          (if Odd m then -((q : ℂ) ^ 2)⁻¹ else -1)) / (y * (y ^ 2 - ((q : ℂ) ^ 2)⁻¹))) / v *
        rowsProd (Real.pi / l) (rows μ) y) =
      (r : ℂ) / ((q : ℂ) - (q : ℂ)⁻¹) *
        ((y ^ 2 + (if Odd m then 1 - ((q : ℂ) ^ 2)⁻¹ else 0) * y +
            (if Odd m then -((q : ℂ) ^ 2)⁻¹ else -1)) / (y * (y ^ 2 - ((q : ℂ) ^ 2)⁻¹)) *
          rowsProd (Real.pi / l) (rows μ) y) by field_simp, hpf, div_mul_eq_div_div (r : ℂ)⁻¹,
    ← hC0]
  linear_combination -hh + (-S) * hCk - (1 / (y - (q : ℂ)⁻¹)) * hC1 -
    (1 / (y + (q : ℂ)⁻¹)) * hC2

include hq hr in
/-- A step moves one entry of the weight by one, or none. -/
theorem step_cases {a b : (rule m l hm hl).Vertex} (hab : b ∈ (rule m l hm hl).nbr a) :
    (weightRow b.1 = weightRow a.1 ∧
      (rule m l hm hl).val r q a b = scale m l * phase (Real.pi / l) (-1)) ∨
    ∃ (i : Fin (m / 2)) (x z : ℝ),
      rows (weightRow b.1) = Function.update (rows (weightRow a.1)) i z ∧
        (x = rows (weightRow a.1) i ∧ z = x + 2 ∨ x = -rows (weightRow a.1) i ∧ z = -(x + 2)) ∧
        (rule m l hm hl).val r q a b = scale m l * phase (Real.pi / l) x := by
  have hf : Allowed m l a.1 := a.2
  have hb : Allowed m l b.1 := b.2
  have hscale : ∀ x y : ℝ, y = 2 - m + x →
      phase (Real.pi / l) y = scale m l * phase (Real.pi / l) x := fun x y h => by
    rw [h, phase_add, scale]
  rcases (rule m l hm hl).mem_nbr.1 hab with ⟨w, hw, -⟩ | ⟨w, hw, -⟩
  · rcases row_cases w with ⟨i, rfl | rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨h0, -⟩ := (up_lo_iff hf i).1 (hw ▸ hb)
      refine Or.inr ⟨i, _, _, ?_, Or.inl ⟨rfl, rfl⟩, ?_⟩
      · rw [hw, weightRow_up_lo h0, rows_update]
        congr 1
        push_cast
        ring
      · rw [val_addBox hm hl hq a hw]
        refine hscale _ _ ?_
        rw [rows, weightRow, if_pos h0, val_lo]
        ring
    · obtain ⟨h1, h0, hwt⟩ := weightRow_up_rev (f := a.1) (i := i) (hw ▸ hb)
      refine Or.inr ⟨i, _, _, ?_, Or.inr ⟨rfl, rfl⟩, ?_⟩
      · rw [hw, hwt, rows_update, h1]
        congr 1
        push_cast
        ring
      · rw [val_addBox hm hl hq a hw]
        refine hscale _ _ ?_
        have := i.2
        rw [rows, h1, h0, Fin.val_rev, val_lo, Nat.cast_sub (by omega)]
        push_cast
        ring
    · refine Or.inl ⟨by rw [hw, (weightRow_mid j).1], ?_⟩
      rw [val_addBox hm hl hq a hw]
      refine hscale _ _ ?_
      have hj := j.2
      have h1 : a.1 (mid j) + 1 ≤ 1 := by
        by_contra hc
        have h2 := hb.2.1 (mid j) (by rw [hw, addBox_same]; omega)
        rw [rev_mid, hw, addBox_same] at h2
        omega
      have hmid : (m : ℝ) = 2 * ((mid j : Fin m) : ℕ) + 1 := by
        exact_mod_cast (show m = 2 * (m / 2) + 1 by omega)
      rw [show a.1 (mid j) = 0 by omega, hmid]
      push_cast
      ring
  · have hpos : 0 < a.1 w := by rw [hw, addBox_same]; omega
    have hbw : b.1 = removeBox a.1 w := by rw [hw, removeBox_addBox]
    rcases row_cases w with ⟨i, rfl | rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨h0, hwt⟩ := weightRow_down_lo hf hpos (hbw ▸ hb)
      obtain ⟨h1, he⟩ := eq_of_weightRow_ne_zero h0.ne'
      refine Or.inr ⟨i, _, _, ?_, Or.inr ⟨rfl, rfl⟩, ?_⟩
      · rw [hbw, hwt, rows_update, Nat.cast_sub h0]
        congr 1
        push_cast
        ring
      · rw [val_removeBox hm hl hq hr a hpos hbw]
        refine hscale _ _ ?_
        rw [rows, he, val_lo]
        ring
    · have h1 : a.1 (lo i).rev = 1 := le_antisymm (rev_le_one hf i) hpos
      refine Or.inr ⟨i, _, _, ?_, Or.inl ⟨rfl, rfl⟩, ?_⟩
      · rw [hbw, weightRow_down_rev hf h1, rows_update]
        congr 1
        push_cast
        ring
      · rw [val_removeBox hm hl hq hr a hpos hbw]
        refine hscale _ _ ?_
        have := i.2
        rw [rows, weightRow_eq_zero (by omega), h1, Fin.val_rev, val_lo,
          Nat.cast_sub (by omega)]
        push_cast
        ring
    · refine Or.inl ⟨by rw [hbw, (weightRow_mid j).2], ?_⟩
      rw [val_removeBox hm hl hq hr a hpos hbw]
      refine hscale _ _ ?_
      have hj := j.2
      have h1 : a.1 (mid j) = 1 := by
        by_contra hc
        have h2 := hf.2.1 (mid j) (by omega)
        rw [rev_mid] at h2
        omega
      have hmid : (m : ℝ) = 2 * ((mid j : Fin m) : ℕ) + 1 := by
        exact_mod_cast (show m = 2 * (m / 2) + 1 by omega)
      rw [h1, hmid]
      push_cast
      ring

include hm hq hr in
/-- The factor of the recursion at a step that keeps the weight is one. -/
theorem murphyFactor_middle :
    ∀ᶠ u : ℂ in cofinite,
      murphyFactor r q (scale m l * phase (Real.pi / l) (-1)) u = 1 := by
  have hv0 : scale m l ≠ 0 := phase_ne_zero _ _
  set y := scale m l * phase (Real.pi / (l : ℝ)) (-1) with hydef
  have hy0 : y ≠ 0 := mul_ne_zero hv0 (phase_ne_zero _ _)
  have hinv : ((r : ℂ) ^ 2 * y)⁻¹ = y := by
    refine inv_eq_of_mul_eq_one_left ?_
    have h := scale_sq hm hq hr (l := l)
    rw [hydef, phase_neg_one hq]
    have := q.ne_zero
    field_simp
    linear_combination h
  filter_upwards [eventually_div_ne y hy0 {1, (q : ℂ) ^ 2, ((q : ℂ) ^ 2)⁻¹}] with u hu
  have h1 : u - y ≠ 0 := fun e => hu 1 (by simp) (by rw [sub_eq_zero.1 e, div_self hy0])
  have h2 : u - (q : ℂ) ^ 2 * y ≠ 0 := fun e =>
    hu ((q : ℂ) ^ 2) (by simp) (by rw [sub_eq_zero.1 e, mul_div_cancel_right₀ _ hy0])
  have h3 : u - ((q : ℂ) ^ 2)⁻¹ * y ≠ 0 := fun e =>
    hu (((q : ℂ) ^ 2)⁻¹) (by simp) (by rw [sub_eq_zero.1 e, mul_div_cancel_right₀ _ hy0])
  rw [murphyFactor, hinv]
  exact div_self (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) h2) h3)

/-- **The walk graph of the orthogonal series.** -/
noncomputable def walkGraph : WalkGraph r q :=
  (rule m l hm hl).walkGraph (r := r) (q := q) (by omega) hq
    (by rw [hr, norm_pow, hq, Complex.norm_exp_ofReal_mul_I, one_pow])
    (norm_pos_iff.1 (loopValue_facts hm hl hq hr ⟨0, (rule m l hm hl).P_zero⟩).2.2)
    (fun a => weight l (weightRow a.1))
    (fun a => weight_pos hm hl (inAlcove_of_allowed a.2))
    (by
      rw [show weightRow (0 : Fin m → ℕ) = 0 from funext fun u => by simp [weightRow]]
      exact weight_zero hm hl)
    (fun a => (loopValue_facts hm hl hq hr a).1)
    (fun {a b} hab => (rule m l hm hl).recursion_of_rowsProd (scale_sq hm hq hr)
      (phase_neg_two hq) (fun a => weight l (weightRow a.1)) (fun a => rows (weightRow a.1)) _
      (gen_eq hm hl hq hr)
      (fun {a b} h => (step_cases hm hl hq hr h).imp
        (fun h' => ⟨congrArg rows h'.1, by rw [h'.2]; exact murphyFactor_middle hm hq hr⟩) id)
      hab)

/-- The walk graph of the orthogonal series is positive. -/
theorem isPositive_walkGraph : (walkGraph hm hl hq hr).IsPositive := by
  unfold walkGraph
  generalize_proofs
  apply DiagramRule.isPositive_walkGraph; assumption

end Orthogonal

end BMW
