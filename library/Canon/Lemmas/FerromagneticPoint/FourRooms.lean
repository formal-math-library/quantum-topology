/-
A ring of four rooms.
-/
import Canon.Lemmas.FerromagneticPoint.Gates
import Canon.Lemmas.FerromagneticPoint.Rooms
import Canon.Lemmas.FerromagneticPoint.Series

/-!
# A ring of four rooms

Four rooms form a ring.  They are separated by told spins, and each of them has a gate to the next
one.  The two sides of a gate follow opposite paths.  A room lets a wall pass from gate to gate if
its likelihood ratio is what the two gates say, up to a constant; every room does so for one of the
two parities of its gates.  If the four parities add up to zero, then a wall runs through all rooms
with a probability that is hardly smaller than that of the four gates.

## Main result

* `ComparisonTheorems.RandomBond.le_sum_noise_ring`: a wall around the ring.
-/

open Finset Real
open scoped Classical Function

namespace ComparisonTheorems.RandomBond

variable {V E : Type*} [Fintype E] [DecidableEq E] {p : E → ℝ}

/-- The sign that belongs to a type. -/
def typeSign (a : ZMod 2) : ℝ :=
  if a = 0 then 1 else -1

/-- Opposite types. -/
theorem typeSign_add_one (a : ZMod 2) : typeSign (a + 1) = -typeSign a := by
  have h : ∀ a : ZMod 2, a + 1 = 0 ↔ a ≠ 0 := by decide
  unfold typeSign
  by_cases ha : a = 0 <;> simp [ha, h]

/-- **A wall around the ring.**  The class `g` turns the part `U i` of the told spins at the room
`i`, and at most `N` of the bonds between told spins. -/
theorem le_sum_noise_ring [Fintype V] [DecidableEq V] {ends : E → V × V} {K : Set V}
    {U : Fin 4 → Set V} {S : Fin 4 → Set E} {g : E → ZMod 2} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (hS : Pairwise (Disjoint on S))
    (hSK : ∀ i j, i ≠ j → touched ends (S i) ∩ touched ends (S j) ⊆ K)
    (hg : ∀ i, ∀ e ∈ S i, g e = border ends (U i) e) (hK : (⋃ i, S i)ᶜ ⊆ inside ends K) {k : ℝ}
    {N : ℕ} (hk : 0 < k) (hk₁ : k ≤ 1) (hpk : ∀ e ∉ ⋃ i, S i, k ≤ p e ∧ p e ≤ 1 / 2)
    (hN : #{e | e ∉ ⋃ i, S i ∧ g e ≠ 0} ≤ N) {near near' : Fin 4 → ZMod 2 → Set (E → ZMod 2)}
    (hnear : ∀ i a, DependsOn (· ∈ near i a) (S i))
    (hnear' : ∀ i a, DependsOn (· ∈ near' i a) (S i))
    {s : Fin 4 → ZMod 2} (hs : ∑ i, s i = 0) {c C ψ : ℝ} (hc : 0 ≤ c) {n : ZMod 2 → ℝ}
    (hn : ∀ a, 0 ≤ n a) (h : ∀ i a b, a + b = s i → c * (n a * n b) ≤ ∑ t with (t ∈ near i a ∧
      t ∈ near' i b) ∧ |log (toldRatio ends (seen p (S i)) K (U i) t) -
        (typeSign a + typeSign b) * ψ| ≤ C, noise p t) :
    c ^ 4 * (n 0 * n 1) ^ 4 ≤ ∑ t with (∃ a : Fin 4 → ZMod 2, ∀ i, t ∈ near i (a i) ∧
      t ∈ near' i (a (i + 1) + 1)) ∧
        exp (-4 * C) * k ^ N * toldWeight ends p K t ≤ toldWeight ends p K (t + g), noise p t := by
  -- the types of the gates
  obtain ⟨a, ha⟩ : ∃ a : Fin 4 → ZMod 2, ∀ i, a i + (a (i + 1) + 1) = s i := by
    have key : ∀ s : Fin 4 → ZMod 2, ∑ i, s i = 0 → ∀ i, (![0, s 0 + 1, s 0 + s 1,
        s 0 + s 1 + s 2 + 1] : Fin 4 → ZMod 2) i + ((![0, s 0 + 1, s 0 + s 1,
          s 0 + s 1 + s 2 + 1] : Fin 4 → ZMod 2) (i + 1) + 1) = s i := by decide
    exact ⟨_, key s hs⟩
  set A : Fin 4 → Set (E → ZMod 2) := fun i => {t | (t ∈ near i (a i) ∧
    t ∈ near' i (a (i + 1) + 1)) ∧ |log (toldRatio ends (seen p (S i)) K (U i) t) -
      (typeSign (a i) + typeSign (a (i + 1) + 1)) * ψ| ≤ C} with hA
  have h₁ : ∀ i, DependsOn (fun t => if t ∈ A i then (1 : ℝ) else 0) (S i) := fun i t t' ht => by
    simp only [hA, Set.mem_ofPred_eq, hnear i _ ht, hnear' i _ ht,
      dependsOn_toldRatio (S i) K (U i) ht]
  have h₂ : ∀ i, c * (n (a i) * n (a (i + 1) + 1)) ≤
      noiseMean p fun t => if t ∈ A i then 1 else 0 := fun i => by
    refine (h i _ _ (ha i)).trans_eq ?_
    rw [sum_filter]
    simp only [noiseMean, hA, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
  have h₃ : c ^ 4 * (n 0 * n 1) ^ 4 = ∏ i, c * (n (a i) * n (a (i + 1) + 1)) := by
    have h₀ : ∀ b : ZMod 2, n b * n (b + 1) = n 0 * n 1 := fun b => by
      rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b with rfl | rfl
      · rw [zero_add]
      · exact mul_comm _ _
    have h₁ := h₀ (a 0)
    have h₂ := h₀ (a 1)
    have h₃ := h₀ (a 2)
    have h₄ := h₀ (a 3)
    rw [Fin.prod_univ_four]
    change _ = c * (n (a 0) * n (a 1 + 1)) * (c * (n (a 1) * n (a 2 + 1))) *
      (c * (n (a 2) * n (a 3 + 1))) * (c * (n (a 3) * n (a 0 + 1)))
    calc _ = c ^ 4 * ((n 0 * n 1) * (n 0 * n 1) * (n 0 * n 1) * (n 0 * n 1)) := by ring
      _ = c ^ 4 * ((n (a 0) * n (a 0 + 1)) * (n (a 1) * n (a 1 + 1)) * (n (a 2) * n (a 2 + 1)) *
          (n (a 3) * n (a 3 + 1))) := by rw [h₁, h₂, h₃, h₄]
      _ = _ := by ring
  have h₄ := prod_le_prod (s := univ) (fun i _ => mul_nonneg hc (mul_nonneg (hn (a i))
    (hn (a (i + 1) + 1)))) fun i _ => h₂ i
  have h₅ : noiseMean p (fun t => ∏ i, if t ∈ A i then (1 : ℝ) else 0) =
      ∏ i, noiseMean p fun t => if t ∈ A i then 1 else 0 := by
    convert noiseMean_prod (p := p) hS h₁ univ
  rw [h₃]
  refine h₄.trans ?_
  rw [← h₅, noiseMean, sum_filter]
  refine sum_le_sum fun t _ => ?_
  have h₅ := (noise_pos hp t).le
  by_cases ht : ∀ i, t ∈ A i
  · -- the likelihoods of the rooms are multiplied
    have h₆ : exp (-4 * C) * k ^ N * toldWeight ends p K t ≤ toldWeight ends p K (t + g) := by
      set w := toldWeight ends (seen p ∅) K 0 with hw
      have hw₀ : 0 < w := toldWeight_pos (seen_mem hp ∅) 0
      have h₇ : ∀ t, toldWeight ends p K t / w = (∏ i, toldWeight ends (seen p (S i)) K t / w) *
          (toldWeight ends (seen p (⋃ i, S i)ᶜ) K t / w) := fun t => by
        have h₈ := toldWeight_union (ends := ends) (p := p) (K := K)
          (disjoint_compl_right (a := ⋃ i, S i)) (fun v hv => ?_) t
        · rw [Set.union_compl_self, show seen p Set.univ = p from funext fun e =>
            if_pos (Set.mem_univ e), show toldWeight ends (seen p ∅) K t = w from
              dependsOn_toldWeight ∅ K fun e he => he.elim] at h₈
          rw [← toldWeight_iUnion hS hSK hp, div_mul_div_comm, ← h₈, ← hw,
            mul_div_mul_right _ _ hw₀.ne']
        · obtain ⟨-, e, he, rfl | rfl⟩ := hv
          exacts [(hK he).1, (hK he).2]
      have h₈ : ∀ i, 0 < toldWeight ends (seen p (S i)) K t := fun i =>
        toldWeight_pos (seen_mem hp _) _
      have h₉ : ∀ i, toldWeight ends (seen p (S i)) K (t + g) / w =
          toldRatio ends (seen p (S i)) K (U i) t * (toldWeight ends (seen p (S i)) K t / w) :=
        fun i => by
        rw [toldRatio, ← mul_div_assoc, div_mul_cancel₀ _ (h₈ i).ne']
        exact congrArg (· / w) (dependsOn_toldWeight (S i) K fun e he => by
          rw [Pi.add_apply, Pi.add_apply, hg i e he])
      have h₁₀ : exp (-4 * C) ≤ ∏ i, toldRatio ends (seen p (S i)) K (U i) t := by
        have h₇ : ∀ i, 0 < toldRatio ends (seen p (S i)) K (U i) t := fun i =>
          div_pos (toldWeight_pos (seen_mem hp _) _) (toldWeight_pos (seen_mem hp _) _)
        rw [← exp_log (prod_pos fun i _ => h₇ i), exp_le_exp, log_prod fun i _ => (h₇ i).ne']
        have h₈ := fun i => (abs_le.1 (ht i).2).1
        simp only [typeSign_add_one] at h₈
        have h₉ := h₈ 0
        have h₁₀ := h₈ 1
        have h₁₁ := h₈ 2
        have h₁₂ := h₈ 3
        rw [Fin.sum_univ_four]
        change _ ≤ _ - (typeSign (a 0) + -typeSign (a 1)) * ψ at h₉
        change _ ≤ _ - (typeSign (a 1) + -typeSign (a 2)) * ψ at h₁₀
        change _ ≤ _ - (typeSign (a 2) + -typeSign (a 3)) * ψ at h₁₁
        change _ ≤ _ - (typeSign (a 3) + -typeSign (a 0)) * ψ at h₁₂
        linarith
      have h₁₁ := pow_mul_toldWeight_le (S := (⋃ i, S i)ᶜ) hk hk₁ hpk hK (by convert hN) t
      rw [← div_le_div_iff_of_pos_right hw₀, mul_div_assoc, h₇, h₇ (t + g), prod_congr rfl
        fun i _ => h₉ i, prod_mul_distrib]
      have h₁₂ : 0 ≤ ∏ i, toldWeight ends (seen p (S i)) K t / w :=
        prod_nonneg fun i _ => (div_pos (h₈ i) hw₀).le
      have h₁₃ := mul_le_mul h₁₀ ((div_le_div_iff_of_pos_right hw₀).2 h₁₁)
        (div_nonneg (mul_nonneg (pow_pos hk N).le (toldWeight_pos (seen_mem hp _) _).le) hw₀.le)
        ((exp_pos _).le.trans h₁₀)
      calc _ = (∏ i, toldWeight ends (seen p (S i)) K t / w) * (exp (-4 * C) * (k ^ N *
          toldWeight ends (seen p (⋃ i, S i)ᶜ) K t / w)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₁₃ h₁₂
        _ = _ := by ring
    rw [if_pos ⟨⟨a, fun i => (ht i).1⟩, h₆⟩, prod_eq_one fun i _ => if_pos (ht i), mul_one]
  · push Not at ht
    obtain ⟨i, hi⟩ := ht
    rw [prod_eq_zero (mem_univ i) (if_neg hi), mul_zero]
    split_ifs
    exacts [h₅, le_rfl]

end ComparisonTheorems.RandomBond
