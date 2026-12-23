/-
The recursions of the intersection numbers and Hodge integrals as equations.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Numbers
import Mathlib.Data.Multiset.Basic

/-!
# The recursions as equations

The depth of the two auxiliary recursions does not matter once it is large enough, so the
numbers for products of cotangent classes and of Chern characters satisfy their recursions and vanish
off the dimension and, for unstable `(g, n)`, everywhere.

## Main results

* `GromovWitten.psiNumberAux_eq`, `GromovWitten.hodgeCharNumberAux_eq`: independence of depth.
* `GromovWitten.psiNumber_eq`, `GromovWitten.hodgeCharNumber_eq`: the recursions.
* `GromovWitten.hodgeCharNumber_eq_zero`: vanishing off the dimension.
-/

noncomputable section

open Finset

namespace GromovWitten

/-- The parts of a decomposition of a multiset have the sum as union. -/
theorem sum_add_sum_of_mem_antidiagonal {d : Multiset ℕ} {p : Multiset ℕ × Multiset ℕ}
    (hp : p ∈ d.antidiagonal) : p.1.sum + p.2.sum = d.sum := by
  rw [← Multiset.sum_add, Multiset.mem_antidiagonal.1 hp]

/-- The parts of a decomposition of a multiset add up in cardinality. -/
theorem card_add_card_of_mem_antidiagonal {d : Multiset ℕ} {p : Multiset ℕ × Multiset ℕ}
    (hp : p ∈ d.antidiagonal) : p.1.card + p.2.card = d.card := by
  rw [← Multiset.card_add, Multiset.mem_antidiagonal.1 hp]

/-- The supremum of a non-empty multiset of numbers is one of them. -/
theorem sup_mem {d : Multiset ℕ} (h : 0 < d.card) : d.sup ∈ d := by
  induction d using Multiset.induction_on with
  | empty => simp at h
  | cons a s ih =>
    rw [Multiset.sup_cons]
    rcases le_total s.sup a with hle | hle
    · rw [sup_eq_left.2 hle]
      exact Multiset.mem_cons_self a s
    · rw [sup_eq_right.2 hle]
      rcases Nat.eq_zero_or_pos s.card with h0 | h0
      · obtain rfl := Multiset.card_eq_zero.1 h0
        simp only [Multiset.sup_zero, bot_eq_zero, nonpos_iff_eq_zero] at hle ⊢
        simp [hle]
      · exact Multiset.mem_cons_of_mem (ih h0)

/-- An auxiliary intersection number off the stable range or the dimension is zero. -/
theorem psiNumberAux_eq_zero (N g : ℕ) (d : Multiset ℕ)
    (h : ¬(2 < 2 * g + d.card ∧ d.sum + 3 = 3 * g + d.card)) : psiNumberAux N g d = 0 := by
  cases N with
  | zero => rfl
  | succ N => rw [psiNumberAux, if_neg h]

/-- The right side of the Virasoro recursion at a largest exponent, over given numbers `F`. -/
def psiStep (F : ℕ → Multiset ℕ → ℚ) (g : ℕ) (d : Multiset ℕ) : ℚ :=
  ((((d.erase d.sup).map fun j =>
      if d.sup + j = 0 then 0
      else shiftWeight d.sup j * F g ((d.sup + j - 1) ::ₘ (d.erase d.sup).erase j)).sum) +
    (1 / 2) * ∑ a ∈ range (d.sup - 1),
      ((Nat.doubleFactorial (2 * a + 1) : ℚ) *
        Nat.doubleFactorial (2 * (d.sup - 2 - a) + 1)) *
      ((if 0 < g then F (g - 1) (a ::ₘ (d.sup - 2 - a) ::ₘ d.erase d.sup) else 0) +
      ∑ g' ∈ range (g + 1), ((d.erase d.sup).antidiagonal.map fun p =>
        F g' (a ::ₘ p.1) * F (g - g') ((d.sup - 2 - a) ::ₘ p.2)).sum)) /
    Nat.doubleFactorial (2 * d.sup + 1)

/-- One step of the auxiliary recursion. -/
theorem psiNumberAux_succ (N g : ℕ) (d : Multiset ℕ) :
    psiNumberAux (N + 1) g d =
      if 2 < 2 * g + d.card ∧ d.sum + 3 = 3 * g + d.card then
        if g = 0 ∧ d.card = 3 then 1 else if g = 1 ∧ d.card = 1 then 1 / 24
        else psiStep (psiNumberAux N) g d
      else 0 := by
  rw [psiNumberAux]
  rfl

/-- Beyond the measure `3g + n` one more step changes nothing. -/
theorem psiNumberAux_succ_eq (N g : ℕ) (d : Multiset ℕ) (hN : 3 * g + d.card ≤ N) :
    psiNumberAux (N + 1) g d = psiNumberAux N g d := by
  induction N generalizing g d with
  | zero => rw [psiNumberAux_eq_zero 1 g d (by omega), psiNumberAux_eq_zero 0 g d (by omega)]
  | succ N ih =>
    rw [psiNumberAux_succ (N + 1), psiNumberAux_succ N]
    by_cases hs : 2 < 2 * g + d.card ∧ d.sum + 3 = 3 * g + d.card
    swap
    · rw [if_neg hs, if_neg hs]
    rw [if_pos hs, if_pos hs]
    split_ifs with h0 h1
    · rfl
    · rfl
    have hn : (d.erase d.sup).card + 1 = d.card := by
      rcases Nat.eq_zero_or_pos d.card with hd | hd
      · have : d.sum = 0 := by rw [Multiset.card_eq_zero.1 hd, Multiset.sum_zero]
        omega
      · exact Multiset.card_erase_add_one (sup_mem hd)
    unfold psiStep
    congr 1
    congr 1
    · refine congrArg Multiset.sum (Multiset.map_congr rfl fun j hj => ?_)
      split_ifs with hz
      · rfl
      have hc := Multiset.card_pos_iff_exists_mem.2 ⟨j, hj⟩
      have := Multiset.card_erase_add_one hj
      rw [ih g _ (by rw [Multiset.card_cons]; omega)]
    · refine congrArg _ (sum_congr rfl fun a _ => congrArg _ ?_)
      congr 1
      · split_ifs with hg
        · exact ih (g - 1) _ (by rw [Multiset.card_cons, Multiset.card_cons]; omega)
        · rfl
      refine sum_congr rfl fun g' hg' =>
        congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
      have hp' := card_add_card_of_mem_antidiagonal hp
      have hg'' : g' ≤ g := Nat.le_of_lt_succ (mem_range.1 hg')
      by_cases h1 : g' = g ∧ p.2.card = 0
      · have hz : ∀ M, psiNumberAux M (g - g') ((d.sup - 2 - a) ::ₘ p.2) = 0 := fun M =>
          psiNumberAux_eq_zero _ _ _ (by rw [Multiset.card_cons]; omega)
        rw [hz, hz, mul_zero, mul_zero]
      by_cases h2 : g' = 0 ∧ p.1.card = 0
      · have hz : ∀ M, psiNumberAux M g' (a ::ₘ p.1) = 0 := fun M =>
          psiNumberAux_eq_zero _ _ _ (by rw [Multiset.card_cons]; omega)
        rw [hz, hz, zero_mul, zero_mul]
      rw [ih g' _ (by rw [Multiset.card_cons]; omega),
        ih (g - g') _ (by rw [Multiset.card_cons]; omega)]

/-- **The depth does not matter** above `3g + n`. -/
theorem psiNumberAux_eq (N g : ℕ) (d : Multiset ℕ) (hN : 3 * g + d.card ≤ N) :
    psiNumberAux N g d = psiNumber g d := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih => rw [psiNumberAux_succ_eq N g d hN, ih]

/-- Intersection numbers vanish off the stable range and the dimension. -/
theorem psiNumber_eq_zero (g : ℕ) (d : Multiset ℕ)
    (h : ¬(2 < 2 * g + d.card ∧ d.sum + 3 = 3 * g + d.card)) : psiNumber g d = 0 :=
  psiNumberAux_eq_zero _ g d h

/-- The value `⟨τ_0^3⟩_0 = 1`. -/
theorem psiNumber_zero_three (d : Multiset ℕ) (hd : d.card = 3) (hs : d.sum = 0) :
    psiNumber 0 d = 1 := by
  rw [← psiNumberAux_eq (2 + 1) 0 d (by omega), psiNumberAux_succ,
    if_pos ⟨by omega, by omega⟩, if_pos ⟨rfl, hd⟩]

/-- The value `⟨τ_1⟩_1 = 1/24`. -/
theorem psiNumber_one_one : psiNumber 1 ({1} : Multiset ℕ) = 1 / 24 := by
  rw [← psiNumberAux_eq (3 + 1) 1 _ (by simp), psiNumberAux_succ, if_pos ⟨by simp, by simp⟩,
    if_neg (by simp), if_pos ⟨rfl, by simp⟩]

/-- **The Virasoro recursion** at a largest exponent, as an equation. -/
theorem psiNumber_eq (g : ℕ) (d : Multiset ℕ) (hs : 2 < 2 * g + d.card)
    (hdim : d.sum + 3 = 3 * g + d.card) (h0 : ¬(g = 0 ∧ d.card = 3))
    (h1 : ¬(g = 1 ∧ d.card = 1)) : psiNumber g d = psiStep psiNumber g d := by
  have hM : ∀ N g' d', psiNumberAux N g' d' ≠ psiNumber g' d' → N < 3 * g' + d'.card :=
    fun N g' d' h => lt_of_not_ge fun hle => h (psiNumberAux_eq N g' d' hle)
  set N := 3 * g + d.card + 3 with hN
  have hn : (d.erase d.sup).card + 1 = d.card := by
    rcases Nat.eq_zero_or_pos d.card with hd | hd
    · have : d.sum = 0 := by rw [Multiset.card_eq_zero.1 hd, Multiset.sum_zero]
      omega
    · exact Multiset.card_erase_add_one (sup_mem hd)
  rw [← psiNumberAux_eq (N + 1) g d (by omega), psiNumberAux_succ, if_pos ⟨hs, hdim⟩,
    if_neg h0, if_neg h1]
  unfold psiStep
  congr 1
  congr 1
  · refine congrArg Multiset.sum (Multiset.map_congr rfl fun j hj => ?_)
    split_ifs with hz
    · rfl
    have := Multiset.card_erase_add_one hj
    rw [psiNumberAux_eq N g _ (by rw [Multiset.card_cons]; omega)]
  · refine congrArg _ (sum_congr rfl fun a _ => congrArg _ ?_)
    congr 1
    · split_ifs with hg
      · exact psiNumberAux_eq N (g - 1) _ (by rw [Multiset.card_cons, Multiset.card_cons]; omega)
      · rfl
    refine sum_congr rfl fun g' hg' =>
      congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
    have hp' := card_add_card_of_mem_antidiagonal hp
    have hg'' : g' ≤ g := Nat.le_of_lt_succ (mem_range.1 hg')
    rw [psiNumberAux_eq N g' _ (by rw [Multiset.card_cons]; omega),
      psiNumberAux_eq N (g - g') _ (by rw [Multiset.card_cons]; omega)]

/-- The right side of Mumford's recursion, over given numbers `F`. -/
def hodgeCharStep (F : ℕ → Multiset ℕ → Multiset ℕ → ℚ) (g : ℕ) (c d : Multiset ℕ) : ℚ :=
  bernoulli (2 * c.sup + 2) / (Nat.factorial (2 * c.sup + 2)) *
    (F g (c.erase c.sup) ((2 * c.sup + 2) ::ₘ d) -
      (d.map fun k => F g (c.erase c.sup) ((k + (2 * c.sup + 1)) ::ₘ d.erase k)).sum +
      (1 / 2) * ∑ a ∈ range (2 * c.sup + 1), (-1) ^ a *
        ((if 0 < g then F (g - 1) (c.erase c.sup) (a ::ₘ (2 * c.sup - a) ::ₘ d) else 0) +
        ∑ g' ∈ range (g + 1), ((c.erase c.sup).antidiagonal.map fun u =>
          (d.antidiagonal.map fun p =>
            F g' u.1 (a ::ₘ p.1) * F (g - g') u.2 ((2 * c.sup - a) ::ₘ p.2)).sum).sum))

/-- One step of the auxiliary recursion. -/
theorem hodgeCharNumberAux_succ (N g : ℕ) (c d : Multiset ℕ) :
    hodgeCharNumberAux (N + 1) g c d =
      if c.card = 0 then psiNumber g d
      else if 2 < 2 * g + d.card then hodgeCharStep (hodgeCharNumberAux N) g c d else 0 := by
  rw [hodgeCharNumberAux]
  rfl

/-- The step only looks at fewer insertions. -/
theorem hodgeCharStep_congr {F G : ℕ → Multiset ℕ → Multiset ℕ → ℚ} (g : ℕ) (c d : Multiset ℕ)
    (hc : c.card ≠ 0) (h : ∀ g' c' d', c'.card < c.card → F g' c' d' = G g' c' d') :
    hodgeCharStep F g c d = hodgeCharStep G g c d := by
  have he : (c.erase c.sup).card < c.card := by
    rw [Multiset.card_erase_of_mem (sup_mem (Nat.pos_of_ne_zero hc))]
    exact Nat.pred_lt hc
  unfold hodgeCharStep
  rw [h g _ _ he]
  congr 2
  · exact congrArg _ (congrArg Multiset.sum (Multiset.map_congr rfl fun k _ => h g _ _ he))
  · refine congrArg _ (sum_congr rfl fun a _ => congrArg _ ?_)
    rw [h (g - 1) _ _ he]
    refine congrArg _ (sum_congr rfl fun g' _ =>
      congrArg Multiset.sum (Multiset.map_congr rfl fun u hu =>
        congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => ?_)))
    have hu' := card_add_card_of_mem_antidiagonal hu
    rw [h g' u.1 _ (by omega), h (g - g') u.2 _ (by omega)]

/-- **The depth does not matter** above the number of insertions. -/
theorem hodgeCharNumberAux_eq (N g : ℕ) (c d : Multiset ℕ) (hN : c.card ≤ N) :
    hodgeCharNumberAux N g c d = hodgeCharNumber g c d := by
  induction N using Nat.strong_induction_on generalizing g c d with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos c.card with hc | hc
    · rw [hodgeCharNumber, hc]
      cases N with
      | zero => rfl
      | succ N => rw [hodgeCharNumberAux_succ, if_pos hc]; rfl
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      obtain ⟨L, hL⟩ : ∃ L, c.card = L + 1 := ⟨c.card - 1, by omega⟩
      rw [hodgeCharNumber, hL, hodgeCharNumberAux_succ, hodgeCharNumberAux_succ,
        if_neg hc.ne', if_neg hc.ne']
      split_ifs with hs
      · refine hodgeCharStep_congr g c d (by omega) fun g' c' d' hlt => ?_
        rw [ih M (by omega) g' c' d' (by omega), ih L (by omega) g' c' d' (by omega)]
      · rfl

/-- Without insertions the integral is an intersection number. -/
theorem hodgeCharNumber_zero (g : ℕ) (d : Multiset ℕ) :
    hodgeCharNumber g 0 d = psiNumber g d := rfl

/-- Unstable integrals vanish. -/
theorem hodgeCharNumber_eq_zero_of_unstable (g : ℕ) (c d : Multiset ℕ)
    (h : ¬2 < 2 * g + d.card) : hodgeCharNumber g c d = 0 := by
  have h0 : psiNumber g d = 0 := psiNumber_eq_zero g d fun hh => h hh.1
  rw [← hodgeCharNumberAux_eq (c.card + 1) g c d (Nat.le_succ _), hodgeCharNumberAux_succ,
    if_neg h, h0, ite_self]

/-- **Mumford's recursion** at a largest degree, as an equation. -/
theorem hodgeCharNumber_eq (g : ℕ) (c d : Multiset ℕ) (hc : c.card ≠ 0)
    (hs : 2 < 2 * g + d.card) :
    hodgeCharNumber g c d = hodgeCharStep hodgeCharNumber g c d := by
  rw [← hodgeCharNumberAux_eq (c.card + 1) g c d (Nat.le_succ _), hodgeCharNumberAux_succ,
    if_neg hc, if_pos hs]
  exact hodgeCharStep_congr g c d hc fun g' c' d' hlt => hodgeCharNumberAux_eq _ _ _ _ hlt.le

/-- A largest element splits off the sum of the degrees. -/
theorem sum_degree_erase {c : Multiset ℕ} {j : ℕ} (hj : j ∈ c) :
    (c.map fun i => 2 * i + 1).sum = 2 * j + 1 + ((c.erase j).map fun i => 2 * i + 1).sum := by
  conv_lhs => rw [← Multiset.cons_erase hj]
  rw [Multiset.map_cons, Multiset.sum_cons]

/-- **Integrals vanish off the dimension** `3g - 3 + n`. -/
theorem hodgeCharNumber_eq_zero (g : ℕ) (c d : Multiset ℕ)
    (h : d.sum + (c.map fun j => 2 * j + 1).sum + 3 ≠ 3 * g + d.card) :
    hodgeCharNumber g c d = 0 := by
  induction hk : c.card using Nat.strong_induction_on generalizing g c d with
  | _ k ih =>
    subst hk
    by_cases hc : c.card = 0
    · obtain rfl := Multiset.card_eq_zero.1 hc
      rw [hodgeCharNumber_zero]
      exact psiNumber_eq_zero g d fun hh => h (by simpa using hh.2)
    by_cases hs : 2 < 2 * g + d.card
    swap
    · exact hodgeCharNumber_eq_zero_of_unstable g c d hs
    have hm := sup_mem (Nat.pos_of_ne_zero hc)
    have hlt : (c.erase c.sup).card < c.card := by
      rw [Multiset.card_erase_of_mem hm]
      exact Nat.pred_lt hc
    have hS := sum_degree_erase hm
    have z : ∀ g' c' d', c'.card < c.card →
        d'.sum + (c'.map fun j => 2 * j + 1).sum + 3 ≠ 3 * g' + d'.card →
          hodgeCharNumber g' c' d' = 0 :=
      fun g' c' d' hl hne => ih _ hl g' c' d' hne rfl
    rw [hodgeCharNumber_eq g c d hc hs]
    unfold hodgeCharStep
    rw [z g _ _ hlt (by rw [Multiset.sum_cons, Multiset.card_cons]; omega)]
    have e1 : (d.map fun k => hodgeCharNumber g (c.erase c.sup)
        ((k + (2 * c.sup + 1)) ::ₘ d.erase k)).sum = 0 := by
      refine Multiset.sum_eq_zero fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hx
      have e : k + (d.erase k).sum = d.sum := by
        rw [← Multiset.sum_cons, Multiset.cons_erase hk]
      have e' : (d.erase k).card + 1 = d.card := by
        rw [← Multiset.card_cons k, Multiset.cons_erase hk]
      exact z g _ _ hlt (by rw [Multiset.sum_cons, Multiset.card_cons]; omega)
    rw [e1, sum_eq_zero fun a ha => ?_]
    · simp
    have ha' : a ≤ 2 * c.sup := Nat.le_of_lt_succ (mem_range.1 ha)
    rw [mul_eq_zero]
    refine Or.inr ?_
    have e2 : (if 0 < g then hodgeCharNumber (g - 1) (c.erase c.sup)
        (a ::ₘ (2 * c.sup - a) ::ₘ d) else 0) = 0 := by
      split_ifs with hg
      · exact z (g - 1) _ _ hlt (by simp only [Multiset.sum_cons, Multiset.card_cons]; omega)
      · rfl
    rw [e2, zero_add, sum_eq_zero fun g' hg' => ?_]
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hx
    refine Multiset.sum_eq_zero fun y hy => ?_
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hy
    have hp1 := card_add_card_of_mem_antidiagonal hp
    have hp2 := sum_add_sum_of_mem_antidiagonal hp
    have hu1 := card_add_card_of_mem_antidiagonal hu
    have hu2 : (u.1.map fun j => 2 * j + 1).sum + (u.2.map fun j => 2 * j + 1).sum =
        ((c.erase c.sup).map fun j => 2 * j + 1).sum := by
      rw [← Multiset.sum_add, ← Multiset.map_add, Multiset.mem_antidiagonal.1 hu]
    have hg'' : g' ≤ g := Nat.le_of_lt_succ (mem_range.1 hg')
    by_cases hA : (a ::ₘ p.1).sum + (u.1.map fun j => 2 * j + 1).sum + 3 =
        3 * g' + (a ::ₘ p.1).card
    · simp only [Multiset.sum_cons, Multiset.card_cons] at hA
      rw [z (g - g') u.2 _ (by omega) (by simp only [Multiset.sum_cons, Multiset.card_cons]; omega),
        mul_zero]
    · rw [z g' u.1 _ (by omega) hA, zero_mul]

end GromovWitten
