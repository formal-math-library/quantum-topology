/-
Sums over complementary counts on a pairing, when a pair of points is cut out.
-/
import Canon.Lemmas.ColoredJones.Tail.VertexSum
import Canon.Lemmas.Diagram.Detach
import Mathlib.Data.Int.Interval

/-!
# Cutting a pair out of a sum over counts

Give every point of a pairing `e` a count between `0` and `N`, two partners adding up to `N`, and
let every count carry `η` to a turning.  If two points `a`, `b` also add up to `N` and carry the
turns `c a` and `c b = -c a` of a corner between them, the sum over the counts is the sum for the
pairing with `a` and `b` cut out, the turning of the joined pair being the sum along it; when `a`
and `b` are partners they close up to a loop, which contributes the value of a loop of colour `N`.

## Main definitions

* `ColoredJones.Tail.pairValues`, `ColoredJones.Tail.spliceTurn`: the counts and the new turning.

## Main results

* `ColoredJones.Tail.sum_splice`: the sum with a pair cut out.
-/

open Finset

namespace ColoredJones.Tail

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Counts in `[0, N]` that add up to `N` on the two points of every pair. -/
def pairValues (e : H → H) (N : ℕ) : Finset (H → ℤ) :=
  (Fintype.piFinset fun _ : H => Icc (0 : ℤ) N).filter fun m => ∀ x, m (e x) = N - m x

/-- The turning after the pair `a`, `b` has been cut out, with the turns `c` of the corner between
them. -/
def spliceTurn (e : H → H) (τ c : H → ℤ) (a b : H) (x : H) : ℤ :=
  if x = a ∨ x = b then 0
  else if x = e a then τ x + c a + τ b
  else if x = e b then τ x + c b + τ a
  else τ x

/-- Membership of the counts. -/
theorem mem_pairValues {e : H → H} {N : ℕ} {m : H → ℤ} :
    m ∈ pairValues e N ↔ (∀ x, 0 ≤ m x ∧ m x ≤ N) ∧ ∀ x, m (e x) = N - m x := by
  simp [pairValues, Fintype.mem_piFinset]

variable {e : H → H} {a b : H}

omit [Fintype H] in
/-- The pairing after cutting, off the pair cut out. -/
theorem detach_apply_of_ne (h2 : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x) (hab : a ≠ b) {x : H}
    (hxa : x ≠ a) (hxb : x ≠ b) :
    Diagram.detach e a b x = if x = e a then e b else if x = e b then e a else e x := by
  split_ifs with h1 h3
  · subst h1
    exact Diagram.detach_partner h2 hne hab
  · subst h3
    conv_lhs => rw [← Diagram.detach_partner h2 hne hab]
    exact Diagram.detach_detach h2 a b (e a)
  · exact Diagram.detach_of_pair h2 rfl hxa (fun h => h1 (by rw [← h, h2])) hxb
      fun h => h3 (by rw [← h, h2])

omit [Fintype H] in
/-- The turning after cutting is odd on the new pairs. -/
theorem spliceTurn_detach (h2 : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x) (hab : a ≠ b)
    {τ c : H → ℤ} (hτ : ∀ x, τ (e x) = -τ x) (hc : c b = -c a) (x : H) :
    spliceTurn e τ c a b (Diagram.detach e a b x) = -spliceTurn e τ c a b x := by
  rcases eq_or_ne x a with rfl | hxa
  · simp [spliceTurn, Diagram.detach_left h2 hne hab]
  rcases eq_or_ne x b with rfl | hxb
  · simp [spliceTurn, Diagram.detach_right hne hab]
  have hτ' : ∀ y, τ y = -τ (e y) := fun y => by rw [hτ, neg_neg]
  rw [detach_apply_of_ne h2 hne hab hxa hxb]
  by_cases h1 : x = e a
  · subst h1
    have e1 : e b ≠ a := fun h => hxb (by rw [← h, h2])
    have e3 : e b ≠ e a := fun h => hab (by rw [← h2 a, ← h, h2])
    simp only [spliceTurn, hne b, e1, e3, hxa, hxb, or_self, if_false, if_true]
    rw [hτ a, hτ b, hc]
    ring
  by_cases h3 : x = e b
  · subst h3
    have e1 : e a ≠ b := fun h => hxa (by rw [← h, h2])
    simp only [spliceTurn, hne a, e1, hxa, hxb, h1, or_self, if_false, if_true]
    rw [hτ a, hτ b, hc]
    ring
  have e1 : e x ≠ a := fun h => h1 (by rw [← h, h2])
  have e2 : e x ≠ b := fun h => h3 (by rw [← h, h2])
  have e3 : e x ≠ e a := fun h => hxa (by rw [← h2 x, h, h2])
  have e4 : e x ≠ e b := fun h => hxb (by rw [← h2 x, h, h2])
  simp only [h1, h3, if_false, spliceTurn, e1, e2, e3, e4, hxa, hxb, or_self]
  exact hτ x

variable {R : Type*} [CommRing R]

/-- The value of a loop, summed along either of its two directions. -/
theorem sum_turn_eq_loopWeight (η : Rˣ) (N : ℕ) {w : ℤ} (hw : w = 4 ∨ w = -4) :
    ∑ i ∈ Icc (0 : ℤ) N, ((η ^ (w * (2 * i - N)) : Rˣ) : R) = Diagram.PD.loopWeight η N := by
  have h : ∀ f : ℤ → R, ∑ i ∈ Icc (0 : ℤ) N, f i = ∑ j ∈ range (N + 1), f j := fun f => by
    refine sum_nbij' (fun i => i.toNat) (fun j => (j : ℤ)) ?_ ?_ ?_ ?_ ?_ <;>
      intro i hi <;> simp only [mem_Icc, mem_range] at hi ⊢ <;> try omega
    rw [Int.toNat_of_nonneg hi.1]
  rw [h]
  rcases hw with rfl | rfl
  · rfl
  · rw [Diagram.PD.loopWeight, ← sum_range_reflect (fun j : ℕ =>
      ((η ^ (4 * (2 * (j : ℤ) - N)) : Rˣ) : R))]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hj)
    congr 2
    rw [show ((N + 1 - 1 - j : ℕ) : ℤ) = (N : ℤ) - j by omega]
    ring

omit [DecidableEq H] in
/-- Two sums that agree off a finite set differ by their difference there. -/
theorem sum_sub_sum_eq (s : Finset H) {f g : H → ℤ} (h : ∀ x ∉ s, f x = g x) :
    ∑ x, f x - ∑ x, g x = ∑ x ∈ s, (f x - g x) := by
  rw [← sum_sub_distrib]
  exact (sum_subset (subset_univ s) fun x _ hx => by rw [h x hx, sub_self]).symm

/-- **A pair cut out of a sum over counts.** -/
theorem sum_splice (h2 : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x) (hab : a ≠ b) (η : Rˣ) (N : ℕ)
    {τ c : H → ℤ} (hτ : ∀ x, τ (e x) = -τ x) (hc : c b = -c a)
    (hloop : e a = b → τ a + c b = 4 ∨ τ a + c b = -4) (F : (H → ℤ) → R)
    (hF : ∀ m m', (∀ x, x ≠ a → x ≠ b → m x = m' x) → F m = F m') :
    ∑ m ∈ (pairValues e N).filter (fun m : H → ℤ => m a + m b = N), F m *
        ((η ^ (∑ x, τ x * m x + (c a * (N - m a) + c b * (N - m b))) : Rˣ) : R) =
      (if e a = b then Diagram.PD.loopWeight η N else 1) *
        ∑ m ∈ (pairValues (Diagram.detach e a b) N).filter (fun m : H → ℤ => m a = 0), F m *
          ((η ^ ∑ x, spliceTurn e τ c a b x * m x : Rˣ) : R) := by
  classical
  set τ' := spliceTurn e τ c a b with hτ'
  have hτ'a : τ' a = 0 := by simp [τ', spliceTurn]
  have hτ'b : τ' b = 0 := by simp [τ', spliceTurn]
  have hl := Diagram.detach_left h2 hne hab
  have hr := Diagram.detach_right (α := H) hne hab
  let set0 : (H → ℤ) → H → ℤ := fun m x => if x = a then 0 else if x = b then (N : ℤ) else m x
  have hset0F : ∀ m, F (set0 m) = F m := fun m =>
    hF _ _ fun x hxa hxb => by simp [set0, hxa, hxb]
  by_cases hloop' : e a = b
  · -- a loop is closed
    rw [if_pos hloop']
    have hba : e b = a := by rw [← hloop', h2]
    have he' : ∀ x, Diagram.detach e a b x = e x := fun x => by
      simp [Diagram.detach, hba]
    have hexp : ∀ (m : H → ℤ) (i : ℤ), m a = i → m b = N - i →
        ∑ x, τ x * m x + (c a * (N - m a) + c b * (N - m b)) =
          (τ a + c b) * (2 * i - N) + ∑ x, τ' x * set0 m x := by
      intro m i ha hb
      have h := sum_sub_sum_eq {a, b} (f := fun x => τ x * m x) (g := fun x => τ' x * set0 m x)
        fun x hx => by
          simp only [mem_insert, mem_singleton, not_or] at hx
          simp [τ', spliceTurn, set0, hx.1, hx.2, hloop', hba]
      rw [sum_pair hab] at h
      have htb : τ b = -τ a := by rw [← hloop', hτ]
      simp only [hτ'a, hτ'b, zero_mul, sub_zero, ha, hb, htb] at h
      rw [ha, hb, hc]
      linear_combination h
    rw [← sum_turn_eq_loopWeight η N (hloop hloop'), sum_mul_sum, ← sum_product']
    refine sum_bij' (fun m _ => (m a, set0 m))
      (fun p _ x => if x = a then p.1 else if x = b then (N : ℤ) - p.1 else p.2 x)
      ?_ ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm, hmab⟩ := mem_filter.1 hm
      obtain ⟨hb', he⟩ := mem_pairValues.1 hm
      refine mem_product.2 ⟨mem_Icc.2 (hb' a), mem_filter.2 ⟨mem_pairValues.2 ⟨fun x => ?_,
        fun x => ?_⟩, by simp [set0]⟩⟩
      · simp only [set0]
        have := hb' x
        split_ifs <;> omega
      · rw [he']
        have := he x
        rcases eq_or_ne x a with rfl | hxa
        · simp [set0, hloop', Ne.symm hab]
        rcases eq_or_ne x b with rfl | hxb
        · simp [set0, hba, hxa]
        have e1 : e x ≠ a := fun h => hxb (by rw [← h2 x, h, hloop'])
        have e2 : e x ≠ b := fun h => hxa (by rw [← h2 x, h, hba])
        simp only [set0, hxa, hxb, e1, e2, if_false]
        exact this
    · intro p hp
      obtain ⟨hi, hm⟩ := mem_product.1 hp
      obtain ⟨hm, hma⟩ := mem_filter.1 hm
      obtain ⟨hb', he⟩ := mem_pairValues.1 hm
      rw [mem_Icc] at hi
      refine mem_filter.2 ⟨mem_pairValues.2 ⟨fun x => ?_, fun x => ?_⟩,
        by simp [Ne.symm hab]⟩
      · have := hb' x
        split_ifs <;> omega
      · have := he x
        rw [he'] at this
        rcases eq_or_ne x a with rfl | hxa
        · simp [hloop', Ne.symm hab]
        rcases eq_or_ne x b with rfl | hxb
        · simp [hba, hxa]
        have e1 : e x ≠ a := fun h => hxb (by rw [← h2 x, h, hloop'])
        have e2 : e x ≠ b := fun h => hxa (by rw [← h2 x, h, hba])
        simp only [hxa, hxb, e1, e2, if_false]
        exact this
    · intro m hm
      have hmab := (mem_filter.1 hm).2
      funext x
      simp only [set0]
      split_ifs with h1 h2 <;> (subst_vars; omega)
    · intro p hp
      obtain ⟨-, hm⟩ := mem_product.1 hp
      obtain ⟨hm, hma⟩ := mem_filter.1 hm
      have hmb := (mem_pairValues.1 hm).2 a
      rw [hl, hma] at hmb
      refine Prod.ext (by simp) (funext fun x => ?_)
      simp only [set0]
      split_ifs with h1 h2 <;> subst_vars <;> omega
    · intro m hm
      have hmab := (mem_filter.1 hm).2
      rw [hset0F, hexp m (m a) rfl (by omega), zpow_add, Units.val_mul]
      ring
  · -- two pairs are joined into one
    rw [if_neg hloop', one_mul]
    have hba : e b ≠ a := fun h => hloop' (by rw [← h, h2])
    refine sum_bij' (fun m _ => set0 m)
      (fun m _ x => if x = a then (N : ℤ) - m (e a) else if x = b then m (e a) else m x)
      ?_ ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm, hmab⟩ := mem_filter.1 hm
      obtain ⟨hb', he⟩ := mem_pairValues.1 hm
      refine mem_filter.2 ⟨mem_pairValues.2 ⟨fun x => ?_, fun x => ?_⟩, by simp [set0]⟩
      · simp only [set0]
        have := hb' x
        split_ifs <;> omega
      · rcases eq_or_ne x a with rfl | hxa
        · simp [set0, hl, Ne.symm hab]
        rcases eq_or_ne x b with rfl | hxb
        · simp [set0, hr, hxa]
        have ha' := he a
        have hb'' := he b
        have hx := he x
        rw [detach_apply_of_ne h2 hne hab hxa hxb]
        simp only [set0]
        by_cases h1 : x = e a
        · subst h1
          rw [if_pos rfl, if_neg hba, if_neg (hne b), if_neg hxa, if_neg hxb]
          omega
        by_cases h3 : x = e b
        · subst h3
          rw [if_neg h1, if_pos rfl, if_neg (hne a), if_neg hloop', if_neg hxa, if_neg hxb]
          omega
        rw [if_neg h1, if_neg h3, if_neg (fun h => h1 (by rw [← h, h2])),
          if_neg (fun h => h3 (by rw [← h, h2])), if_neg hxa, if_neg hxb]
        exact hx
    · intro m hm
      obtain ⟨hm, hma⟩ := mem_filter.1 hm
      obtain ⟨hb', he⟩ := mem_pairValues.1 hm
      have hp := he (e a)
      rw [Diagram.detach_partner h2 hne hab] at hp
      refine mem_filter.2 ⟨mem_pairValues.2 ⟨fun x => ?_, fun x => ?_⟩,
        by simp [Ne.symm hab]⟩
      · have := hb' x
        have := hb' (e a)
        split_ifs <;> omega
      · have hx := he x
        rcases eq_or_ne x a with rfl | hxa
        · simp [hne x, hloop']
        rcases eq_or_ne x b with rfl | hxb
        · simp [hba, hne x, hp, hxa]
        rw [detach_apply_of_ne h2 hne hab hxa hxb] at hx
        rw [if_neg hxa, if_neg hxb]
        by_cases h1 : x = e a
        · subst h1
          rw [h2, if_pos rfl]
        by_cases h3 : x = e b
        · subst h3
          rw [h2, if_neg (Ne.symm hab), if_pos rfl]
          omega
        rw [if_neg (fun h => h1 (by rw [← h, h2])), if_neg (fun h => h3 (by rw [← h, h2]))]
        rw [if_neg h1, if_neg h3] at hx
        exact hx
    · intro m hm
      obtain ⟨hm, hmab⟩ := mem_filter.1 hm
      obtain ⟨-, he⟩ := mem_pairValues.1 hm
      have ha' := he a
      funext x
      simp only [set0]
      rw [if_neg (hne a), if_neg hloop']
      split_ifs with h1 h2 <;> (subst_vars; omega)
    · intro m hm
      obtain ⟨hm, hma⟩ := mem_filter.1 hm
      have hmb := (mem_pairValues.1 hm).2 a
      rw [hl, hma] at hmb
      funext x
      simp only [set0]
      split_ifs with h1 h2 <;> (subst_vars; omega)
    · intro m hm
      obtain ⟨hm, hmab⟩ := mem_filter.1 hm
      obtain ⟨-, he⟩ := mem_pairValues.1 hm
      rw [hset0F]
      congr 3
      have ha' := he a
      have hb' := he b
      have hd : e a ≠ e b := fun h => hab (by rw [← h2 a, h, h2])
      have h := sum_sub_sum_eq {a, b, e a, e b} (f := fun x => τ x * m x)
        (g := fun x => τ' x * set0 m x) fun x hx => by
          simp only [mem_insert, mem_singleton, not_or] at hx
          obtain ⟨h1, h2', h3, h4⟩ := hx
          simp [τ', spliceTurn, set0, h1, h2', h3, h4]
      have e1 : τ' (e a) = τ (e a) + c a + τ b := by
        simp [τ', spliceTurn, hne a, hloop']
      have e2 : τ' (e b) = τ (e b) + c b + τ a := by
        simp [τ', spliceTurn, hba, hne b, hd.symm]
      rw [sum_insert (by simp [hab, Ne.symm (hne a), Ne.symm hba]),
        sum_insert (by simp [Ne.symm (hne b), Ne.symm hloop']), sum_pair hd] at h
      have htb : m b = N - m a := by omega
      simp only [set0, hτ'a, hτ'b, e1, e2, hne a, hne b, hba, hloop', if_false, zero_mul,
        sub_zero, hτ a, hτ b, ha', hb', hc, htb] at h
      rw [hc, htb]
      linear_combination h

end ColoredJones.Tail
