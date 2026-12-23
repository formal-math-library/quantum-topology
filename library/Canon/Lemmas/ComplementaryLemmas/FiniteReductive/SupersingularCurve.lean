import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Points of the curve `s² + s = u³` in characteristic two

Let `k` be an algebraically closed field of characteristic two, `m` a natural number and `α` a cube
root of unity in `k`. We count the solutions of `s² + s = u³` for which `s` lies in the field with
`4 ^ m` elements and `u` solves `α u ^ 4 ^ m = u`.
-/

open Finset Polynomial

namespace ComplementaryLemmas.DeligneLusztig

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- A separable polynomial over an algebraically closed field has as many roots as its degree. -/
theorem card_root {p : k[X]} (hp : p.Separable) : Nat.card {x // p.eval x = 0} = p.natDegree := by
  classical
  rw [← splits_iff_card_roots.1 (IsAlgClosed.splits p), ← Multiset.toFinset_card_of_nodup
    (nodup_roots hp)]
  exact Nat.subtype_card _ fun x ↦ by rw [Multiset.mem_toFinset, mem_roots hp.ne_zero, IsRoot.def]

variable [CharP k 2] (m : ℕ)

omit [IsAlgClosed k] in
/-- Powers with exponent `4 ^ m` are additive. -/
theorem add_pow_four (a b : k) : (a + b) ^ 4 ^ m = a ^ 4 ^ m + b ^ 4 ^ m := by
  rw [show (4 : ℕ) ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num, add_pow_char_pow]

/-- The solutions of `α u ^ 4 ^ m = u`, a line over the field with `4 ^ m` elements. -/
def line (α : k) : AddSubgroup k where
  carrier := {u | α * u ^ 4 ^ m = u}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, add_pow_four] at *
    rw [mul_add, ha, hb]
  neg_mem' {a} ha := by
    simpa [CharTwo.neg_eq] using ha

variable {m}

omit [IsAlgClosed k] in
theorem mem_line {α u : k} : u ∈ line m α ↔ α * u ^ 4 ^ m = u := Iff.rfl

theorem card_line {α : k} (hα : α ≠ 0) (hm : m ≠ 0) : Nat.card (line m α) = 4 ^ m := by
  have hN : 1 < 4 ^ m := Nat.one_lt_pow hm (by norm_num)
  have h4 : ((4 ^ m : ℕ) : k) = 0 := by
    rw [CharP.cast_eq_zero_iff k 2]
    exact dvd_pow (by norm_num) hm
  have hd : (C α * X ^ 4 ^ m - X : k[X]).natDegree = 4 ^ m := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> rw [natDegree_C_mul_X_pow _ _ hα]
    rwa [natDegree_X]
  rw [← hd, ← card_root (k := k)]
  · refine Nat.card_congr (Equiv.subtypeEquivRight fun u ↦ ?_)
    simp [mem_line, sub_eq_zero]
  · rw [Separable]
    have : derivative (C α * X ^ 4 ^ m - X : k[X]) = -1 := by
      simp [derivative_X_pow, h4]
    rw [this]
    exact isCoprime_one_right.neg_right


/-! ### The trace to the field with two elements -/

section Trace

omit [IsAlgClosed k]

variable (m) in
/-- The trace from the field with `4 ^ m` elements to the field with two elements. -/
def tr (t : k) : k := ∑ i ∈ range (2 * m), t ^ 2 ^ i

theorem tr_add (s t : k) : tr m (s + t) = tr m s + tr m t := by
  simp only [tr, add_pow_char_pow, sum_add_distrib]

theorem tr_sq_add (s : k) : tr m (s ^ 2 + s) = s ^ 4 ^ m + s := by
  have h (n : ℕ) : ∑ i ∈ range n, (s ^ 2 + s) ^ 2 ^ i = s ^ 2 ^ n + s := by
    induction n with
    | zero => simp [CharTwo.add_self_eq_zero]
    | succ n ih =>
      rw [sum_range_succ, ih, add_pow_char_pow, ← pow_mul, ← pow_succ']
      linear_combination CharTwo.add_self_eq_zero (s ^ 2 ^ n)
  rw [tr, h, pow_mul]
  norm_num

theorem tr_sq {t : k} (ht : t ^ 4 ^ m = t) : tr m (t ^ 2) = tr m t := by
  have := tr_sq_add (m := m) t
  rw [tr_add, ht, CharTwo.add_self_eq_zero] at this
  exact CharTwo.add_eq_zero.1 this

theorem tr_eq {t : k} (ht : t ^ 4 ^ m = t) : tr m t = 0 ∨ tr m t = 1 := by
  have : tr m t ^ 2 = tr m t := Eq.trans
    (by simp only [tr, sum_pow_char, ← pow_mul, mul_comm]) (tr_sq ht)
  have : tr m t * (tr m t - 1) = 0 := by linear_combination this
  simpa [sub_eq_zero] using this

open Classical in
variable (m) in
/-- The nontrivial additive character of order two of the field with `4 ^ m` elements. -/
noncomputable def sgn (t : k) : ℤ := if tr m t = 0 then 1 else -1

theorem sgn_add {s t : k} (hs : s ^ 4 ^ m = s) (ht : t ^ 4 ^ m = t) :
    sgn m (s + t) = sgn m s * sgn m t := by
  obtain h | h := tr_eq hs <;> obtain h' | h' := tr_eq ht <;>
    simp [sgn, tr_add, h, h', CharTwo.add_self_eq_zero]

end Trace

/-! ### The character sum -/

/-- There is an element of trace one. -/
theorem exists_tr_eq_one (hm : m ≠ 0) : ∃ t : k, t ^ 4 ^ m = t ∧ tr m t = 1 := by
  obtain ⟨s, hs⟩ : ∃ s : k, s ^ 4 ^ m + s = 1 := by
    have hN : 1 < 4 ^ m := Nat.one_lt_pow hm (by norm_num)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (X ^ 4 ^ m + (X + C (1 : k))) (by
      rw [degree_add_eq_left_of_degree_lt] <;> rw [degree_X_pow]
      · exact_mod_cast hN.ne_bot
      · rw [degree_X_add_C]
        exact_mod_cast hN)
    exact ⟨s, CharTwo.add_eq_zero.1 (by simpa [add_assoc] using hs)⟩
  refine ⟨s ^ 2 + s, ?_, by rw [tr_sq_add, hs]⟩
  rw [add_pow_four, ← pow_mul, mul_comm, pow_mul]
  linear_combination (s ^ 4 ^ m - s) * (hs + CharTwo.two_eq_zero (R := k))

variable {α : k}

omit [IsAlgClosed k] in
/-- The products `a b²` of elements of the line lie in the field with `4 ^ m` elements. -/
theorem mul_sq_pow (hα : α ^ 3 = 1) {a b : k} (ha : a ∈ line m α) (hb : b ∈ line m α) :
    (a * b ^ 2) ^ 4 ^ m = a * b ^ 2 := by
  rw [mem_line] at ha hb
  calc (a * b ^ 2) ^ 4 ^ m = α ^ 3 * (a ^ 4 ^ m * (b ^ 4 ^ m) ^ 2) := by rw [hα]; ring
    _ = (α * a ^ 4 ^ m) * (α * b ^ 4 ^ m) ^ 2 := by ring
    _ = a * b ^ 2 := by rw [ha, hb]

omit [IsAlgClosed k] in
/-- The trace of the polar form of `u³`. -/
theorem tr_polar (hα : α ^ 3 = 1) {c h : k} (hc : c ∈ line m α) (hh : h ∈ line m α) :
    tr m (c ^ 2 * h + c * h ^ 2) = tr m (c ^ 2 * (h + h ^ 4)) := by
  rw [tr_add, ← tr_sq (mul_sq_pow hα hc hh), ← tr_add]
  congr 1
  ring

/-- The character `c ↦ sgn (c² h + c h²)` of the line is nontrivial unless `h⁴ = h`. -/
theorem exists_sgn_eq_neg_one (hm : m ≠ 0) (hα : α ^ 3 = 1) {h : k} (hh : h ∈ line m α)
    (h4 : h ^ 4 ≠ h) : ∃ c ∈ line m α, sgn m (c ^ 2 * h + c * h ^ 2) = -1 := by
  obtain ⟨t, ht, ht'⟩ := exists_tr_eq_one (k := k) hm
  have hκ : h + h ^ 4 ≠ 0 := fun e ↦ h4 (CharTwo.add_eq_zero.1 e).symm
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (t / (h + h ^ 4)) (n := 2) two_pos
  have hκ' : α * (h + h ^ 4) ^ 4 ^ m = h + h ^ 4 := by
    rw [mem_line] at hh
    rw [add_pow_four, ← pow_mul, mul_comm 4, pow_mul]
    linear_combination (1 + (α * h ^ 4 ^ m) ^ 3 + (α * h ^ 4 ^ m) ^ 2 * h + α * h ^ 4 ^ m * h ^ 2 +
      h ^ 3) * hh - α * (h ^ 4 ^ m) ^ 4 * hα
  have hc' : c ∈ line m α := by
    rw [mem_line, ← CharTwo.sq_inj, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, hc, div_pow, ht,
      mul_div_assoc', div_eq_div_iff (pow_ne_zero _ hκ) hκ]
    linear_combination -α ^ 2 * t * hκ' + t * (h + h ^ 4) ^ 4 ^ m * hα
  refine ⟨c, hc', ?_⟩
  rw [sgn, tr_polar hα hc' hh, hc, div_mul_cancel₀ t hκ, ht', if_neg one_ne_zero]

/-- The sum of the values of the character at the cubes of the elements of the line. -/
noncomputable def cubeSum (m : ℕ) (α : k) : ℤ := ∑ᶠ u : line m α, sgn m ((u : k) ^ 3)

omit [IsAlgClosed k] in
theorem cube_pow (hα : α ^ 3 = 1) {a : k} (ha : a ∈ line m α) : (a ^ 3) ^ 4 ^ m = a ^ 3 := by
  simpa [pow_succ, mul_assoc] using mul_sq_pow hα ha ha

/-- The square of the character sum. -/
theorem cubeSum_sq (hm : m ≠ 0) (hα : α ^ 3 = 1) :
    cubeSum m α ^ 2 = 4 ^ m * Nat.card {h : line m α // (h : k) ^ 4 = h} := by
  classical
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα
  have hc := card_line (k := k) hα0 hm
  have : Finite (line m α) := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  let _ := Fintype.ofFinite (line m α)
  have h₁ : cubeSum m α ^ 2 = ∑ h : line m α, ∑ c : line m α, sgn m ((h : k) ^ 3) *
      sgn m ((c : k) ^ 2 * h + c * (h : k) ^ 2) := by
    rw [sum_comm, cubeSum, finsum_eq_sum_of_fintype, sq, sum_mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.addLeft c) fun b : line m α ↦
      sgn m ((c : k) ^ 3) * sgn m ((b : k) ^ 3)]
    refine sum_congr rfl fun h _ ↦ ?_
    have hc := cube_pow hα c.2
    have hh := cube_pow hα h.2
    have hch := mul_sq_pow hα c.2 h.2
    have hhc := mul_sq_pow hα h.2 c.2
    have hb := cube_pow hα (c + h).2
    rw [Equiv.coe_addLeft, ← sgn_add hc hb, ← sgn_add hh (by rw [add_pow_four, hch, mul_comm, hhc])]
    congr 1
    push_cast
    linear_combination ((c : k) ^ 3 + c ^ 2 * h + c * h ^ 2) * CharTwo.two_eq_zero (R := k)
  have h₂ (h : line m α) : ∑ c : line m α, sgn m ((h : k) ^ 3) *
      sgn m ((c : k) ^ 2 * h + c * (h : k) ^ 2) = if (h : k) ^ 4 = h then 4 ^ m else 0 := by
    rw [← mul_sum]
    split_ifs with h4
    · have h₃ : sgn m ((h : k) ^ 3) = 1 := by
        obtain h0 | h0 := eq_or_ne (h : k) 0
        · simp [sgn, tr, h0]
        · have : (h : k) ^ 3 = 1 := mul_right_cancel₀ h0 (by rw [one_mul, ← pow_succ, h4])
          simp [sgn, tr, this, CharTwo.two_eq_zero]
      have h₅ (c : line m α) : sgn m ((c : k) ^ 2 * h + c * (h : k) ^ 2) = 1 := by
        rw [sgn, tr_polar hα c.2 h.2, h4, CharTwo.add_self_eq_zero, mul_zero]
        simp [tr]
      simp [h₃, h₅, ← Nat.card_eq_fintype_card, hc]
    · obtain ⟨c₀, hc₀, h₀⟩ := exists_sgn_eq_neg_one hm hα h.2 h4
      have := Equiv.sum_comp (Equiv.addRight (⟨c₀, hc₀⟩ : line m α))
        fun c : line m α ↦ sgn m ((c : k) ^ 2 * h + c * (h : k) ^ 2)
      have h₃ (c : line m α) : sgn m (((c + ⟨c₀, hc₀⟩ : line m α) : k) ^ 2 * h +
          ((c + ⟨c₀, hc₀⟩ : line m α) : k) * (h : k) ^ 2) =
            - sgn m ((c : k) ^ 2 * h + c * (h : k) ^ 2) := by
        rw [← mul_neg_one, ← h₀, ← sgn_add]
        · congr 1
          push_cast
          linear_combination (c : k) * c₀ * h * CharTwo.two_eq_zero (R := k)
        · rw [add_pow_four, mul_comm, mul_sq_pow hα h.2 c.2, mul_sq_pow hα c.2 h.2]
        · rw [add_pow_four, mul_comm, mul_sq_pow hα h.2 hc₀, mul_sq_pow hα hc₀ h.2]
      simp only [Equiv.coe_addRight, h₃, sum_neg_distrib] at this
      rw [show ∑ c : line m α, sgn m ((c : k) ^ 2 * h + c * (h : k) ^ 2) = 0 by linarith, mul_zero]
  rw [h₁, sum_congr rfl fun h _ ↦ h₂ h, sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul,
    mul_comm, Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [IsAlgClosed k] [CharP k 2] in
theorem pow_four_eq {h : k} (h4 : h ^ 4 = h) (n : ℕ) : h ^ 4 ^ n = h := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, h4]

theorem cubeSum_one_sq (hm : m ≠ 0) : cubeSum m (1 : k) ^ 2 = 4 ^ (m + 1) := by
  have e : {h : line m (1 : k) // (h : k) ^ 4 = h} ≃ line 1 (1 : k) :=
    { toFun h := ⟨h.1, by simpa [mem_line] using h.2⟩
      invFun h := ⟨⟨h, by
        have := h.2
        rw [mem_line, one_mul, pow_one] at this
        rw [mem_line, one_mul, pow_four_eq this]⟩,
        by simpa only [mem_line, one_mul, pow_one] using h.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [cubeSum_sq hm (one_pow 3), Nat.card_congr e, card_line one_ne_zero one_ne_zero]
  push_cast
  ring

theorem cubeSum_sq_of_ne_one (hm : m ≠ 0) (hα : α ^ 3 = 1) (h1 : α ≠ 1) :
    cubeSum m α ^ 2 = 4 ^ m := by
  have : Unique {h : line m α // (h : k) ^ 4 = h} :=
    { default := ⟨0, by simp⟩
      uniq h := by
        refine Subtype.ext (Subtype.ext ?_)
        by_contra h0
        have := h.1.2
        rw [mem_line, pow_four_eq h.2] at this
        exact h1 (mul_right_cancel₀ h0 (by rw [this, one_mul])) }
  rw [cubeSum_sq hm hα, Nat.card_unique, Nat.cast_one, mul_one]

/-! ### Points of the curve -/

/-- The solutions of `s² + s = u³` with `s` in the field with `4 ^ m` elements and `u` in the line.
-/
def Points (m : ℕ) (α : k) : Type _ :=
  {p : k × k // p.1 ∈ line m α ∧ p.2 ^ 4 ^ m = p.2 ∧ p.2 ^ 2 + p.2 = p.1 ^ 3}

omit [IsAlgClosed k] in
theorem eq_or_eq_of_sq_add {s x t : k} (hs : s ^ 2 + s = t) (hx : x ^ 2 + x = t) :
    x = s ∨ x = s + 1 := by
  have : (x - s) * (x - (s + 1)) = 0 := by
    linear_combination hx - hs - (x + s * x - s ^ 2 - s) * CharTwo.two_eq_zero (R := k)
  simpa [sub_eq_zero] using this

omit [IsAlgClosed k] in
instance (t e : k) : Finite {s : k // s ^ 4 ^ m = s + e ∧ s ^ 2 + s = t} := by
  by_cases h : ∃ s : k, s ^ 2 + s = t
  · obtain ⟨s, hs⟩ := h
    exact Set.Finite.subset (Set.toFinite {s, s + 1}) fun x hx ↦ eq_or_eq_of_sq_add hs hx.2
  · have : IsEmpty {s : k // s ^ 4 ^ m = s + e ∧ s ^ 2 + s = t} := ⟨fun s ↦ h ⟨s, s.2.2⟩⟩
    infer_instance

omit [CharP k 2] in
/-- The equation `s² + s = t` has a solution. -/
theorem exists_sq_add (t : k) : ∃ s : k, s ^ 2 + s = t := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (X ^ 2 + (X + C (-t))) (by
    rw [degree_add_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    · norm_num
    · rw [degree_X_add_C]
      norm_num)
  have : s ^ 2 + (s + -t) = 0 := by simpa using hs
  exact ⟨s, by linear_combination this⟩

/-- The power with exponent `4 ^ m` moves the solutions of `s² + s = t` by the trace of `t`. -/
theorem card_sq_add_eq [DecidableEq k] (t e : k) :
    Nat.card {s : k // s ^ 4 ^ m = s + e ∧ s ^ 2 + s = t} = if tr m t = e then 2 else 0 := by
  have h (x : k) (hx : x ^ 2 + x = t) : x ^ 4 ^ m = x + e ↔ tr m t = e := by
    rw [← hx, tr_sq_add]
    exact ⟨fun h ↦ by linear_combination h + x * CharTwo.two_eq_zero (R := k),
      fun h ↦ by linear_combination h - x * CharTwo.two_eq_zero (R := k)⟩
  split_ifs with h'
  · obtain ⟨s, hs⟩ := exists_sq_add t
    rw [Nat.subtype_card {s, s + 1}, card_pair (by simp)]
    intro x
    rw [mem_insert, mem_singleton]
    refine ⟨fun hx ↦ ?_, fun hx ↦ eq_or_eq_of_sq_add hs hx.2⟩
    have hx : x ^ 2 + x = t := by
      obtain rfl | rfl := hx
      · exact hs
      · linear_combination hs + (s + 1) * CharTwo.two_eq_zero (R := k)
    exact ⟨(h x hx).2 h', hx⟩
  · have : IsEmpty {s : k // s ^ 4 ^ m = s + e ∧ s ^ 2 + s = t} :=
      ⟨fun s ↦ h' ((h s s.2.2).1 s.2.1)⟩
    exact Nat.card_of_isEmpty

theorem finite_line (hm : m ≠ 0) (hα : α ^ 3 = 1) : Finite (line m α) :=
  Nat.finite_of_card_ne_zero (by
    rw [card_line (by rintro rfl; simp at hα) hm]
    positivity)

/-- The points of the curve with given first coordinate. -/
def pointsEquiv (m : ℕ) (α : k) :
    Points m α ≃ Σ u : line m α, {s : k // s ^ 4 ^ m = s + 0 ∧ s ^ 2 + s = (u : k) ^ 3} where
  toFun p := ⟨⟨p.1.1, p.2.1⟩, p.1.2, by simpa using p.2.2⟩
  invFun p := ⟨(p.1, p.2), p.1.2, by simpa using p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_points (hm : m ≠ 0) (hα : α ^ 3 = 1) : Finite (Points m α) :=
  have := finite_line hm hα
  .of_equiv _ (pointsEquiv m α).symm

/-- The number of points of the curve. -/
theorem card_points (hm : m ≠ 0) (hα : α ^ 3 = 1) :
    (Nat.card (Points m α) : ℤ) = 4 ^ m + cubeSum m α := by
  classical
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα
  have hc := card_line (k := k) hα0 hm
  have := finite_line hm hα
  let _ := Fintype.ofFinite (line m α)
  have h (u : line m α) : ((if tr m ((u : k) ^ 3) = 0 then 2 else 0 : ℕ) : ℤ) =
      1 + sgn m ((u : k) ^ 3) := by
    rw [sgn]
    split_ifs <;> simp
  rw [Nat.card_congr (pointsEquiv m α), Nat.card_sigma, cubeSum, finsum_eq_sum_of_fintype,
    Nat.cast_sum, sum_congr rfl fun u _ ↦ (congrArg _ (card_sq_add_eq _ _)).trans (h u),
    sum_add_distrib, sum_const, card_univ, ← Nat.card_eq_fintype_card, hc]
  simp

omit [CharP k 2] in
/-- There is a primitive cube root of unity. -/
theorem exists_omega : ∃ ω : k, ω ^ 2 + ω + 1 = 0 := by
  obtain ⟨s, hs⟩ := exists_sq_add (-1 : k)
  exact ⟨s, by rw [hs, neg_add_cancel]⟩

/-- The number of points of the curve is two modulo three, since a cube root of unity acts on it
with two fixed points. -/
theorem card_points_modEq (hm : m ≠ 0) (hα : α ^ 3 = 1) : Nat.card (Points m α) ≡ 2 [MOD 3] := by
  classical
  obtain ⟨ω, hω⟩ := exists_omega (k := k)
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have h4 : ω ^ 4 = ω := by linear_combination ω * h3
  have := finite_points hm hα
  let _ := Fintype.ofFinite (Points m α)
  let f : Function.End (Points m α) := fun p ↦ ⟨(ω * p.1.1, p.1.2), by
    have := p.2.1
    rw [mem_line] at this ⊢
    rw [mul_pow, pow_four_eq h4]
    linear_combination ω * this, p.2.2.1, by
    rw [p.2.2.2]
    linear_combination - p.1.1 ^ 3 * h3⟩
  have hf : f ^ 3 ^ 1 = 1 := by
    funext p
    refine Subtype.ext (Prod.ext ?_ rfl)
    change ω * (ω * (ω * p.1.1)) = p.1.1
    linear_combination p.1.1 * h3
  have := Equiv.Perm.card_fixedPoints_modEq hf
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at this
  have h0 (p : f.fixedPoints) : p.1.1.1 = 0 := by
    have h : ω * p.1.1.1 = p.1.1.1 := congrArg (fun q : Points m α ↦ q.1.1) p.2
    by_contra h0
    obtain rfl : ω = 1 := mul_right_cancel₀ h0 (by rw [h, one_mul])
    exact one_ne_zero (α := k) (by linear_combination hω - CharTwo.two_eq_zero (R := k))
  have e : f.fixedPoints ≃ {s : k // s ^ 4 ^ m = s + 0 ∧ s ^ 2 + s = 0} :=
    { toFun p := ⟨p.1.1.2, by simpa using p.1.2.2.1, by simpa [h0 p] using p.1.2.2.2⟩
      invFun s := ⟨⟨(0, s), zero_mem _, by simpa using s.2.1, by simpa using s.2.2⟩,
        Subtype.ext (Prod.ext (mul_zero ω) rfl)⟩
      left_inv p := Subtype.ext (Subtype.ext (Prod.ext (h0 p).symm rfl))
      right_inv _ := rfl }
  rwa [Nat.card_congr e, card_sq_add_eq, if_pos (by simp [tr])] at this

/-- An integer that is one modulo three is determined by its square. -/
theorem eq_neg_two_pow {S : ℤ} {n : ℕ} (h : S ^ 2 = 4 ^ n) (h3 : S ≡ 1 [ZMOD 3]) :
    S = (-2) ^ n := by
  have : S ^ 2 = ((-2) ^ n) ^ 2 := by
    rw [h, ← pow_mul, mul_comm, pow_mul]
    norm_num
  obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.1 this
  · exact h
  · have h2 : (-2 : ℤ) ^ n ≡ 1 [ZMOD 3] := by
      simpa using (show (-2 : ℤ) ≡ 1 [ZMOD 3] from rfl).pow n
    have := h3.symm.trans (h ▸ h2.neg)
    exact absurd this (by decide)

theorem cubeSum_modEq (hm : m ≠ 0) (hα : α ^ 3 = 1) : cubeSum m α ≡ 1 [ZMOD 3] := by
  have h := (Int.natCast_modEq_iff.2 (card_points_modEq hm hα))
  have h4 : (4 : ℤ) ^ m ≡ 1 [ZMOD 3] := by simpa using (show (4 : ℤ) ≡ 1 [ZMOD 3] from rfl).pow m
  rw [card_points hm hα] at h
  simpa using h.sub h4

/-- The number of points over the field with `4 ^ m` elements. -/
theorem card_points_one (hm : m ≠ 0) :
    (Nat.card (Points m (1 : k)) : ℤ) = 4 ^ m + (-2) ^ (m + 1) := by
  rw [card_points hm (one_pow 3),
    eq_neg_two_pow (cubeSum_one_sq hm) (cubeSum_modEq hm (one_pow 3))]

/-- The number of points of the twisted curve. -/
theorem card_points_of_ne_one (hm : m ≠ 0) (hα : α ^ 3 = 1) (h1 : α ≠ 1) :
    (Nat.card (Points m α) : ℤ) = 4 ^ m + (-2) ^ m := by
  rw [card_points hm hα, eq_neg_two_pow (cubeSum_sq_of_ne_one hm hα h1) (cubeSum_modEq hm hα)]

end ComplementaryLemmas.DeligneLusztig
