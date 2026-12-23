import Canon.Lemmas.ComparisonTheorems.BasicClassical.EvenRootPairing
import Canon.Lemmas.ComparisonTheorems.BasicClassical.IsotropicRootSpace
import Canon.Lemmas.ComparisonTheorems.BasicClassical.TrivialCentre

/-!
# Root spaces of dimension two

The root spaces of a finite-dimensional simple metrized Lie superalgebra are lines, unless its roots
are those of `psl(2|2)`: for orthogonal vectors `c`, `c'` with `(c', c') = -(c, c) ≠ 0` the even
roots are `±2 c`, `±2 c'`, the odd roots are `±c ± c'`, and the root spaces of the odd roots have
dimension two.  Nothing is assumed about the Killing form.

## Main definitions and results

* `ComparisonTheorems.BasicClassical.HasPslTwoRoots`: the roots are those of `psl(2|2)`.
* `ComparisonTheorems.BasicClassical.forall_line_or_hasPslTwoRoots`: the alternative.
-/

namespace ComparisonTheorems.BasicClassical

open LieSuperalgebraB Module Set

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}

/-- The roots of `g` with respect to `H` are those of **`psl(2|2)`**: for orthogonal linear forms
`c`, `c'` on `H` with `(c', c') = -(c, c) ≠ 0`, the even roots are `±2 c`, `±2 c'` and the odd roots
are `±c ± c'`, with root spaces of dimension two. -/
structure HasPslTwoRoots (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (H : Submodule K L) (c c' : Dual K H) : Prop where
  form_self_ne_zero : weightForm B H c c ≠ 0
  form_self_eq_neg : weightForm B H c' c' = -weightForm B H c c
  form_eq_zero : weightForm B H c c' = 0
  mem_even_iff : ∀ v : Dual K H, v ∈ g.rootSet H 0 ↔
    ∃ s : K, IsSign s ∧ (v = (2 * s) • c ∨ v = (2 * s) • c')
  mem_odd_iff : ∀ v : Dual K H, v ∈ g.rootSet H 1 ↔
    ∃ s t : K, IsSign s ∧ IsSign t ∧ v = s • c + t • c'
  finrank_eq_two : ∀ v ∈ g.rootSet H 1, finrank K (g.weightSpace H v) = 2

variable [CharZero K] [FiniteDimensional K L]

/-! ### Lengths of even roots -/

/-- Two even roots that are not orthogonal have lengths of the same sign: their quotient is a
positive rational number. -/
theorem exists_nat_mul_eq_mul (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {e f : Dual K H} (he : e ∈ g.rootSet H 0)
    (hf : f ∈ g.rootSet H 0) (hef : weightForm B H e f ≠ 0) :
    ∃ m n : ℕ, m ≠ 0 ∧ n ≠ 0 ∧ (m : K) * weightForm B H f f = n * weightForm B H e e := by
  by_cases h1 : e = f
  · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h1]⟩
  by_cases h2 : e = -f
  · refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    rw [h2, weightForm_neg_right, hH.weightForm_neg_left h, neg_neg]
  have he0 := hH.weightForm_self_ne_zero h hz he.1 he.2
  have hf0 := hH.weightForm_self_ne_zero h hz hf.1 hf.2
  obtain ⟨m, n, hm, hn, hmn⟩ := cartan_mem_of_mem_rootSet hH h hz he hf h1 h2
  rw [apply_coroot, div_eq_iff hf0, hH.weightForm_comm h f e] at hm
  rw [apply_coroot, div_eq_iff he0] at hn
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hef (by push_cast at hm; linear_combination hm / 2)
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hmn
  have hpos : (0 < m ∧ 0 < n) ∨ (m < 0 ∧ n < 0) := by omega
  refine ⟨m.natAbs, n.natAbs, by omega, by omega, ?_⟩
  rcases hpos with h3 | h3
  · rw [Nat.cast_natAbs, Nat.cast_natAbs, abs_of_pos h3.1, abs_of_pos h3.2]
    linear_combination hn - hm
  · rw [Nat.cast_natAbs, Nat.cast_natAbs, abs_of_neg h3.1, abs_of_neg h3.2]
    push_cast
    linear_combination hm - hn

/-- An even root is orthogonal to one of two even roots of opposite lengths. -/
theorem weightForm_eq_zero_or_eq_zero (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {e f f' : Dual K H} (he : e ∈ g.rootSet H 0)
    (hf : f ∈ g.rootSet H 0) (hf' : f' ∈ g.rootSet H 0)
    (hff' : weightForm B H f' f' = -weightForm B H f f) :
    weightForm B H e f = 0 ∨ weightForm B H e f' = 0 := by
  by_contra! hcon
  obtain ⟨m, n, hm, hn, hmn⟩ := exists_nat_mul_eq_mul hH h hz he hf hcon.1
  obtain ⟨m', n', hm', hn', hmn'⟩ := exists_nat_mul_eq_mul hH h hz he hf' hcon.2
  rw [hff'] at hmn'
  have h1 : ((m * n' + m' * n : ℕ) : K) * weightForm B H f f = 0 := by
    push_cast
    linear_combination (n' : K) * hmn - (n : K) * hmn'
  refine (mul_ne_zero (Nat.cast_ne_zero.2 ?_) (hH.weightForm_self_ne_zero h hz hf.1 hf.2)) h1
  have h2 := Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn')
  omega

/-- Two even roots of the same length that pair to this length are equal. -/
theorem eq_of_weightForm_eq (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {e f : Dual K H} (he : e ∈ g.rootSet H 0)
    (hf : f ∈ g.rootSet H 0) (hef : weightForm B H e f = weightForm B H e e)
    (hff : weightForm B H f f = weightForm B H e e) : e = f := by
  have he0 := hH.weightForm_self_ne_zero h hz he.1 he.2
  by_contra h1
  by_cases h2 : e = -f
  · rw [h2, weightForm_neg_right, hH.weightForm_neg_left h, neg_neg] at hef
    exact he0 (by rw [← hff]; linear_combination -hef / 2)
  obtain ⟨m, n, hm, hn, hmn⟩ := cartan_mem_of_mem_rootSet hH h hz he hf h1 h2
  rw [apply_coroot, hH.weightForm_comm h f e, hef, hff, mul_div_assoc, div_self he0, mul_one] at hm
  rw [apply_coroot, hef, mul_div_assoc, div_self he0, mul_one] at hn
  have hm2 : m = 2 := by exact_mod_cast hm.symm
  have hn2 : n = 2 := by exact_mod_cast hn.symm
  simp [hm2, hn2] at hmn

/-! ### The roots not orthogonal to an isotropic root of higher multiplicity -/

section Roots

variable {a c : Dual K H}

/-- Let `a` be an isotropic root and `c`, `c + 2 a` even roots not orthogonal to `a`.  Every even
root `e` not orthogonal to `a` for which `e + 2 a` is an even root is `c` or `-(c + 2 a)`. -/
theorem eq_or_eq_neg_of_add_two_smul (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) (ha : a ∈ g.rootSet H 1)
    (haa : weightForm B H a a = 0) (hac : weightForm B H a c ≠ 0) (hc : c ∈ g.rootSet H 0)
    (hc' : c + (2 : K) • a ∈ g.rootSet H 0) {e : Dual K H} (hae : weightForm B H a e ≠ 0)
    (he : e ∈ g.rootSet H 0) (he' : e + (2 : K) • a ∈ g.rootSet H 0) :
    e = c ∨ e = -(c + (2 : K) • a) := by
  have hcc := (eq_two_or_eq_neg_two_of_isotropic hH h hz haa ha.2 two_ne_zero hac hc.2 hc'.2).2
  have hee := (eq_two_or_eq_neg_two_of_isotropic hH h hz haa ha.2 two_ne_zero hae he.2 he'.2).2
  have key : ∀ u v : Dual K H, ∀ s t : K, weightForm B H (u + s • a) (v + t • a) =
      weightForm B H u v + t * weightForm B H a u + s * weightForm B H a v := fun u v s t ↦ by
    simp only [← hH.weightBilin_apply h, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    simp only [hH.weightBilin_apply h, haa, hH.weightForm_comm h u a]
    ring
  have hlc : weightForm B H (c + (2 : K) • a) (c + (2 : K) • a) = -weightForm B H c c := by
    rw [key]
    linear_combination 2 * hcc
  have hle : weightForm B H (e + (2 : K) • a) (e + (2 : K) • a) = -weightForm B H e e := by
    rw [key]
    linear_combination 2 * hee
  have hec' : weightForm B H e (c + (2 : K) • a) = weightForm B H e c - weightForm B H e e := by
    have h1 := key e c 0 2
    rw [zero_smul, add_zero] at h1
    rw [h1]
    linear_combination hee
  have hce' : weightForm B H c (e + (2 : K) • a) = weightForm B H e c - weightForm B H c c := by
    have h1 := key c e 0 2
    rw [zero_smul, add_zero] at h1
    rw [h1, hH.weightForm_comm h c e]
    linear_combination hcc
  by_cases hp : weightForm B H e c = 0
  · have hlen : weightForm B H c c = -weightForm B H e e := by
      rcases weightForm_eq_zero_or_eq_zero hH h hz he' hc hc' hlc with h1 | h1
      · rw [hH.weightForm_comm h, hce', hp, zero_sub, neg_eq_zero] at h1
        exact absurd h1 (hH.weightForm_self_ne_zero h hz hc.1 hc.2)
      · rw [key, hp] at h1
        linear_combination hcc + hee - h1
    refine Or.inr (eq_of_weightForm_eq hH h hz he (hH.neg_mem_rootSet h hc') ?_ ?_)
    · rw [weightForm_neg_right, hec', hp]
      ring
    · rw [weightForm_neg_right, hH.weightForm_neg_left h, hlc, hlen]
      ring
  · have h1 := (weightForm_eq_zero_or_eq_zero hH h hz he hc hc' hlc).resolve_left hp
    have h2 := (weightForm_eq_zero_or_eq_zero hH h hz hc he he' hle).resolve_left
      (by rwa [hH.weightForm_comm h])
    rw [hec'] at h1
    rw [hce'] at h2
    exact Or.inl (eq_of_weightForm_eq hH h hz he hc (by linear_combination h1)
      (by linear_combination h1 - h2))

variable (hstar : ∀ b : Dual K H, g.weightSpace H b ≠ ⊥ → weightForm B H a b ≠ 0 →
  ∃ t : K, g.weightSpace H (b + t • a) ⊓ g.part 0 ≠ ⊥ ∧
    g.weightSpace H (b + (t + 2) • a) ⊓ g.part 0 ≠ ⊥)

include hstar

/-- Let `a` be an isotropic root such that for every root `b` not orthogonal to `a` there are even
roots `b + t a` and `b + (t + 2) a`, and let `c`, `c + 2 a` be two such even roots.  Then the even
roots not orthogonal to `a` are `±c` and `±(c + 2 a)`. -/
theorem eq_of_mem_rootSet_zero (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) (ha : a ∈ g.rootSet H 1)
    (haa : weightForm B H a a = 0) (hac : weightForm B H a c ≠ 0) (hc : c ∈ g.rootSet H 0)
    (hc' : c + (2 : K) • a ∈ g.rootSet H 0) {e : Dual K H} (hae : weightForm B H a e ≠ 0)
    (he : e ∈ g.rootSet H 0) :
    e = c ∨ e = -c ∨ e = c + (2 : K) • a ∨ e = -(c + (2 : K) • a) := by
  have hne : ∀ s : K, e + s • a ≠ 0 := fun s h0 ↦ hae (by
    have h1 := weightForm_add_right B H a e (s • a)
    rwa [h0, weightForm_zero_right, weightForm_smul_right, haa, mul_zero, add_zero, eq_comm] at h1)
  obtain ⟨t, h1, h2⟩ := hstar e (weightSpace_ne_bot_of_mem_rootSet he) hae
  by_cases ht : t = 0
  · rw [ht, zero_add] at h2
    rcases eq_or_eq_neg_of_add_two_smul hH h hz ha haa hac hc hc' hae he ⟨hne 2, h2⟩ with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inr (Or.inr h3))
  rcases (eq_two_or_eq_neg_two_of_isotropic hH h hz haa ha.2 ht hae he.2 h1).1 with rfl | rfl
  · rcases (eq_two_or_eq_neg_two_of_isotropic hH h hz haa ha.2 (by norm_num) hae he.2 h2).1 with
      h3 | h3
    · norm_num at h3
    · norm_num at h3
  · have h3 : -e + (2 : K) • a ∈ g.rootSet H 0 := by
      rw [show -e + (2 : K) • a = -(e + (-2 : K) • a) by module]
      exact hH.neg_mem_rootSet h ⟨hne (-2), h1⟩
    rcases eq_or_eq_neg_of_add_two_smul hH h hz ha haa hac hc hc'
      (by rwa [weightForm_neg_right, neg_ne_zero]) (hH.neg_mem_rootSet h he) h3 with h4 | h4
    · exact Or.inr (Or.inl (neg_eq_iff_eq_neg.1 h4))
    · exact Or.inr (Or.inr (Or.inl (neg_injective h4)))

/-- In the situation of `eq_of_mem_rootSet_zero`, the odd roots not orthogonal to `a` are
`±(c + a)`. -/
theorem eq_of_mem_rootSet_one (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) (ha : a ∈ g.rootSet H 1)
    (haa : weightForm B H a a = 0) (hac : weightForm B H a c ≠ 0) (hc : c ∈ g.rootSet H 0)
    (hc' : c + (2 : K) • a ∈ g.rootSet H 0) {b : Dual K H} (hab : weightForm B H a b ≠ 0)
    (hb : b ∈ g.rootSet H 1) : b = c + a ∨ b = -(c + a) := by
  have hcc := (eq_two_or_eq_neg_two_of_isotropic hH h hz haa ha.2 two_ne_zero hac hc.2 hc'.2).2
  have hcc0 := hH.weightForm_self_ne_zero h hz hc.1 hc.2
  have hlen : ∀ s : K, weightForm B H (c + s • a) (c + s • a) = (1 - s) * weightForm B H c c :=
    fun s ↦ by
      simp only [← hH.weightBilin_apply h, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      simp only [hH.weightBilin_apply h, haa, hH.weightForm_comm h c a]
      linear_combination s * hcc
  have hneg : ∀ u : Dual K H, weightForm B H (-u) (-u) = weightForm B H u u := fun u ↦ by
    rw [weightForm_neg_right, hH.weightForm_neg_left h, neg_neg]
  have hb4 : weightForm B H b b = 0 ∨ 4 * weightForm B H b b = weightForm B H c c ∨
      4 * weightForm B H b b = -weightForm B H c c := by
    by_cases hbb : weightForm B H b b = 0
    · exact Or.inl hbb
    have h1 := hH.weightSpace_add_self_inf_part_zero_ne_bot h hbb hb.2
    rw [← two_smul K b] at h1
    have h2 : weightForm B H ((2 : K) • b) ((2 : K) • b) = 4 * weightForm B H b b := by
      rw [hH.weightForm_smul_smul h]
      ring
    rw [← h2]
    rcases eq_of_mem_rootSet_zero hstar hH h hz ha haa hac hc hc' (e := (2 : K) • b)
      (by rw [weightForm_smul_right]; exact mul_ne_zero two_ne_zero hab)
      ⟨smul_ne_zero two_ne_zero hb.1, h1⟩ with h3 | h3 | h3 | h3
    · exact Or.inr (Or.inl (by rw [h3]))
    · exact Or.inr (Or.inl (by rw [h3, hneg]))
    · exact Or.inr (Or.inr (by rw [h3, hlen]; ring))
    · exact Or.inr (Or.inr (by rw [h3, hneg, hlen]; ring))
  -- the lengths of `c - a` and `c + 3 a` do not occur
  have hexcl : ∀ k : K, (k = 2 ∨ k = -2) → weightForm B H b b ≠ k * weightForm B H c c := by
    intro k hk h1
    rw [h1] at hb4
    rcases hk with rfl | rfl <;> rcases hb4 with h2 | h2 | h2
    · exact hcc0 (by linear_combination h2 / 2)
    · exact hcc0 (by linear_combination h2 / 7)
    · exact hcc0 (by linear_combination h2 / 9)
    · exact hcc0 (by linear_combination -h2 / 2)
    · exact hcc0 (by linear_combination -h2 / 9)
    · exact hcc0 (by linear_combination -h2 / 7)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha.2
  obtain ⟨y, P⟩ := IsOddPair.exists_of_mem hH h hx.1 hx.2 hx0
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hab' : ∀ s : K, weightForm B H a (b + s • a) = weightForm B H a b := fun s ↦ by
    rw [weightForm_add_right, weightForm_smul_right, haa, mul_zero, add_zero]
  obtain ⟨s, hs, h1⟩ : ∃ s : K, (s = 1 ∨ s = -1) ∧ b + s • a ∈ g.rootSet H 0 := by
    have hne : ∀ s : K, b + s • a ≠ 0 := fun s h0 ↦ hab (by
      rw [← hab' s, h0, weightForm_zero_right])
    rcases P.weightSpace_add_or_sub_inf_part_ne_bot hH h hab hb.2 with h1 | h1
    · exact ⟨1, Or.inl rfl, hne 1, by rwa [one_smul, ← h11]⟩
    · exact ⟨-1, Or.inr rfl, hne (-1), by
        rwa [show b + (-1 : K) • a = b - a by module, ← h11]⟩
  have hsub : ∀ e : Dual K H, b + s • a = e → b = e + (-s) • a := fun e he ↦ by
    rw [← he]
    module
  rcases eq_of_mem_rootSet_zero hstar hH h hz ha haa hac hc hc' (by rwa [hab']) h1 with
    h2 | h2 | h2 | h2 <;> rcases hs with rfl | rfl
  · refine absurd ?_ (hexcl 2 (Or.inl rfl))
    rw [hsub _ h2, hlen]
    ring
  · exact Or.inl (by rw [hsub _ h2]; module)
  · exact Or.inr (by rw [hsub _ h2]; module)
  · refine absurd ?_ (hexcl 2 (Or.inl rfl))
    rw [hsub _ h2, show -c + -(-1 : K) • a = -(c + (-1 : K) • a) by module, hneg, hlen]
    ring
  · exact Or.inl (by rw [hsub _ h2]; module)
  · refine absurd ?_ (hexcl (-2) (Or.inr rfl))
    rw [hsub _ h2, show c + (2 : K) • a + -(-1 : K) • a = c + (3 : K) • a by module, hlen]
    ring
  · refine absurd ?_ (hexcl (-2) (Or.inr rfl))
    rw [hsub _ h2, show -(c + (2 : K) • a) + -(1 : K) • a = -(c + (3 : K) • a) by module, hneg,
      hlen]
    ring
  · exact Or.inr (by rw [hsub _ h2]; module)

/-- In the situation of `eq_of_mem_rootSet_zero`, if the Lie superalgebra is simple, all its roots
are `±c`, `±(c + 2 a)`, `±a` and `±(c + a)`. -/
theorem exists_isSign_eq_smul (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) (hs : g.IsSimple)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) (ha : a ∈ g.rootSet H 1)
    (haa : weightForm B H a a = 0) (hac : weightForm B H a c ≠ 0) (hc : c ∈ g.rootSet H 0)
    (hc' : c + (2 : K) • a ∈ g.rootSet H 0) {j : ZMod 2} {b : Dual K H} (hb : b ∈ g.rootSet H j) :
    ∃ s : K, IsSign s ∧
      (b = s • c ∨ b = s • (c + (2 : K) • a) ∨ b = s • a ∨ b = s • (c + a)) := by
  have hcc := (eq_two_or_eq_neg_two_of_isotropic hH h hz haa ha.2 two_ne_zero hac hc.2 hc'.2).2
  have hcc0 := hH.weightForm_self_ne_zero h hz hc.1 hc.2
  have hca : a (coroot B H c) = -1 := by
    rw [apply_coroot, hcc, hH.weightForm_comm h c a]
    field_simp
  have hc2 : c (coroot B H c) = 2 := apply_coroot_self hcc0
  set S : Set (Dual K H) := {b | ∃ s : K, IsSign s ∧
    (b = s • c ∨ b = s • (c + (2 : K) • a) ∨ b = s • a ∨ b = s • (c + a))}
  -- a root not orthogonal to `a` is in the list
  have hmem : ∀ (i : ZMod 2) (v : Dual K H), v ∈ g.rootSet H i → weightForm B H a v ≠ 0 →
      v ∈ S := by
    intro i v hv hav
    have h1 : IsSign (1 : K) := Or.inl rfl
    have h2 : IsSign (-1 : K) := Or.inr rfl
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · rcases eq_of_mem_rootSet_zero hstar hH h hz ha haa hac hc hc' hav hv with h3 | h3 | h3 | h3
      · exact ⟨1, h1, Or.inl (by rw [h3, one_smul])⟩
      · exact ⟨-1, h2, Or.inl (by rw [h3]; module)⟩
      · exact ⟨1, h1, Or.inr (Or.inl (by rw [h3, one_smul]))⟩
      · exact ⟨-1, h2, Or.inr (Or.inl (by rw [h3]; module))⟩
    · rcases eq_of_mem_rootSet_one hstar hH h hz ha haa hac hc hc' hav hv with h3 | h3
      · exact ⟨1, h1, Or.inr (Or.inr (Or.inr (by rw [h3, one_smul])))⟩
      · exact ⟨-1, h2, Or.inr (Or.inr (Or.inr (by rw [h3]; module)))⟩
  -- the roots outside the list are orthogonal to `a` and to `c`
  have hout : ∀ (i : ZMod 2) (v : Dual K H), v ∈ g.rootSet H i → v ∉ S →
      weightForm B H a v = 0 ∧ weightForm B H c v = 0 := by
    intro i v hv hvS
    have h1 : weightForm B H a v = 0 := by
      by_contra h1
      exact hvS (hmem i v hv h1)
    refine ⟨h1, ?_⟩
    by_contra h2
    obtain ⟨w, hw⟩ : ∃ w, w = v - v (coroot B H c) • c := ⟨_, rfl⟩
    have hwr : w ∈ g.rootSet H i := hw ▸ sub_smul_mem_rootSet hH h hz hc hv
    have hvc : v (coroot B H c) ≠ 0 := by
      rw [apply_coroot]
      exact div_ne_zero (mul_ne_zero two_ne_zero h2) hcc0
    have hwc : v = w - w (coroot B H c) • c := by
      rw [hw, LinearMap.sub_apply, LinearMap.smul_apply, hc2, smul_eq_mul]
      module
    obtain ⟨s, hs, h3 | h3 | h3 | h3⟩ := hmem i w hwr (by
      rw [hw, sub_eq_add_neg, weightForm_add_right, weightForm_neg_right, weightForm_smul_right, h1,
        zero_add, neg_ne_zero]
      exact mul_ne_zero hvc hac)
    all_goals
      rw [h3] at hwc
      simp only [LinearMap.smul_apply, LinearMap.add_apply, hc2, hca, smul_eq_mul] at hwc
    · exact hvS ⟨-s, hs.neg, Or.inl (by rw [hwc]; module)⟩
    · exact hvS ⟨s, hs, Or.inr (Or.inl (by rw [hwc]; module))⟩
    · exact hvS ⟨s, hs, Or.inr (Or.inr (Or.inr (by rw [hwc]; module)))⟩
    · exact hvS ⟨s, hs, Or.inr (Or.inr (Or.inl (by rw [hwc]; module)))⟩
  refine hH.mem_of_orthogonal h hs hz S (fun u hu _ _ v hvS hv0 hv ↦ ?_)
    (⟨1, Or.inl rfl, Or.inl (one_smul K c).symm⟩ : c ∈ S) hc.1
    (weightSpace_ne_bot_of_mem_rootSet hc) hb.1 (weightSpace_ne_bot_of_mem_rootSet hb)
  obtain ⟨i, hvi⟩ : ∃ i : ZMod 2, v ∈ g.rootSet H i :=
    (hH.mem_rootSet_union_iff.2 ⟨hv0, hv⟩).elim (fun h1 ↦ ⟨0, h1⟩) fun h1 ↦ ⟨1, h1⟩
  obtain ⟨h1, h2⟩ := hout i v hvi hvS
  obtain ⟨s, -, rfl | rfl | rfl | rfl⟩ := hu <;>
    simp only [hH.weightForm_smul_left h, hH.weightForm_add_left h, h1, h2, mul_zero, add_zero]

end Roots

/-! ### Multiplicities -/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- For an even root `e` on whose coroot `b` takes the value `-1`, some root vector of `e` kills no
non-zero vector of weight `b`. -/
theorem exists_bracket_ne_zero (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {e b : Dual K H} (he : e ∈ g.rootSet H 0)
    (hb : b (coroot B H e) = -1) :
    ∃ x ∈ g.weightSpace H e, ∀ v ∈ g.weightSpace H b, v ≠ 0 → g.bracket x v ≠ 0 := by
  obtain ⟨x, y, hx, -, -, t⟩ := hH.exists_isSl2Triple h hz he.1 he.2
  refine ⟨x, hx.1, fun v hv hv0 hxv ↦ ?_⟩
  obtain ⟨n, hn⟩ := (⟨hv0, by rw [Module.End.lie_apply, hv (coroot B H e), hb], hxv⟩ :
    t.HasPrimitiveVectorWith v (-1 : K)).exists_nat
  have h1 : ((n + 1 : ℕ) : K) = 0 := by
    push_cast
    rw [← hn]
    ring
  exact absurd (Nat.cast_eq_zero.1 h1) (Nat.succ_ne_zero n)

/-- The dimension of the weight space does not drop from `b` to `b + e`, for an even root `e` on
whose coroot `b` takes the value `-1`. -/
theorem finrank_weightSpace_le_add (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {e b : Dual K H} (he : e ∈ g.rootSet H 0)
    (hb : b (coroot B H e) = -1) :
    finrank K (g.weightSpace H b) ≤ finrank K (g.weightSpace H (b + e)) := by
  obtain ⟨x, hx, hx0⟩ := exists_bracket_ne_zero hH h hz he hb
  have hmaps : ∀ v ∈ g.weightSpace H b, g.bracket x v ∈ g.weightSpace H (b + e) := fun v hv ↦ by
    rw [add_comm]
    exact g.bracket_mem_weightSpace hH.le_part_zero hx hv
  refine LinearMap.finrank_le_finrank_of_injective (f := (g.bracket x).restrict hmaps)
    ((injective_iff_map_eq_zero _).2 fun v hv ↦ ?_)
  by_contra hv0
  exact hx0 v v.2 (fun h0 ↦ hv0 (Subtype.ext h0)) (congrArg Subtype.val hv)

/-- Let `a` be an isotropic root and `c`, `c + 2 a` even roots with `(a, c) ≠ 0`, such that `c - a`
is not a root.  Then the root space of `a` has dimension at most two. -/
theorem finrank_weightSpace_le_two (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {a c : Dual K H} (ha : a ∈ g.rootSet H 1)
    (haa : weightForm B H a a = 0) (hac : weightForm B H a c ≠ 0) (hc : c ∈ g.rootSet H 0)
    (hc' : c + (2 : K) • a ∈ g.rootSet H 0) (hca : g.weightSpace H (c - a) = ⊥) :
    finrank K (g.weightSpace H a) ≤ 2 := by
  have hodd := hH.weightSpace_le_part_one_of_weightForm_self_eq_zero h hz ha.1 haa
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc.2
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha.2
  obtain ⟨y, P⟩ := IsOddPair.exists_of_mem hH h hx.1 hx.2 hx0
  -- the vectors of weight `-a` kill `e`
  have hkill : ∀ w ∈ g.weightSpace H (-a), g.bracket w e = 0 := fun w hw ↦ by
    have h1 := g.bracket_mem_weightSpace hH.le_part_zero hw he.1
    rwa [neg_add_eq_sub, hca, Submodule.mem_bot] at h1
  have hxe : g.bracket x e ∈ g.weightSpace H (a + c) :=
    g.bracket_mem_weightSpace hH.le_part_zero hx.1 he.1
  let φ : g.weightSpace H a →ₗ[K] g.weightSpace H (c + (2 : K) • a) :=
    ((g.bracket.flip (g.bracket x e)).comp (g.weightSpace H a).subtype).codRestrict _ fun v ↦ by
      have h1 := g.bracket_mem_weightSpace hH.le_part_zero v.2 hxe
      rwa [show a + (a + c) = c + (2 : K) • a by module] at h1
  -- the kernel of this map is spanned by `x`
  have hker : finrank K (LinearMap.ker φ) ≤ 1 := by
    have hxx : g.bracket x x = 0 :=
      hH.bracket_eq_zero_of_weightForm_self_eq_zero h hz ha.1 haa (a := 1) (b := 1) (by norm_num)
        (by rw [one_smul]; exact hx.1) hx.2 (by rw [one_smul]; exact hx.1) hx.2
    refine finrank_le_one (⟨⟨x, hx.1⟩, Subtype.ext
      (g.bracket_bracket_eq_zero_of_bracket_self_eq_zero hx.2 hxx e)⟩ : LinearMap.ker φ)
      fun ⟨⟨v, hv⟩, hvφ⟩ ↦ ⟨B v y, Subtype.ext (Subtype.ext (sub_eq_zero.1 ?_).symm)⟩
    change v - B v y • x = 0
    replace hvφ : g.bracket v (g.bracket x e) = 0 := congrArg Subtype.val hvφ
    have hv' : v - B v y • x ∈ g.weightSpace H a :=
      Submodule.sub_mem _ hv (Submodule.smul_mem _ _ hx.1)
    have hye : g.bracket y (g.bracket x e) = weightForm B H a c • e := by
      have h1 := P.bracket_bracket_add_of_mem_weightSpace hH h he.1
      rwa [hkill y P.mem_right, map_zero, zero_add] at h1
    have h1 : g.bracket (v - B v y • x) e = 0 := by
      have h2 := g.bracket_bracket_apply_of_mem_part_one (hodd hv) P.odd_right (g.bracket x e)
      rw [hvφ, map_zero, add_zero, hye, hH.bracket_eq_form_smul_coweight h hv P.mem_right, map_smul,
        map_smul, LinearMap.smul_apply, hxe (coweight B H a), smul_comm] at h2
      have h3 : (a + c) (coweight B H a) = weightForm B H a c := by
        have h4 := weightForm_add_right B H a a c
        rwa [haa, zero_add] at h4
      rw [h3] at h2
      have h4 := smul_right_injective L hac h2
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, ← h4, sub_self]
    by_contra hne
    obtain ⟨w, Q⟩ := IsOddPair.exists_of_mem hH h hv' (hodd hv') hne
    exact he0 (Q.eq_zero_of_bracket_eq_zero hH h hac he.1 h1 (hkill w Q.mem_right))
  have h1 := φ.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range φ).finrank_le
  have h3 := hH.finrank_weightSpace_eq_one h hz hc'.1 hc'.2
  omega

/-- Let `a` be an isotropic root of multiplicity at least two of a simple Lie superalgebra, such
that for every root `b` not orthogonal to `a` there are even roots `b + t a` and `b + (t + 2) a`,
and let `c`, `c + 2 a` be two such even roots.  Then the roots are those of `psl(2|2)`. -/
theorem hasPslTwoRoots_of_isotropic (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hs : g.IsSimple) {a c : Dual K H} (hstar : ∀ b : Dual K H, g.weightSpace H b ≠ ⊥ →
      weightForm B H a b ≠ 0 → ∃ t : K, g.weightSpace H (b + t • a) ⊓ g.part 0 ≠ ⊥ ∧
        g.weightSpace H (b + (t + 2) • a) ⊓ g.part 0 ≠ ⊥)
    (ha : a ∈ g.rootSet H 1) (haa : weightForm B H a a = 0) (hac : weightForm B H a c ≠ 0)
    (hc : c ∈ g.rootSet H 0) (hc' : c + (2 : K) • a ∈ g.rootSet H 0)
    (hfin : 2 ≤ finrank K (g.weightSpace H a)) :
    HasPslTwoRoots g B H ((2 : K)⁻¹ • c) ((2 : K)⁻¹ • c + a) := by
  have hz : ∀ x : L, g.bracket x = 0 → x = 0 := fun x ↦ eq_zero_of_bracket_eq_zero hs
  have hcc := (eq_two_or_eq_neg_two_of_isotropic hH h hz haa ha.2 two_ne_zero hac hc.2 hc'.2).2
  have hcc0 := hH.weightForm_self_ne_zero h hz hc.1 hc.2
  have hca : weightForm B H c a = weightForm B H a c := hH.weightForm_comm h c a
  have hlen : ∀ s t : K, weightForm B H (s • c + t • a) (s • c + t • a) =
      s * (s - t) * weightForm B H c c := fun s t ↦ by
    simp only [← hH.weightBilin_apply h, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    simp only [hH.weightBilin_apply h, haa, hca]
    linear_combination s * t * hcc
  have hsmul : ∀ {j : ZMod 2} {u : Dual K H} {s : K}, u ∈ g.rootSet H j → IsSign s →
      s • u ∈ g.rootSet H j := by
    rintro j u s hu (rfl | rfl)
    · rwa [one_smul]
    · rw [show (-1 : K) • u = -u by module]
      exact hH.neg_mem_rootSet h hu
  have hac1 : a (coroot B H c) = -1 := by
    rw [apply_coroot, hcc, hca]
    field_simp
  have hca1 : c + a ∈ g.rootSet H 1 := by
    have h1 := sub_smul_mem_rootSet hH h hz hc ha
    rwa [hac1, show a - (-1 : K) • c = c + a by module] at h1
  have hall := fun (j : ZMod 2) (b : Dual K H) (hb : b ∈ g.rootSet H j) ↦
    exists_isSign_eq_smul hstar hH h hs hz ha haa hac hc hc' hb
  have hodd : ∀ v : Dual K H, v ∈ g.rootSet H 1 ↔
      ∃ s : K, IsSign s ∧ (v = s • a ∨ v = s • (c + a)) := by
    refine fun v ↦ ⟨fun hv ↦ ?_, ?_⟩
    · obtain ⟨s, hs, rfl | rfl | h1 | h1⟩ := hall 1 v hv
      · exact absurd hv (hH.notMem_rootSet_one h hz (hsmul hc hs))
      · exact absurd hv (hH.notMem_rootSet_one h hz (hsmul hc' hs))
      · exact ⟨s, hs, Or.inl h1⟩
      · exact ⟨s, hs, Or.inr h1⟩
    · rintro ⟨s, hs, rfl | rfl⟩
      · exact hsmul ha hs
      · exact hsmul hca1 hs
  have heven : ∀ v : Dual K H, v ∈ g.rootSet H 0 ↔
      ∃ s : K, IsSign s ∧ (v = s • c ∨ v = s • (c + (2 : K) • a)) := by
    refine fun v ↦ ⟨fun hv ↦ ?_, ?_⟩
    · obtain ⟨s, hs, h1 | h1 | rfl | rfl⟩ := hall 0 v hv
      · exact ⟨s, hs, Or.inl h1⟩
      · exact ⟨s, hs, Or.inr h1⟩
      · exact absurd (hsmul ha hs) (hH.notMem_rootSet_one h hz hv)
      · exact absurd (hsmul hca1 hs) (hH.notMem_rootSet_one h hz hv)
    · rintro ⟨s, hs, rfl | rfl⟩
      · exact hsmul hc hs
      · exact hsmul hc' hs
  -- the root spaces of the odd roots have the same dimension
  have hcoroot : ∀ e b : Dual K H, b (coroot B H (-e)) = -b (coroot B H e) := fun e b ↦ by
    rw [apply_coroot, apply_coroot, hH.weightForm_neg_left h, hH.weightForm_neg_left h,
      weightForm_neg_right, neg_neg, mul_neg, neg_div]
  have hval : a (coroot B H (c + (2 : K) • a)) = 1 ∧ c (coroot B H (c + (2 : K) • a)) = 0 := by
    have h1 := hlen 1 2
    rw [one_smul] at h1
    constructor
    · rw [apply_coroot, h1, hH.weightForm_add_left h, hH.weightForm_smul_left h, haa, hca, hcc]
      field_simp
      ring
    · rw [apply_coroot, hH.weightForm_add_left h, hH.weightForm_smul_left h, hcc]
      ring
  have hstep := fun {e b : Dual K H} (he : e ∈ g.rootSet H 0) (hb : b (coroot B H e) = -1) ↦
    finrank_weightSpace_le_add hH h hz he hb
  have h1 := hstep hc hac1
  have h2 := hstep (b := a + c) (hH.neg_mem_rootSet h hc')
    (by rw [hcoroot, LinearMap.add_apply, hval.1, hval.2, add_zero])
  have h3 := hstep (b := -a) (hH.neg_mem_rootSet h hc)
    (by rw [hcoroot, LinearMap.neg_apply, neg_neg, hac1])
  have h4 := hstep (b := -a + -c) hc'
    (by rw [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.neg_apply, hval.1, hval.2, neg_zero,
      add_zero])
  rw [show a + c + -(c + (2 : K) • a) = -a by module] at h2
  rw [show -a + -c + (c + (2 : K) • a) = a by module] at h4
  have h5 : finrank K (g.weightSpace H a) ≤ 2 := by
    refine finrank_weightSpace_le_two hH h hz ha haa hac hc hc' ?_
    by_contra hne
    have h6 : weightForm B H (c - a) (c - a) = 2 * weightForm B H c c := by
      have h7 := hlen 1 (-1)
      rw [show (1 : K) • c + (-1 : K) • a = c - a by module] at h7
      rw [h7]
      ring
    have h7 : ∀ s : K, IsSign s → ∀ u : Dual K H, c - a = s • u →
        weightForm B H u u = 2 * weightForm B H c c := fun s hs u hu ↦ by
      rw [← h6, hu, hH.weightForm_smul_smul h, hs.mul_self, one_mul]
    have h8 : c - a ≠ 0 := fun h0 ↦ mul_ne_zero two_ne_zero hcc0 (by
      rw [← h6, h0, weightForm_zero_right])
    obtain ⟨j, hj⟩ : ∃ j : ZMod 2, c - a ∈ g.rootSet H j :=
      (hH.mem_rootSet_union_iff.2 ⟨h8, hne⟩).elim (fun h9 ↦ ⟨0, h9⟩) fun h9 ↦ ⟨1, h9⟩
    obtain ⟨s, hs, h9 | h9 | h9 | h9⟩ := hall j _ hj
    · exact hcc0 (by linear_combination -h7 s hs _ h9)
    · have h10 := hlen 1 2
      rw [one_smul, h7 s hs _ h9] at h10
      exact hcc0 (by linear_combination h10 / 3)
    · exact hcc0 (by linear_combination (haa - h7 s hs _ h9) / 2)
    · have h10 := hlen 1 1
      rw [one_smul, one_smul, h7 s hs _ h9] at h10
      exact hcc0 (by linear_combination h10 / 2)
  refine ⟨?_, ?_, ?_, fun v ↦ ?_, fun v ↦ ?_, fun v hv ↦ ?_⟩
  · rw [hH.weightForm_smul_smul h]
    exact mul_ne_zero (by norm_num) hcc0
  · have h6 := hlen 2⁻¹ 1
    rw [one_smul] at h6
    rw [h6, hH.weightForm_smul_smul h]
    ring
  · rw [weightForm_add_right, hH.weightForm_smul_smul h, hH.weightForm_smul_left h, hca]
    linear_combination hcc / 4
  · rw [heven]
    refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
    rw [show (2 * s) • (2 : K)⁻¹ • c = s • c by module,
      show (2 * s) • ((2 : K)⁻¹ • c + a) = s • (c + (2 : K) • a) by module]
  · rw [hodd]
    constructor
    · rintro ⟨s, hs, rfl | rfl⟩
      · exact ⟨-s, s, hs.neg, hs, by module⟩
      · exact ⟨s, s, hs, hs, by module⟩
    · rintro ⟨s, t, rfl | rfl, rfl | rfl, rfl⟩
      · exact ⟨1, Or.inl rfl, Or.inr (by module)⟩
      · exact ⟨-1, Or.inr rfl, Or.inl (by module)⟩
      · exact ⟨1, Or.inl rfl, Or.inl (by module)⟩
      · exact ⟨-1, Or.inr rfl, Or.inr (by module)⟩
  · obtain ⟨s, rfl | rfl, rfl | rfl⟩ := (hodd v).1 hv
    · rw [one_smul]
      omega
    · rw [one_smul, add_comm]
      omega
    · rw [show (-1 : K) • a = -a by module]
      omega
    · rw [show (-1 : K) • (c + a) = -a + -c by module]
      omega

/-- The weight space of a linear form of non-zero length is zero or a line. -/
theorem exists_eq_smul_of_weightForm_self_ne_zero (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (hz : ∀ x : L, g.bracket x = 0 → x = 0) {a : Dual K H}
    (haa : weightForm B H a a ≠ 0) {v : L} (hv : v ∈ g.weightSpace H a) (hv0 : v ≠ 0) {w : L}
    (hw : w ∈ g.weightSpace H a) : ∃ k : K, w = k • v := by
  have ha : a ≠ 0 := fun h0 ↦ haa (by rw [h0, weightForm_zero_right])
  have h1 : finrank K (g.weightSpace H a) = 1 := by
    by_cases hev : g.weightSpace H a ⊓ g.part 0 = ⊥
    · exact hH.finrank_weightSpace_eq_one_of_mem_part_one h haa hv
        (hH.weightSpace_le_part_one_of_inf_part_zero_eq_bot hev hv) hv0
    · exact hH.finrank_weightSpace_eq_one h hz ha hev
  obtain ⟨k, hk⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : g.weightSpace H a)
    (fun h0 ↦ hv0 (congrArg Subtype.val h0))).1 h1 ⟨w, hw⟩
  exact ⟨k, (congrArg Subtype.val hk).symm⟩

/-- **Root spaces are lines, or the roots are those of `psl(2|2)`.**  In a finite-dimensional simple
Lie superalgebra over a field of characteristic zero with a metrizing form and a Cartan subspace,
the root spaces are lines, or the roots are those of `psl(2|2)`. -/
theorem forall_line_or_hasPslTwoRoots (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hs : g.IsSimple) :
    (∀ a : Dual K H, a ≠ 0 → ∀ v ∈ g.weightSpace H a, v ≠ 0 → ∀ w ∈ g.weightSpace H a,
      ∃ k : K, w = k • v) ∨ ∃ c c' : Dual K H, HasPslTwoRoots g B H c c' := by
  have hz : ∀ x : L, g.bracket x = 0 → x = 0 := fun x ↦ eq_zero_of_bracket_eq_zero hs
  rw [or_iff_not_imp_left]
  intro hcon
  push Not at hcon
  obtain ⟨a, ha0, x, hx, hx0, x', hx', hxx'⟩ := hcon
  have haa : weightForm B H a a = 0 := by
    by_contra haa
    obtain ⟨k, hk⟩ := exists_eq_smul_of_weightForm_self_ne_zero hH h hz haa hx hx0 hx'
    exact hxx' k hk
  have ha : a ∈ g.rootSet H 1 := ⟨ha0, (Submodule.ne_bot_iff _).2 ⟨x, ⟨hx,
    hH.weightSpace_le_part_one_of_weightForm_self_eq_zero h hz ha0 haa hx⟩, hx0⟩⟩
  have hstar := fun (b : Dual K H) (hb : g.weightSpace H b ≠ ⊥) (hab : weightForm B H a b ≠ 0) ↦
    exists_even_roots_of_forall_ne_smul hH h hz ha0 haa hx hx0 hx' hxx' hab hb
  obtain ⟨b, hb, hab⟩ := exists_weightForm_ne_zero hH h hz ha0
  obtain ⟨t, h1, h2⟩ := hstar b hb hab
  have hac : ∀ s : K, weightForm B H a (b + s • a) ≠ 0 := fun s ↦ by
    rwa [weightForm_add_right, weightForm_smul_right, haa, mul_zero, add_zero]
  have hne : ∀ s : K, b + s • a ≠ 0 := fun s h0 ↦ hac s (by rw [h0, weightForm_zero_right])
  refine ⟨_, _, hasPslTwoRoots_of_isotropic hH h hs hstar ha haa (hac t) ⟨hne t, h1⟩
    ⟨?_, by rwa [show b + t • a + (2 : K) • a = b + (t + 2) • a by module]⟩ ?_⟩
  · rw [show b + t • a + (2 : K) • a = b + (t + 2) • a by module]
    exact hne _
  · by_contra! hlt
    obtain ⟨v, hv⟩ := finrank_le_one_iff.1 (Nat.le_of_lt_succ hlt)
    obtain ⟨k, hk⟩ := hv ⟨x, hx⟩
    obtain ⟨k', hk'⟩ := hv ⟨x', hx'⟩
    replace hk : k • (v : L) = x := congrArg Subtype.val hk
    replace hk' : k' • (v : L) = x' := congrArg Subtype.val hk'
    have hk0 : k ≠ 0 := fun h0 ↦ hx0 (by rw [← hk, h0, zero_smul])
    exact hxx' (k' / k) (by rw [← hk, ← hk', smul_smul, div_mul_cancel₀ _ hk0])

end ComparisonTheorems.BasicClassical
