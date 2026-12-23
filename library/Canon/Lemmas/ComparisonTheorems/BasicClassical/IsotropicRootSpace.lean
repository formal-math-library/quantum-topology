import Canon.Lemmas.LieSuper.Kac.EvenRootString
import Canon.Lemmas.LieSuper.Kac.Irreducible
import Canon.Lemmas.LieSuper.Kac.IsotropicRule

/-!
# Root spaces of isotropic roots

Let `g` be a finite-dimensional metrized Lie superalgebra with trivial centre over a field of
characteristic zero, with a Cartan subspace.  Nothing is assumed about the Killing form.  Two odd
pairs for multiples of an isotropic root `a`, with zero brackets between the pairs, act on the
weight spaces of the forms `b + t a`, for `(a, b) ≠ 0`, as a Clifford algebra of rank four.  So two
different forms of this shape are even roots, and the Cartan integers of these even roots leave few
possibilities.

## Main results

* `ComparisonTheorems.BasicClassical.exists_even_roots_of_isOddPair`: the two even roots.
* `ComparisonTheorems.BasicClassical.eq_two_or_eq_neg_two_of_isotropic`: the difference of two even roots
  is `±2 a` if it is a multiple of an isotropic root `a` that is not orthogonal to them.
-/

namespace ComparisonTheorems.BasicClassical

open LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}
  {a b : Module.Dual K H} {x y x' y' u : L} {r : K}

/-- The two vectors of an odd pair, exchanged, with a sign, form an odd pair for the opposite
form. -/
theorem isOddPair_neg (h : g.IsMetrized B) (P : g.IsOddPair B H a x y) :
    g.IsOddPair B H (-a) y (-x) where
  mem_left := P.mem_right
  odd_left := P.odd_right
  mem_right := by
    rw [neg_neg]
    exact Submodule.neg_mem _ P.mem_left
  odd_right := Submodule.neg_mem _ P.odd_left
  form_eq := by
    have h1 := h.supersymmetric 1 1 y x P.odd_right P.odd_left
    rw [P.form_eq, ZMod.val_one, mul_one, pow_one] at h1
    rw [map_neg, h1, neg_neg]

/-- The actions of two odd elements with bracket zero anticommute. -/
theorem bracket_bracket_eq_neg (hx : x ∈ g.part 1) (hy : y ∈ g.part 1) (hxy : g.bracket x y = 0)
    (v : L) : g.bracket x (g.bracket y v) = -g.bracket y (g.bracket x v) := by
  have h1 := g.bracket_bracket_apply_of_mem_part_one hx hy v
  rw [hxy, map_zero, LinearMap.zero_apply] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

variable [CharZero K] [FiniteDimensional K L]

/-- Let `x`, `y` and `x'`, `y'` be odd pairs for an isotropic form `a` and for `r a`, with
`[x, y'] = 0`, and `u ≠ 0` an even vector of weight `b` with `(a, b) ≠ 0` that is killed by `y` and
by `y'`.  Then `r ≠ -1`, and `b + (1 + r) a` is an even root. -/
theorem ne_neg_one_and_inf_part_zero_ne_bot (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) (P : g.IsOddPair B H a x y)
    (P' : g.IsOddPair B H (r • a) x' y') (hr : r ≠ 0) (hxy' : g.bracket x y' = 0)
    (hab : weightForm B H a b ≠ 0) (hu : u ∈ g.weightSpace H b ⊓ g.part 0) (hu0 : u ≠ 0)
    (hyu : g.bracket y u = 0) (hyu' : g.bracket y' u = 0) :
    r ≠ -1 ∧ g.weightSpace H (b + (1 + r) • a) ⊓ g.part 0 ≠ ⊥ := by
  have h1 : g.bracket y' (g.bracket x (g.bracket x' u)) ≠ 0 := by
    have h2 := bracket_bracket_eq_neg P.odd_left P'.odd_right hxy' (g.bracket x' u)
    have h3 := P'.bracket_bracket_add_of_mem_weightSpace hH h hu.1
    rw [hyu', map_zero, zero_add, hH.weightForm_smul_left h] at h3
    rw [h3, map_smul] at h2
    intro h4
    rw [h4, neg_zero, smul_eq_zero] at h2
    exact hu0 (P.eq_zero_of_bracket_eq_zero hH h hab hu.1
      (h2.resolve_left (mul_ne_zero hr hab)) hyu)
  have hv := P.bracket_left_mem hH (P'.bracket_left_mem hH hu)
  have h11 : (0 : ZMod 2) + 1 + 1 = 0 := by decide
  rw [h11] at hv
  have hv0 : g.bracket x (g.bracket x' u) ≠ 0 := fun h0 => h1 (by rw [h0, map_zero])
  refine ⟨?_, ?_⟩
  · rintro rfl
    have hb0 : b ≠ 0 := fun h0 => hab (by rw [h0, weightForm, LinearMap.zero_apply])
    have hbev : g.weightSpace H b ⊓ g.part 0 ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨u, hu, hu0⟩
    have hb1 := hH.finrank_weightSpace_eq_one h hz hb0 hbev
    have hvb : g.bracket x (g.bracket x' u) ∈ g.weightSpace H b := by
      have h2 := hv.1
      rwa [show b + (-1 : K) • a + a = b by module] at h2
    obtain ⟨k, hk⟩ := (finrank_eq_one_iff_of_nonzero' (⟨u, hu.1⟩ : g.weightSpace H b)
      (fun h0 => hu0 (congrArg Subtype.val h0))).1 hb1 ⟨_, hvb⟩
    have hk' : k • u = g.bracket x (g.bracket x' u) := congrArg Subtype.val hk
    exact h1 (by rw [← hk', map_smul, hyu', smul_zero])
  · rw [show b + (1 + r) • a = b + r • a + a by module]
    exact (Submodule.ne_bot_iff _).2 ⟨_, hv, hv0⟩

/-- Let `x`, `y` and `x'`, `y'` be odd pairs for an isotropic form `a ≠ 0` and for `r a`, `r ≠ 0`,
such that the brackets between the pairs vanish.  For every weight `b` with `(a, b) ≠ 0` there are
two even roots `b + t a` and `b + (t + 1 + s) a`, with `s = ±r` and `s ≠ -1`. -/
theorem exists_even_roots_of_isOddPair (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) (ha : a ≠ 0) (haa : weightForm B H a a = 0)
    (P : g.IsOddPair B H a x y) (P' : g.IsOddPair B H (r • a) x' y') (hr : r ≠ 0)
    (hxx' : g.bracket x x' = 0) (hxy' : g.bracket x y' = 0) (hyx' : g.bracket y x' = 0)
    (hyy' : g.bracket y y' = 0) (hab : weightForm B H a b ≠ 0) (hb : g.weightSpace H b ≠ ⊥) :
    ∃ t s : K, (s = r ∨ s = -r) ∧ s ≠ -1 ∧ g.weightSpace H (b + t • a) ⊓ g.part 0 ≠ ⊥ ∧
      g.weightSpace H (b + (t + 1 + s) • a) ⊓ g.part 0 ≠ ⊥ := by
  have haa' : ∀ t : K, weightForm B H a (b + t • a) = weightForm B H a b := fun t ↦ by
    rw [weightForm_add_right, weightForm_smul_right, haa, mul_zero, add_zero]
  -- odd weight vectors of multiples of `a` have square zero
  have hsq : ∀ {c : K} {v : L}, c ≠ 0 → v ∈ g.weightSpace H (c • a) → v ∈ g.part 1 → ∀ w : L,
      g.bracket v (g.bracket v w) = 0 := fun {c v} hc hv hv1 ↦
    g.bracket_bracket_eq_zero_of_bracket_self_eq_zero hv1
      (hH.bracket_eq_zero_of_weightForm_self_eq_zero h hz ha haa
        (by rw [← two_mul]; exact mul_ne_zero two_ne_zero hc) hv hv1 hv hv1)
  have hy2 := hsq (neg_ne_zero.2 one_ne_zero)
    (by rw [neg_one_smul K a]; exact P.mem_right : y ∈ g.weightSpace H ((-1 : K) • a)) P.odd_right
  have hx2' := hsq hr P'.mem_left P'.odd_left
  have hy2' := hsq (neg_ne_zero.2 hr)
    (by rw [show -r • a = -(r • a) by module]; exact P'.mem_right) P'.odd_right
  -- a homogeneous weight vector killed by `y` and `y'`
  obtain ⟨t, j, u, hu, hu0, hyu, hyu'⟩ : ∃ (t : K) (j : ZMod 2) (u : L),
      u ∈ g.weightSpace H (b + t • a) ⊓ g.part j ∧ u ≠ 0 ∧ g.bracket y u = 0 ∧
        g.bracket y' u = 0 := by
    obtain ⟨j, hj⟩ : ∃ j : ZMod 2, g.weightSpace H b ⊓ g.part j ≠ ⊥ := by
      by_contra! hcon
      have h1 := weightSpace_le_inf_part_sup_inf_part hH.le_part_zero b
      rw [hcon 0, hcon 1, bot_sup_eq] at h1
      exact hb (le_bot_iff.1 h1)
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hj
    obtain ⟨t, i, v, hv, hv0, hyv⟩ : ∃ (t : K) (i : ZMod 2) (v : L),
        v ∈ g.weightSpace H (b + t • a) ⊓ g.part i ∧ v ≠ 0 ∧ g.bracket y v = 0 := by
      by_cases hyw : g.bracket y w = 0
      · exact ⟨0, j, w, by rwa [zero_smul, add_zero], hw0, hyw⟩
      · refine ⟨-1, j + 1, g.bracket y w, ?_, hyw, hy2 w⟩
        rw [show b + (-1 : K) • a = b - a by module]
        exact P.bracket_right_mem hH hw
    by_cases hyv' : g.bracket y' v = 0
    · exact ⟨t, i, v, hv, hv0, hyv, hyv'⟩
    · refine ⟨t - r, i + 1, g.bracket y' v, ?_, hyv', ?_, hy2' v⟩
      · rw [show b + (t - r) • a = b + t • a - r • a by module]
        exact P'.bracket_right_mem hH hv
      · rw [bracket_bracket_eq_neg P.odd_right P'.odd_right hyy', hyv, map_zero, neg_zero]
  rcases ZMod.two_eq_zero_or_one j with rfl | rfl
  · obtain ⟨h1, h2⟩ := ne_neg_one_and_inf_part_zero_ne_bot hH h hz P P' hr hxy'
      (by rwa [haa']) hu hu0 hyu hyu'
    refine ⟨t, r, Or.inl rfl, h1, (Submodule.ne_bot_iff _).2 ⟨u, hu, hu0⟩, ?_⟩
    rwa [show b + (t + 1 + r) • a = b + t • a + (1 + r) • a by module]
  · have hv := P'.bracket_left_mem hH hu
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, show b + t • a + r • a = b + (t + r) • a by module] at hv
    have hv0 : g.bracket x' u ≠ 0 := fun h0 ↦ hu0 (P'.eq_zero_of_bracket_eq_zero hH h
      (by rw [hH.weightForm_smul_left h, haa']; exact mul_ne_zero hr hab) hu.1 h0 hyu')
    have P'' : g.IsOddPair B H (-r • a) y' (-x') := by
      rw [show -r • a = -(r • a) by module]
      exact isOddPair_neg h P'
    obtain ⟨h1, h2⟩ := ne_neg_one_and_inf_part_zero_ne_bot hH h hz P P'' (neg_ne_zero.2 hr)
      (by rw [map_neg, hxx', neg_zero]) (by rwa [haa']) hv hv0
      (by rw [bracket_bracket_eq_neg P.odd_right P'.odd_left hyx', hyu, map_zero, neg_zero])
      (by rw [map_neg, LinearMap.neg_apply, hx2', neg_zero])
    refine ⟨t + r, -r, Or.inr rfl, h1, (Submodule.ne_bot_iff _).2 ⟨_, hv, hv0⟩, ?_⟩
    rwa [show b + (t + r + 1 + -r) • a = b + (t + r) • a + (1 + -r) • a by module]

/-- Let `a` be an isotropic root and let `c` and `c + q a` be even roots with `k q = 2` for a
natural number `k` and `(c, c) = -q (a, c) ≠ 0`.  Then `k = 1`. -/
theorem eq_one_of_natCast_mul_eq_two (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) (haa : weightForm B H a a = 0)
    (hne : g.weightSpace H a ⊓ g.part 1 ≠ ⊥) {c : Module.Dual K H} {q : K} {k : ℕ}
    (hkq : (k : K) * q = 2) (hac : weightForm B H a c ≠ 0)
    (hcc : weightForm B H c c = -q * weightForm B H a c)
    (hc : g.weightSpace H c ⊓ g.part 0 ≠ ⊥)
    (hc' : g.weightSpace H (c + q • a) ⊓ g.part 0 ≠ ⊥) : k = 1 := by
  have hq : q ≠ 0 := fun h0 ↦ two_ne_zero (by rw [← hkq, h0, mul_zero] : (2 : K) = 0)
  have hc0 : c ≠ 0 := fun h0 ↦ hac (by rw [h0, weightForm, LinearMap.zero_apply])
  have hca : weightForm B H c a = weightForm B H a c := hH.weightForm_comm h c a
  have hk0 : k ≠ 0 := fun h0 ↦
    two_ne_zero (by rw [← hkq, h0, Nat.cast_zero, zero_mul] : (2 : K) = 0)
  have hval : a (coroot B H c) = -(k : K) := by
    rw [apply_coroot, hcc, hca]
    field_simp
    linear_combination hkq
  -- the sum `a + c` is an odd root
  have hodd := hH.weightSpace_add_nsmul_inf_part_ne_bot h hz hc0 hc hne hval
    (Nat.one_le_iff_ne_zero.2 hk0)
  rw [one_smul] at hodd
  by_contra hk1
  have hδ : weightForm B H (a + c) (a + c) = (2 - q) * weightForm B H a c := by
    rw [hH.weightForm_add_left h, weightForm_add_right, weightForm_add_right, haa, hca, hcc]
    ring
  have hq2 : q ≠ 2 := fun h0 ↦ hk1 (by
    have h1 : (k : K) = ((1 : ℕ) : K) := by
      rw [h0] at hkq
      push_cast
      linear_combination hkq / 2
    exact Nat.cast_injective h1)
  have hδ0 : weightForm B H (a + c) (a + c) ≠ 0 := by
    rw [hδ]
    exact mul_ne_zero (sub_ne_zero.2 hq2.symm) hac
  have hδ2 := hH.weightSpace_add_self_inf_part_zero_ne_bot h hδ0 hodd
  have hδne : a + c + (a + c) ≠ 0 := fun h0 ↦ by
    have h1 : a + c = 0 := by
      have h2 : (2 : K) • (a + c) = 0 := by rwa [two_smul]
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    exact hδ0 (by rw [h1, weightForm, LinearMap.zero_apply])
  obtain ⟨n, hn⟩ := hH.exists_int_apply_coroot h hz hδne hδ2
    (fun h0 ↦ hc' (by rw [h0, bot_inf_eq]))
  have h1 : 2 * n * ((k : ℤ) - 1) = k := by
    have h2 : (n : K) * (2 - q) = 1 := by
      have h3 : a + c + (a + c) = (2 : K) • (a + c) := (two_smul K _).symm
      rw [apply_coroot, h3, hH.weightForm_smul_smul h, hδ, hH.weightForm_smul_left h,
        hH.weightForm_add_left h, weightForm_add_right, weightForm_add_right,
        weightForm_smul_right, weightForm_smul_right, haa, hca, hcc] at hn
      have h4 := sub_ne_zero.2 hq2.symm
      rw [← hn]
      field_simp
      ring
    have h5 : ((2 * n * ((k : ℤ) - 1) : ℤ) : K) = ((k : ℤ) : K) := by
      push_cast
      linear_combination (k : K) * h2 + (n : K) * hkq
    exact Int.cast_injective h5
  have hk2 : k = 2 := by
    have h2 : 2 ≤ k := by omega
    have h3 : 0 < n := by
      by_contra h4
      nlinarith
    have h4 : (k : ℤ) ≤ 2 := by nlinarith
    omega
  rw [hk2, Nat.cast_ofNat, mul_eq_left₀ two_ne_zero] at hkq
  rw [hkq, one_smul, add_comm] at hc'
  refine hodd (le_bot_iff.1 ((inf_le_inf_right _ (hH.weightSpace_le_part_zero h hz ?_ hc')).trans
    g.isCompl.inf_eq_bot.le))
  exact fun h0 ↦ hδ0 (by rw [h0, weightForm, LinearMap.zero_apply])

/-- If `a` is an isotropic root and `c`, `c + q a` are even roots not orthogonal to `a`, `q ≠ 0`,
then `q = ±2` and `(c, c) = -q (a, c)`. -/
theorem eq_two_or_eq_neg_two_of_isotropic (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) (haa : weightForm B H a a = 0)
    (hne : g.weightSpace H a ⊓ g.part 1 ≠ ⊥) {c : Module.Dual K H} {q : K} (hq : q ≠ 0)
    (hac : weightForm B H a c ≠ 0) (hc : g.weightSpace H c ⊓ g.part 0 ≠ ⊥)
    (hc' : g.weightSpace H (c + q • a) ⊓ g.part 0 ≠ ⊥) :
    (q = 2 ∨ q = -2) ∧ weightForm B H c c = -q * weightForm B H a c := by
  have hca : weightForm B H c a = weightForm B H a c := hH.weightForm_comm h c a
  have hac' : weightForm B H a (c + q • a) = weightForm B H a c := by
    rw [weightForm_add_right, weightForm_smul_right, haa, mul_zero, add_zero]
  have hc0 : c ≠ 0 := fun h0 ↦ hac (by rw [h0, weightForm, LinearMap.zero_apply])
  have hc0' : c + q • a ≠ 0 := fun h0 ↦ hac (by rw [← hac', h0, weightForm, LinearMap.zero_apply])
  have hlen : weightForm B H (c + q • a) (c + q • a) =
      weightForm B H c c + 2 * q * weightForm B H a c := by
    rw [hH.weightForm_add_left h, hH.weightForm_smul_left h, hac', weightForm_add_right,
      weightForm_smul_right, hca]
    ring
  have hcc : weightForm B H c c = -q * weightForm B H a c := by
    rcases hH.weightForm_self_eq_or_eq_neg h hz (fun h0 ↦ hc (by rw [h0, bot_inf_eq]))
      (fun h0 ↦ hc' (by rw [h0, bot_inf_eq])) (hH.weightForm_self_ne_zero h hz hc0 hc)
      (hH.weightForm_self_ne_zero h hz hc0' hc') (by
        rw [hlen, weightForm_add_right, weightForm_smul_right, hca]
        ring) with h1 | h1
    · rw [hlen] at h1
      exact absurd (by linear_combination h1) (mul_ne_zero (mul_ne_zero two_ne_zero hq) hac)
    · rw [hlen] at h1
      linear_combination h1 / 2
  refine ⟨?_, hcc⟩
  obtain ⟨n, hn⟩ := hH.exists_int_apply_coroot h hz hc0 hc (β := a)
    (fun h0 ↦ hne (by rw [h0, bot_inf_eq]))
  have hnq : (n : K) * q = -2 := by
    rw [← hn, apply_coroot, hcc, hca]
    field_simp
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · -- exchange the two even roots
    have h1 := eq_one_of_natCast_mul_eq_two hH h hz haa hne (c := c + q • a) (q := -q) (k := k)
      (by push_cast at hnq; linear_combination -hnq) (by rwa [hac']) (by
        rw [hlen, hac', hcc]
        ring) hc' (by rwa [show c + q • a + -q • a = c by module])
    rw [h1] at hnq
    exact Or.inr (by push_cast at hnq; linear_combination hnq)
  · have h1 := eq_one_of_natCast_mul_eq_two hH h hz haa hne (k := k)
      (by push_cast at hnq; linear_combination -hnq) hac hcc hc hc'
    rw [h1] at hnq
    exact Or.inl (by push_cast at hnq; linear_combination -hnq)

/-- Let `x`, `y` and `x'`, `y'` be odd pairs for an isotropic form `a ≠ 0` and for `r a`, `r ≠ 0`,
such that the brackets between the pairs vanish.  Then `r = ±1`, and for every weight `b` with
`(a, b) ≠ 0` there are two even roots `b + t a` and `b + (t + 2) a`. -/
theorem exists_even_roots_add_two_of_isOddPair (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) (ha : a ≠ 0) (haa : weightForm B H a a = 0)
    (P : g.IsOddPair B H a x y) (P' : g.IsOddPair B H (r • a) x' y') (hr : r ≠ 0)
    (hxx' : g.bracket x x' = 0) (hxy' : g.bracket x y' = 0) (hyx' : g.bracket y x' = 0)
    (hyy' : g.bracket y y' = 0) (hab : weightForm B H a b ≠ 0) (hb : g.weightSpace H b ≠ ⊥) :
    (r = 1 ∨ r = -1) ∧ ∃ t : K, g.weightSpace H (b + t • a) ⊓ g.part 0 ≠ ⊥ ∧
      g.weightSpace H (b + (t + 2) • a) ⊓ g.part 0 ≠ ⊥ := by
  obtain ⟨t, s, hs, hs1, h1, h2⟩ := exists_even_roots_of_isOddPair hH h hz ha haa P P' hr hxx' hxy'
    hyx' hyy' hab hb
  have hq : 1 + s ≠ 0 := fun h0 ↦ hs1 (by linear_combination h0)
  have hab' : weightForm B H a (b + t • a) ≠ 0 := by
    rwa [weightForm_add_right, weightForm_smul_right, haa, mul_zero, add_zero]
  have h3 := (eq_two_or_eq_neg_two_of_isotropic hH h hz haa
    ((Submodule.ne_bot_iff _).2 ⟨x, ⟨P.mem_left, P.odd_left⟩, P.ne_zero⟩) hq hab' h1
    (by rwa [show b + t • a + (1 + s) • a = b + (t + 1 + s) • a by module])).1
  have h4 := (eq_two_or_eq_neg_two_of_isotropic hH h hz (a := r • a)
    (by rw [hH.weightForm_smul_smul h, haa, mul_zero])
    ((Submodule.ne_bot_iff _).2 ⟨x', ⟨P'.mem_left, P'.odd_left⟩, P'.ne_zero⟩)
    (div_ne_zero hq hr) (by rw [hH.weightForm_smul_left h]; exact mul_ne_zero hr hab') h1
    (by rwa [smul_smul, div_mul_cancel₀ _ hr,
      show b + t • a + (1 + s) • a = b + (t + 1 + s) • a by module])).1
  rw [div_eq_iff hr, div_eq_iff hr] at h4
  have hs' : s = 1 := by
    rcases h3 with h3 | h3
    · linear_combination h3
    · have hs3 : s = -3 := by linear_combination h3
      have h5 : (8 : K) = 0 ∨ (4 : K) = 0 := by
        rcases hs with hs | hs <;> rcases h4 with h4 | h4
        · exact Or.inr (by linear_combination h4 - 2 * hs + hs3)
        · exact Or.inl (by linear_combination -h4 - 2 * hs + 3 * hs3)
        · exact Or.inl (by linear_combination -h4 - 2 * hs + 3 * hs3)
        · exact Or.inr (by linear_combination h4 - 2 * hs + hs3)
      rcases h5 with h5 | h5 <;> norm_num at h5
  refine ⟨?_, t, h1, ?_⟩
  · rcases hs with rfl | rfl
    · exact Or.inl hs'
    · exact Or.inr (by linear_combination -hs')
  · rwa [hs', add_assoc, one_add_one_eq_two] at h2

omit [CharZero K] in
/-- A non-zero linear form on the Cartan subspace is not orthogonal to all roots. -/
theorem exists_weightForm_ne_zero (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) (ha : a ≠ 0) :
    ∃ b : Module.Dual K H, g.weightSpace H b ≠ ⊥ ∧ weightForm B H a b ≠ 0 := by
  by_contra! hcon
  exact ha (hH.eq_zero_of_forall_root_weightForm_eq_zero h hz fun c _ hc ↦ hcon c hc)

/-- **The multiples of an isotropic root.**  If `a` is an isotropic root of a metrized Lie
superalgebra with trivial centre, the only multiples of `a` with a non-zero weight space are `0`
and `±a`. -/
theorem eq_of_weightSpace_smul_ne_bot (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) (ha : a ≠ 0) (haa : weightForm B H a a = 0)
    (hne : g.weightSpace H a ≠ ⊥) (hr : g.weightSpace H (r • a) ≠ ⊥) : r = 0 ∨ r = 1 ∨ r = -1 := by
  by_contra! hcon
  obtain ⟨hr0, hr1, hr1'⟩ := hcon
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨x', hx', hx0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
  obtain ⟨y, P⟩ := IsOddPair.exists_of_mem hH h hx
    (hH.weightSpace_le_part_one_of_weightForm_self_eq_zero h hz ha haa hx) hx0
  obtain ⟨y', P'⟩ := IsOddPair.exists_of_mem hH h hx'
    (hH.weightSpace_le_part_one_of_weightForm_self_eq_zero h hz (smul_ne_zero hr0 ha)
      (by rw [hH.weightForm_smul_smul h, haa, mul_zero]) hx') hx0'
  obtain ⟨b, hb, hab⟩ := exists_weightForm_ne_zero hH h hz ha
  have hx1 : x ∈ g.weightSpace H ((1 : K) • a) := by rwa [one_smul]
  have hy1 : y ∈ g.weightSpace H ((-1 : K) • a) := by
    rw [show (-1 : K) • a = -a by module]
    exact P.mem_right
  have hy1' : y' ∈ g.weightSpace H (-r • a) := by
    rw [show -r • a = -(r • a) by module]
    exact P'.mem_right
  have key := fun {c d : K} (hcd : c + d ≠ 0) {v w : L} ↦
    hH.bracket_eq_zero_of_weightForm_self_eq_zero h hz ha haa hcd (v := v) (w := w)
  have h1 := (exists_even_roots_add_two_of_isOddPair hH h hz ha haa P P' hr0
    (key (fun h0 ↦ hr1' (by linear_combination h0)) hx1 P.odd_left hx' P'.odd_left)
    (key (fun h0 ↦ hr1 (by linear_combination -h0)) hx1 P.odd_left hy1' P'.odd_right)
    (key (fun h0 ↦ hr1 (by linear_combination h0)) hy1 P.odd_right hx' P'.odd_left)
    (key (fun h0 ↦ hr1' (by linear_combination -h0)) hy1 P.odd_right hy1' P'.odd_right) hab hb).1
  exact h1.elim hr1 hr1'

/-- **An isotropic root of higher multiplicity.**  If the weight space of an isotropic root `a` is
not a line, then for every weight `b` with `(a, b) ≠ 0` there are two even roots `b + t a` and
`b + (t + 2) a`. -/
theorem exists_even_roots_of_forall_ne_smul (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) (ha : a ≠ 0) (haa : weightForm B H a a = 0)
    (hx : x ∈ g.weightSpace H a) (hx0 : x ≠ 0) (hx' : x' ∈ g.weightSpace H a)
    (hxx' : ∀ k : K, x' ≠ k • x) (hab : weightForm B H a b ≠ 0) (hb : g.weightSpace H b ≠ ⊥) :
    ∃ t : K, g.weightSpace H (b + t • a) ⊓ g.part 0 ≠ ⊥ ∧
      g.weightSpace H (b + (t + 2) • a) ⊓ g.part 0 ≠ ⊥ := by
  have hodd := hH.weightSpace_le_part_one_of_weightForm_self_eq_zero h hz ha haa
  obtain ⟨y, P⟩ := IsOddPair.exists_of_mem hH h hx (hodd hx) hx0
  -- a second vector orthogonal to `y`
  obtain ⟨v, hv, hv0, hvy⟩ : ∃ v ∈ g.weightSpace H a, v ≠ 0 ∧ B v y = 0 :=
    ⟨x' - B x' y • x, Submodule.sub_mem _ hx' (Submodule.smul_mem _ _ hx),
      sub_ne_zero.2 (hxx' _), by
        rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, P.form_eq, smul_eq_mul,
          mul_one, sub_self]⟩
  obtain ⟨w, Q⟩ := IsOddPair.exists_of_mem hH h hv (hodd hv) hv0
  -- a partner of this vector orthogonal to `x`
  have P' : g.IsOddPair B H ((1 : K) • a) v (w - B x w • y) := by
    rw [one_smul]
    refine ⟨hv, hodd hv, Submodule.sub_mem _ Q.mem_right (Submodule.smul_mem _ _ P.mem_right),
      Submodule.sub_mem _ Q.odd_right (Submodule.smul_mem _ _ P.odd_right), ?_⟩
    rw [map_sub, map_smul, hvy, Q.form_eq, smul_zero, sub_zero]
  have hsum := fun {c d : K} (hcd : c + d ≠ 0) {v w : L} ↦
    hH.bracket_eq_zero_of_weightForm_self_eq_zero h hz ha haa hcd (v := v) (w := w)
  have hw : w - B x w • y ∈ g.weightSpace H (-a) := by
    have h1 := P'.mem_right
    rwa [one_smul] at h1
  refine (exists_even_roots_add_two_of_isOddPair hH h hz ha haa P P' one_ne_zero ?_ ?_ ?_ ?_ hab
    hb).2
  · exact hsum (by norm_num : (1 : K) + 1 ≠ 0) (by rwa [one_smul]) P.odd_left (by rwa [one_smul])
      (hodd hv)
  · rw [hH.bracket_eq_form_smul_coweight h hx hw, map_sub, map_smul, P.form_eq, smul_eq_mul,
      mul_one, sub_self, zero_smul]
  · rw [hH.bracket_eq_form_smul_coweight h P.mem_right (by rwa [neg_neg]),
      h.form_eq_zero_symm P.odd_right hvy, zero_smul]
  · refine hsum (by norm_num : (-1 : K) + -1 ≠ 0) ?_ P.odd_right ?_ P'.odd_right
    · rw [show (-1 : K) • a = -a by module]
      exact P.mem_right
    · rwa [show (-1 : K) • a = -a by module]

end ComparisonTheorems.BasicClassical
