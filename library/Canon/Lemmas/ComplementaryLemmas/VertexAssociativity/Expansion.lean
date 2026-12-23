/-
Expansions of a rational function of two variables.
-/
import Canon.Lemmas.Vertex.LocalFields
import Mathlib.Analysis.Analytic.Binomial

/-!
# Expansions of a rational function of two variables

Let `G` be a Laurent polynomial in `x` and `y`. The function `G(x, y) (x - y)^(-N)` is the sum of
its expansion in powers of `x` and `y` where `|x| > |y|`, and of its expansion in powers of `x - y`
and `y` where `|y| > |x - y|`.

## Main results

* `ComplementaryLemmas.VertexAssociativity.hasSum_expansion`: the first expansion.
* `ComplementaryLemmas.VertexAssociativity.hasSum_residue`: the second expansion.
-/

open VertexOperator.Local

noncomputable section

namespace ComplementaryLemmas.VertexAssociativity

section Algebra

variable {W : Type*} [AddCommGroup W] {F : ℤ → ℤ → W}

/-- An expansion vanishes for large second index. -/
theorem expansion_eq_zero {N : ℤ} (hN : ∀ p q, N ≤ q → F p q = 0) (r m : ℤ) {n : ℤ} (hn : N ≤ n) :
    expansion F r m n = 0 := by
  rw [expansion_eq_sum hN r m n (M := 0) (by simpa using hn), Finset.sum_range_zero]

/-- An expansion of a bounded double sequence is bounded. -/
theorem isBounded_expansion (hF : IsBounded F) (r : ℤ) : IsBounded (expansion F r) := by
  obtain ⟨N, hN⟩ := hF
  exact ⟨N, fun p q hq => expansion_eq_zero hN r p hq⟩

/-- Multiplication by `x - y`. -/
theorem expansion_one (hF : IsBounded F) (m n : ℤ) :
    expansion F 1 m n = F (m + 1) n - F m (n + 1) := by
  rw [← zero_add (1 : ℤ), ← expansion_sub_expansion hF, expansion_zero, expansion_zero, zero_add]

/-- Powers of `x - y` multiply. -/
theorem expansion_expansion (hF : IsBounded F) (r s m n : ℤ) :
    expansion (expansion F r) s m n = expansion F (r + s) m n := by
  have hr := isBounded_expansion hF r
  induction s using Int.induction_on generalizing m n with
  | zero => rw [expansion_zero, add_zero]
  | succ i ih =>
    rw [← expansion_sub_expansion hr, ih, ih, expansion_sub_expansion hF, add_assoc]
  | pred i ih =>
    have h1 := isBounded_expansion hr (-i - 1)
    have h2 := isBounded_expansion hF (r + (-i - 1))
    refine sub_eq_zero.1 (eq_zero_of_expansion_eq_zero (r := 1) (F := fun m n =>
      expansion (expansion F r) (-i - 1) m n - expansion F (r + (-i - 1)) m n) ?_
        (fun m n => ?_) m n)
    · obtain ⟨N₁, h1⟩ := h1
      obtain ⟨N₂, h2⟩ := h2
      exact ⟨max N₁ N₂, fun p q hq => by
        dsimp only
        rw [h1 _ _ (le_of_max_le_left hq), h2 _ _ (le_of_max_le_right hq), sub_zero]⟩
    · rw [expansion_sub h1 h2, expansion_one h1, expansion_one h2, expansion_sub_expansion hr,
        expansion_sub_expansion hF, add_assoc, sub_add_cancel, ih, sub_self]

end Algebra

/-- The binomial series for an integer exponent. -/
theorem hasSum_choose (s : ℤ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun j : ℕ => ((Ring.choose s j : ℤ) : ℂ) * t ^ j) ((1 + t) ^ s) := by
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := s)).hasSum
    (y := t) (by simpa [← ofReal_norm, ENNReal.ofReal_lt_one] using ht)
  rw [zero_add, Complex.cpow_intCast] at h
  refine h.congr_fun fun j => ?_
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  congr 1
  exact (Ring.map_choose (Int.castRingHom ℂ) s j)

/-- The value of a Laurent polynomial in `x` and `y`, with `x ^ (-m - 1) * y ^ (-n - 1)` for the
indices `m` and `n`. -/
def eval (G : ℤ × ℤ →₀ ℂ) (x y : ℂ) : ℂ :=
  G.sum fun k g => g * (x ^ (-k.1 - 1) * y ^ (-k.2 - 1))

/-- The expansion of a monomial times a power of `x - y`. -/
theorem expansion_single (p q : ℤ) (g : ℂ) (s m n : ℤ) :
    expansion (fun m n => Finsupp.single (p, q) g (m, n)) s m n =
      if n ≤ q ∧ m + n + s = p + q then
        (((-1) ^ (q - n).toNat * Ring.choose s (q - n).toNat : ℤ) : ℂ) * g else 0 := by
  rw [expansion]
  split_ifs with h
  · rw [finsum_eq_single _ (q - n).toNat fun j hj => ?_]
    · rw [Finsupp.single_apply, if_pos (Prod.ext (by dsimp only; omega) (by dsimp only; omega)),
        zsmul_eq_mul]
    · rw [Finsupp.single_apply, if_neg fun h1 => hj ?_, smul_zero]
      have h2 := (Prod.ext_iff.1 h1).2
      dsimp only at h2
      omega
  · refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
    rw [Finsupp.single_apply, if_neg fun h1 => h ?_, smul_zero]
    have h2 := Prod.ext_iff.1 h1
    dsimp only at h2
    omega

/-- The first expansion of a monomial times a power of `x - y`. -/
theorem hasSum_expansion_single (p q : ℤ) (g : ℂ) (s : ℤ) {x y : ℂ} (hy : y ≠ 0)
    (h : ‖y‖ < ‖x‖) :
    HasSum (fun k : ℤ × ℤ => expansion (fun m n => Finsupp.single (p, q) g (m, n)) s k.1 k.2 *
      (x ^ (-k.1 - 1) * y ^ (-k.2 - 1))) (g * (x ^ (-p - 1) * y ^ (-q - 1)) * (x - y) ^ s) := by
  have hx : x ≠ 0 := norm_pos_iff.1 ((norm_nonneg y).trans_lt h)
  have hi : Function.Injective fun j : ℕ => ((p - s + j, q - j) : ℤ × ℤ) := fun i j hij => by
    have := (Prod.ext_iff.1 hij).2
    dsimp only at this
    omega
  rw [← hi.hasSum_iff fun k hk => ?_]
  · have h1 := (hasSum_choose s (t := -y / x) (by
      rwa [norm_div, norm_neg, div_lt_one (norm_pos_iff.2 hx)])).mul_left
        (g * (x ^ (-p - 1) * y ^ (-q - 1)) * x ^ s)
    rw [mul_assoc _ (x ^ s), ← mul_zpow, mul_add, mul_one, mul_div_cancel₀ _ hx,
      ← sub_eq_add_neg] at h1
    refine h1.congr_fun fun j => ?_
    rw [Function.comp_apply, expansion_single, if_pos ⟨by dsimp only; omega, by dsimp only; omega⟩]
    dsimp only
    rw [show (q - (q - (j : ℤ))).toNat = j by omega,
      show -(p - s + (j : ℤ)) - 1 = (-p - 1) + s - j by ring,
      show -(q - (j : ℤ)) - 1 = (-q - 1) + j by ring, zpow_sub₀ hx, zpow_add₀ hx, zpow_add₀ hy,
      zpow_natCast, zpow_natCast, neg_div, neg_pow (y / x), div_pow]
    push_cast
    ring
  · rw [expansion_single, if_neg fun h1 => hk ⟨(q - k.2).toNat, Prod.ext (by dsimp only; omega)
      (by dsimp only; omega)⟩, zero_mul]

/-- The binomial coefficient of a negative integer. -/
theorem choose_neg_sub_one (t j : ℕ) :
    Ring.choose (-(t : ℤ) - 1) j = (-1) ^ j * ((t + j).choose j : ℤ) := by
  rw [show -(t : ℤ) - 1 = -((t + 1 : ℕ) : ℤ) by push_cast; ring, Ring.choose_neg,
    show ((t + 1 : ℕ) : ℤ) + j - 1 = ((t + j : ℕ) : ℤ) by push_cast; ring, Ring.choose_natCast,
    Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul]

/-- The two expansions of a power of `1 - y` differ by that of a power of `1 + y`. -/
theorem choose_sub_choose (p s : ℤ) :
    (if p ≤ s then (-1) ^ (s - p).toNat * Ring.choose s (s - p).toNat else 0 : ℤ) -
      (s.negOnePow : ℤ) * (if 0 ≤ p then (-1) ^ p.toNat * Ring.choose s p.toNat else 0) =
        if s < 0 then Ring.choose (-p - 1) (-s - 1).toNat else 0 := by
  have hs (j : ℕ) : (-1 : ℤ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ : (∃ t : ℕ, s = t) ∨ ∃ t : ℕ, s = -t - 1 := by
    rcases le_or_gt 0 s with h | h
    · exact .inl ⟨s.toNat, by omega⟩
    · exact .inr ⟨(-s - 1).toNat, by omega⟩
  · rw [if_neg (by omega : ¬ (t : ℤ) < 0), Int.coe_negOnePow_natCast]
    rcases le_or_gt 0 p with hp | hp
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hp
      rw [if_pos hp, Int.toNat_natCast, Ring.choose_natCast]
      by_cases hk : k ≤ t
      · rw [if_pos (by exact_mod_cast hk), show ((t : ℤ) - k).toNat = t - k by omega,
          Ring.choose_natCast, Nat.choose_symm hk]
        have h1 : (-1 : ℤ) ^ t = (-1) ^ (t - k) * (-1) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hk]
        rw [h1]
        linear_combination -(-1) ^ (t - k) * (t.choose k : ℤ) * hs k
      · rw [if_neg (by omega), Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
        simp
    · rw [if_pos (by omega), if_neg (by omega), Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega)]
      simp
  · rw [if_pos (by omega : -(t : ℤ) - 1 < 0), show (-(-(t : ℤ) - 1) - 1).toNat = t by omega]
    have h1 : ((-(t : ℤ) - 1).negOnePow : ℤ) = -(-1) ^ t := by
      rw [Int.negOnePow_sub, Int.negOnePow_neg, Int.negOnePow_one]
      simp [Int.coe_negOnePow_natCast]
    rw [h1]
    rcases le_or_gt 0 p with hp | hp
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hp
      rw [if_neg (by omega), if_pos hp, Int.toNat_natCast, choose_neg_sub_one, choose_neg_sub_one,
        Nat.add_comm k t, Nat.choose_symm_add]
      linear_combination (-1) ^ t * ((t + k).choose k : ℤ) * hs k
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = -k - 1 := ⟨(-p - 1).toNat, by omega⟩
      rw [if_neg (by omega : ¬ 0 ≤ -(k : ℤ) - 1), show -(-(k : ℤ) - 1) - 1 = (k : ℤ) by ring,
        Ring.choose_natCast]
      by_cases hk : t ≤ k
      · rw [if_pos (by omega), show (-(t : ℤ) - 1 - (-(k : ℤ) - 1)).toNat = k - t by omega,
          choose_neg_sub_one, Nat.add_sub_cancel' hk, Nat.choose_symm hk]
        linear_combination (k.choose t : ℤ) * hs (k - t)
      · rw [if_neg (by omega), Nat.choose_eq_zero_of_lt (by omega)]
        simp

/-- The coefficient of `(x - y) ^ (-s - 1) * y ^ (-n - 1)`, read from the expansions in powers of
`x` and `y`. -/
def residue (F : ℤ → ℤ → ℂ) (s n : ℤ) : ℂ :=
  expansion F s 0 n - (s.negOnePow : ℤ) • expansion (fun q p => F p q) s n 0

/-- The residues of a monomial. -/
theorem residue_single (p q : ℤ) (g : ℂ) (s n : ℤ) :
    residue (fun m n => Finsupp.single (p, q) g (m, n)) s n =
      if s < 0 ∧ n + s = p + q then
        ((Ring.choose (-p - 1) (-s - 1).toNat : ℤ) : ℂ) * g else 0 := by
  have h : (fun q' p' : ℤ => Finsupp.single (p, q) g (p', q')) =
      fun q' p' => Finsupp.single (q, p) g (q', p') := by
    funext q' p'
    simp only [Finsupp.single_apply, Prod.mk.injEq, and_comm]
  rw [residue, h, expansion_single, expansion_single]
  by_cases h1 : n + s = p + q
  · obtain rfl : n = p + q - s := by omega
    have h3 := congrArg (fun z : ℤ => (z : ℂ) * g) (choose_sub_choose p s)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ite, Int.cast_zero, sub_mul, ite_mul, zero_mul,
      mul_ite, mul_zero] at h3
    have c1 : (p + q - s ≤ q ∧ 0 + (p + q - s) + s = p + q) ↔ p ≤ s := by omega
    have c2 : (0 ≤ p ∧ p + q - s + 0 + s = q + p) ↔ 0 ≤ p := by omega
    have c3 : (s < 0 ∧ p + q - s + s = p + q) ↔ s < 0 := by omega
    simp only [c1, c2, c3, show q - (p + q - s) = s - p by ring, sub_zero, zsmul_eq_mul]
    split_ifs at h3 ⊢ <;> push_cast at h3 ⊢ <;> linear_combination h3
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), smul_zero, sub_zero]

/-- The second expansion of a monomial. -/
theorem hasSum_residue_single (p q : ℤ) (g : ℂ) {x y : ℂ} (h : ‖x - y‖ < ‖y‖) :
    HasSum (fun k : ℤ × ℤ => residue (fun m n => Finsupp.single (p, q) g (m, n)) k.1 k.2 *
      ((x - y) ^ (-k.1 - 1) * y ^ (-k.2 - 1))) (g * (x ^ (-p - 1) * y ^ (-q - 1))) := by
  have hy : y ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  have hi : Function.Injective fun j : ℕ => ((-j - 1, p + q + j + 1) : ℤ × ℤ) := fun i j hij => by
    have := (Prod.ext_iff.1 hij).1
    dsimp only at this
    omega
  rw [← hi.hasSum_iff fun k hk => ?_]
  · have h1 := (hasSum_choose (-p - 1) (t := (x - y) / y) (by
      rwa [norm_div, div_lt_one (norm_pos_iff.2 hy)])).mul_left
        (g * y ^ (-q - 1) * y ^ (-p - 1))
    rw [mul_assoc _ (y ^ (-p - 1)), ← mul_zpow, mul_add, mul_one, mul_div_cancel₀ _ hy,
      add_sub_cancel, show g * y ^ (-q - 1) * x ^ (-p - 1) = g * (x ^ (-p - 1) * y ^ (-q - 1)) by
        ring] at h1
    refine h1.congr_fun fun j => ?_
    rw [Function.comp_apply, residue_single, if_pos ⟨by dsimp only; omega, by dsimp only; omega⟩]
    dsimp only
    rw [show (-(-(j : ℤ) - 1) - 1) = j by ring, Int.toNat_natCast,
      show -(p + q + (j : ℤ) + 1) - 1 = (-q - 1) + (-p - 1) - j by ring, zpow_sub₀ hy,
      zpow_add₀ hy, zpow_natCast, zpow_natCast, div_pow]
    ring
  · rw [residue_single, if_neg fun h1 => hk ⟨(-k.1 - 1).toNat, Prod.ext (by dsimp only; omega)
      (by dsimp only; omega)⟩, zero_mul]

variable (G : ℤ × ℤ →₀ ℂ) (s : ℤ) {x y : ℂ}

/-- A Laurent polynomial is bounded. -/
theorem isBounded_finsupp : IsBounded fun m n => G (m, n) := by
  obtain ⟨N, hN⟩ := (G.support.image Prod.snd).exists_le
  exact ⟨N + 1, fun p q hq => Finsupp.notMem_support_iff.1 fun h => by
    have := hN q (Finset.mem_image.2 ⟨_, h, rfl⟩)
    omega⟩

/-- A Laurent polynomial is bounded in the other index too. -/
theorem isBounded_finsupp_swap : IsBounded fun q p => G (p, q) := by
  obtain ⟨N, hN⟩ := (G.support.image Prod.fst).exists_le
  exact ⟨N + 1, fun q p hp => Finsupp.notMem_support_iff.1 fun h => by
    have := hN p (Finset.mem_image.2 ⟨_, h, rfl⟩)
    omega⟩

/-- **The first expansion**: of a Laurent polynomial times a power of `x - y`, in powers of `x` and
`y`. -/
theorem hasSum_expansion (hy : y ≠ 0) (h : ‖y‖ < ‖x‖) :
    HasSum (fun k : ℤ × ℤ => expansion (fun m n => G (m, n)) s k.1 k.2 *
      (x ^ (-k.1 - 1) * y ^ (-k.2 - 1))) (eval G x y * (x - y) ^ s) := by
  induction G using Finsupp.induction_linear with
  | zero => simp [expansion, eval, hasSum_zero]
  | add G H hG hH =>
    rw [eval, Finsupp.sum_add_index' (by simp) fun k a b => add_mul a b _, add_mul]
    refine (hG.add hH).congr_fun fun k => ?_
    rw [← add_mul, ← expansion_add (isBounded_finsupp G) (isBounded_finsupp H)]
    rfl
  | single k g =>
    rw [eval, Finsupp.sum_single_index (zero_mul _)]
    exact hasSum_expansion_single k.1 k.2 g s hy h

/-- **The second expansion**: of a Laurent polynomial times a power of `x - y`, in powers of `x - y`
and `y`. -/
theorem hasSum_residue (hxy : x ≠ y) (h : ‖x - y‖ < ‖y‖) :
    HasSum (fun k : ℤ × ℤ => residue (fun m n => G (m, n)) (k.1 + s) k.2 *
      ((x - y) ^ (-k.1 - 1) * y ^ (-k.2 - 1))) (eval G x y * (x - y) ^ s) := by
  have h0 : HasSum (fun k : ℤ × ℤ => residue (fun m n => G (m, n)) k.1 k.2 *
      ((x - y) ^ (-k.1 - 1) * y ^ (-k.2 - 1))) (eval G x y) := by
    induction G using Finsupp.induction_linear with
    | zero => simp [residue, expansion, eval, hasSum_zero]
    | add G H hG hH =>
      rw [eval, Finsupp.sum_add_index' (by simp) fun k a b => add_mul a b _]
      refine (hG.add hH).congr_fun fun k => ?_
      have h1 := expansion_add (isBounded_finsupp G) (isBounded_finsupp H) k.1 0 k.2
      have h2 := expansion_add (isBounded_finsupp_swap G) (isBounded_finsupp_swap H) k.1 k.2 0
      rw [← add_mul, residue, residue, residue]
      congr 1
      simp only [Finsupp.add_apply]
      rw [h1, h2, smul_add]
      ring
    | single k g =>
      rw [eval, Finsupp.sum_single_index (zero_mul _)]
      exact hasSum_residue_single k.1 k.2 g h
  have h1 := h0.mul_right ((x - y) ^ s)
  rw [← ((Equiv.addRight s).prodCongr (Equiv.refl ℤ)).hasSum_iff] at h1
  refine h1.congr_fun fun k => ?_
  simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    Equiv.coe_addRight, Equiv.refl_apply]
  rw [show -k.1 - 1 = -(k.1 + s) - 1 + s by ring, zpow_add₀ (sub_ne_zero.2 hxy)]
  ring

end ComplementaryLemmas.VertexAssociativity
