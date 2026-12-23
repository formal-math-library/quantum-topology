/-
Smooth cut-off functions on pieces of different size.
-/
import Canon.Lemmas.Port.Analysis.SmoothTransitionSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cut-off functions of different size

Let `a` be a positive function on a normed space, the size at a point. We write the function one as
the sum of the squares of smooth functions, each of which lives where `a` is about `l`, and changes
on the length `l`, for one of the numbers `l`.

## Main result

* `exists_scaleCutoff`: these functions.
-/

open Real Set
open scoped ContDiff

noncomputable section

/-- Two smooth functions with squares of sum one that change between zero and one on the unit
interval. -/
private theorem exists_turn : ∃ (p q : ℝ → ℝ) (M : ℝ), ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ q ∧
    (∀ x, p x ^ 2 + q x ^ 2 = 1) ∧ (∀ x ≤ 0, p x = 1 ∧ q x = 0) ∧
      (∀ x, 1 ≤ x → p x = 0 ∧ q x = 1) ∧ ∀ x, |deriv p x| ≤ M ∧ |deriv q x| ≤ M := by
  obtain ⟨C, hC0, hC⟩ := Port.exists_bound_deriv_smoothTransition
  have hS : ContDiff ℝ ∞ fun x => π / 2 * smoothTransition x :=
    contDiff_const.mul smoothTransition.contDiff
  refine ⟨_, _, π / 2 * C, hS.cos, hS.sin, fun x => cos_sq_add_sin_sq _,
    fun x hx => by simp [smoothTransition.zero_of_nonpos hx],
    fun x hx => by simp [smoothTransition.one_of_one_le hx], fun x => ?_⟩
  have h : HasDerivAt (fun x => π / 2 * smoothTransition x) (π / 2 * deriv smoothTransition x) x :=
    (smoothTransition.contDiff.differentiable one_ne_zero x).hasDerivAt.const_mul _
  have h1 {y : ℝ} (hy : |y| ≤ 1) : |y * (π / 2 * deriv smoothTransition x)| ≤ π / 2 * C := by
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < π / 2 by positivity)]
    exact (mul_le_of_le_one_left (by positivity) hy).trans
      (mul_le_mul_of_nonneg_left (hC x) (by positivity))
  rw [h.cos.deriv, h.sin.deriv]
  exact ⟨h1 ((abs_neg _).trans_le (abs_sin_le_one _)), h1 (abs_cos_le_one _)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth function with values and derivatives of bounded length. -/
private def IsCut (b : ℝ) (f : E → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ p, |f p| ≤ 1 ∧ ‖fderiv ℝ f p‖ ≤ b

private theorem IsCut.mul {b c : ℝ} {f g : E → ℝ} (hf : IsCut b f) (hg : IsCut c g) :
    IsCut (b + c) fun p => f p * g p := by
  refine ⟨hf.1.mul hg.1, fun p => ⟨?_, ?_⟩⟩
  · rw [abs_mul]
    exact mul_le_one₀ (hf.2 p).1 (abs_nonneg _) (hg.2 p).1
  · have h : HasFDerivAt (fun p => f p * g p) (f p • fderiv ℝ g p + g p • fderiv ℝ f p) p :=
      (hf.1.differentiable (by simp) p).hasFDerivAt.mul
        (hg.1.differentiable (by simp) p).hasFDerivAt
    rw [h.fderiv, add_comm b]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf.2 p).1).trans (hg.2 p).2
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hg.2 p).1).trans (hf.2 p).2

private theorem IsCut.comp {M b : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg1 : ∀ x, |g x| ≤ 1)
    (hgM : ∀ x, |deriv g x| ≤ M) (hb : 0 ≤ b) (d : ℝ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf1 : ∀ p, ‖fderiv ℝ f p‖ ≤ 1) : IsCut (M * b) fun p => g (b * f p + d) := by
  refine ⟨hg.comp ((contDiff_const.mul hf).add contDiff_const), fun p => ⟨hg1 _, ?_⟩⟩
  have h : HasFDerivAt (fun p => g (b * f p + d))
      (deriv g (b * f p + d) • b • fderiv ℝ f p) p :=
    (hg.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
      (((hf.differentiable (by simp) p).hasFDerivAt.const_mul b).add_const d)
  rw [h.fderiv, norm_smul, norm_smul, Real.norm_of_nonneg hb]
  exact mul_le_mul (hgM _) (mul_le_of_le_one_right hb (hf1 p)) (by positivity)
    ((abs_nonneg _).trans (hgM 0))

/-- **Cut-off functions of different size.** Where the function `a` is about `l` and the function
`s` is in an interval of the length `l`, one cuts off with functions that change on the length `l`.
If `s` is almost constant where `a` is small, the sum of the sizes is bounded. Each function lives
where `k` is at least a multiple of the size, or where it is at most a multiple. -/
theorem exists_scaleCutoff {N : ℕ} (hN : N ≠ 0) (L : ℝ) : ∃ M : ℝ,
    ∀ {a s k : E → ℝ} {S : Set E} {σ r : ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ s → ContDiff ℝ ∞ k →
      (∀ p, ‖fderiv ℝ a p‖ ≤ 1 ∧ ‖fderiv ℝ s p‖ ≤ 1 ∧ ‖fderiv ℝ k p‖ ≤ 1) → 0 < r →
      (∀ p ∈ S, r ≤ a p ∧ 2 * a p ≤ 1 ∧ |s p - σ| ^ N ≤ L * a p) →
      ∃ (ι : Type) (_ : Fintype ι) (h : ι → E → ℝ) (l : ι → ℝ),
        (∀ p ∈ S, ∑ i, h i p ^ 2 = 1) ∧ ∑ i, l i ≤ M ∧
        (∀ p, {i | p ∈ tsupport (h i)}.ncard ≤ 18) ∧ ∀ i, 0 < l i ∧ l i ≤ 1 ∧
          ContDiff ℝ ∞ (h i) ∧ (∀ p, |h i p| ≤ 1 ∧ l i * ‖fderiv ℝ (h i) p‖ ≤ M) ∧
          (∃ s₀, ∀ p ∈ tsupport (h i), l i ≤ 4 * a p ∧ a p ≤ l i ∧ |s p - s₀| ≤ l i) ∧
          ((∀ p ∈ tsupport (h i), l i ≤ 16 * k p) ∨ ∀ p ∈ tsupport (h i), 8 * k p ≤ l i) := by
  obtain ⟨p, q, M, hp, hq, hpq, h0, h1, hM⟩ := exists_turn
  have hp1 (x : ℝ) : |p x| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hpq x])
  have hq1 (x : ℝ) : |q x| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hpq x])
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0).1
  have htel {x y : ℝ} (h : y < 1 → x ≤ 0) : (p x * q y) ^ 2 = p x ^ 2 - p y ^ 2 := by
    rcases lt_or_ge y 1 with hy | hy
    · rw [(h0 x (h hy)).1]
      linear_combination hpq y
    · rw [(h1 y hy).1, (h1 y hy).2]
      ring
  set d : ℝ := (1 / 2) ^ (N⁻¹ : ℝ) with hd
  set R : ℝ := |L| ^ (N⁻¹ : ℝ) with hR
  have hd0 : 0 < d := by positivity
  have hR0 : 0 ≤ R := by positivity
  have hRN (i : ℕ) : (R * d ^ i) ^ N = |L| * (1 / 2) ^ i := by
    rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, hR, hd, rpow_inv_natCast_pow (abs_nonneg L) hN,
      rpow_inv_natCast_pow (by norm_num) hN]
  refine ⟨max (24 * M) (4 * (R * (1 - d)⁻¹) + 12), fun {a s k S σ r} ha hs hk hb hr hS => ?_⟩
  set F : ℕ → ℤ → Bool → E → ℝ := fun i j b x =>
    p (2 * 2 ^ i * a x + -1) * q (4 * 2 ^ i * a x + -1) *
      (p (2 ^ i * s x + -j) * q (2 ^ i * s x + (1 - j))) *
        (bif b then q else p) (16 * 2 ^ i * k x + -1) with hF
  have hFc (i : ℕ) (j : ℤ) (b : Bool) : IsCut (24 * M * 2 ^ i) (F i j b) := by
    have hb' : IsCut (M * (16 * 2 ^ i)) fun x =>
        (bif b then q else p) (16 * 2 ^ i * k x + -1) := by
      cases b
      · exact IsCut.comp hp hp1 (fun x => (hM x).1) (by positivity) _ hk fun x => (hb x).2.2
      · exact IsCut.comp hq hq1 (fun x => (hM x).2) (by positivity) _ hk fun x => (hb x).2.2
    have h := (((IsCut.comp hp hp1 (fun x => (hM x).1) (show 0 ≤ (2 * 2 ^ i : ℝ) by positivity)
      (-1) ha fun x => (hb x).1).mul (IsCut.comp hq hq1 (fun x => (hM x).2)
        (show 0 ≤ (4 * 2 ^ i : ℝ) by positivity) (-1) ha fun x => (hb x).1)).mul
      ((IsCut.comp hp hp1 (fun x => (hM x).1) (show 0 ≤ (2 ^ i : ℝ) by positivity) (-j) hs
        fun x => (hb x).2.1).mul (IsCut.comp hq hq1 (fun x => (hM x).2)
          (show 0 ≤ (2 ^ i : ℝ) by positivity) (1 - j) hs fun x => (hb x).2.1))).mul hb'
    rwa [show M * (2 * 2 ^ i) + M * (4 * 2 ^ i) + (M * 2 ^ i + M * 2 ^ i) + M * (16 * 2 ^ i) =
      24 * M * 2 ^ i by ring] at h
  have hp0 {x : ℝ} (h : p x ≠ 0) : x ≤ 1 := le_of_not_gt fun h' => h (h1 x h'.le).1
  have hq0 {x : ℝ} (h : q x ≠ 0) : 0 ≤ x := le_of_not_gt fun h' => h (h0 x h'.le).2
  have hFs (i : ℕ) (j : ℤ) (b : Bool) : ∀ x ∈ tsupport (F i j b), 1 ≤ 4 * (2 ^ i * a x) ∧
      2 ^ i * a x ≤ 1 ∧ |2 ^ i * s x - j| ≤ 1 ∧
        bif b then 1 ≤ 16 * (2 ^ i * k x) else 8 * (2 ^ i * k x) ≤ 1 := by
    have ha' := ha.continuous
    have hs' := hs.continuous
    have hk' := hk.continuous
    intro x hx
    have hcl (f : E → ℝ) (hf : Continuous f) (h : ∀ x, F i j b x ≠ 0 → f x ≤ 1) : f x ≤ 1 :=
      closure_minimal (t := {x | f x ≤ 1}) h (isClosed_le hf continuous_const) hx
    have h0 {x : E} (hx : F i j b x ≠ 0) := mul_ne_zero_iff.1 hx
    have h1 {x : E} (hx : F i j b x ≠ 0) := mul_ne_zero_iff.1 (h0 hx).1
    have h2 := hcl (fun x => 2 - 4 * (2 ^ i * a x)) (by fun_prop) fun x hx => by
      linarith [hq0 (mul_ne_zero_iff.1 (h1 hx).1).2]
    refine ⟨by linarith, hcl (fun x => 2 ^ i * a x) (by fun_prop) fun x hx => by
      linarith [hp0 (mul_ne_zero_iff.1 (h1 hx).1).1], hcl (fun x => |2 ^ i * s x - j|) (by fun_prop)
        fun x hx => abs_le.2 ⟨?_, ?_⟩, ?_⟩
    · linarith [hq0 (mul_ne_zero_iff.1 (h1 hx).2).2]
    · linarith [hp0 (mul_ne_zero_iff.1 (h1 hx).2).1]
    · cases b
      · exact hcl (fun x => 8 * (2 ^ i * k x)) (by fun_prop) fun x hx => by linarith [hp0 (h0 hx).2]
      · have h3 := hcl (fun x => 2 - 16 * (2 ^ i * k x)) (by fun_prop) fun x hx => by
          linarith [hq0 (h0 hx).2]
        exact (by linarith : 1 ≤ 16 * (2 ^ i * k x))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 ≤ 2 ^ n * r := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / r) one_lt_two
    exact ⟨n, ((div_lt_iff₀ hr).1 hn).le⟩
  set o : ℕ → ℤ := fun i => ⌊2 ^ i * (σ - R * d ^ i)⌋ with ho
  set m : ℕ → ℕ := fun i => ⌈2 * 2 ^ i * (R * d ^ i)⌉₊ + 1 with hm
  have h2i (i : ℕ) : (2 : ℝ) ^ i * (1 / 2) ^ i = 1 := by
    rw [← mul_pow]
    norm_num
  refine ⟨(Σ i : Fin n, Fin (m i + 1)) × Bool, inferInstance,
    fun x => F x.1.1 (o x.1.1 + (x.1.2 : ℕ)) x.2, fun x => (1 / 2) ^ (x.1.1 : ℕ), fun x hx => ?_,
    ?_, fun x => ?_, fun x => ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num),
      (hFc _ _ _).1, fun y => ⟨((hFc _ _ _).2 y).1, ?_⟩,
        ⟨(o x.1.1 + (x.1.2 : ℕ)) * (1 / 2) ^ (x.1.1 : ℕ), fun y hy => ?_⟩, ?_⟩⟩
  · obtain ⟨hxr, hx2, hxN⟩ := hS x hx
    have hx0 : 0 < a x := hr.trans_le hxr
    have h2 (i : ℕ) : ∑ y : Fin (m i + 1), (F i (o i + (y : ℕ)) true x ^ 2 +
        F i (o i + (y : ℕ)) false x ^ 2) =
          p (2 * 2 ^ i * a x + -1) ^ 2 - p (2 * 2 ^ (i + 1) * a x + -1) ^ 2 := by
      have h3 : (p (2 * 2 ^ i * a x + -1) * q (4 * 2 ^ i * a x + -1)) ^ 2 =
          p (2 * 2 ^ i * a x + -1) ^ 2 - p (2 * 2 ^ (i + 1) * a x + -1) ^ 2 := by
        rw [htel fun h => by linarith, show 2 * 2 ^ (i + 1) * a x = 4 * 2 ^ i * a x by ring]
      have h4 (j : ℤ) : F i j true x ^ 2 + F i j false x ^ 2 =
          (p (2 * 2 ^ i * a x + -1) * q (4 * 2 ^ i * a x + -1)) ^ 2 *
            (p (2 ^ i * s x + -j) ^ 2 - p (2 ^ i * s x + (1 - j)) ^ 2) := by
        rw [← htel fun h => by linarith]
        simp only [hF, cond_true, cond_false]
        linear_combination (p (2 * 2 ^ i * a x + -1) * q (4 * 2 ^ i * a x + -1) *
          (p (2 ^ i * s x + -j) * q (2 ^ i * s x + (1 - j)))) ^ 2 * hpq (16 * 2 ^ i * k x + -1)
      simp only [h4, ← Finset.mul_sum, ← h3]
      by_cases h5 : p (2 * 2 ^ i * a x + -1) = 0
      · simp [h5]
      have h6 : 2 ^ i * a x ≤ 1 := by linarith [hp0 h5]
      have h7 : |s x - σ| ≤ R * d ^ i := by
        refine le_of_pow_le_pow_left₀ hN (by positivity) (hxN.trans ?_)
        rw [hRN]
        refine mul_le_mul (le_abs_self L) ?_ hx0.le (abs_nonneg L)
        have h8 := mul_le_mul_of_nonneg_right h6 (show (0 : ℝ) ≤ (1 / 2) ^ i by positivity)
        rwa [mul_right_comm, h2i, one_mul, one_mul] at h8
      have h8 := Int.floor_le (2 ^ i * (σ - R * d ^ i))
      have h9 := Int.lt_floor_add_one (2 ^ i * (σ - R * d ^ i))
      have h10 := Nat.le_ceil (2 * 2 ^ i * (R * d ^ i))
      have h11 := mul_le_mul_of_nonneg_left (abs_le.1 h7).1 (show (0 : ℝ) ≤ 2 ^ i by positivity)
      have h12 := mul_le_mul_of_nonneg_left (abs_le.1 h7).2 (show (0 : ℝ) ≤ 2 ^ i by positivity)
      have h13 := Finset.sum_range_sub
        (fun y : ℕ => p (2 ^ i * s x + (1 - ((o i + y : ℤ) : ℝ))) ^ 2) (m i + 1)
      rw [(h0 _ _).1, (h1 _ _).1, ← Fin.sum_univ_eq_sum_range (fun y : ℕ =>
        p (2 ^ i * s x + (1 - ((o i + (y + 1 : ℕ) : ℤ) : ℝ))) ^ 2 -
          p (2 ^ i * s x + (1 - ((o i + y : ℤ) : ℝ))) ^ 2)] at h13
      · refine (congrArg _ ((Finset.sum_congr rfl fun y _ => ?_).trans
          (h13.trans (by norm_num)))).trans (mul_one _)
        congr 4
        push_cast
        ring
      · push_cast
        linarith
      · push_cast [hm]
        linarith
    rw [Fintype.sum_prod_type, Fintype.sum_sigma]
    simp only [Fintype.sum_bool]
    simp only [h2]
    rw [Fin.sum_univ_eq_sum_range (fun i => p (2 * 2 ^ i * a x + -1) ^ 2 -
      p (2 * 2 ^ (i + 1) * a x + -1) ^ 2), Finset.sum_range_sub', (h0 _ _).1, (h1 _ _).1]
    · norm_num
    · linarith [mul_le_mul_of_nonneg_left hxr (show 0 ≤ (2 ^ n : ℝ) by positivity)]
    · linarith
  · have hd1 : d < 1 := rpow_lt_one (by norm_num) (by norm_num) (by positivity)
    have h2 := (summable_geometric_of_lt_one hd0.le hd1).sum_le_tsum (Finset.range n)
      fun i _ => (pow_pos hd0 i).le
    have h3 := summable_geometric_two.sum_le_tsum (Finset.range n)
      fun i _ => (by positivity : (0 : ℝ) ≤ (1 / 2) ^ i)
    rw [tsum_geometric_of_lt_one hd0.le hd1] at h2
    rw [tsum_geometric_two] at h3
    have h4 (i : ℕ) : ((m i + 1 : ℕ) : ℝ) * (2 * (1 / 2) ^ i) ≤
        4 * (R * d ^ i) + 6 * (1 / 2) ^ i := by
      have h5 := (Nat.ceil_lt_add_one (show 0 ≤ 2 * 2 ^ i * (R * d ^ i) by positivity)).le
      have h6 := mul_le_mul_of_nonneg_right h5 (show (0 : ℝ) ≤ 2 * (1 / 2) ^ i by positivity)
      push_cast [hm]
      linear_combination h6 + 4 * (R * d ^ i) * h2i i
    rw [Fintype.sum_prod_type, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    refine (Finset.sum_le_sum fun (i : Fin n) _ => h4 i).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun i => 4 * (R * d ^ i) + 6 * (1 / 2 : ℝ) ^ i),
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    refine le_trans ?_ (le_max_right _ _)
    linarith [mul_le_mul_of_nonneg_left h2 hR0]
  · have h2 {i i' : ℕ} (h : 1 ≤ 4 * (2 ^ i * a x)) (h' : 2 ^ i' * a x ≤ 1) : i' ≤ i + 2 := by
      by_contra h3
      have h4 : 0 < a x := by
        have : (0 : ℝ) < 4 * 2 ^ i := by positivity
        exact pos_of_mul_pos_right (by linarith) this.le
      have h5 := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (one_le_two (α := ℝ)) (show i + 3 ≤ i' by omega)) h4.le
      rw [pow_add] at h5
      linarith
    refine (ncard_le_ncard_of_injOn (t := univ) (fun y => (((y.1.1 : ℕ) : ZMod 3),
      ((o y.1.1 + (y.1.2 : ℕ) : ℤ) : ZMod 3), y.2)) (fun _ _ => mem_univ _) ?_).trans ?_
    · rintro ⟨⟨i, j⟩, b⟩ hx ⟨⟨i', j'⟩, b'⟩ hx' h
      obtain ⟨h3, h4, h5, -⟩ := hFs _ _ _ x hx
      obtain ⟨h3', h4', h5', -⟩ := hFs _ _ _ x hx'
      obtain ⟨h6, h7, rfl⟩ : ((i : ℕ) : ZMod 3) = ((i' : ℕ) : ZMod 3) ∧
        ((o i + (j : ℕ) : ℤ) : ZMod 3) = ((o i' + (j' : ℕ) : ℤ) : ZMod 3) ∧ b = b' := by
          simpa using h
      obtain rfl : i = i' := by
        have h8 := (ZMod.natCast_eq_natCast_iff' _ _ 3).1 h6
        have h9 : (i' : ℕ) ≤ i + 2 := h2 h3 h4'
        have h10 : (i : ℕ) ≤ i' + 2 := h2 h3' h4
        omega
      obtain rfl : j = j' := by
        have h8 := (ZMod.intCast_eq_intCast_iff' _ _ 3).1 h7
        have h9 : |((o i + (j : ℕ) : ℤ) : ℝ) - ((o i + (j' : ℕ) : ℤ) : ℝ)| ≤ 2 := by
          rw [abs_le] at h5 h5' ⊢
          constructor <;> linarith
        have h10 : |(o i + (j : ℕ)) - (o i + (j' : ℕ))| ≤ 2 := by exact_mod_cast h9
        rw [abs_le] at h10
        omega
      rfl
    · rw [ncard_univ, Nat.card_eq_fintype_card]
      decide
  · refine (mul_le_mul_of_nonneg_left ((hFc _ _ _).2 y).2 (by positivity)).trans ?_
    rw [mul_left_comm, mul_comm ((1 / 2 : ℝ) ^ _), h2i, mul_one]
    exact le_max_left _ _
  · obtain ⟨h2, h3, h4, -⟩ := hFs _ _ _ y hy
    have h5 := h2i x.1.1
    rw [abs_le] at h4 ⊢
    push_cast at h4
    have h6 : (0 : ℝ) < (1 / 2) ^ (x.1.1 : ℕ) := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (1 / 2 : ℝ) ^ (x.1.1 : ℕ) * h2 + 4 * a y * h5
    · linear_combination (1 / 2 : ℝ) ^ (x.1.1 : ℕ) * h3 - a y * h5
    · linear_combination (1 / 2 : ℝ) ^ (x.1.1 : ℕ) * h4.1 + s y * h5
    · linear_combination (1 / 2 : ℝ) ^ (x.1.1 : ℕ) * h4.2 - s y * h5
  · obtain ⟨⟨i, j⟩, b⟩ := x
    cases b
    · refine .inr fun y hy => ?_
      have h2 : 8 * (2 ^ (i : ℕ) * k y) ≤ 1 := (hFs _ _ _ y hy).2.2.2
      linear_combination (1 / 2 : ℝ) ^ (i : ℕ) * h2 - 8 * k y * h2i i
    · refine .inl fun y hy => ?_
      have h2 : 1 ≤ 16 * (2 ^ (i : ℕ) * k y) := (hFs _ _ _ y hy).2.2.2
      linear_combination (1 / 2 : ℝ) ^ (i : ℕ) * h2 + 16 * k y * h2i i
