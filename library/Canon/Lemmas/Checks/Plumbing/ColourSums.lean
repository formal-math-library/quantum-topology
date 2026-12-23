/-
Sums over the colours of one vertex of a plumbing graph.
-/
import Canon.GPPV.SurgerySum
import Canon.Lemmas.Plumbing.WRTSum

/-!
# Sums over the colour of one vertex

The colour of a vertex of weight `±1` or `0` with at most two neighbours can be summed out of the
surgery formula of a plumbing graph.  At `±1` the sum is a translate of the quadratic Gauss sum, at
`0` it is the orthogonality of sines.

## Main results

* `ColourSums.sum_twist`: the sum at the weight `±1`.
* `ColourSums.sum_sine`: the sum at the weight `0`.
-/

open Complex Finset Plumbing

namespace Checks.ColourSums

variable {k : ℕ} {ε : ℤ}

/-- The phase `exp (πi ε n² / 2k)`. -/
noncomputable def gauss (k : ℕ) (ε n : ℤ) : ℂ :=
  exp (Real.pi * I * ε * n ^ 2 / (2 * k))

/-- A sum over a period may be translated. -/
theorem sum_range_add {N : ℕ} {h : ℤ → ℂ} (hper : ∀ n, h (n + N) = h n) (c : ℤ) :
    ∑ n ∈ range N, h (n + c) = ∑ n ∈ range N, h n := by
  have key (h : ℤ → ℂ) (hper : ∀ n, h (n + N) = h n) :
      ∑ n ∈ range N, h (n + 1) = ∑ n ∈ range N, h n := by
    have h1 := Finset.sum_range_succ (fun n : ℕ ↦ h n) N
    rw [Finset.sum_range_succ' (fun n : ℕ ↦ h n) N, show h (N : ℤ) = h 0 by simpa using hper 0]
      at h1
    exact_mod_cast add_right_cancel h1
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← ih, ← key (fun n ↦ h (n + c)) fun n ↦ by rw [add_right_comm, hper]]
    exact sum_congr rfl fun n _ ↦ by rw [add_comm (c : ℤ) 1, add_assoc]
  | pred c ih =>
    rw [← ih, ← key (fun n ↦ h (n + (-c - 1))) fun n ↦ by rw [add_right_comm, hper]]
    exact sum_congr rfl fun n _ ↦ by congr 1; ring

/-- An even function of period `2k` that vanishes at `0` and `k`: its sum over the colours is half
the sum over a period. -/
theorem two_mul_sum_Icc {g : ℤ → ℂ} (h0 : g 0 = 0) (hk : g k = 0) (heven : ∀ n, g (-n) = g n)
    (hper : ∀ n, g (n + (2 * k : ℕ)) = g n) :
    2 * ∑ n ∈ Icc 1 (k - 1), g n = ∑ n ∈ range (2 * k), g n := by
  have hhalf : ∑ n ∈ Icc 1 (k - 1), g (n : ℤ) = ∑ n ∈ range k, g (n : ℤ) := by
    refine sum_subset (fun n hn ↦ ?_) fun n hn hn' ↦ ?_
    · simp only [mem_Icc, mem_range] at hn ⊢
      omega
    · simp only [mem_Icc, mem_range] at hn hn'
      rw [show n = 0 by omega]
      simpa using h0
  have hupper : ∑ j ∈ range k, g ((k + j : ℕ) : ℤ) = ∑ j ∈ range k, g (j : ℤ) := by
    have h1 := Finset.sum_range_succ (fun n : ℕ ↦ g n) k
    rw [Finset.sum_range_succ' (fun n : ℕ ↦ g n) k] at h1
    simp only [Nat.cast_zero, h0, hk, add_zero] at h1
    rw [← h1, ← Finset.sum_range_reflect]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [← heven, ← hper]
    congr 1
    omega
  rw [two_mul k, Finset.sum_range_add, hupper, hhalf, two_mul]

/-- The phases have the period `2k`. -/
theorem gauss_add (hk : k ≠ 0) (n : ℤ) : gauss k ε (n + (2 * k : ℕ)) = gauss k ε n := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  refine exp_eq_exp_iff_exists_int.2 ⟨ε * (n + k), ?_⟩
  push_cast
  field_simp
  ring

/-- A linear phase translates the quadratic one. -/
theorem exp_mul_gauss (hε : ε = 1 ∨ ε = -1) (n c : ℤ) :
    exp (Real.pi * I * (n * c : ℤ) / k) * gauss k ε n =
      gauss k (-ε) c * gauss k ε (n + ε * c) := by
  simp only [gauss, ← exp_add]
  congr 1
  rcases hε with rfl | rfl <;> push_cast <;> ring

/-- The quadratic Gauss sum with a linear phase. -/
theorem sum_exp_mul_gauss (hk : k ≠ 0) (hε : ε = 1 ∨ ε = -1) (c : ℤ) :
    ∑ n ∈ range (2 * k), exp (Real.pi * I * (n * c : ℤ) / k) * gauss k ε n =
      gauss k (-ε) c * ∑ n ∈ range (2 * k), gauss k ε n := by
  rw [← sum_range_add (fun n ↦ gauss_add hk n) (ε * c), mul_sum]
  exact sum_congr rfl fun n _ ↦ exp_mul_gauss hε n c

/-- The product of two sines. -/
theorem quantumSine_mul (n a b : ℤ) :
    quantumSine k (n * a) * quantumSine k (n * b) =
      exp (Real.pi * I * (n * (a + b) : ℤ) / k) + exp (Real.pi * I * (n * (-(a + b)) : ℤ) / k) -
        exp (Real.pi * I * (n * (a - b) : ℤ) / k) - exp (Real.pi * I * (n * (b - a) : ℤ) / k) := by
  have h (x y : ℤ) : exp (Real.pi * I * x / k) * exp (Real.pi * I * y / k) =
      exp (Real.pi * I * (x + y : ℤ) / k) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  have h' (x : ℤ) : exp (-(Real.pi * I * x / k)) = exp (Real.pi * I * (-x : ℤ) / k) := by
    congr 1
    push_cast
    ring
  simp only [quantumSine, h', sub_mul, mul_sub, h]
  ring_nf

/-- Two sines and a quadratic phase, summed over a period. -/
theorem sum_range_sine (hk : k ≠ 0) (hε : ε = 1 ∨ ε = -1) (a b : ℤ) :
    ∑ n ∈ range (2 * k), quantumSine k (n * a) * quantumSine k (n * b) * gauss k ε n =
      -(2 * ε) * (∑ n ∈ range (2 * k), gauss k ε n) * (gauss k (-ε) a * gauss k (-ε) b) *
        quantumSine k (a * b) := by
  have h (c : ℤ) := sum_exp_mul_gauss hk hε c
  have e : gauss k (-ε) (a + b) - gauss k (-ε) (a - b) =
      -ε * (gauss k (-ε) a * gauss k (-ε) b) * quantumSine k (a * b) := by
    have h1 (b : ℤ) : gauss k (-ε) (a + b) =
        gauss k (-ε) a * gauss k (-ε) b * exp (-(ε * (Real.pi * I * (a * b : ℤ) / k))) := by
      simp only [gauss, ← exp_add]
      congr 1
      push_cast
      ring
    have h2 : gauss k (-ε) (-b) = gauss k (-ε) b := by simp [gauss]
    rw [sub_eq_add_neg a, h1, h1, h2, quantumSine]
    rcases hε with rfl | rfl <;> push_cast <;> ring_nf
  have e' (c : ℤ) : gauss k (-ε) (-c) = gauss k (-ε) c := by simp [gauss]
  simp only [quantumSine_mul, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, h]
  rw [e', ← neg_sub a b, e']
  linear_combination 2 * (∑ n ∈ range (2 * k), gauss k ε n) * e

/-- The twist `ζ ^ (w (n² - 1) / 4)` of the colour `n` at a vertex of weight `w`. -/
noncomputable def twist (k : ℕ) (w n : ℤ) : ℂ :=
  exp (2 * Real.pi * I * (w * (n ^ 2 - 1) : ℤ) / (4 * k))

/-- The twist by quadratic phases. -/
theorem twist_eq (w n : ℤ) : twist k w n = gauss k w n * gauss k (-w) 1 := by
  simp only [twist, gauss, ← exp_add]
  congr 1
  push_cast
  ring

/-- The quantum integers are quotients of sines. -/
theorem qNumber_eq (x : ℤ) : qNumber k x = quantumSine k x / quantumSine k 1 := by
  simp [qNumber, quantumSine]

/-- The surgery sum of one vertex. -/
theorem surgerySum_singleVertex (w : ℤ) :
    (singleVertex w).surgerySum k = ∑ n ∈ Icc 1 (k - 1), qNumber k n ^ 2 * twist k w n := by
  have hdeg (v) : (singleVertex w).degree v = 0 := by
    simp [Graph.degree, singleVertex, SimpleGraph.neighborSet]
  rw [Graph.surgerySum]
  refine sum_nbij' (fun n ↦ n 0) (fun a _ ↦ a) (fun n hn ↦ Fintype.mem_piFinset.1 hn 0)
    (fun a ha ↦ Fintype.mem_piFinset.2 fun _ ↦ ha)
    (fun n _ ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]) (fun a _ ↦ rfl) fun n _ ↦ ?_
  simp [hdeg, zpow_ofNat, twist]
  simp [singleVertex]

/-- Two sines and a quadratic phase, summed over the colours. -/
theorem sum_Icc_sine (hk : k ≠ 0) (hε : ε = 1 ∨ ε = -1) (a b : ℤ) :
    ∑ n ∈ Icc 1 (k - 1), quantumSine k (n * a) * quantumSine k (n * b) * gauss k ε n =
      -ε * (∑ n ∈ range (2 * k), gauss k ε n) * (gauss k (-ε) a * gauss k (-ε) b) *
        quantumSine k (a * b) := by
  have h1 (c : ℤ) : quantumSine k (k * c) = 0 := (quantumSine_eq_zero_iff hk _).2 ⟨c, rfl⟩
  have h2 (n c : ℤ) : quantumSine k ((n + (2 * k : ℕ)) * c) = quantumSine k (n * c) := by
    rw [← quantumSine_add_mul hk (n * c) c]
    congr 1
    push_cast
    ring
  have h := two_mul_sum_Icc (k := k)
    (g := fun n ↦ quantumSine k (n * a) * quantumSine k (n * b) * gauss k ε n)
    (by simp [quantumSine]) (by simp [h1]) (fun n ↦ by simp [quantumSine_neg, gauss])
    fun n ↦ by simp only [h2, gauss_add hk]
  rw [sum_range_sine hk hε] at h
  linear_combination h / 2

/-- **The sum over the colour of a vertex of weight `±1`** whose neighbours have the colours `a` and
`b`. -/
theorem sum_twist (hk : 2 ≤ k) (hε : ε = 1 ∨ ε = -1) (a b : ℤ) :
    ∑ n ∈ Icc 1 (k - 1), qNumber k (n * a) * qNumber k (n * b) * twist k ε n =
      (singleVertex ε).surgerySum k * (qNumber k (a * b) * twist k (-ε) a * twist k (-ε) b) := by
  have hk0 : k ≠ 0 := by omega
  have hS := quantumSine_one_ne_zero hk
  have h (a b : ℤ) : ∑ n ∈ Icc 1 (k - 1), qNumber k (n * a) * qNumber k (n * b) * twist k ε n =
      (quantumSine k 1 ^ 2)⁻¹ * gauss k (-ε) 1 *
        ∑ n ∈ Icc 1 (k - 1), quantumSine k (n * a) * quantumSine k (n * b) * gauss k ε n := by
    rw [mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [qNumber_eq, qNumber_eq, twist_eq]
    field_simp
  have h1 := h 1 1
  simp only [mul_one, ← sq] at h1
  have h2 := sum_Icc_sine hk0 hε 1 1
  simp only [mul_one, ← sq, one_pow] at h2
  have h3 : gauss k ε 1 * gauss k (-ε) 1 = 1 := by
    rw [gauss, gauss, ← exp_add, ← exp_zero]
    congr 1
    push_cast
    ring
  rw [surgerySum_singleVertex, h, h1, sum_Icc_sine hk0 hε, h2, qNumber_eq, twist_eq, twist_eq,
    neg_neg]
  field_simp
  linear_combination ε * (∑ n ∈ range (2 * k), gauss k ε n) * gauss k (-ε) a * gauss k (-ε) b *
    quantumSine k (a * b) * gauss k (-ε) 1 * (gauss k ε 1 * gauss k (-ε) 1 + 1) * h3

/-- The sum of a linear phase over a period. -/
theorem sum_range_exp (hk : k ≠ 0) {c : ℤ} (hc : ¬(2 * k : ℤ) ∣ c) :
    ∑ n ∈ range (2 * k), exp (Real.pi * I * (n * c : ℤ) / k) = 0 := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have h (n : ℕ) : exp (Real.pi * I * (n * c : ℤ) / k) = exp (Real.pi * I * c / k) ^ n := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have h1 : exp (Real.pi * I * c / k) ≠ 1 := by
    rw [ne_eq, exp_eq_one_iff]
    rintro ⟨n, hn⟩
    refine hc ⟨n, ?_⟩
    field_simp at hn
    exact_mod_cast (by linear_combination hn : (c : ℂ) = 2 * k * n)
  simp only [h]
  rw [geom_sum_eq h1, ← exp_nat_mul, exp_eq_one_iff.2 ⟨c, by push_cast; field_simp⟩, sub_self,
    zero_div]

/-- The orthogonality of sines. -/
theorem sum_Icc_sine_mul {a b : ℕ} (ha : a ∈ Icc 1 (k - 1)) (hb : b ∈ Icc 1 (k - 1)) :
    ∑ n ∈ Icc 1 (k - 1), quantumSine k (n * a) * quantumSine k (n * b) =
      if a = b then -(2 * k : ℂ) else 0 := by
  rw [mem_Icc] at ha hb
  have hk : k ≠ 0 := by omega
  have h1 (c : ℤ) : quantumSine k (k * c) = 0 := (quantumSine_eq_zero_iff hk _).2 ⟨c, rfl⟩
  have h2 (n c : ℤ) : quantumSine k ((n + (2 * k : ℕ)) * c) = quantumSine k (n * c) := by
    rw [← quantumSine_add_mul hk (n * c) c]
    congr 1
    push_cast
    ring
  have h := two_mul_sum_Icc (k := k) (g := fun n ↦ quantumSine k (n * a) * quantumSine k (n * b))
    (by simp [quantumSine]) (by simp [h1]) (fun n ↦ by simp [quantumSine_neg]) fun n ↦ by
      simp only [h2]
  have h3 {c : ℤ} (h0 : c ≠ 0) (h1 : |c| < 2 * k) :
      ∑ n ∈ range (2 * k), exp (Real.pi * I * (n * c : ℤ) / k) = 0 :=
    sum_range_exp hk fun h ↦ h0 (Int.eq_zero_of_abs_lt_dvd h h1)
  suffices ∑ n ∈ range (2 * k), quantumSine k (n * a) * quantumSine k (n * b) =
      if a = b then -(4 * k : ℂ) else 0 by
    rw [this] at h
    split_ifs at h ⊢ <;> linear_combination h / 2
  simp only [quantumSine_mul, sum_add_distrib, sum_sub_distrib]
  rw [h3 (by omega) (by rw [abs_lt]; omega), h3 (by omega) (by rw [abs_lt]; omega)]
  split_ifs with hab
  · subst hab
    simp
    ring
  · rw [h3 (by omega) (by rw [abs_lt]; omega), h3 (by omega) (by rw [abs_lt]; omega)]
    simp

/-- **The sum over the colour of a vertex of weight `0`** between two vertices of the colours `a`
and `b`: it is zero unless these are equal. -/
theorem sum_sine {a b : ℕ} (ha : a ∈ Icc 1 (k - 1)) (hb : b ∈ Icc 1 (k - 1)) :
    ∑ n ∈ Icc 1 (k - 1), qNumber k (n * a) * qNumber k (n * b) =
      if a = b then (singleVertex 0).surgerySum k else 0 := by
  have h {a b : ℕ} (ha : a ∈ Icc 1 (k - 1)) (hb : b ∈ Icc 1 (k - 1)) :
      ∑ n ∈ Icc 1 (k - 1), qNumber k (n * a) * qNumber k (n * b) =
        if a = b then (quantumSine k 1 ^ 2)⁻¹ * -(2 * k) else 0 := by
    simp only [qNumber_eq, div_mul_div_comm, ← sum_div, sum_Icc_sine_mul ha hb]
    split_ifs <;> ring
  rw [mem_Icc] at ha
  have h1 : 1 ∈ Icc 1 (k - 1) := mem_Icc.2 ⟨le_rfl, by omega⟩
  have h2 := h h1 h1
  simp only [Nat.cast_one, mul_one, ← sq, if_true] at h2
  rw [h (mem_Icc.2 ha) hb, surgerySum_singleVertex]
  simp only [twist, zero_mul, Int.cast_zero, mul_zero, zero_div, exp_zero, mul_one, h2]

end Checks.ColourSums
