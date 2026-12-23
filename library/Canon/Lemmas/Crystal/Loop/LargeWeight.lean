/-
Kashiwara's operators of the negative part and of the modules of large highest weight.
-/
import Canon.Lemmas.Crystal.Loop.Consequences
import Canon.Lemmas.Crystal.Loop.Uniqueness
import Canon.Lemmas.Crystal.Sl2Tensor

/-!
# Kashiwara's operators on `V(λ)` for large `λ`

Let `P` be an element of the negative part `f` of the quantum group, written along its
`i`-strings as `P = ∑ k, θ_i^(k) u_k` with `e'_i (u_k) = 0`.  In the module `V(λ)` the vector
`u_k • v_λ` is not killed by `E_i`, but `E_i (u_k • v_λ)` is `q_i ^ ⟨h_i, λ⟩ / (q_i - q_i⁻¹)`
times `r_i (u_k) • v_λ`, which is small when `⟨h_i, λ⟩` is large.  This file turns that remark
into the comparison of Kashiwara's operators of `f` and of `V(λ)`:

* `Crystal.IsSl2.lowerTilde_dividedPowerInt_sub_mem`,
  `Crystal.IsSl2.raiseTilde_dividedPowerInt_sub_mem`: in a module of quantum `sl₂`, `f̃` and `ẽ`
  almost commute with the divided powers of `F` on a weight vector `y` for which `E y` is small;
* `QuantumGroup.IntegrableModule.RootForm.opE_smul_vector_of_der_eq_zero`: the formula for
  `E_i (u • v_λ)` when `e'_i (u) = 0`;
* `QuantumGroup.IntegrableModule.RootForm.comparable_eq_top`,
  `QuantumGroup.IntegrableModule.RootForm.exists_forall_kashiwara_smul_vector_sub_mem`: for every `P` in
  `f` and every `i` there is `N` such that `(f̃_i P) • v_λ ≡ f̃_i (P • v_λ)` and
  `(ẽ_i P) • v_λ ≡ ẽ_i (P • v_λ)` modulo `q L(λ)` whenever `⟨h_i, λ⟩ ≥ N`, provided the lattices
  `L(λ)` are stable under `ẽ_i` and every element of `f` is brought into all of them by one
  power of `q`.
-/

namespace Crystal

open QuantumGroup
open scoped DirectSum Pointwise

section DividedPower

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {v : Kˣ} {E F T : Module.End K V}

/-- Divided powers compose by a Gaussian binomial coefficient:
`F^(a) F^(b) = [a + b choose a] F^(a+b)`. -/
theorem dividedPowerInt_dividedPowerInt (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1) (F : Module.End K V)
    (a b : ℕ) (x : V) :
    dividedPowerInt v F a (dividedPowerInt v F b x) =
      qBinomial v (a + b) a • dividedPowerInt v F ((a + b : ℕ) : ℤ) x := by
  have ha : qFactorial v a ≠ 0 := qFactorial_ne_zero_of_not_root hv a
  have hb : qFactorial v b ≠ 0 := qFactorial_ne_zero_of_not_root hv b
  have hab : qFactorial v (a + b) ≠ 0 := qFactorial_ne_zero_of_not_root hv (a + b)
  have h := qBinomial_mul_qFactorial v (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  rw [dividedPowerInt_natCast, dividedPowerInt_natCast, dividedPowerInt_natCast,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul,
    smul_smul, pow_add, Module.End.mul_apply]
  congr 1
  have hbin : qBinomial v (a + b) a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact hab h.symm
  rw [← h]
  field_simp

end DividedPower

section Scaled

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- A linear map over `ℚ(q)` that preserves an `A₀`-submodule `L` preserves `c L` for every
scalar `c`. -/
theorem map_mem_smul_pointwise (f : V →ₗ[RatFunc ℚ] V) {L : Submodule regularAtZero V}
    (hf : ∀ x ∈ L, f x ∈ L) (c : RatFunc ℚ) {x : V} (hx : x ∈ c • L) : f x ∈ c • L := by
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [map_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (hf y hy)

/-- `c L` is stable under multiplication by the elements of `A₀`. -/
theorem smul_mem_smul_pointwise {L : Submodule regularAtZero V} {a : RatFunc ℚ}
    (ha : a ∈ regularAtZero) (c : RatFunc ℚ) {x : V} (hx : x ∈ c • L) : a • x ∈ c • L :=
  (c • L).smul_mem ⟨a, ha⟩ hx

/-- `(c a) L ⊆ c L` for `a` in `A₀`. -/
theorem mul_smul_pointwise_le (L : Submodule regularAtZero V) (c : RatFunc ℚ) {a : RatFunc ℚ}
    (ha : a ∈ regularAtZero) : (c * a) • L ≤ c • L := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [mul_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (L.smul_mem ⟨a, ha⟩ hy)

/-- An element of `c L` multiplied by `b` lies in `(b c) L`. -/
theorem smul_mem_mul_smul_pointwise {L : Submodule regularAtZero V} (b c : RatFunc ℚ) {x : V}
    (hx : x ∈ c • L) : b • x ∈ (b * c) • L := by
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [smul_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ hy

end Scaled

section Sl2Estimate

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
variable {v : (RatFunc ℚ)ˣ} {E F T : Module.End (RatFunc ℚ) V}

/-- An `A₀`-submodule stable under `ẽ` and `f̃` contains the string components of its
elements. -/
theorem IsSl2.dividedPowerInt_component_mem (h : IsSl2 v E F T) {L : Submodule regularAtZero V}
    (hE : ∀ x ∈ L, raiseTilde v E F T x ∈ L) (hF : ∀ x ∈ L, lowerTilde v E F T x ∈ L)
    (l : ⨁ n, stringHead v E T n) (hl : stringSum v (stringHead v E T) F 0 l ∈ L) (n : ℕ) :
    dividedPowerInt v F n ((l n : stringHead v E T n) : V) ∈ L := by
  have h1 := h.component_mem_of_stable (fun _ => L.toAddSubgroup) 0 (fun _ _ x hx => hE x hx)
    (fun _ x hx => hF x hx) l (by simpa using hl) (Nat.zero_le n) (Nat.zero_le n)
  simpa using h1

/-- If an `A₀`-submodule stable under `f̃` contains `F^(n) u`, for `u` killed by `E` of weight
`m`, it contains `F^(a) u` for all `a ≥ n`. -/
theorem IsSl2.dividedPowerInt_mem_of_le (h : IsSl2 v E F T) {L : Submodule regularAtZero V}
    (hF : ∀ x ∈ L, lowerTilde v E F T x ∈ L) {m : ℕ} {u : V} (hu : E u = 0)
    (hT : T u = ((v ^ (m : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u) {n a : ℕ} (hna : n ≤ a)
    (hn : dividedPowerInt v F n u ∈ L) : dividedPowerInt v F a u ∈ L := by
  rcases Nat.lt_or_ge m a with hma | ham
  · rw [h.dividedPowerInt_eq_zero_of_lt hu hT hma]
    exact zero_mem _
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hna
    have hpow : ∀ (k : ℕ) (x : V), x ∈ L → (lowerTilde v E F T ^ k) x ∈ L := by
      intro k
      induction k with
      | zero => intro x hx; simpa using hx
      | succ k ih =>
        intro x hx
        rw [pow_succ', Module.End.mul_apply]
        exact hF _ (ih x hx)
    have h1 := stringShift_one_pow_apply v (stringHead v E T) F h.bijective
      (antitone_stringHead v E T) j n (mem_stringHead ham hu hT)
    have h2 := hpow j _ hn
    rw [show lowerTilde v E F T = stringShift v (stringHead v E T) F 1 from rfl, h1] at h2
    exact_mod_cast h2

end Sl2Estimate

section Head

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {v : Kˣ} {E F T : Module.End K V}

/-- A vector `y` of weight `m ≥ 0` of a module of quantum `sl₂` is the sum of a vector killed by
`E`, of the same weight, and of an explicit combination of the string components of `E y`: if
`E y = ∑ j, F^(j) z_j` is the decomposition into strings, then
`y - ∑ j, [m + j + 2]⁻¹ F^(j+1) z_j` is killed by `E`. -/
theorem IsSl2.exists_head_add (h : IsSl2 v E F T) {m : ℕ} {y : V}
    (hy : T y = ((v ^ (m : ℤ) : Kˣ) : K) • y) (l : ⨁ n, stringHead v E T n)
    (hl : stringSum v (stringHead v E T) F 0 l = E y) (M : ℕ) (hM : ∀ j, M ≤ j → l j = 0) :
    ∃ u : V, E u = 0 ∧ T u = ((v ^ (m : ℤ) : Kˣ) : K) • u ∧
      y = u + ∑ j ∈ Finset.range M, (qInt v ((m : ℤ) + j + 2))⁻¹ •
        dividedPowerInt v F ((j + 1 : ℕ) : ℤ) ((l j : stringHead v E T j) : V) := by
  have hTl : ∀ j : ℕ, T ((l j : stringHead v E T j) : V) =
      ((v ^ ((m : ℤ) + 2 + 2 * j) : Kˣ) : K) • ((l j : stringHead v E T j) : V) := by
    intro j
    refine h.torus_component l ?_ j
    rw [hl]
    exact h.weight_raise m y hy
  have hEl : ∀ j : ℕ, E ((l j : stringHead v E T j) : V) = 0 := fun j =>
    raise_eq_zero_of_mem_stringHead (l j).2
  have hq : ∀ j : ℕ, qInt v ((m : ℤ) + j + 2) ≠ 0 := fun j =>
    qInt_ne_zero_of_not_root h.not_root (by omega)
  refine ⟨y - ∑ j ∈ Finset.range M, (qInt v ((m : ℤ) + j + 2))⁻¹ •
    dividedPowerInt v F ((j + 1 : ℕ) : ℤ) ((l j : stringHead v E T j) : V), ?_, ?_, by abel⟩
  · rw [map_sub, map_sum, ← hl, stringSum_eq_sum_range v _ F 0 l M hM, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, h.raise_dividedPowerInt_succ (hEl j) (hTl j) j, smul_smul, add_zero,
      show (m : ℤ) + 2 + 2 * j - j = (m : ℤ) + j + 2 by ring, inv_mul_cancel₀ (hq j), one_smul]
  · rw [map_sub, map_sum, hy, smul_sub, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, h.torus_dividedPower, hTl j, map_smul, smul_smul, smul_smul, smul_smul,
      mul_assoc, ← Units.val_mul, ← zpow_add, mul_comm]
    congr 4
    push_cast
    ring

end Head

section Coefficient

variable {v : (RatFunc ℚ)ˣ}

/-- For `v` in `q A₀` and `j < M`, the scalar `[m + j + 2]⁻¹ [a + j + 1 choose a]` is
`v ^ (m + 1 - a M)` times an element of `A₀`. -/
theorem exists_inv_qInt_mul_qBinomial (hv : (v : RatFunc ℚ) ∈ regularAtZero)
    (hv0 : evalZero (v : RatFunc ℚ) = 0) (m a : ℕ) {j M : ℕ} (hj : j < M) :
    ∃ A ∈ regularAtZero, (qInt v ((m : ℤ) + j + 2))⁻¹ * qBinomial v (a + (j + 1)) a =
      ((v ^ ((m : ℤ) + 1 - a * M) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * A := by
  have h1 := evalZero_pow_mul_qInt hv hv0 (m + j + 1)
  rw [show ((m + j + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + j + 2 by push_cast; ring] at h1
  have h2 := evalZero_pow_mul_qBinomial hv hv0 (Nat.le_add_right a (j + 1))
  rw [Nat.add_sub_cancel_left] at h2
  have hx : (v : RatFunc ℚ) ≠ 0 := v.ne_zero
  refine ⟨(v : RatFunc ℚ) ^ (j + a * (M - (j + 1))) *
      ((v : RatFunc ℚ) ^ (m + j + 1) * qInt v ((m : ℤ) + j + 2))⁻¹ *
      ((v : RatFunc ℚ) ^ (a * (j + 1)) * qBinomial v (a + (j + 1)) a),
    mul_mem (mul_mem (pow_mem hv _)
      (mem_regularAtZero_of_evalZero_eq_one (evalZero_inv_eq_one h1)))
      (mem_regularAtZero_of_evalZero_eq_one h2), ?_⟩
  have key : ((v ^ ((m : ℤ) + 1 - a * M) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
      (v : RatFunc ℚ) ^ (j + a * (M - (j + 1))) * ((v : RatFunc ℚ) ^ (m + j + 1))⁻¹ *
      (v : RatFunc ℚ) ^ (a * (j + 1)) = 1 := by
    rw [Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
      ← zpow_add₀ hx, ← zpow_add₀ hx, ← zpow_add₀ hx]
    convert zpow_zero (v : RatFunc ℚ) using 2
    push_cast [Nat.cast_sub (Nat.succ_le_of_lt hj)]
    ring
  rw [mul_inv]
  linear_combination (-((qInt v ((m : ℤ) + j + 2))⁻¹ * qBinomial v (a + (j + 1)) a)) * key

end Coefficient

section Estimate

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
variable {v : (RatFunc ℚ)ˣ} {E F T : Module.End (RatFunc ℚ) V}

/-- The divided powers of a vector `y` of weight `m` whose image `E y` is small are close to
those of a vector killed by `E`.  Let `L` be an `A₀`-submodule stable under `ẽ` and `f̃`, and
let `E y` lie in `c L`, with at most `M` string components.  Then there is `u` of weight `m`
killed by `E` such that `F^(a) y - F^(a) u` lies in `v ^ (m + 1 - a M) c L` for all `a`. -/
theorem IsSl2.exists_head_dividedPowerInt_sub_mem (h : IsSl2 v E F T)
    (hv : (v : RatFunc ℚ) ∈ regularAtZero) (hv0 : evalZero (v : RatFunc ℚ) = 0)
    {L : Submodule regularAtZero V}
    (hE : ∀ x ∈ L, raiseTilde v E F T x ∈ L) (hF : ∀ x ∈ L, lowerTilde v E F T x ∈ L)
    {m : ℕ} {y : V} (hy : T y = ((v ^ (m : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • y) (c : RatFunc ℚ)
    (l : ⨁ n, stringHead v E T n) (hl : stringSum v (stringHead v E T) F 0 l = E y)
    (hEy : E y ∈ c • L) (M : ℕ) (hM : ∀ j, M ≤ j → l j = 0) :
    ∃ u : V, E u = 0 ∧ T u = ((v ^ (m : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u ∧ ∀ a : ℕ,
      dividedPowerInt v F a y - dividedPowerInt v F a u ∈
        (((v ^ ((m : ℤ) + 1 - a * M) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * c) • L := by
  obtain ⟨u, hEu, hTu, hyu⟩ := h.exists_head_add hy l hl M hM
  refine ⟨u, hEu, hTu, fun a => ?_⟩
  have hE' : ∀ x ∈ c • L, raiseTilde v E F T x ∈ c • L := fun x hx =>
    map_mem_smul_pointwise _ hE c hx
  have hF' : ∀ x ∈ c • L, lowerTilde v E F T x ∈ c • L := fun x hx =>
    map_mem_smul_pointwise _ hF c hx
  have hTl : ∀ j : ℕ, T ((l j : stringHead v E T j) : V) =
      ((v ^ (((m + 2 + 2 * j : ℕ) : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        ((l j : stringHead v E T j) : V) := by
    intro j
    have h1 := h.torus_component l (w := (m : ℤ) + 2) (by rw [hl]; exact h.weight_raise m y hy) j
    rw [h1]
    congr 3
  have hsub : dividedPowerInt v F a y - dividedPowerInt v F a u =
      ∑ j ∈ Finset.range M, ((qInt v ((m : ℤ) + j + 2))⁻¹ * qBinomial v (a + (j + 1)) a) •
        dividedPowerInt v F ((a + (j + 1) : ℕ) : ℤ) ((l j : stringHead v E T j) : V) := by
    rw [← map_sub]
    nth_rewrite 1 [hyu]
    rw [add_sub_cancel_left, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, dividedPowerInt_dividedPowerInt h.not_root, smul_smul]
  rw [hsub]
  refine Submodule.sum_mem _ fun j hj => ?_
  obtain ⟨A, hA, hcoef⟩ := exists_inv_qInt_mul_qBinomial hv hv0 m a (Finset.mem_range.mp hj)
  have hcomp := h.dividedPowerInt_component_mem hE' hF' l (by rw [hl]; exact hEy) j
  have hhigh := h.dividedPowerInt_mem_of_le hF' (raise_eq_zero_of_mem_stringHead (l j).2) (hTl j)
    (show j ≤ a + (j + 1) by omega) hcomp
  have hmem := smul_mem_mul_smul_pointwise
    ((v ^ ((m : ℤ) + 1 - a * M) : (RatFunc ℚ)ˣ) : RatFunc ℚ) c (smul_mem_smul_pointwise hA c hhigh)
  rw [smul_smul] at hmem
  rw [hcoef]
  exact hmem

/-- The scaled lattices `v ^ a c L` decrease with `a`, for `v` in `A₀`. -/
theorem zpow_mul_smul_pointwise_le (hv : (v : RatFunc ℚ) ∈ regularAtZero)
    (L : Submodule regularAtZero V) (c : RatFunc ℚ) {a b : ℤ} (hab : a ≤ b) :
    (((v ^ b : (RatFunc ℚ)ˣ) : RatFunc ℚ) * c) • L ≤
      (((v ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) * c) • L := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have h1 : ((v ^ b : (RatFunc ℚ)ˣ) : RatFunc ℚ) * c =
      ((v ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) * c * (v : RatFunc ℚ) ^ k := by
    rw [show b = a + (k : ℤ) by omega, zpow_add, Units.val_mul, zpow_natCast,
      Units.val_pow_eq_pow_val]
    ring
  rw [h1]
  exact mul_smul_pointwise_le L _ (pow_mem hv k)

/-- `f̃` almost commutes with divided powers on a vector `y` of weight `m` whose image `E y` is
small: if `E y` lies in `c L`, with at most `M` string components, then
`f̃ (F^(n) y) - F^(n+1) y` lies in `v ^ (m + 1 - (n + 1) M) c L`. -/
theorem IsSl2.lowerTilde_dividedPowerInt_sub_mem (h : IsSl2 v E F T)
    (hv : (v : RatFunc ℚ) ∈ regularAtZero) (hv0 : evalZero (v : RatFunc ℚ) = 0)
    {L : Submodule regularAtZero V}
    (hE : ∀ x ∈ L, raiseTilde v E F T x ∈ L) (hF : ∀ x ∈ L, lowerTilde v E F T x ∈ L)
    {m : ℕ} {y : V} (hy : T y = ((v ^ (m : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • y) (c : RatFunc ℚ)
    (l : ⨁ n, stringHead v E T n) (hl : stringSum v (stringHead v E T) F 0 l = E y)
    (hEy : E y ∈ c • L) (M : ℕ) (hM : ∀ j, M ≤ j → l j = 0) (n : ℕ) :
    lowerTilde v E F T (dividedPowerInt v F n y) - dividedPowerInt v F ((n + 1 : ℕ) : ℤ) y ∈
      (((v ^ ((m : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) * M) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * c) • L := by
  obtain ⟨u, hEu, hTu, hr⟩ :=
    h.exists_head_dividedPowerInt_sub_mem hv hv0 hE hF hy c l hl hEy M hM
  have hhead : lowerTilde v E F T (dividedPowerInt v F n u) =
      dividedPowerInt v F ((n + 1 : ℕ) : ℤ) u := by
    rcases Nat.lt_or_ge m n with hmn | hnm
    · rw [h.dividedPowerInt_eq_zero_of_lt hEu hTu hmn,
        h.dividedPowerInt_eq_zero_of_lt hEu hTu (Nat.lt_succ_of_lt hmn), map_zero]
    · have h1 := lowerTilde_dividedPower h hnm hEu hTu
      rw [h1]
      push_cast
      rfl
  have e : lowerTilde v E F T (dividedPowerInt v F n y) - dividedPowerInt v F ((n + 1 : ℕ) : ℤ) y =
      lowerTilde v E F T (dividedPowerInt v F n y - dividedPowerInt v F n u) -
        (dividedPowerInt v F ((n + 1 : ℕ) : ℤ) y - dividedPowerInt v F ((n + 1 : ℕ) : ℤ) u) := by
    rw [map_sub, hhead]
    abel
  rw [e]
  refine Submodule.sub_mem _ ?_ (hr (n + 1))
  refine zpow_mul_smul_pointwise_le hv L c ?_ (map_mem_smul_pointwise _ hF _ (hr n))
  push_cast
  nlinarith [Nat.zero_le M]

/-- `ẽ` almost commutes with divided powers on a vector `y` of weight `m` whose image `E y` is
small: if `E y` lies in `c L`, with at most `M` string components, and `n ≤ m`, then
`ẽ (F^(n) y) - F^(n-1) y` lies in `v ^ (m + 1 - n M) c L`. -/
theorem IsSl2.raiseTilde_dividedPowerInt_sub_mem (h : IsSl2 v E F T)
    (hv : (v : RatFunc ℚ) ∈ regularAtZero) (hv0 : evalZero (v : RatFunc ℚ) = 0)
    {L : Submodule regularAtZero V}
    (hE : ∀ x ∈ L, raiseTilde v E F T x ∈ L) (hF : ∀ x ∈ L, lowerTilde v E F T x ∈ L)
    {m : ℕ} {y : V} (hy : T y = ((v ^ (m : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • y) (c : RatFunc ℚ)
    (l : ⨁ n, stringHead v E T n) (hl : stringSum v (stringHead v E T) F 0 l = E y)
    (hEy : E y ∈ c • L) (M : ℕ) (hM : ∀ j, M ≤ j → l j = 0) {n : ℕ} (hn : n ≤ m) :
    raiseTilde v E F T (dividedPowerInt v F n y) - dividedPowerInt v F ((n : ℤ) + -1) y ∈
      (((v ^ ((m : ℤ) + 1 - (n : ℤ) * M) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * c) • L := by
  obtain ⟨u, hEu, hTu, hr⟩ :=
    h.exists_head_dividedPowerInt_sub_mem hv hv0 hE hF hy c l hl hEy M hM
  have hhead := raiseTilde_dividedPower h hn hEu hTu
  have e : raiseTilde v E F T (dividedPowerInt v F n y) - dividedPowerInt v F ((n : ℤ) + -1) y =
      raiseTilde v E F T (dividedPowerInt v F n y - dividedPowerInt v F n u) -
        (dividedPowerInt v F ((n : ℤ) + -1) y - dividedPowerInt v F ((n : ℤ) + -1) u) := by
    rw [map_sub, hhead]
    abel
  rw [e]
  refine Submodule.sub_mem _ (map_mem_smul_pointwise _ hE _ (hr n)) ?_
  rcases n with _ | k
  · have h0 : dividedPowerInt v F (((0 : ℕ) : ℤ) + -1) = 0 :=
      dividedPowerInt_of_neg v F (by norm_num)
    rw [h0, LinearMap.zero_apply, LinearMap.zero_apply, sub_zero]
    exact zero_mem _
  · rw [show ((k + 1 : ℕ) : ℤ) + -1 = (k : ℤ) by push_cast; ring]
    refine zpow_mul_smul_pointwise_le hv L c ?_ (hr k)
    push_cast
    nlinarith [Nat.zero_le M]

end Estimate

end Crystal

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- On the class of a monomial `w`, `bar ∘ r_i ∘ bar` is `q ^ (i·|w| - i·i)` times `_i r`. -/
theorem bar_derRight_mk_word (i : I) (w : List I) :
    bar C (derRight C i (mk C (LusztigFree.word w))) =
      ((RatFunc.X : RatFunc ℚ) ^
        (((LusztigFree.weight w).sum fun j k => (k : ℤ) * C.pairing i j) - C.pairing i i)) •
        der C i (mk C (LusztigFree.word w)) := by
  classical
  induction w with
  | nil =>
    rw [LusztigFree.word_nil, map_one, derRight_one, der_one, map_zero, smul_zero]
  | cons j w ih =>
    rw [sum_weight_cons, LusztigFree.word_cons, map_mul, mk_ι, derRight_theta_mul, der_theta_mul,
      map_add, map_mul, bar_theta, ih, twist_mk_word]
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl, if_pos rfl, bar_smul, bar_mk, LusztigFree.bar_word, ratFuncBar_X_zpow,
        neg_neg, smul_add, smul_smul, mul_smul_comm, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 2
      · ring_nf
      · ring_nf
    · rw [if_neg hj, if_neg hj, map_zero, zero_add, zero_add, smul_smul, mul_smul_comm,
        ← zpow_add₀ RatFunc.X_ne_zero]
      congr 2
      ring

/-- On the weight space `f_ν`, the map `bar ∘ r_i ∘ bar` is `q ^ (i·ν - i·i)` times Kashiwara's
derivation `e'_i`. -/
theorem barDerRight_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) :
    barDerRight C i x =
      ((RatFunc.X : RatFunc ℚ) ^ ((ν.sum fun j k => (k : ℤ) * C.pairing i j) - C.pairing i i)) •
        der C i x := by
  refine Submodule.span_induction (p := fun x _ => barDerRight C i x =
    ((RatFunc.X : RatFunc ℚ) ^ ((ν.sum fun j k => (k : ℤ) * C.pairing i j) - C.pairing i i)) •
      der C i x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, rfl, rfl⟩
    rw [barDerRight_apply, bar_mk, LusztigFree.bar_word]
    exact bar_derRight_mk_word C i w
  · rw [map_zero, map_zero, smul_zero]
  · intro a b _ _ ha hb
    rw [map_add, map_add, ha, hb, smul_add]
  · intro a b _ hb
    rw [map_smul, map_smul, hb, smul_comm]

/-- On the elements of `f_ν` killed by Kashiwara's derivation `e'_i`, the operator `E_i` of the
Verma module of highest weight `λ` is `q_i ^ ⟨h_i, λ⟩ / (q_i - q_i⁻¹)` times `r_i`. -/
theorem vermaRaise_of_der_eq_zero (n : I → ℕ) (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) (hd : der C i x = 0) :
    vermaRaise C n i x =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
        (RatFunc.X : RatFunc ℚ) ^ (C.d i * n i)) • derRight C i x := by
  have h := barDerRight_of_mem_weightSpace C i hx
  rw [hd, smul_zero, barDerRight_apply] at h
  rw [vermaRaise_apply, h, smul_zero, sub_zero, smul_smul]

end LusztigAlgebraB

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- For `P` in `f_ν` killed by Kashiwara's derivation `e'_i`, the generator `E_i` sends
`P • v_λ` to `q_i ^ ⟨h_i, λ⟩ / (q_i - q_i⁻¹)` times `r_i (P) • v_λ`. -/
theorem opE_smul_vector_of_der_eq_zero (i : I) {ν : I →₀ ℕ} {P : LusztigAlgebraB C}
    (hP : P ∈ LusztigAlgebraB.weightSpace C ν) (hd : LusztigAlgebraB.der C i P = 0) :
    opE C n i (P • vector C n) =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
        (RatFunc.X : RatFunc ℚ) ^ (C.d i * n i)) •
        (LusztigAlgebraB.derRight C i P • vector C n) := by
  rw [opE_smul_vector, LusztigAlgebraB.vermaRaise_of_der_eq_zero C n i hP hd, smul_assoc]

end IntegrableModule.RootForm

end QuantumGroup

namespace Crystal

/-- The scalar of the comparison of Kashiwara's operators: for `v = q ^ d`, the product of
`v ^ e`, of `q ^ (d n) / (q ^ d - q ^ (-d))` and of `q ^ (-c)` is `q ^ r` times an element of
`A₀` as soon as `r ≤ d e + d + d n - c`. -/
theorem exists_zpow_mul_eq_X_pow_mul {d : ℕ} (hd : 0 < d) (e : ℤ) (ni c r : ℕ)
    (h : (r : ℤ) ≤ d * e + d + d * ni - c) :
    ∃ a ∈ regularAtZero,
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d) ^ e : (RatFunc ℚ)ˣ) :
          RatFunc ℚ) *
        ((((RatFunc.X : RatFunc ℚ) ^ d - ((RatFunc.X : RatFunc ℚ) ^ d)⁻¹)⁻¹ *
          (RatFunc.X : RatFunc ℚ) ^ (d * ni)) * ((RatFunc.X : RatFunc ℚ) ^ c)⁻¹) =
        (RatFunc.X : RatFunc ℚ) ^ r * a := by
  have hx : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hu : IsRegularUnit ((RatFunc.X : RatFunc ℚ) ^ (2 * d) - 1) := by
    have h1 := (isRegularUnit_one_add_X_mul (y := -(RatFunc.X : RatFunc ℚ) ^ (2 * d - 1))
      (neg_mem (pow_mem X_mem_regularAtZero _))).neg
    have e1 : -(1 + RatFunc.X * -(RatFunc.X : RatFunc ℚ) ^ (2 * d - 1)) =
        RatFunc.X ^ (2 * d) - 1 := by
      have e2 : (RatFunc.X : RatFunc ℚ) ^ (2 * d) = RatFunc.X * RatFunc.X ^ (2 * d - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [e2]
      ring
    rwa [e1] at h1
  have hu0 := hu.ne_zero
  refine ⟨(RatFunc.X : RatFunc ℚ) ^ ((d : ℤ) * e + d + d * ni - c - r) *
    ((RatFunc.X : RatFunc ℚ) ^ (2 * d) - 1)⁻¹,
    mul_mem (X_zpow_mem_regularAtZero (by omega)) hu.inv_mem, ?_⟩
  have hd' : (RatFunc.X : RatFunc ℚ) ^ d ≠ 0 := pow_ne_zero _ hx
  have h1 : ((RatFunc.X : RatFunc ℚ) ^ d - ((RatFunc.X : RatFunc ℚ) ^ d)⁻¹)⁻¹ =
      (RatFunc.X : RatFunc ℚ) ^ d * ((RatFunc.X : RatFunc ℚ) ^ (2 * d) - 1)⁻¹ := by
    have h2 : (RatFunc.X : RatFunc ℚ) ^ d - ((RatFunc.X : RatFunc ℚ) ^ d)⁻¹ =
        ((RatFunc.X : RatFunc ℚ) ^ (2 * d) - 1) * ((RatFunc.X : RatFunc ℚ) ^ d)⁻¹ := by
      rw [sub_mul, one_mul, two_mul, pow_add, mul_assoc, mul_inv_cancel₀ hd', mul_one]
    rw [h2, mul_inv, inv_inv, mul_comm]
  have hz : (RatFunc.X : RatFunc ℚ) ^ ((d : ℤ) * e + d + d * ni - c - r) =
      (RatFunc.X : RatFunc ℚ) ^ ((d : ℤ) * e) * (RatFunc.X : RatFunc ℚ) ^ d *
        (RatFunc.X : RatFunc ℚ) ^ (d * ni) * ((RatFunc.X : RatFunc ℚ) ^ c)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ r)⁻¹ := by
    rw [zpow_sub₀ hx, zpow_sub₀ hx, zpow_add₀ hx, zpow_add₀ hx, zpow_natCast, zpow_natCast,
      zpow_natCast, ← Nat.cast_mul, zpow_natCast, div_eq_mul_inv, div_eq_mul_inv]
  rw [h1, hz, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_mk0,
    ← zpow_natCast (RatFunc.X : RatFunc ℚ) d, ← zpow_mul, zpow_natCast]
  have hr : (RatFunc.X : RatFunc ℚ) ^ r ≠ 0 := pow_ne_zero _ hx
  field_simp

end Crystal

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped DirectSum Pointwise

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- Comparison of Kashiwara's operators of `f` and of `V(λ)` on one string.  Let `u` in `f_μ` be
killed by `e'_i`, and let `q ^ c` bring `r_i (u) • v_λ` into `L(λ)`, a lattice stable under
`ẽ_i`.  If `⟨h_i, λ⟩` is large enough, then `(f̃_i P) • v_λ - f̃_i (P • v_λ)` and
`(ẽ_i P) • v_λ - ẽ_i (P • v_λ)` lie in `q ^ r L(λ)` for `P = θ_i^(k) u`. -/
theorem kashiwara_dividedPower_smul_vector_sub_mem (i : I)
    (hE : ∀ x ∈ crystalLattice C n, kashiwaraE C n i x ∈ crystalLattice C n)
    {μ : I →₀ ℕ} {u : LusztigAlgebraB C} (hu : u ∈ LusztigAlgebraB.weightSpace C μ)
    (hd : LusztigAlgebraB.der C i u = 0) (c : ℕ)
    (hc : (RatFunc.X : RatFunc ℚ) ^ c • (LusztigAlgebraB.derRight C i u • vector C n) ∈
      crystalLattice C n)
    (k r : ℕ)
    (hn : (μ.sum fun j a => a * (C.cartan i j).natAbs) + (k + 1) * (μ i + 1) + c + r ≤ n i) :
    LusztigAlgebraB.kashiwaraF C i
          (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (LusztigAlgebraB.theta C i) k * u) • vector C n -
        kashiwaraF C n i
          ((dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (LusztigAlgebraB.theta C i) k * u) • vector C n) ∈
        (RatFunc.X : RatFunc ℚ) ^ r • crystalLattice C n ∧
      LusztigAlgebraB.kashiwaraE C i
          (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (LusztigAlgebraB.theta C i) k * u) • vector C n -
        kashiwaraE C n i
          ((dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (LusztigAlgebraB.theta C i) k * u) • vector C n) ∈
        (RatFunc.X : RatFunc ℚ) ^ r • crystalLattice C n := by
  obtain ⟨hv, hv0⟩ := Crystal.evalZero_mk0_X_pow (C.d_pos i).ne'
  have hsl := isSl2 C n i
  have hyW : u • vector C n ∈ weightSpace C n μ := smul_vector_mem_weightSpace C n hu
  -- the weight of `u • v_λ`
  have hsS : (μ.sum fun j a => (a : ℤ) * C.cartan i j) ≤
      ((μ.sum fun j a => a * (C.cartan i j).natAbs : ℕ) : ℤ) := by
    rw [Finsupp.sum, Finsupp.sum, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Nat.cast_mul, Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
  have hn' : ((μ.sum fun j a => a * (C.cartan i j).natAbs : ℕ) : ℤ) +
      ((k + 1 : ℕ) : ℤ) * ((μ i + 1 : ℕ) : ℤ) + c + r ≤ n i := by exact_mod_cast hn
  have hc0 : (0 : ℤ) ≤ c := Nat.cast_nonneg c
  have hr0 : (0 : ℤ) ≤ r := Nat.cast_nonneg r
  have hk1 : ((k + 1 : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * ((μ i + 1 : ℕ) : ℤ) := by
    exact_mod_cast Nat.le_mul_of_pos_right (k + 1) (Nat.succ_pos (μ i))
  have hk0 : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := Nat.cast_nonneg _
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = n i - μ.sum fun j a => (a : ℤ) * C.cartan i j :=
    ⟨((n i : ℤ) - μ.sum fun j a => (a : ℤ) * C.cartan i j).toNat,
      Int.toNat_of_nonneg (by linarith)⟩
  have hT : opK C n i (u • vector C n) =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (m : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • (u • vector C n) := by
    rw [opK_eq_val_zpow_of_mem_weightSpace C n i hyW, hm]
  -- the string decomposition of `E_i (u • v_λ)`
  obtain ⟨η, hEyW, hη⟩ : ∃ η : I →₀ ℕ, opE C n i (u • vector C n) ∈ weightSpace C n η ∧
      η i ≤ μ i := by
    by_cases h0 : μ i = 0
    · exact ⟨μ, by rw [opE_eq_zero_of_mem_weightSpace C n i hyW h0]; exact zero_mem _, le_rfl⟩
    · refine ⟨μ - Finsupp.single i 1, opE_mem_weightSpace C n i ?_, ?_⟩
      · rwa [Finsupp.sub_add_single_one_cancel h0]
      · simp
  obtain ⟨l, hl, -, hl0⟩ := exists_stringSum_eq C n i hEyW
  have hM : ∀ j, μ i + 1 ≤ j → l j = 0 := fun j hj => hl0 j (by omega)
  -- `E_i (u • v_λ)` is small
  have hEyc : opE C n i (u • vector C n) ∈
      ((((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
        (RatFunc.X : RatFunc ℚ) ^ (C.d i * n i)) * ((RatFunc.X : RatFunc ℚ) ^ c)⁻¹) •
        crystalLattice C n := by
    rw [opE_smul_vector_of_der_eq_zero C n i hu hd]
    have h1 : LusztigAlgebraB.derRight C i u • vector C n ∈
        ((RatFunc.X : RatFunc ℚ) ^ c)⁻¹ • crystalLattice C n := by
      rw [Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨_, hc, inv_smul_smul₀ (pow_ne_zero _ RatFunc.X_ne_zero) _⟩
    exact Crystal.smul_mem_mul_smul_pointwise _ _ h1
  have hEL : ∀ x ∈ crystalLattice C n,
      Crystal.raiseTilde (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C n i) (opF C n i) (opK C n i) x ∈ crystalLattice C n := by
    rw [IntegrableModule.RootForm.raiseTilde_eq]
    exact hE
  have hFL : ∀ x ∈ crystalLattice C n,
      Crystal.lowerTilde (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C n i) (opF C n i) (opK C n i) x ∈ crystalLattice C n := by
    rw [IntegrableModule.RootForm.lowerTilde_eq]
    exact fun x hx => kashiwaraF_mem_crystalLattice C n i hx
  have hdiv : ∀ a : ℕ,
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) a * u) • vector C n =
      Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) a (u • vector C n) := by
    intro a
    rw [dividedPowerInt_opF_apply, mul_smul]
  have hmk : ((k + 1 : ℕ) : ℤ) ≤ m := by linarith
  have hdpos : (1 : ℤ) ≤ C.d i := by exact_mod_cast C.d_pos i
  constructor
  · have h1 := hsl.lowerTilde_dividedPowerInt_sub_mem hv hv0 hEL hFL hT _ l hl hEyc (μ i + 1) hM k
    obtain ⟨a, ha, hsc⟩ := Crystal.exists_zpow_mul_eq_X_pow_mul (C.d_pos i)
      ((m : ℤ) + 1 - ((k + 1 : ℕ) : ℤ) * ((μ i + 1 : ℕ) : ℤ)) (n i) c r (by
        have hn0 : (0 : ℤ) ≤ n i := Nat.cast_nonneg _
        nlinarith)
    rw [hsc] at h1
    have h2 := Crystal.mul_smul_pointwise_le (crystalLattice C n) ((RatFunc.X : RatFunc ℚ) ^ r)
      ha h1
    rw [IntegrableModule.RootForm.lowerTilde_eq] at h2
    rw [LusztigAlgebraB.kashiwaraF_dividedPower_mul C i k hd, hdiv, hdiv, ← neg_sub]
    exact neg_mem h2
  · have h1 := hsl.raiseTilde_dividedPowerInt_sub_mem hv hv0 hEL hFL hT _ l hl hEyc (μ i + 1) hM
      (n := k) (by omega)
    obtain ⟨a, ha, hsc⟩ := Crystal.exists_zpow_mul_eq_X_pow_mul (C.d_pos i)
      ((m : ℤ) + 1 - (k : ℤ) * ((μ i + 1 : ℕ) : ℤ)) (n i) c r (by
        have hn0 : (0 : ℤ) ≤ n i := Nat.cast_nonneg _
        have hμ0 : (0 : ℤ) ≤ ((μ i + 1 : ℕ) : ℤ) := Nat.cast_nonneg _
        have hkk : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
        rw [hkk] at hn'
        have h3 : (c : ℤ) + r ≤ (m : ℤ) + 1 - (k : ℤ) * ((μ i + 1 : ℕ) : ℤ) + 1 + n i := by
          linarith
        have h4 := mul_le_mul_of_nonneg_right hdpos (le_trans (add_nonneg hc0 hr0) h3)
        linarith)
    rw [hsc] at h1
    have h2 := Crystal.mul_smul_pointwise_le (crystalLattice C n) ((RatFunc.X : RatFunc ℚ) ^ r)
      ha h1
    have hEk : LusztigAlgebraB.kashiwaraE C i
          (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (LusztigAlgebraB.theta C i) k * u) • vector C n =
        Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) ((k : ℤ) + -1) (u • vector C n) := by
      rcases k with _ | k'
      · rw [dividedPower_zero, one_mul, LusztigAlgebraB.kashiwaraE_apply_of_der_eq_zero C i hd,
          zero_smul, Crystal.dividedPowerInt_of_neg _ _ (by norm_num), LinearMap.zero_apply]
      · rw [LusztigAlgebraB.kashiwaraE_dividedPower_succ_mul C i k' hd, hdiv,
          show ((k' + 1 : ℕ) : ℤ) + -1 = (k' : ℤ) by push_cast; ring]
    rw [IntegrableModule.RootForm.raiseTilde_eq] at h2
    rw [hEk, hdiv, ← neg_sub]
    exact neg_mem h2

/-- The elements `P` of `f` on which Kashiwara's operators `f̃_i`, `ẽ_i` of `f` and of the
modules `V(λ)` agree to every order in `q` when `⟨h_i, λ⟩` is large: for every `r` there is `N`
such that `(f̃_i P) • v_λ - f̃_i (P • v_λ)` and `(ẽ_i P) • v_λ - ẽ_i (P • v_λ)` lie in
`q ^ r L(λ)` whenever `⟨h_i, λ⟩ ≥ N`.  They form a subspace of `f` over `ℚ(q)`. -/
noncomputable def comparable (i : I) : Submodule (RatFunc ℚ) (LusztigAlgebraB C) where
  carrier := {P | ∀ r : ℕ, ∃ N : ℕ, ∀ n : I → ℕ, N ≤ n i →
    LusztigAlgebraB.kashiwaraF C i P • vector C n - kashiwaraF C n i (P • vector C n) ∈
        (RatFunc.X : RatFunc ℚ) ^ r • crystalLattice C n ∧
      LusztigAlgebraB.kashiwaraE C i P • vector C n - kashiwaraE C n i (P • vector C n) ∈
        (RatFunc.X : RatFunc ℚ) ^ r • crystalLattice C n}
  add_mem' := by
    intro a b ha hb r
    obtain ⟨Na, hNa⟩ := ha r
    obtain ⟨Nb, hNb⟩ := hb r
    refine ⟨max Na Nb, fun n hn => ?_⟩
    have h1 := hNa n (le_trans (le_max_left _ _) hn)
    have h2 := hNb n (le_trans (le_max_right _ _) hn)
    have e1 : LusztigAlgebraB.kashiwaraF C i (a + b) • vector C n -
          kashiwaraF C n i ((a + b) • vector C n) =
        LusztigAlgebraB.kashiwaraF C i a • vector C n - kashiwaraF C n i (a • vector C n) +
          (LusztigAlgebraB.kashiwaraF C i b • vector C n - kashiwaraF C n i (b • vector C n)) := by
      rw [map_add, add_smul, add_smul, map_add]
      abel
    have e2 : LusztigAlgebraB.kashiwaraE C i (a + b) • vector C n -
          kashiwaraE C n i ((a + b) • vector C n) =
        LusztigAlgebraB.kashiwaraE C i a • vector C n - kashiwaraE C n i (a • vector C n) +
          (LusztigAlgebraB.kashiwaraE C i b • vector C n - kashiwaraE C n i (b • vector C n)) := by
      rw [map_add, add_smul, add_smul, map_add]
      abel
    rw [e1, e2]
    exact ⟨add_mem h1.1 h2.1, add_mem h1.2 h2.2⟩
  zero_mem' := by
    intro r
    refine ⟨0, fun n _ => ?_⟩
    rw [map_zero, map_zero, zero_smul, map_zero, map_zero, sub_zero]
    exact ⟨zero_mem _, zero_mem _⟩
  smul_mem' := by
    intro a b hb r
    obtain ⟨M, hM⟩ := Crystal.exists_X_pow_mul_mem_regularAtZero a
    obtain ⟨N, hN⟩ := hb (r + M)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have key : ∀ z : IntegrableModule.RootForm C n,
        z ∈ (RatFunc.X : RatFunc ℚ) ^ (r + M) • crystalLattice C n →
        a • z ∈ (RatFunc.X : RatFunc ℚ) ^ r • crystalLattice C n := by
      intro z hz
      have h2 := Crystal.smul_mem_mul_smul_pointwise a _ hz
      have e : a * (RatFunc.X : RatFunc ℚ) ^ (r + M) =
          (RatFunc.X : RatFunc ℚ) ^ r * ((RatFunc.X : RatFunc ℚ) ^ M * a) := by ring
      rw [e] at h2
      exact Crystal.mul_smul_pointwise_le _ _ hM h2
    have e1 : LusztigAlgebraB.kashiwaraF C i (a • b) • vector C n -
          kashiwaraF C n i ((a • b) • vector C n) =
        a • (LusztigAlgebraB.kashiwaraF C i b • vector C n - kashiwaraF C n i (b • vector C n)) := by
      rw [map_smul, smul_assoc, smul_assoc, map_smul, smul_sub]
    have e2 : LusztigAlgebraB.kashiwaraE C i (a • b) • vector C n -
          kashiwaraE C n i ((a • b) • vector C n) =
        a • (LusztigAlgebraB.kashiwaraE C i b • vector C n - kashiwaraE C n i (b • vector C n)) := by
      rw [map_smul, smul_assoc, smul_assoc, map_smul, smul_sub]
    rw [e1, e2]
    exact ⟨key _ h1.1, key _ h1.2⟩

/-- Comparison of Kashiwara's operators of `f` and of `V(λ)` for large `λ`.  Suppose that every
lattice `L(λ)` is stable under the operators `ẽ_i`, and that every element of `f` is brought
into all the lattices `L(λ)` by one power of `q`.  Then for every `P` in `f`, every `i` and
every `r` there is `N` such that `(f̃_i P) • v_λ - f̃_i (P • v_λ)` and
`(ẽ_i P) • v_λ - ẽ_i (P • v_λ)` lie in `q ^ r L(λ)` whenever `⟨h_i, λ⟩ ≥ N`. -/
theorem comparable_eq_top
    (hE : ∀ (n : I → ℕ) (i : I), ∀ x ∈ crystalLattice C n, kashiwaraE C n i x ∈ crystalLattice C n)
    (hU : ∀ Q : LusztigAlgebraB C, ∃ c : ℕ, ∀ n : I → ℕ,
      (RatFunc.X : RatFunc ℚ) ^ c • (Q • vector C n) ∈ crystalLattice C n)
    (i : I) : comparable C i = ⊤ := by
  rw [eq_top_iff, ← LusztigAlgebraB.iSup_weightSpace C]
  refine iSup_le fun ν => ?_
  rw [LusztigAlgebraB.weightSpace_eq_span_weightStrings C i ν]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, μ, u, -, hu, hd, rfl⟩ r
  obtain ⟨c, hc⟩ := hU (LusztigAlgebraB.derRight C i u)
  exact ⟨_, fun n hn =>
    kashiwara_dividedPower_smul_vector_sub_mem C n i (hE n i) hu hd c (hc n) k r hn⟩

/-- For large `⟨h_i, λ⟩`, Kashiwara's operators of `f` and of `V(λ)` agree modulo `q L(λ)` on
`P • v_λ`, under the hypotheses of `comparable_eq_top`. -/
theorem exists_forall_kashiwara_smul_vector_sub_mem
    (hE : ∀ (n : I → ℕ) (i : I), ∀ x ∈ crystalLattice C n, kashiwaraE C n i x ∈ crystalLattice C n)
    (hU : ∀ Q : LusztigAlgebraB C, ∃ c : ℕ, ∀ n : I → ℕ,
      (RatFunc.X : RatFunc ℚ) ^ c • (Q • vector C n) ∈ crystalLattice C n)
    (i : I) (P : LusztigAlgebraB C) :
    ∃ N : ℕ, ∀ n : I → ℕ, N ≤ n i →
      LusztigAlgebraB.kashiwaraF C i P • vector C n - kashiwaraF C n i (P • vector C n) ∈
          (RatFunc.X : RatFunc ℚ) • crystalLattice C n ∧
        LusztigAlgebraB.kashiwaraE C i P • vector C n - kashiwaraE C n i (P • vector C n) ∈
          (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  have hP : P ∈ comparable C i := by
    rw [comparable_eq_top C hE hU i]
    trivial
  obtain ⟨N, hN⟩ := hP 1
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rwa [pow_one] at h

end IntegrableModule.RootForm

end QuantumGroup
