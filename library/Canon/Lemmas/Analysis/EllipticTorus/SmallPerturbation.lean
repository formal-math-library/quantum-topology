/-
A nearly elliptic square system is invertible up to finitely many modes.
-/
import Canon.Lemmas.Analysis.EllipticTorus.OperatorOrder

/-!
# The inverse of a nearly elliptic square system

Replace the constant part of a nearly elliptic square system of order `m` by `R ^ m` on the modes
of weight at most `R`; this changes the system by a smoothing operator.  For large `R` the new
constant part is invertible and dominates the variable part, lower orders included, so the series
of Neumann converges in order `0`.  The elliptic estimate carries the inverse to the higher
orders, the commutators with the powers of the weight to the lower ones: it has order `-m`.

## Main definitions

* `EllipticTorus.NearlyElliptic.lowModes`: the correction on the modes of weight at most `R`.

## Main results

* `EllipticTorus.NearlyElliptic.exists_inverse`: the inverse of order `-m` of the corrected
  system.
-/

open scoped ENNReal NNReal Topology
open Filter

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [CompleteSpace V]

namespace NearlyElliptic

variable (P : NearlyElliptic ι V V) (R : ℝ)

/-- The symbol of the constant part at one mode. -/
def symbolAt (n : ι → ℤ) : V →L[ℂ] V := ∑ α ∈ P.top, monomial α n • P.A α

/-- The constant part with `R ^ m` on the modes of weight at most `R`. -/
def constModAt (n : ι → ℤ) : V →L[ℂ] V :=
  if weight n ≤ R then ((R ^ P.order : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V else P.symbolAt n

/-- The correction on the modes of weight at most `R`. -/
def lowModes (c : (ι → ℤ) → V) : (ι → ℤ) → V :=
  fun n => (P.constModAt R n - P.symbolAt n) (c n)

/-- The corrected constant part. -/
def constMod (c : (ι → ℤ) → V) : (ι → ℤ) → V := fun n => P.constModAt R n (c n)

/-- The part with variable coefficients. -/
def varPart (c : (ι → ℤ) → V) : (ι → ℤ) → V := op P.top P.e c + op P.low P.b c

omit [FiniteDimensional ℂ V] [DecidableEq ι] [CompleteSpace V] in
/-- The corrected system is the sum of its constant and its variable part. -/
theorem apply_add_lowModes (c : (ι → ℤ) → V) :
    P.apply c + P.lowModes R c = P.constMod R c + P.varPart c := by
  funext n
  simp [apply, lowModes, constMod, varPart, symbolAt]
  abel

omit [FiniteDimensional ℂ V] [DecidableEq ι] [CompleteSpace V] in
/-- The correction is smoothing. -/
theorem isSmoothing_lowModes : IsSmoothing (P.lowModes R) :=
  isSmoothing_of_finite (finite_setOf_weight_le R).toFinset
    (fun n => P.constModAt R n - P.symbolAt n) fun n hn => by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
      simp [constModAt, hn]

omit [FiniteDimensional ℂ V] in
/-- The system has its order. -/
theorem isOfOrder_apply : IsOfOrder (P.order : ℤ) P.apply :=
  (((isOfOrder_op (fun α hα => (P.degree_top α hα).le)
    fun α _ r => kerNorm_single_zero_ne_top r (P.A α)).add
    (isOfOrder_op (fun α hα => (P.degree_top α hα).le) P.rapid_e)).add
    (isOfOrder_op (fun α hα => (P.degree_low α hα).le) P.rapid_b)).congr
      fun c _ => P.apply_eq c

omit [FiniteDimensional ℂ V] [DecidableEq ι] in
/-- The variable part has the order of the system. -/
theorem isOfOrder_varPart : IsOfOrder (P.order : ℤ) P.varPart :=
  (isOfOrder_op (fun α hα => (P.degree_top α hα).le) P.rapid_e).add
    (isOfOrder_op (fun α hα => (P.degree_low α hα).le) P.rapid_b)

omit [FiniteDimensional ℂ V] in
/-- The corrected system has the order of the system. -/
theorem isOfOrder_apply_add_lowModes :
    IsOfOrder (P.order : ℤ) fun c => P.apply c + P.lowModes R c :=
  P.isOfOrder_apply.add (P.isSmoothing_lowModes R _)

omit [FiniteDimensional ℂ V] in
/-- The corrected constant part has the order of the system. -/
theorem isOfOrder_constMod : IsOfOrder (P.order : ℤ) (P.constMod R) :=
  ((P.isOfOrder_apply_add_lowModes R).sub P.isOfOrder_varPart).congr fun c _ => by
    rw [apply_add_lowModes, add_sub_cancel_right]

omit [FiniteDimensional ℂ V] [CompleteSpace V] [DecidableEq ι] in
/-- For large `R` the corrected constant part dominates `m` orders, and `R` times `m - 1`
orders. -/
theorem exists_forall_constMod_bound :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ n v,
      weight n ^ P.order * ‖v‖ ≤ 4 / 3 * P.c₀ * ‖P.constModAt R n v‖ ∧
        R * (weight n ^ (P.order - 1) * ‖v‖) ≤ 4 / 3 * P.c₀ * ‖P.constModAt R n v‖ := by
  refine ⟨max 1 (4 * P.c₀), le_max_left _ _, fun R hR n v => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hw := one_le_weight n
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le P.order_pos
  have hzero : ‖v‖ ≤ P.c₀ * ‖v‖ := by
    have h := P.elliptic 0 v
    rw [show ∑ α ∈ P.top, monomial α (0 : ι → ℤ) • P.A α v = 0 from Finset.sum_eq_zero
      fun α hα => by
        obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
          by_contra hcon
          have h1 := P.degree_top α hα
          rw [show α = 0 from funext fun i => not_not.1 fun hi => hcon ⟨i, hi⟩] at h1
          have h2 := P.order_pos
          simp [degree] at h1
          omega
        rw [show monomial α (0 : ι → ℤ) = 0 from Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [hi]), zero_smul], norm_zero, zero_add] at h
    simpa [weight] using h
  rw [show P.order - 1 = k by omega, show P.order = k + 1 by omega]
  by_cases hn : weight n ≤ R
  · have e : ‖P.constModAt R n v‖ = R ^ (k + 1) * ‖v‖ := by
      simp [constModAt, hn, norm_smul, abs_of_nonneg hR0, show P.order = k + 1 by omega]
    rw [e]
    have hlow : R ^ (k + 1) * ‖v‖ ≤ 4 / 3 * P.c₀ * (R ^ (k + 1) * ‖v‖) := by
      have h1 : R ^ (k + 1) * ‖v‖ ≤ R ^ (k + 1) * (P.c₀ * ‖v‖) :=
        mul_le_mul_of_nonneg_left hzero (pow_nonneg hR0 _)
      have h2 : 0 ≤ (P.c₀ : ℝ) * (R ^ (k + 1) * ‖v‖) := by positivity
      linarith
    refine ⟨le_trans (by gcongr) hlow, le_trans ?_ hlow⟩
    rw [pow_succ' R, mul_assoc R]
    gcongr
  · have hRn : R ≤ weight n := (not_le.1 hn).le
    have e : P.constModAt R n v = ∑ α ∈ P.top, monomial α n • P.A α v := by
      simp [constModAt, hn, symbolAt]
    have h := P.elliptic n v
    rw [← e, show P.order = k + 1 by omega] at h
    have h4 : 4 * (P.c₀ : ℝ) * ‖v‖ ≤ weight n ^ (k + 1) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (((le_max_right _ _).trans hR).trans
        (hRn.trans (le_self_pow₀ hw (Nat.succ_ne_zero k)))) (norm_nonneg v)
    have hhigh : weight n ^ (k + 1) * ‖v‖ ≤ 4 / 3 * P.c₀ * ‖P.constModAt R n v‖ := by
      rw [mul_add] at h
      linarith
    refine ⟨hhigh, le_trans ?_ hhigh⟩
    rw [pow_succ' (weight n), mul_assoc]
    gcongr

omit [FiniteDimensional ℂ V] [CompleteSpace V] [DecidableEq ι] in
/-- For some `R` the corrected constant part dominates the variable part. -/
theorem exists_dominant : ∃ R : ℝ,
    (∀ n v, weight n ^ P.order * ‖v‖ ≤ 4 / 3 * P.c₀ * ‖P.constModAt R n v‖) ∧
      ∀ c, sobNorm 0 (P.varPart c) ≤ ((3 / 4 : ℝ≥0) : ℝ≥0∞) * sobNorm 0 (P.constMod R c) := by
  obtain ⟨R₀, hR₀, hb⟩ := P.exists_forall_constMod_bound
  set m := P.order
  set K := ENNReal.ofReal ((2 * Real.pi) ^ m)
  set Kl := (∑ α ∈ P.low, kerNorm 0 (P.b α)) * ENNReal.ofReal ((2 * Real.pi) ^ (m - 1))
  have hKl : Kl ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.sum_ne_top.2 fun α hα => P.rapid_b α hα 0)
    ENNReal.ofReal_ne_top
  set C : ℝ≥0 := 4 / 3 * P.c₀
  set R : ℝ := max R₀ (12 * Kl.toReal * C)
  have hR : 0 < R := zero_lt_one.trans_le (hR₀.trans (le_max_left _ _))
  refine ⟨R, fun n v => (hb R (le_max_left _ _) n v).1, fun c => ?_⟩
  set N := sobNorm 0 (P.constMod R c)
  have hconv : ∀ {x : ℝ} (n : ι → ℤ), x * ‖c n‖ ≤ C * ‖P.constModAt R n (c n)‖ →
      0 ≤ x → ENNReal.ofReal x * ‖c n‖ₑ ≤
        (C : ℝ≥0∞) * (ENNReal.ofReal (weight n ^ (0 : ℤ)) * ‖P.constMod R c n‖ₑ) := by
    intro x n h hx
    rw [zpow_zero, ENNReal.ofReal_one, one_mul, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h
  have hm : sobNorm (m : ℤ) c ≤ C * N := sobNorm_le_of_le _ fun n => by
    rw [zpow_natCast]
    exact hconv n (by simpa [C] using (hb R (le_max_left _ _) n (c n)).1)
      (pow_nonneg (weight_pos n).le _)
  have hm1 : ENNReal.ofReal R * sobNorm ((m - 1 : ℕ) : ℤ) c ≤ C * N := by
    refine (ellTwo_const_mul _ _).symm.trans_le ((ellTwo_mono fun n => ?_).trans_eq
      (ellTwo_const_mul _ _))
    rw [← mul_assoc, ← ENNReal.ofReal_mul hR.le, zpow_natCast]
    exact hconv n (by simpa [C, mul_assoc] using (hb R (le_max_left _ _) n (c n)).2)
      (mul_nonneg hR.le (pow_nonneg (weight_pos n).le _))
  have htop : sobNorm 0 (op P.top P.e c) ≤ P.top.card * (P.ε * K) * sobNorm (m : ℤ) c := by
    refine (sobNorm_sum_le _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun α hα =>
      (P.small α hα _).trans (mul_le_mul' le_rfl
        (sobNorm_deriv_le 0 (P.degree_top α hα).le c))).trans_eq ?_)
    rw [nsmul_eq_mul, zero_add]
    ring
  have hlow : sobNorm 0 (op P.low P.b c) ≤ Kl * sobNorm ((m - 1 : ℕ) : ℤ) c := by
    refine (sobNorm_op_le 0 (m := m - 1) (fun α hα => ?_) _ _).trans_eq (by rw [zero_add]; rfl)
    have := P.degree_low α hα
    omega
  have h1 : (P.top.card : ℝ≥0∞) * (P.ε * K) * C ≤ ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by
    have hK : K = (((2 * NNReal.pi) ^ m : ℝ≥0) : ℝ≥0∞) := by
      simp only [K, ← ENNReal.ofReal_coe_nnreal]
      congr 1
    rw [hK, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
      ENNReal.coe_le_coe]
    calc (P.top.card : ℝ≥0) * (P.ε * (2 * NNReal.pi) ^ m) * C
        = 4 / 3 * (P.c₀ * P.ε * P.top.card * (2 * NNReal.pi) ^ m) := by simp only [C]; ring
      _ ≤ 4 / 3 * (1 / 2) := by gcongr; exact P.small_enough
      _ = 2 / 3 := by norm_num
  have h2 : Kl * C ≤ ((1 / 12 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_toReal hKl, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := le_max_right R₀ (12 * Kl.toReal * C)
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    linarith
  have h3 : Kl * sobNorm ((m - 1 : ℕ) : ℤ) c ≤ ((1 / 12 : ℝ≥0) : ℝ≥0∞) * N := by
    have hRne : ENNReal.ofReal R ≠ 0 := (ENNReal.ofReal_pos.2 hR).ne'
    refine (ENNReal.mul_le_mul_iff_right hRne ENNReal.ofReal_ne_top).1 ?_
    calc ENNReal.ofReal R * (Kl * sobNorm ((m - 1 : ℕ) : ℤ) c)
        = Kl * (ENNReal.ofReal R * sobNorm ((m - 1 : ℕ) : ℤ) c) := by ring
      _ ≤ Kl * (C * N) := mul_le_mul' le_rfl hm1
      _ = Kl * C * N := by ring
      _ ≤ ((1 / 12 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal R * N := mul_le_mul' h2 le_rfl
      _ = _ := by ring
  calc sobNorm 0 (P.varPart c)
      ≤ P.top.card * (P.ε * K) * (C * N) + ((1 / 12 : ℝ≥0) : ℝ≥0∞) * N :=
        (sobNorm_add_le _ _ _).trans
          (add_le_add (htop.trans (mul_le_mul' le_rfl hm)) (hlow.trans h3))
    _ ≤ ((2 / 3 : ℝ≥0) : ℝ≥0∞) * N + ((1 / 12 : ℝ≥0) : ℝ≥0∞) * N :=
        add_le_add (by rw [← mul_assoc]; exact mul_le_mul' h1 le_rfl) le_rfl
    _ = _ := by
        rw [← add_mul, ← ENNReal.coe_add]
        norm_num

variable {P R} {θ C : ℝ≥0}

omit [FiniteDimensional ℂ V] [CompleteSpace V] [DecidableEq ι] in
/-- The corrected constant part controls `m` orders. -/
theorem sobNorm_order_le_constMod
    (hM : ∀ n v, weight n ^ P.order * ‖v‖ ≤ C * ‖P.constModAt R n v‖) (c : (ι → ℤ) → V) :
    sobNorm (P.order : ℤ) c ≤ C * sobNorm 0 (P.constMod R c) := by
  refine sobNorm_le_of_le _ fun n => ?_
  rw [zpow_natCast, zpow_zero, ENNReal.ofReal_one, one_mul, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (pow_nonneg (weight_pos n).le _),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (hM n (c n))

omit [FiniteDimensional ℂ V] [DecidableEq ι] in
/-- A family of finite order whose image under the corrected system has order `s` has order
`s + m`. -/
theorem sobNorm_ne_top_of_apply_add (s : ℤ) {c : (ι → ℤ) → V} (hc : HasFiniteOrder c)
    (hf : sobNorm s (P.apply c + P.lowModes R c) ≠ ⊤) : sobNorm (s + P.order) c ≠ ⊤ := by
  obtain ⟨t, ht⟩ := hc
  suffices h : ∀ k : ℕ, sobNorm (min (s + P.order) (t + k)) c ≠ ⊤ from
    ne_top_of_le_ne_top (h (s + P.order - t).toNat) (sobNorm_mono (by omega) c)
  intro k
  induction k with
  | zero => exact ne_top_of_le_ne_top ht (sobNorm_mono (by simp) c)
  | succ k ih =>
    set r : ℤ := min s (t + k + 1 - P.order)
    refine ne_top_of_le_ne_top (P.sobNorm_ne_top r ?_ ?_) (sobNorm_mono (by omega) c)
    · exact ne_top_of_le_ne_top ih (sobNorm_mono (by omega) c)
    · rw [← add_sub_cancel_right (P.apply c) (P.lowModes R c)]
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
        ⟨ne_top_of_le_ne_top hf (sobNorm_mono (min_le_left _ _) _),
          (P.isSmoothing_lowModes R).sobNorm_ne_top _ ⟨t, ht⟩⟩) (sobNorm_sub_le _ _ _)

variable (hM : ∀ n v, weight n ^ P.order * ‖v‖ ≤ C * ‖P.constModAt R n v‖)
  (hE : ∀ c, sobNorm 0 (P.varPart c) ≤ θ * sobNorm 0 (P.constMod R c)) (hθ : θ < 1)

include hM hE hθ

omit [FiniteDimensional ℂ V] in
/-- The a priori bound in order zero. -/
theorem sobNorm_order_le {c : (ι → ℤ) → V} (hc : sobNorm (P.order : ℤ) c ≠ ⊤) :
    sobNorm (P.order : ℤ) c ≤
      C * ((1 - (θ : ℝ≥0∞))⁻¹ * sobNorm 0 (P.apply c + P.lowModes R c)) := by
  set N := sobNorm 0 (P.constMod R c)
  have hN : N ≠ ⊤ := (P.isOfOrder_constMod R).sobNorm_ne_top (by rwa [zero_add])
  have hθ' : (θ : ℝ≥0∞) < 1 := by exact_mod_cast hθ
  refine (sobNorm_order_le_constMod hM c).trans (mul_le_mul' le_rfl ?_)
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
    (Or.inl (tsub_pos_of_lt hθ').ne') (Or.inl (ENNReal.sub_ne_top ENNReal.one_ne_top)),
    ENNReal.mul_sub (fun _ _ => hN), mul_one, tsub_le_iff_right]
  calc N = sobNorm 0 ((P.apply c + P.lowModes R c) - P.varPart c) := by
        rw [P.apply_add_lowModes, add_sub_cancel_right]
    _ ≤ sobNorm 0 (P.apply c + P.lowModes R c) + θ * N :=
        (sobNorm_sub_le _ _ _).trans (add_le_add le_rfl (hE c))
    _ = _ := by rw [mul_comm]

omit [FiniteDimensional ℂ V] in
/-- The corrected system is injective on families of finite order. -/
theorem eq_of_apply_add_eq {c c' : (ι → ℤ) → V} (hc : HasFiniteOrder c)
    (hc' : HasFiniteOrder c') (h : P.apply c + P.lowModes R c = P.apply c' + P.lowModes R c') :
    c = c' := by
  have h0 : P.apply (c - c') + P.lowModes R (c - c') = 0 := by
    rw [(P.isOfOrder_apply_add_lowModes R).map_sub hc hc', h, sub_self]
  have hm : sobNorm (0 + (P.order : ℤ)) (c - c') ≠ ⊤ :=
    sobNorm_ne_top_of_apply_add (R := R) 0 (hc.sub hc') (by simp [h0])
  rw [zero_add] at hm
  have := sobNorm_order_le hM hE hθ hm
  rw [h0, sobNorm_zero, mul_zero, mul_zero, nonpos_iff_eq_zero] at this
  exact sub_eq_zero.1 (sobNorm_eq_zero_iff.1 this)

/-- A solution in order zero by the series of Neumann. -/
theorem exists_solution_zero {f : (ι → ℤ) → V} (hf : sobNorm 0 f ≠ ⊤) :
    ∃ c, sobNorm (P.order : ℤ) c ≠ ⊤ ∧ P.apply c + P.lowModes R c = f := by
  have hsurj : ∀ n w, ∃ v, (P.constModAt R n : V →ₗ[ℂ] V) v = w := fun n =>
    LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => by
      have h := hM n v
      rw [show P.constModAt R n v = 0 from hv, norm_zero, mul_zero] at h
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h (pow_pos (weight_pos n) _)))
  choose inv hinv using hsurj
  let next : ((ι → ℤ) → V) → (ι → ℤ) → V := fun c n => inv n ((f - P.varPart c) n)
  let seq : ℕ → (ι → ℤ) → V := fun k => next^[k] 0
  have hseq : ∀ k, P.constMod R (seq (k + 1)) = f - P.varPart (seq k) := fun k => by
    funext n
    simp only [seq, Function.iterate_succ_apply']
    exact hinv n _
  have hfin : ∀ k, sobNorm (P.order : ℤ) (seq k) ≠ ⊤ := by
    intro k
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      have hk : sobNorm 0 (P.constMod R (seq k)) ≠ ⊤ :=
        (P.isOfOrder_constMod R).sobNorm_ne_top (by rwa [zero_add])
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := (C : ℝ≥0∞)) ENNReal.coe_ne_top
        (ENNReal.add_ne_top.2
          ⟨hf, ENNReal.mul_ne_top (a := (θ : ℝ≥0∞)) ENNReal.coe_ne_top hk⟩)) ?_
      refine (sobNorm_order_le_constMod hM _).trans (mul_le_mul' le_rfl ?_)
      rw [hseq]
      exact (sobNorm_sub_le _ _ _).trans (add_le_add le_rfl (hE _))
  have hord : ∀ k, HasFiniteOrder (seq k) := fun k => ⟨_, hfin k⟩
  set B := sobNorm 0 (P.constMod R (seq 1 - seq 0))
  have hB : B ≠ ⊤ := (P.isOfOrder_constMod R).sobNorm_ne_top (by
    rw [zero_add]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin 1, hfin 0⟩) (sobNorm_sub_le _ _ _))
  have hstep : ∀ k, sobNorm 0 (P.constMod R (seq (k + 1) - seq k)) ≤ (θ : ℝ≥0∞) ^ k * B := by
    intro k
    induction k with
    | zero => simp [B]
    | succ k ih =>
      rw [(P.isOfOrder_constMod R).map_sub (hord _) (hord _), hseq, hseq,
        sub_sub_sub_cancel_left, ← neg_sub, sobNorm_neg,
        ← P.isOfOrder_varPart.map_sub (hord _) (hord _)]
      exact (hE _).trans ((mul_le_mul' le_rfl ih).trans_eq (by rw [pow_succ]; ring))
  have hdiff : ∀ b i, sobNorm 0 (P.constMod R (seq (b + i) - seq b)) ≤
      (∑' j : ℕ, (θ : ℝ≥0∞) ^ (b + j)) * B := by
    intro b i
    have e : seq (b + i) - seq b = ∑ j ∈ Finset.range i, (seq (b + j + 1) - seq (b + j)) := by
      induction i with
      | zero => simp
      | succ i ih => rw [Finset.sum_range_succ, ← ih, ← add_assoc]; abel
    rw [e, (P.isOfOrder_constMod R).map_sum fun j _ => (hord _).sub (hord _),
      ← ENNReal.tsum_mul_right]
    exact (sobNorm_sum_le _ _ _).trans ((Finset.sum_le_sum fun j _ => hstep _).trans
      (ENNReal.sum_le_tsum _))
  have hlim0 : Tendsto (fun b : ℕ => C * ((∑' j : ℕ, (θ : ℝ≥0∞) ^ (b + j)) * B)) atTop
      (𝓝 0) := by
    have hsum : ∑' j : ℕ, (θ : ℝ≥0∞) ^ j ≠ ⊤ := by
      rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt (by exact_mod_cast hθ)).ne'
    have h := ENNReal.tendsto_sum_nat_add (fun j => (θ : ℝ≥0∞) ^ j) hsum
    simp only [add_comm _ (_ : ℕ)] at h
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h (Or.inr hB))
      (Or.inr ENNReal.coe_ne_top)
  obtain ⟨c, hc, -, hlim⟩ := exists_tendsto_of_cauchy _ hfin fun ε hε => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hlim0 (ε / 2)
      (ENNReal.half_pos hε.ne'))
    refine ⟨N, fun a ha b hb => ?_⟩
    have hle : ∀ a ≥ N, sobNorm (P.order : ℤ) (seq a - seq N) ≤ ε / 2 := fun a ha => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
      exact (sobNorm_order_le_constMod hM _).trans
        ((mul_le_mul' le_rfl (hdiff N i)).trans (hN N le_rfl))
    rw [← sub_sub_sub_cancel_right (seq a) (seq b) (seq N)]
    exact (sobNorm_sub_le _ _ _).trans ((add_le_add (hle a ha) (hle b hb)).trans_eq
      (ENNReal.add_halves ε))
  obtain ⟨K₁, hK₁, h₁⟩ := (P.isOfOrder_constMod R).exists_bound 0
  obtain ⟨K₂, hK₂, h₂⟩ := P.isOfOrder_varPart.exists_bound 0
  simp only [zero_add] at h₁ h₂
  have hcf : HasFiniteOrder c := ⟨_, hc⟩
  have hfinc : ∀ k, sobNorm (P.order : ℤ) (seq k - c) ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin k, hc⟩) (sobNorm_sub_le _ _ _)
  have hle : ∀ k, sobNorm 0 (P.apply c + P.lowModes R c - f) ≤
      K₁ * sobNorm (P.order : ℤ) (seq (k + 1) - c) +
        K₂ * sobNorm (P.order : ℤ) (seq k - c) := by
    intro k
    have e : P.apply c + P.lowModes R c - f =
        -(P.constMod R (seq (k + 1)) - P.constMod R c) -
          (P.varPart (seq k) - P.varPart c) := by
      rw [hseq, P.apply_add_lowModes]; abel
    rw [e, ← P.isOfOrder_varPart.map_sub (hord _) hcf,
      ← (P.isOfOrder_constMod R).map_sub (hord _) hcf]
    refine (sobNorm_sub_le _ _ _).trans (add_le_add ?_ (h₂ _ (hfinc k)))
    rw [sobNorm_neg]
    exact h₁ _ (hfinc _)
  have hzero : Tendsto (fun k => K₁ * sobNorm (P.order : ℤ) (seq (k + 1) - c) +
      K₂ * sobNorm (P.order : ℤ) (seq k - c)) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul (hlim.comp (tendsto_add_atTop_nat 1))
      (Or.inr hK₁)).add (ENNReal.Tendsto.const_mul hlim (Or.inr hK₂))
  exact ⟨c, hc, sub_eq_zero.1
    (sobNorm_eq_zero_iff.1 (nonpos_iff_eq_zero.1 (ge_of_tendsto' hzero hle)))⟩

omit [FiniteDimensional ℂ V] in
/-- The bound of a solution in a nonnegative order. -/
theorem exists_bound_natCast (k : ℕ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ c, HasFiniteOrder c →
    sobNorm (k : ℤ) (P.apply c + P.lowModes R c) ≠ ⊤ →
      sobNorm (k + P.order : ℤ) c ≤ K * sobNorm (k : ℤ) (P.apply c + P.lowModes R c) := by
  have hθ' : (θ : ℝ≥0∞) < 1 := by exact_mod_cast hθ
  induction k with
  | zero =>
    refine ⟨C * (1 - (θ : ℝ≥0∞))⁻¹, ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hθ').ne'), fun c hc hf => ?_⟩
    simp only [Nat.cast_zero, zero_add] at hf ⊢
    rw [mul_assoc]
    exact sobNorm_order_le hM hE hθ (by simpa using sobNorm_ne_top_of_apply_add 0 hc hf)
  | succ k ih =>
    obtain ⟨K, hK, hb⟩ := ih
    obtain ⟨C₁, hC₁, hest⟩ := P.exists_estimate ((k + 1 : ℕ) : ℤ)
    obtain ⟨C₂, hC₂, hlow⟩ :=
      (P.isSmoothing_lowModes R ((k + P.order : ℤ) - (k + 1 : ℕ))).exists_bound ((k + 1 : ℕ) : ℤ)
    refine ⟨C₁ * (1 + C₂ * K + K), ENNReal.mul_ne_top hC₁ (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hC₂ hK⟩, hK⟩),
      fun c hc hf => ?_⟩
    simp only [add_sub_cancel] at hlow
    set F := sobNorm ((k + 1 : ℕ) : ℤ) (P.apply c + P.lowModes R c)
    have hmono : sobNorm (k : ℤ) (P.apply c + P.lowModes R c) ≤ F := sobNorm_mono (by simp) _
    have hk : sobNorm (k + P.order : ℤ) c ≤ K * F :=
      (hb c hc (ne_top_of_le_ne_top hf hmono)).trans (mul_le_mul' le_rfl hmono)
    refine (hest c (sobNorm_ne_top_of_apply_add _ hc hf)).trans ?_
    rw [mul_assoc C₁]
    refine mul_le_mul' le_rfl ?_
    calc sobNorm ((k + 1 : ℕ) : ℤ) (P.apply c) + sobNorm (((k + 1 : ℕ) : ℤ) + P.order - 1) c
        ≤ F + C₂ * (K * F) + K * F := by
          refine add_le_add ?_ ?_
          · rw [← add_sub_cancel_right (P.apply c) (P.lowModes R c)]
            exact (sobNorm_sub_le _ _ _).trans (add_le_add le_rfl ((hlow c
              (ne_top_of_le_ne_top (ENNReal.mul_ne_top hK hf) hk)).trans
                (mul_le_mul' le_rfl hk)))
          · exact (sobNorm_mono (by push_cast; omega) c).trans hk
      _ = _ := by ring

/-- A solution, with its bound, in every order. -/
theorem exists_solution (s : ℤ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f, sobNorm s f ≠ ⊤ → ∃ c,
    P.apply c + P.lowModes R c = f ∧ sobNorm (s + P.order) c ≠ ⊤ ∧
      sobNorm (s + P.order) c ≤ K * sobNorm s f := by
  have hnat : ∀ k : ℕ, ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f, sobNorm (k : ℤ) f ≠ ⊤ → ∃ c,
      P.apply c + P.lowModes R c = f ∧ sobNorm ((k : ℤ) + P.order) c ≠ ⊤ ∧
        sobNorm ((k : ℤ) + P.order) c ≤ K * sobNorm (k : ℤ) f := by
    intro k
    obtain ⟨K, hK, hb⟩ := exists_bound_natCast hM hE hθ k
    refine ⟨K, hK, fun f hf => ?_⟩
    obtain ⟨c, hc, rfl⟩ := exists_solution_zero hM hE hθ
      (ne_top_of_le_ne_top hf (sobNorm_mono (Int.natCast_nonneg k) f))
    exact ⟨c, rfl, sobNorm_ne_top_of_apply_add _ ⟨_, hc⟩ hf, hb c ⟨_, hc⟩ hf⟩
  rcases le_or_gt 0 s with hs | hs
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    exact hnat k
  · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hs.le
    clear hs
    induction k with
    | zero => simpa using hnat 0
    | succ k ih =>
      obtain ⟨K, hK, hsol⟩ := ih
      obtain ⟨C₁, hC₁, hR⟩ := ((isOfOrder_op_weightMul_sub (W := V) 1
          (fun α hα => (P.degree_top α hα).le) P.rapid_e).add
        (isOfOrder_op_weightMul_sub 1 (fun α hα => (P.degree_low α hα).le) P.rapid_b)).exists_bound
          (-(k : ℤ))
      simp only [sub_self, add_zero] at hR
      refine ⟨K + K * C₁ * K, ENNReal.add_ne_top.2
        ⟨hK, ENNReal.mul_ne_top (ENNReal.mul_ne_top hK hC₁) hK⟩, fun f hf => ?_⟩
      set g := weightMul (-1) f
      have hg : sobNorm (-(k : ℤ)) g = sobNorm (-((k + 1 : ℕ) : ℤ)) f :=
        (sobNorm_weight_smul _ _ f).trans (by rw [Nat.cast_succ]; ring_nf)
      obtain ⟨u, hu, hun, hub⟩ := hsol g (by rwa [hg])
      set r := f - (P.apply (weightMul 1 u) + P.lowModes R (weightMul 1 u))
      have hf' : f = weightMul 1 (P.apply u + P.lowModes R u) := by
        rw [hu, weightMul_weightMul, show (1 : ℤ) + -1 = 0 from rfl, weightMul_zero]
      have hrb : sobNorm (-(k : ℤ)) r ≤ C₁ * sobNorm (-(k : ℤ) + P.order) u := by
        refine le_of_eq_of_le (congrArg _ ?_) (hR u hun)
        funext n
        simp [r, hf', apply_add_lowModes, constMod, varPart, weightMul]
        abel
      obtain ⟨v, hv, hvn, hvb⟩ :=
        hsol r (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC₁ hun) hrb)
      have e : sobNorm (-((k + 1 : ℕ) : ℤ) + P.order) (weightMul 1 u) =
          sobNorm (-(k : ℤ) + P.order) u :=
        (sobNorm_weight_smul _ _ u).trans (by rw [Nat.cast_succ]; ring_nf)
      have hle : sobNorm (-((k + 1 : ℕ) : ℤ) + P.order) (weightMul 1 u + v) ≤
          (K + K * C₁ * K) * sobNorm (-((k + 1 : ℕ) : ℤ)) f := by
        refine (sobNorm_add_le _ _ _).trans ?_
        rw [e, add_mul, ← hg]
        refine add_le_add hub ?_
        refine ((sobNorm_mono (by omega) v).trans hvb).trans ?_
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul' le_rfl (hrb.trans (mul_le_mul' le_rfl hub))
      refine ⟨weightMul 1 u + v, ?_, ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2
        ⟨hK, ENNReal.mul_ne_top (ENNReal.mul_ne_top hK hC₁) hK⟩) hf) hle, hle⟩
      rw [(P.isOfOrder_apply_add_lowModes R).map_add _ _
        ((isOfOrder_weightMul 1).hasFiniteOrder ⟨_, hun⟩) ⟨_, hvn⟩, hv, add_sub_cancel]

omit hM hE hθ

/-- A nearly elliptic square system, corrected on finitely many modes, has an inverse of order
minus its order on the families of finite order. -/
theorem exists_inverse (P : NearlyElliptic ι V V) :
    ∃ S G, IsSmoothing S ∧ IsOfOrder (-(P.order : ℤ)) G ∧
      (∀ f, HasFiniteOrder f → P.apply (G f) + S (G f) = f) ∧
        ∀ c, HasFiniteOrder c → G (P.apply c + S c) = c := by
  obtain ⟨R, hM', hE⟩ := P.exists_dominant
  have hM : ∀ n v, weight n ^ P.order * ‖v‖ ≤
      ((4 / 3 * P.c₀ : ℝ≥0) : ℝ) * ‖P.constModAt R n v‖ := fun n v => by simpa using hM' n v
  have hθ : (3 / 4 : ℝ≥0) < 1 := by norm_num
  have hsol : ∀ f : (ι → ℤ) → V, HasFiniteOrder f →
      ∃ c, HasFiniteOrder c ∧ P.apply c + P.lowModes R c = f := fun f hf => by
    obtain ⟨s, hs⟩ := hf
    obtain ⟨K, -, h⟩ := exists_solution hM hE hθ s
    obtain ⟨c, hc, hcn, -⟩ := h f hs
    exact ⟨c, ⟨_, hcn⟩, hc⟩
  classical
  let G : ((ι → ℤ) → V) → (ι → ℤ) → V := fun f =>
    if h : HasFiniteOrder f then (hsol f h).choose else 0
  have hG : ∀ f, HasFiniteOrder f →
      HasFiniteOrder (G f) ∧ P.apply (G f) + P.lowModes R (G f) = f := fun f hf => by
    simp only [G, dif_pos hf]
    exact (hsol f hf).choose_spec
  have hord := P.isOfOrder_apply_add_lowModes R
  have huniq : ∀ f c, HasFiniteOrder f → HasFiniteOrder c →
      P.apply c + P.lowModes R c = f → G f = c := fun f c hf hc h =>
    eq_of_apply_add_eq hM hE hθ (hG f hf).1 hc ((hG f hf).2.trans h.symm)
  refine ⟨P.lowModes R, G, P.isSmoothing_lowModes R,
    ⟨fun f f' hf hf' => ?_, fun a f hf => ?_, fun s => ?_⟩,
    fun f hf => (hG f hf).2, fun c hc => huniq _ _ (hord.hasFiniteOrder hc) hc rfl⟩
  · exact huniq _ _ (hf.add hf') ((hG f hf).1.add (hG f' hf').1)
      (by rw [hord.map_add _ _ (hG f hf).1 (hG f' hf').1, (hG f hf).2, (hG f' hf').2])
  · exact huniq _ _ (hf.const_smul a) ((hG f hf).1.const_smul a)
      (by rw [hord.map_smul _ _ (hG f hf).1, (hG f hf).2])
  · obtain ⟨K, hK, h⟩ := exists_solution hM hE hθ (s + -(P.order : ℤ))
    rw [neg_add_cancel_right] at h
    refine ⟨K, hK, fun f hf => ?_⟩
    obtain ⟨c, hc, hcn, hcb⟩ := h f hf
    rwa [huniq f c ⟨_, hf⟩ ⟨_, hcn⟩ hc]

end NearlyElliptic

end EllipticTorus
