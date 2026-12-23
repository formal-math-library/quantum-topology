import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Perfectoid.FontaineTheta

/-!
# The ring of integers of `ℂ_p` and the element `[p♭] - p`

The ring `O` of integers of `ℂ_p` is `p`-adically complete and `p` is not a unit in it. A
compatible system of `p`-power roots of `p` gives an element `p♭` of its tilt with `(p♭)♯ = p`, so
that `[p♭] - p` lies in the kernel of Fontaine's map `θ`. Its image under the Frobenius does not:
`θ(φ([p♭] - p)) = p ^ p - p`.
-/

noncomputable section

namespace ComplementaryLemmas.PadicComplexIntegers

open WittVector

variable (p : ℕ) [Fact p.Prime]

/-- The ring of integers `O = {x ∈ ℂ_p | ‖x‖ ≤ 1}` of `ℂ_p`. -/
abbrev Integers : ValuationSubring ℂ_[p] :=
  (NormedField.valuation (K := ℂ_[p])).valuationSubring

/-- In `ℂ_p`, `‖p‖ = p⁻¹`. -/
theorem norm_natCast : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  simpa [Padic.norm_p] using PadicComplex.norm_extends' p (p : ℚ_[p])

/-- In `ℂ_p`, `0 < ‖p‖`. -/
theorem norm_natCast_pos : 0 < ‖(p : ℂ_[p])‖ := by
  rw [norm_natCast]
  exact inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)

/-- In `ℂ_p`, `‖p‖ < 1`. -/
theorem norm_natCast_lt_one : ‖(p : ℂ_[p])‖ < 1 := by
  rw [norm_natCast]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

/-- `x ∈ O` if and only if `‖x‖ ≤ 1`. -/
theorem mem_integers {x : ℂ_[p]} : x ∈ Integers p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    coe_nnnorm, NNReal.coe_one]

/-- `a ∈ pⁿ O` if and only if `‖a‖ ≤ ‖p‖ⁿ`. -/
theorem mem_span_pow_iff (a : Integers p) (n : ℕ) :
    a ∈ Ideal.span {(p : Integers p)} ^ n ↔ ‖(a : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    have hc := (mem_integers p).1 c.2
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast, norm_mul,
      norm_pow]
    exact mul_le_of_le_one_right (by positivity) hc
  · intro h
    refine ⟨⟨(a : ℂ_[p]) / (p : ℂ_[p]) ^ n, (mem_integers p).2 ?_⟩, Subtype.ext ?_⟩
    · rw [norm_div, norm_pow, div_le_one (pow_pos (norm_natCast_pos p) n)]
      exact h
    · simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast]
      field_simp

/-- Congruence modulo `pⁿ` in `O` is `‖a - b‖ ≤ ‖p‖ⁿ`. -/
theorem smodEq_iff (a b : Integers p) (n : ℕ) :
    a ≡ b [SMOD (Ideal.span {(p : Integers p)} ^ n • ⊤ : Submodule (Integers p) (Integers p))] ↔
      ‖(a : ℂ_[p]) - b‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_span_pow_iff, AddSubgroupClass.coe_sub]

/-- `p` is not a unit of `O`. -/
instance fact_not_isUnit : Fact ¬IsUnit (p : Integers p) :=
  ⟨fun h => by
    have h1 := (Valuation.valuationSubring.integers _).isUnit_iff_valuation_eq_one.1 h
    have h2 : ‖(p : ℂ_[p])‖ = 1 := by
      have := congrArg (fun x : NNReal => (x : ℝ)) h1
      simpa [NormedField.valuation_apply] using this
    exact (norm_natCast_lt_one p).ne h2⟩

/-- `O` is `p`-adically complete: `ℂ_p` is complete and `O` is its closed unit ball. -/
instance isAdicComplete : IsAdicComplete (Ideal.span {(p : Integers p)}) (Integers p) where
  haus' x hx := by
    have h : ∀ n : ℕ, ‖(x : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ n := fun n => by
      have := (smodEq_iff p x 0 n).1 (hx n)
      rwa [ZeroMemClass.coe_zero, sub_zero] at this
    have h0 : ‖(x : ℂ_[p])‖ ≤ 0 := ge_of_tendsto'
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_natCast_lt_one p)) h
    exact Subtype.ext (by rw [ZeroMemClass.coe_zero]; exact norm_le_zero_iff.1 h0)
  prec' f hf := by
    let g : ℕ → ℂ_[p] := fun n => f n
    have hg : ∀ m n, m ≤ n → ‖g m - g n‖ ≤ ‖(p : ℂ_[p])‖ ^ m := fun m n h =>
      (smodEq_iff p _ _ m).1 (hf h)
    have hc : CauchySeq g := cauchySeq_of_le_geometric ‖(p : ℂ_[p])‖ 1 (norm_natCast_lt_one p)
      fun n => by
        rw [dist_eq_norm, one_mul]
        exact hg n (n + 1) n.le_succ
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    have hbound : ∀ m, ‖g m - L‖ ≤ ‖(p : ℂ_[p])‖ ^ m := fun m =>
      le_of_tendsto ((tendsto_const_nhds.sub hL).norm)
        (Filter.eventually_atTop.2 ⟨m, fun n hn => hg m n hn⟩)
    have hL1 : ‖L‖ ≤ 1 :=
      le_of_tendsto hL.norm (Filter.Eventually.of_forall fun n => (mem_integers p).1 (f n).2)
    exact ⟨⟨L, (mem_integers p).2 hL1⟩, fun n => (smodEq_iff p _ _ n).2 (hbound n)⟩

/-- A `p`-th root in `O` of an element of `O` (`ℂ_p` is algebraically closed). -/
theorem exists_pow_eq (a : Integers p) : ∃ b : Integers p, b ^ p = a := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ_[p]) (Fact.out : p.Prime).pos
  refine ⟨⟨z, (mem_integers p).2 ?_⟩, Subtype.ext hz⟩
  have ha := (mem_integers p).1 a.2
  rw [← hz, norm_pow] at ha
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero).1 ha

/-- A compatible system of `p`-power roots of `a` in `O`: `r 0 = a`, `r (n + 1) ^ p = r n`. -/
def root (a : Integers p) : ℕ → Integers p
  | 0 => a
  | n + 1 => (exists_pow_eq p (root a n)).choose

/-- `r (n + 1) ^ p = r n`. -/
theorem root_succ_pow (a : Integers p) (n : ℕ) : root p a (n + 1) ^ p = root p a n :=
  (exists_pow_eq p (root p a n)).choose_spec

/-- `r n ^ (p ^ n) = a`. -/
theorem root_pow_pow (a : Integers p) (n : ℕ) : root p a n ^ p ^ n = a := by
  induction n with
  | zero => rw [pow_zero, pow_one]; rfl
  | succ n ih => rw [pow_succ', pow_mul, root_succ_pow, ih]

/-- The element `a♭ = (a, a^{1/p}, a^{1/p²}, …)` of the tilt of `O`. -/
def flat (a : Integers p) : PreTilt (Integers p) p :=
  Subtype.mk (fun n => Ideal.Quotient.mk _ (root p a n)) fun n => by
    rw [← map_pow, root_succ_pow]

/-- `(a♭)♯ = a`. -/
theorem untilt_flat (a : Integers p) : (flat p a).untilt = a := by
  refine Perfection.teichmuller_spec fun n => ⟨root p a n, rfl, ?_⟩
  rw [root_pow_pow]

/-- `[p♭] - p` lies in the kernel of `θ`. -/
theorem teichmuller_flat_sub_mem_ker :
    teichmuller p (flat p (p : Integers p)) - p ∈ RingHom.ker (fontaineTheta (Integers p) p) := by
  rw [RingHom.mem_ker, map_sub, fontaineTheta_teichmuller, untilt_flat, map_natCast, sub_self]

/-- The Frobenius of `W(R)` moves `[p♭] - p` out of the kernel of `θ`: the value is `p ^ p - p`. -/
theorem fontaineTheta_frobenius_ne_zero :
    fontaineTheta (Integers p) p
      (frobenius (teichmuller p (flat p (p : Integers p)) - p)) ≠ 0 := by
  have hF : frobenius (teichmuller p (flat p (p : Integers p))) =
      teichmuller p (flat p (p : Integers p)) ^ p := by
    rw [frobenius_eq_map_frobenius, map_teichmuller, frobenius_def, map_pow]
  rw [map_sub, map_natCast, hF, map_sub, map_pow, fontaineTheta_teichmuller, untilt_flat,
    map_natCast, sub_ne_zero]
  intro h
  have h1 := congrArg (fun x : Integers p => ‖(x : ℂ_[p])‖) h
  simp only [SubmonoidClass.coe_pow, SubringClass.coe_natCast, norm_pow] at h1
  exact (pow_lt_self_of_lt_one₀ (norm_natCast_pos p) (norm_natCast_lt_one p)
    (Fact.out : p.Prime).one_lt).ne h1

end ComplementaryLemmas.PadicComplexIntegers
