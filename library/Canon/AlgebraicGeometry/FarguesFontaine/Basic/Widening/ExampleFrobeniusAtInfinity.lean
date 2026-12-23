import Canon.AlgebraicGeometry.FarguesFontaine.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Perfectoid.Untilt

namespace FrobeniusAtInfinity

open FarguesFontaine

variable (p : ℕ) [Fact p.Prime]

/-- The ring of integers `O_C = {x ∈ ℂ_p | ‖x‖ ≤ 1}` of `C = ℂ_p`. -/
noncomputable abbrev intCp : ValuationSubring ℂ_[p] :=
  (NormedField.valuation (K := ℂ_[p])).valuationSubring

/-- In `ℂ_p`, `‖p‖ = p⁻¹`. -/
theorem norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  simpa [Padic.norm_p] using PadicComplex.norm_extends' p (p : ℚ_[p])

/-- In `ℂ_p`, `0 < ‖p‖`. -/
theorem norm_p_pos : 0 < ‖(p : ℂ_[p])‖ := by
  rw [norm_p]
  exact inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)

/-- In `ℂ_p`, `‖p‖ < 1`. -/
theorem norm_p_lt_one : ‖(p : ℂ_[p])‖ < 1 := by
  rw [norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

/-- `x ∈ O_C` if and only if `‖x‖ ≤ 1`. -/
theorem mem_int {x : ℂ_[p]} : x ∈ (intCp p) ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    coe_nnnorm, NNReal.coe_one]

/-- `a ∈ pⁿ O_C` if and only if `‖a‖ ≤ ‖p‖ⁿ`. -/
theorem mem_pow_iff (a : (intCp p)) (n : ℕ) :
    a ∈ Ideal.span {(p : (intCp p))} ^ n ↔ ‖(a : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    have hc := (mem_int p).1 c.2
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast, norm_mul,
      norm_pow]
    exact mul_le_of_le_one_right (by positivity) hc
  · intro h
    refine ⟨⟨(a : ℂ_[p]) / (p : ℂ_[p]) ^ n, (mem_int p).2 ?_⟩, Subtype.ext ?_⟩
    · rw [norm_div, norm_pow, div_le_one (pow_pos (norm_p_pos p) n)]
      exact h
    · simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast]
      field_simp

/-- Congruence modulo `pⁿ` in `O_C` is `‖a - b‖ ≤ ‖p‖ⁿ`. -/
theorem smodEq_iff (a b : (intCp p)) (n : ℕ) :
    a ≡ b [SMOD (Ideal.span {(p : (intCp p))} ^ n • ⊤ : Submodule (intCp p) (intCp p))] ↔
      ‖(a : ℂ_[p]) - b‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_pow_iff, AddSubgroupClass.coe_sub]

/-- `p` is not a unit of `O_C`. -/
instance fact_not_isUnit : Fact ¬IsUnit (p : (intCp p)) :=
  ⟨fun h => by
    have h1 := (Valuation.valuationSubring.integers _).isUnit_iff_valuation_eq_one.1 h
    have h2 : ‖(p : ℂ_[p])‖ = 1 := by
      have := congrArg (fun x : NNReal => (x : ℝ)) h1
      simpa [NormedField.valuation_apply] using this
    exact (norm_p_lt_one p).ne h2⟩

/-- `O_C` is `p`-adically complete: `ℂ_p` is complete and `O_C` is its closed unit ball. -/
instance isAdicComplete : IsAdicComplete (Ideal.span {(p : (intCp p))}) (intCp p) where
  haus' x hx := by
    have h : ∀ n : ℕ, ‖(x : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ n := fun n => by
      have := (smodEq_iff p x 0 n).1 (hx n)
      rwa [ZeroMemClass.coe_zero, sub_zero] at this
    have h0 : ‖(x : ℂ_[p])‖ ≤ 0 := ge_of_tendsto'
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt_one p)) h
    exact Subtype.ext (by rw [ZeroMemClass.coe_zero]; exact norm_le_zero_iff.1 h0)
  prec' f hf := by
    let g : ℕ → ℂ_[p] := fun n => f n
    have hg : ∀ m n, m ≤ n → ‖g m - g n‖ ≤ ‖(p : ℂ_[p])‖ ^ m := fun m n h =>
      (smodEq_iff p _ _ m).1 (hf h)
    have hc : CauchySeq g := cauchySeq_of_le_geometric ‖(p : ℂ_[p])‖ 1 (norm_p_lt_one p)
      fun n => by
        rw [dist_eq_norm, one_mul]
        exact hg n (n + 1) n.le_succ
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    have hbound : ∀ m, ‖g m - L‖ ≤ ‖(p : ℂ_[p])‖ ^ m := fun m =>
      le_of_tendsto ((tendsto_const_nhds.sub hL).norm)
        (Filter.eventually_atTop.2 ⟨m, fun n hn => hg m n hn⟩)
    have hL1 : ‖L‖ ≤ 1 :=
      le_of_tendsto hL.norm (Filter.Eventually.of_forall fun n => (mem_int p).1 (f n).2)
    exact ⟨⟨L, (mem_int p).2 hL1⟩, fun n => (smodEq_iff p _ _ n).2 (hbound n)⟩

/-- A compatible system of `p`-power roots of `p` in `ℂ_p`: `r 0 = p`, `r (n + 1) ^ p = r n`
(`ℂ_p` is algebraically closed). -/
noncomputable def root : ℕ → ℂ_[p]
  | 0 => p
  | n + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (root n) (Fact.out : p.Prime).pos)

/-- `r (n + 1) ^ p = r n`. -/
theorem root_succ_pow (n : ℕ) : root p (n + 1) ^ p = root p n :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (root p n) (Fact.out : p.Prime).pos)

/-- Every `r n` lies in `O_C`. -/
theorem norm_root_le_one (n : ℕ) : ‖root p n‖ ≤ 1 := by
  induction n with
  | zero => exact (norm_p_lt_one p).le
  | succ n ih =>
    rw [← root_succ_pow, norm_pow] at ih
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero).1 ih

/-- `p♭ ∈ O_{C♭}`: the class of `(p, p^{1/p}, p^{1/p²}, …)` in the perfection of `O_C/p`. -/
noncomputable def pFlat : PreTilt (intCp p) p :=
  Subtype.mk (fun n => Ideal.Quotient.mk _ ⟨root p n, (mem_int p).2 (norm_root_le_one p n)⟩)
    fun n => by
      rw [← map_pow]
      congr 1
      exact Subtype.ext (root_succ_pow p n)

/-- `‖(p♭)♯‖ = ‖p‖`: `(p♭)♯ = ((p♭)^{1/p})♯ ^ p` and `((p♭)^{1/p})♯ ≡ p^{1/p}` mod `p`. -/
theorem norm_untilt_pFlat : ‖((PreTilt.untilt (pFlat p) : (intCp p)) : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ := by
  have hroot : ‖(p : ℂ_[p])‖ < ‖root p 1‖ := by
    refine lt_of_not_ge fun h => ?_
    have h1 : ‖root p 1‖ ^ p = ‖(p : ℂ_[p])‖ := by
      rw [← norm_pow, root_succ_pow]
      rfl
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h p
    rw [h1] at h2
    exact absurd h2 (not_le.2 (pow_lt_self_of_lt_one₀ (norm_p_pos p) (norm_p_lt_one p)
      (Fact.out : p.Prime).one_lt))
  have hz : Ideal.Quotient.mk (Ideal.span {(p : (intCp p))})
      (PreTilt.untilt ((frobeniusEquiv (PreTilt (intCp p) p) p).symm (pFlat p))) =
        Ideal.Quotient.mk _ ⟨root p 1, (mem_int p).2 (norm_root_le_one p 1)⟩ := by
    rw [PreTilt.mk_untilt_eq_coeff_zero]
    exact PreTilt.coeff_frobeniusEquiv_symm 0 (pFlat p)
  rw [Ideal.Quotient.eq] at hz
  have hd := (mem_pow_iff p _ 1).1 (by rw [pow_one]; exact hz)
  rw [pow_one, AddSubgroupClass.coe_sub] at hd
  set u := PreTilt.untilt ((frobeniusEquiv (PreTilt (intCp p) p) p).symm (pFlat p))
  have hu : ‖(u : ℂ_[p])‖ = ‖root p 1‖ := by
    have hne : ‖(u : ℂ_[p]) - root p 1‖ ≠ ‖root p 1‖ := (hd.trans_lt hroot).ne
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
    rw [sub_add_cancel] at this
    rw [this, max_eq_right (hd.trans hroot.le)]
  have hpow := PreTilt.untilt_iterate_frobeniusEquiv_symm_pow (pFlat p) 1
  simp only [Function.iterate_one, pow_one] at hpow
  rw [← hpow, SubmonoidClass.coe_pow, norm_pow, hu, ← norm_pow, root_succ_pow]
  rfl

/-- The point `∞ ∈ Y_(0,∞)` for `C = ℂ_p` and `ϖ = p♭`: `a ↦ |θ(a)|`. -/
noncomputable def infinity : Y p (pFlat p) :=
  Y.infinity p ℂ_[p] (pFlat p) (by rw [norm_untilt_pFlat]; exact norm_p_pos p)
    (by rw [norm_untilt_pFlat]; exact norm_p_lt_one p)

/-- At `∞`, `|a| ≤ |b|` if and only if `‖θ(a)‖ ≤ ‖θ(b)‖` in `ℂ_p`. -/
theorem infinity_vle (a b : WittVector p (PreTilt (intCp p) p)) :
    (infinity p).1.vle a b ↔ ‖((WittVector.fontaineTheta (intCp p) p a : (intCp p)) : ℂ_[p])‖ ≤
      ‖((WittVector.fontaineTheta (intCp p) p b : (intCp p)) : ℂ_[p])‖ := by
  show NormedField.valuation ((WittVector.fontaineTheta (intCp p) p a : (intCp p)) : ℂ_[p]) ≤
      NormedField.valuation ((WittVector.fontaineTheta (intCp p) p b : (intCp p)) : ℂ_[p]) ↔ _
  rw [NormedField.valuation_apply, NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm,
    coe_nnnorm]

/-- The Frobenius homeomorphism `φ` of `Y_(0,∞)` moves `∞`: at `∞`, `|p| ≤ |[p♭]|` (both have
norm `|p|`), while at `φ(∞)`, `|[p♭]| = |[p♭]^p(∞)| = |p|^p < |p|`. -/
theorem frobeniusHomeomorph_infinity_ne :
    Y.frobeniusHomeomorph (infinity p) ≠ infinity p := by
  intro h
  have hF : WittVector.frobenius (WittVector.teichmuller p (pFlat p)) =
      WittVector.teichmuller p (pFlat p) ^ p := by
    rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def,
      map_pow]
  have h1 : (infinity p).1.vle (p : WittVector p (PreTilt (intCp p) p))
      (WittVector.teichmuller p (pFlat p)) := by
    rw [infinity_vle, map_natCast, WittVector.fontaineTheta_teichmuller, SubringClass.coe_natCast,
      norm_untilt_pFlat]
  have h2 : ¬ (Y.frobeniusHomeomorph (infinity p)).1.vle (p : WittVector p (PreTilt (intCp p) p))
      (WittVector.teichmuller p (pFlat p)) := by
    change ¬ (infinity p).1.vle (WittVector.frobenius (p : WittVector p (PreTilt (intCp p) p)))
      (WittVector.frobenius (WittVector.teichmuller p (pFlat p)))
    rw [map_natCast, hF, infinity_vle, map_natCast, map_pow, WittVector.fontaineTheta_teichmuller,
      SubmonoidClass.coe_pow, norm_pow, SubringClass.coe_natCast, norm_untilt_pFlat, not_le]
    exact pow_lt_self_of_lt_one₀ (norm_p_pos p) (norm_p_lt_one p) (Fact.out : p.Prime).one_lt
  rw [h] at h2
  exact h2 h1

/-- The same for `Y.frobenius`, the pullback along the Witt vector Frobenius (no perfectness
used in its definition): `φ(∞) ≠ ∞`. -/
theorem frobenius_infinity_ne : Y.frobenius (infinity p) ≠ infinity p :=
  frobeniusHomeomorph_infinity_ne p

/-- The inverse `φ⁻¹` moves `∞` as well. -/
theorem frobeniusHomeomorph_symm_infinity_ne :
    (Y.frobeniusHomeomorph (ϖ := pFlat p)).symm (infinity p) ≠ infinity p := by
  intro h
  have h' := congrArg (Y.frobeniusHomeomorph (ϖ := pFlat p)) h
  rw [Homeomorph.apply_symm_apply] at h'
  exact frobeniusHomeomorph_infinity_ne p h'.symm

end FrobeniusAtInfinity
