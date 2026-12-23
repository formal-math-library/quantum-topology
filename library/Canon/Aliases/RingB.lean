import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Valuation.ValuationSubring

namespace Aliases.RingB

open Polynomial

/-- The residue field `IsLocalRing.ResidueField R` is `R/℘`: the residue map is onto and its kernel
is the maximal ideal `℘ = IsLocalRing.maximalIdeal R`.
The statement is given in three parts: the residue
map is surjective, its kernel is `℘`, and two elements have the same residue exactly when their
difference lies in `℘`.
Catalogue: nt-def-residue-field. -/
theorem residueField_agreement (R : Type*) [CommRing R] [IsLocalRing R] :
    Function.Surjective (IsLocalRing.residue R : R → IsLocalRing.ResidueField R) ∧
      RingHom.ker (IsLocalRing.residue R) = IsLocalRing.maximalIdeal R ∧
      ∀ x y : R, IsLocalRing.residue R x = IsLocalRing.residue R y ↔
        x - y ∈ IsLocalRing.maximalIdeal R := by
  refine ⟨IsLocalRing.residue_surjective, IsLocalRing.ker_residue, fun x y => ?_⟩
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, IsLocalRing.ker_residue]

/-- The residue field of `ℤ_[p]` (ring of integers of `ℚ_[p]`) has exactly `p` elements.
This is shown by identifying the
residue field with `ZMod p` and counting its elements.
Catalogue: nt-def-residue-field. -/
theorem residueField_value (p : ℕ) [Fact p.Prime] :
    Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p := by
  rw [Nat.card_congr (PadicInt.residueField (p := p)).toEquiv, Nat.card_zmod]

lemma gcd_ne_one_iff_zmod (p : ℕ) [Fact p.Prime] (a : ℤ) :
    Int.gcd a p ≠ 1 ↔ (a : ZMod p) = 0 := by
  have hp : p.Prime := Fact.out
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd, ← hp.coprime_iff_not_dvd.not_left,
    Nat.coprime_comm]
  rfl

lemma isSquare_zmod_iff (p : ℕ) (a : ℤ) :
    IsSquare (a : ZMod p) ↔ ∃ x : ℤ, x ^ 2 ≡ a [ZMOD p] := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨(r.cast : ℤ), ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, ZMod.intCast_cast, ZMod.cast_id', id, hr,
      sq]
  · rintro ⟨x, hx⟩
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow] at hx
    exact ⟨(x : ZMod p), by rw [← hx, sq]⟩

/-- Mathlib's `legendreSym p a` is `0` when `gcd(a,p) ≠ 1`, `+1` when `a` is a quadratic residue
and `−1` when `a` is a quadratic nonresidue mod `p`, for every integer `a`.
The statement is given as three equivalences, one
for each value `0`, `1`, `-1`, with residuosity expressed as solvability of `x ^ 2 ≡ a [ZMOD p]`.
Catalogue: nt-def-legendre-symbol. -/
theorem legendreSym_agreement (p : ℕ) [Fact p.Prime] (a : ℤ) :
    (legendreSym p a = 0 ↔ Int.gcd a p ≠ 1) ∧
      (legendreSym p a = 1 ↔ Int.gcd a p = 1 ∧ ∃ x : ℤ, x ^ 2 ≡ a [ZMOD p]) ∧
      (legendreSym p a = -1 ↔ Int.gcd a p = 1 ∧ ¬∃ x : ℤ, x ^ 2 ≡ a [ZMOD p]) := by
  have hg := gcd_ne_one_iff_zmod p a
  rw [← isSquare_zmod_iff]
  refine ⟨by rw [legendreSym.eq_zero_iff, hg], ?_, ?_⟩
  · by_cases h0 : (a : ZMod p) = 0
    · have : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).2 h0
      simp [this, hg.2 h0]
    · rw [legendreSym.eq_one_iff p h0, ← not_ne_iff (b := 1), hg]
      simp [h0]
  · by_cases h0 : (a : ZMod p) = 0
    · have : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).2 h0
      simp [this, hg.2 h0]
    · rw [legendreSym.eq_neg_one_iff, ← not_ne_iff (b := 1), hg]
      simp [h0]

lemma zmod_five_squares :
    ¬IsSquare ((2 : ℤ) : ZMod 5) ∧ ¬IsSquare ((3 : ℤ) : ZMod 5) ∧ IsSquare ((4 : ℤ) : ZMod 5) ∧
      ((4 : ℤ) : ZMod 5) ≠ 0 ∧ ((5 : ℤ) : ZMod 5) = 0 := by
  simp only [Int.cast_ofNat]
  unfold IsSquare
  decide

/-- Textbook values mod 5: `1, 4` are residues, `2, 3` nonresidues, and `(5/5) = 0`.
Catalogue: nt-def-legendre-symbol. -/
theorem legendreSym_value [Fact (Nat.Prime 5)] :
    legendreSym 5 1 = 1 ∧ legendreSym 5 2 = -1 ∧ legendreSym 5 3 = -1 ∧
      legendreSym 5 4 = 1 ∧ legendreSym 5 5 = 0 := by
  obtain ⟨h2, h3, h4, h40, h5⟩ := zmod_five_squares
  exact ⟨legendreSym.at_one 5, (legendreSym.eq_neg_one_iff 5).2 h2,
    (legendreSym.eq_neg_one_iff 5).2 h3, (legendreSym.eq_one_iff 5 h40).2 h4,
    (legendreSym.eq_zero_iff 5 5).2 h5⟩

/-- `Polynomial R` is the ring of finitely supported coefficient sequences with coefficientwise
sum and convolution product; `Polynomial.C` is the ring embedding `ε₀`, `C c * X ^ j` is `ε_j(c)`,
and every polynomial is `Σ aᵢ Xⁱ`.
Concretely: coefficients have finite
support, polynomials are determined by their coefficients, addition is coefficientwise and
multiplication is the convolution over `Finset.antidiagonal`, together with the description of
the monomials `C c * X ^ j`.
Catalogue: nt-def-polynomial-ring. -/
theorem polynomial_agreement (R : Type*) [CommRing R] :
    (∀ g : R[X], {i | g.coeff i ≠ 0}.Finite) ∧
      (∀ g h : R[X], g = h ↔ ∀ i, g.coeff i = h.coeff i) ∧
      (∀ (g h : R[X]) (i : ℕ), (g + h).coeff i = g.coeff i + h.coeff i ∧
        (g * h).coeff i = ∑ jk ∈ Finset.antidiagonal i, g.coeff jk.1 * h.coeff jk.2) ∧
      (∀ (c : R) (j i : ℕ), (C c * X ^ j : R[X]).coeff i = if i = j then c else 0) ∧
      (∀ c d : R, C (c + d) = C c + C d ∧ C (c * d) = C c * C d) ∧
      Function.Injective (C : R → R[X]) ∧
      ∀ g : R[X], g = ∑ i ∈ Finset.range (g.natDegree + 1), C (g.coeff i) * X ^ i :=
  ⟨fun g => g.support.finite_toSet.subset fun _ hi => mem_support_iff.2 hi,
    fun _ _ => Polynomial.ext_iff, fun g h i => ⟨coeff_add g h i, coeff_mul g h i⟩,
    fun c j i => coeff_C_mul_X_pow c j i, fun _ _ => ⟨C_add, C_mul⟩, C_injective,
    fun g => g.as_sum_range_C_mul_X_pow⟩

/-- Textbook value: over `ℤ/2`, `X²` and `X` are different polynomials although they define the
same function, so `R[X]` is not the ring of polynomial functions.
The statement is checked by comparing the coefficient
of `X ^ 2` and by evaluating both polynomials at every `x : ZMod 2`.
Catalogue: nt-def-polynomial-ring. -/
theorem polynomial_value :
    (X ^ 2 : (ZMod 2)[X]) ≠ X ∧
      ∀ x : ZMod 2, (X ^ 2 : (ZMod 2)[X]).eval x = (X : (ZMod 2)[X]).eval x := by
  refine ⟨fun h => ?_, fun x => ?_⟩
  · have := congrArg (coeff · 2) h
    simp [coeff_X] at this
  · simp [ZMod.pow_card x]

lemma chebyshevC_eval_add_inv_nat {R : Type*} [CommRing R] (x : Rˣ) (n : ℕ) :
    (Polynomial.Chebyshev.C R n).eval ((x : R) + ↑x⁻¹) = (x : R) ^ n + (↑x⁻¹ : R) ^ n := by
  rw [← dickson_one_one_eq_chebyshev_C]
  exact dickson_one_one_eval_add_inv _ _ x.mul_inv n

/-- Mathlib's `Polynomial.Chebyshev.C` is the skein `T_k`: `T₀ = 2`, `T₁ = z`,
`T_{n} = z T_{n-1} − T_{n-2}`, and `T_k(X + X⁻¹) = X^k + X^{-k}` for all `k ∈ ℤ`.
This is stated as the initial values, the
recurrence for all `n : ℤ`, and the evaluation at `x + x⁻¹` for a unit `x`.
Catalogue: qt-def-chebyshev-polynomials-of-the-first-kind-skein-normalisation. -/
theorem chebyshevC_agreement (R : Type*) [CommRing R] :
    Polynomial.Chebyshev.C R 0 = 2 ∧ Polynomial.Chebyshev.C R 1 = X ∧
      (∀ n : ℤ, Polynomial.Chebyshev.C R n =
        X * Polynomial.Chebyshev.C R (n - 1) - Polynomial.Chebyshev.C R (n - 2)) ∧
      ∀ (x : Rˣ) (k : ℤ), (Polynomial.Chebyshev.C R k).eval ((x : R) + ↑x⁻¹) =
        ((x ^ k : Rˣ) : R) + ((x⁻¹ ^ k : Rˣ) : R) := by
  refine ⟨Polynomial.Chebyshev.C_zero R, Polynomial.Chebyshev.C_one R, fun n => ?_, fun x k => ?_⟩
  · have := Polynomial.Chebyshev.C_add_two R (n - 2)
    rwa [show n - 2 + 2 = n by ring, show n - 2 + 1 = n - 1 by ring] at this
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using chebyshevC_eval_add_inv_nat x n
  · rw [Polynomial.Chebyshev.C_neg, zpow_neg, zpow_neg, ← inv_zpow, ← inv_zpow, inv_inv,
      add_comm ((x⁻¹ ^ (n : ℤ) : Rˣ) : R)]
    simpa using chebyshevC_eval_add_inv_nat x n

/-- Textbook value: `T₂ = z² − 2` and `T₃ = z³ − 3z` (the `2cos`-normalisation, not `cos`).
The statement is checked over `ℤ`, with `T₃` obtained
from the recurrence.
Catalogue: qt-def-chebyshev-polynomials-of-the-first-kind-skein-normalisation. -/
theorem chebyshevC_value :
    Polynomial.Chebyshev.C ℤ 2 = X ^ 2 - 2 ∧ Polynomial.Chebyshev.C ℤ 3 = X ^ 3 - 3 * X := by
  refine ⟨Polynomial.Chebyshev.C_two ℤ, ?_⟩
  have := Polynomial.Chebyshev.C_add_two ℤ 1
  rw [show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
    Polynomial.Chebyshev.C_two, Polynomial.Chebyshev.C_one] at this
  rw [this]; ring

/-- `PowerSeries k` over a field `k` is a local ring whose maximal ideal is `(X)`, i.e. the
series with zero constant term; every element of it is a multiple of `X`.
The definition of the formal power series ring is stated here in abridged form.
Catalogue: qt-def-formal-power-series-ring. -/
theorem powerSeries_agreement (k : Type*) [Field k] :
    IsLocalRing (PowerSeries k) ∧
      IsLocalRing.maximalIdeal (PowerSeries k) = Ideal.span {PowerSeries.X} ∧
      ∀ f : PowerSeries k, f ∈ IsLocalRing.maximalIdeal (PowerSeries k) ↔
        ∃ g : PowerSeries k, f = PowerSeries.X * g := by
  refine ⟨inferInstance, PowerSeries.maximalIdeal_eq_span_X, fun f => ?_⟩
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton]
  rfl

/-- Textbook value: `1 − h` is a unit of `ℂ⟦h⟧` (inverse `Σ hⁿ`) while `h` is not.
Both facts follow from the criterion that a power series is a unit iff its constant coefficient
is a unit.
Catalogue: qt-def-formal-power-series-ring. -/
theorem powerSeries_value :
    IsUnit (1 - PowerSeries.X : PowerSeries ℂ) ∧ ¬IsUnit (PowerSeries.X : PowerSeries ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  · rw [PowerSeries.isUnit_iff_constantCoeff]
    simp

/-- On any commutative ring, `Valuation.IsEquiv v w` holds iff there is an isomorphism of ordered
value groups `α : Γ_v ≃*o Γ_w` with `w = α ∘ v` (clause (i)), iff `|a| ≥ |b| ↔ |a|' ≥ |b|'`
for all `a b` (clause (iii)); equivalent valuations have the same support (part of (ii)).
Catalogue: nt-def-equivalence-of-valuations. -/
theorem isEquiv_agreement {R Γ₀ Γ'₀ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀]
    [LinearOrderedCommGroupWithZero Γ'₀] (v : Valuation R Γ₀) (w : Valuation R Γ'₀) :
    (v.IsEquiv w ↔ ∃ α : MonoidWithZeroHom.ValueGroup₀ (.ofClass v) ≃*o
        MonoidWithZeroHom.ValueGroup₀ (.ofClass w), ∀ a : R, α (v.restrict a) = w.restrict a) ∧
      (v.IsEquiv w ↔ ∀ a b : R, v a ≥ v b ↔ w a ≥ w b) ∧
      (v.IsEquiv w → v.supp = w.supp) := by
  refine ⟨⟨fun h => ⟨h.orderMonoidIso, h.orderMonoidIso_spec⟩, fun ⟨α, hα⟩ a b => ?_⟩,
    ⟨fun h a b => h b a, fun h a b => h b a⟩, fun h => ?_⟩
  · rw [← v.restrict_le_iff, ← map_le_map_iff α, hα, hα, w.restrict_le_iff]
  · ext x
    simp [Valuation.mem_supp_iff, h.eq_zero]

/-- Squaring is strictly monotone on `ℤᵐ⁰`. -/
theorem sq_strictMono : StrictMono (powMonoidWithZeroHom two_ne_zero :
    WithZero (Multiplicative ℤ) →*₀ WithZero (Multiplicative ℤ)) :=
  fun _ _ hab => pow_lt_pow_left₀ hab zero_le two_ne_zero

/-- On `ℤ`, the `2`-adic valuation is equivalent to its square (a different valuation, with
`|2|' = |2|²`), while the `3`-adic valuation has the same support `{0}` but is not equivalent.
This illustrates the definition of equivalence of valuations.
Catalogue: nt-def-equivalence-of-valuations. -/
theorem isEquiv_value :
    ((Int.padicValuation 2).map _ sq_strictMono.monotone).IsEquiv (Int.padicValuation 2) ∧
      (Int.padicValuation 2).map _ sq_strictMono.monotone ≠ Int.padicValuation 2 ∧
      (Int.padicValuation 2).supp = (Int.padicValuation 3).supp ∧
      ¬(Int.padicValuation 2).IsEquiv (Int.padicValuation 3) := by
  refine ⟨Valuation.isEquiv_map_self_of_strictMono _ sq_strictMono, fun h => ?_, ?_, fun h => ?_⟩
  · have h2 := congrArg (fun u : Valuation ℤ (WithZero (Multiplicative ℤ)) => u 2) h
    have e : Int.padicValuation 2 2 = WithZero.exp (-1) := by
      exact_mod_cast Int.padicValuation_self 2
    simp only [Valuation.map_apply, powMonoidWithZeroHom_apply, e] at h2
    rw [← WithZero.exp_nsmul, WithZero.exp_injective.eq_iff] at h2
    norm_num at h2
  · ext x
    simp [Valuation.mem_supp_iff]
  · have h12 := (h 1 2).2
    have e3 : Int.padicValuation 3 2 = 1 := Int.padicValuation_eq_one_iff.2 (by norm_num)
    have e2 : Int.padicValuation 2 2 = WithZero.exp (-1) := by
      exact_mod_cast Int.padicValuation_self 2
    simp only [map_one, e3, e2] at h12
    exact absurd (h12 le_rfl) (by
      rw [not_le, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)

/-- `ValuationRing R` is the source's condition (`x` or `x⁻¹` in `R` for all `x` of the fraction
field); `Valuation.valuationSubring v` is `{x | v x ≤ 1}`; `ValuationRing.valuation` takes values
in `K/R×` ordered by `x ≤ y ↔ x = z y`, `z ∈ R`, with valuation ring exactly `R`.
Catalogue: nt-def-valuation-ring. -/
theorem valuationRing_agreement (R K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] :
    (ValuationRing R ↔ ∀ x : K, x ≠ 0 →
        (∃ a : R, algebraMap R K a = x) ∨ ∃ a : R, algebraMap R K a = x⁻¹) ∧
      (∀ {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (x : K),
        x ∈ v.valuationSubring ↔ v x ≤ 1) ∧
      ∀ [ValuationRing R] (x y : K),
        (ValuationRing.valuation R K x ≤ ValuationRing.valuation R K y ↔ ∃ z : R, z • y = x) ∧
        (x ∈ (ValuationRing.valuation R K).integer ↔ ∃ a : R, algebraMap R K a = x) := by
  refine ⟨?_, fun v x => Valuation.mem_valuationSubring_iff v x,
    fun x y => ⟨Iff.rfl, ValuationRing.mem_integer_iff R K x⟩⟩
  rw [ValuationRing.iff_isInteger_or_isInteger R K]
  refine ⟨fun h x _ => h x, fun h x => ?_⟩
  by_cases hx : x = 0
  · exact Or.inl ⟨0, by simp [hx]⟩
  · exact h x hx

/-- Textbook value: `ℤ_[p]` is a valuation ring whose induced valuation ring in `ℚ_[p]` is the
closed unit ball `{x | ‖x‖ ≤ 1}`.
This illustrates the definition of a valuation ring.
Catalogue: nt-def-valuation-ring. -/
theorem valuationRing_value (p : ℕ) [Fact p.Prime] :
    ValuationRing ℤ_[p] ∧
      ∀ x : ℚ_[p], x ∈ (ValuationRing.valuation ℤ_[p] ℚ_[p]).integer ↔ ‖x‖ ≤ 1 := by
  refine ⟨inferInstance, fun x => ?_⟩
  rw [ValuationRing.mem_integer_iff]
  constructor
  · rintro ⟨a, rfl⟩
    rw [PadicInt.algebraMap_apply]
    exact a.norm_le_one
  · intro h
    exact ⟨⟨x, h⟩, (PadicInt.algebraMap_apply (p := p) ⟨x, h⟩).trans rfl⟩

end Aliases.RingB
