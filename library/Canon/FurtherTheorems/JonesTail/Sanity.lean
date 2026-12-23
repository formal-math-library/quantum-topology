/-
Tests for the tail of the coloured Jones polynomials of a link.
-/
import Canon.ColoredJones.Tail.Normalisation.Sanity
import Canon.Lemmas.Diagram.StateTable
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.FurtherTheorems.JonesTail.Evaluation
import Canon.Lemmas.FurtherTheorems.JonesTail.Ratio
import Canon.LinkPoly.ColoredJonesRatio.Sanity
import Canon.FurtherTheorems.JonesTail
import Mathlib.RingTheory.LaurentSeries

/-!
# Tests for the tail of the coloured Jones polynomials

* The relation `P ≐_n Q`: the example of the source, with five coefficients that agree and six that
  do not; for Laurent series it says that the first `n` coefficients agree up to sign.  It is
  symmetric and transitive, does not see signs and powers of `q`, and covers half-integral
  exponents.
* The coloured Jones polynomials as series: the formula of the source, the Jones polynomial for
  `N = 2` and the value `1` for `N = 1`; the unknot, both trefoils, the Hopf link, and the rows
  `N = 2` and `N = 3` of the source's table for the knot `6_2`.  For knots they are Laurent
  polynomials in `q` with integer coefficients, and two diagrams of a knot give the same.  Their
  normal forms are the library's normalisations at the lowest power of `q`, and for Laurent
  polynomials in `A` the relation is the agreement of the library's normalisations in `A⁻¹`.
* The tail is unique up to a sign and a power of `q`, and exists exactly when the series of the
  colours `N` and `N + 1` agree in their first `N` coefficients.  The unknot has the tail `1`, two
  unlinked circles have `1 + q + q ^ 2 + ⋯`, and the tail of the left-handed trefoil begins with
  `1 - q - q ^ 2`.
-/

namespace FurtherTheorems.JonesTail.Tests

open HahnSeries
open scoped Manifold LaurentPolynomial LaurentSeries

/-! ### Powers of `q` -/

/-- The exponents of a power series are natural numbers. -/
theorem exists_natCast_eq {P : PowerSeries ℚ} {x : ℚ} (h : (ofPowerSeries ℚ ℚ P).coeff x ≠ 0) :
    ∃ n : ℕ, (n : ℚ) = x := by
  by_contra hx
  rw [ofPowerSeries_apply] at h
  exact h (embDomain_of_notMem_range fun ⟨n, hn⟩ => hx ⟨n, hn⟩)

/-- The constant term of a power series as a coefficient at the exponent `0`. -/
theorem coeff_ofPowerSeries_zero (P : PowerSeries ℚ) :
    (ofPowerSeries ℚ ℚ P).coeff 0 = PowerSeries.constantCoeff P := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← ofPowerSeries_apply_coeff (Γ := ℚ),
    Nat.cast_zero]

/-! ### Agreement of the first coefficients -/

/-- Property. The power series with positive constant term that a series becomes is unique. -/
theorem isNormalForm_unique {P : HahnSeries ℚ ℚ} {P' P'' : PowerSeries ℚ}
    (h : IsNormalForm P P') (h' : IsNormalForm P P'') : P' = P'' := by
  obtain ⟨h0, ε, s, hP⟩ := h
  obtain ⟨h0', ε', s', hP'⟩ := h'
  have key : ∀ x : ℚ, (ofPowerSeries ℚ ℚ P'').coeff x =
      (((ε' * ε : ℤˣ) : ℤ) : ℚ) * (ofPowerSeries ℚ ℚ P').coeff (x - (s' - s)) := fun x => by
    have hε : ((ε : ℤ) : ℚ) * ((ε : ℤ) : ℚ) = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
    rw [hP', hP, coeff_single_mul, coeff_single_mul, Units.val_mul, Int.cast_mul, mul_assoc,
      ← mul_assoc ((ε : ℤ) : ℚ), hε, one_mul, sub_sub, sub_add_cancel]
  have hη : (((ε' * ε : ℤˣ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Units.ne_zero (ε' * ε)
  rw [← coeff_ofPowerSeries_zero] at h0 h0'
  obtain ⟨n, hn⟩ := exists_natCast_eq (x := 0 - (s' - s)) fun e => by
    rw [key, e, mul_zero] at h0'
    exact lt_irrefl _ h0'
  obtain ⟨m, hm⟩ := exists_natCast_eq (P := P'') (x := s' - s) (by
    rw [key, sub_self]
    exact mul_ne_zero hη h0.ne')
  have hd : s' - s = 0 := by
    have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    linarith
  rw [hd] at key
  simp only [sub_zero] at key
  have h1 : ε' * ε = 1 := by
    rcases Int.units_eq_one_or (ε' * ε) with e | e
    · exact e
    · rw [key, e] at h0'
      norm_num at h0'
      linarith
  refine ofPowerSeries_injective (Γ := ℚ) (HahnSeries.ext (funext fun x => ?_))
  rw [key, h1, Units.val_one, Int.cast_one, one_mul]

/-- A power series with positive constant term is its own normal form. -/
theorem isNormalForm_ofPowerSeries {P : PowerSeries ℚ} (h : 0 < PowerSeries.constantCoeff P) :
    IsNormalForm (ofPowerSeries ℚ ℚ P) P :=
  ⟨h, 1, 0, by simp⟩

/-- Property. The relation may be read on the normal forms. -/
theorem firstCoeffsAgree_iff {n : ℕ} {P Q : HahnSeries ℚ ℚ} {P' Q' : PowerSeries ℚ}
    (hP : IsNormalForm P P') (hQ : IsNormalForm Q Q') :
    FirstCoeffsAgree n P Q ↔ ∀ i < n, PowerSeries.coeff i P' = PowerSeries.coeff i Q' := by
  refine ⟨?_, fun h => ⟨P', Q', hP, hQ, h⟩⟩
  rintro ⟨P'', Q'', hP'', hQ'', h⟩
  rwa [isNormalForm_unique hP hP'', isNormalForm_unique hQ hQ'']

/-- Value. The example of the source: `-q ^ (-4) + 2 q ^ (-3) - 3 + 11 q ≐_5 1 - 2 q + 3 q ^ 4`, and
six coefficients do not agree. -/
theorem firstCoeffsAgree_example :
    let P : HahnSeries ℚ ℚ := single (-4) (-1) + single (-3) 2 - single 0 3 + single 1 11
    let Q : HahnSeries ℚ ℚ := single 0 1 - single 1 2 + single 4 3
    FirstCoeffsAgree 5 P Q ∧ ¬ FirstCoeffsAgree 6 P Q := by
  intro P Q
  have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
  have h3 : (3 : PowerSeries ℚ) = PowerSeries.C 3 := rfl
  have h11 : (11 : PowerSeries ℚ) = PowerSeries.C 11 := rfl
  have hP : IsNormalForm P (1 - 2 * PowerSeries.X + 3 * PowerSeries.X ^ 4 -
      11 * PowerSeries.X ^ 5) := by
    refine ⟨by simp, -1, 4, ?_⟩
    rw [h2, h3, h11]
    simp only [map_sub, map_add, map_mul, map_one, ofPowerSeries_C, ofPowerSeries_X,
      ofPowerSeries_X_pow, P, mul_add, mul_sub, single_mul_single, C_apply, ← single_zero_one]
    norm_num
    abel
  have hQ : IsNormalForm Q (1 - 2 * PowerSeries.X + 3 * PowerSeries.X ^ 4) := by
    refine ⟨by simp, 1, 0, ?_⟩
    rw [h2, h3]
    simp only [map_sub, map_add, map_mul, map_one, ofPowerSeries_C, ofPowerSeries_X,
      ofPowerSeries_X_pow, Q, mul_add, mul_sub, single_mul_single, C_apply, ← single_zero_one]
    norm_num
  rw [firstCoeffsAgree_iff hP hQ, firstCoeffsAgree_iff hP hQ]
  rw [h2, h3, h11]
  constructor
  · intro i hi
    interval_cases i <;> simp [PowerSeries.coeff_X_pow]
  · intro h
    have := h 5 (by norm_num)
    simp [PowerSeries.coeff_X_pow] at this

/-- Property. The relation is symmetric. -/
theorem firstCoeffsAgree_symm {n : ℕ} {P Q : HahnSeries ℚ ℚ} (h : FirstCoeffsAgree n P Q) :
    FirstCoeffsAgree n Q P := by
  obtain ⟨P', Q', hP, hQ, h⟩ := h
  exact ⟨Q', P', hQ, hP, fun i hi => (h i hi).symm⟩

/-- Property. The relation is transitive. -/
theorem firstCoeffsAgree_trans {n : ℕ} {P Q R : HahnSeries ℚ ℚ} (h : FirstCoeffsAgree n P Q)
    (h' : FirstCoeffsAgree n Q R) : FirstCoeffsAgree n P R := by
  obtain ⟨P', Q', hP, hQ, h⟩ := h
  obtain ⟨Q'', R', hQ', hR, h'⟩ := h'
  obtain rfl := isNormalForm_unique hQ hQ'
  exact ⟨P', R', hP, hR, fun i hi => (h i hi).trans (h' i hi)⟩

/-- Property. Agreement of more coefficients is stronger. -/
theorem firstCoeffsAgree_mono {m n : ℕ} (hmn : m ≤ n) {P Q : HahnSeries ℚ ℚ}
    (h : FirstCoeffsAgree n P Q) : FirstCoeffsAgree m P Q := by
  obtain ⟨P', Q', hP, hQ, h⟩ := h
  exact ⟨P', Q', hP, hQ, fun i hi => h i (hi.trans_le hmn)⟩

/-- A sign and a power of `q` do not change the normal form. -/
theorem isNormalForm_single_mul {P : HahnSeries ℚ ℚ} {P' : PowerSeries ℚ} (h : IsNormalForm P P')
    (ε : ℤˣ) (s : ℚ) : IsNormalForm (single s ((ε : ℤ) : ℚ) * P) P' := by
  obtain ⟨h0, η, t, hP⟩ := h
  refine ⟨h0, η * ε, t - s, ?_⟩
  have hε : ((ε : ℤ) : ℚ) * ((ε : ℤ) : ℚ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  rw [hP, ← mul_assoc, single_mul_single, sub_add_cancel, Units.val_mul, Int.cast_mul, mul_assoc,
    hε, mul_one]

/-- A sign does not change the normal form. -/
theorem isNormalForm_neg_one_pow_mul {P : HahnSeries ℚ ℚ} {P' : PowerSeries ℚ}
    (h : IsNormalForm P P') (m : ℕ) : IsNormalForm ((-1) ^ m * P) P' := by
  have e : (-1 : HahnSeries ℚ ℚ) ^ m = single 0 ((((-1) ^ m : ℤˣ) : ℤ) : ℚ) := by
    rw [← C_apply]
    simp
  rw [e]
  exact isNormalForm_single_mul h _ _

/-- Property. A sign and a power of `q` do not matter. -/
theorem firstCoeffsAgree_single_mul {n : ℕ} {P Q : HahnSeries ℚ ℚ} (h : FirstCoeffsAgree n P Q)
    (ε η : ℤˣ) (s t : ℚ) :
    FirstCoeffsAgree n (single s ((ε : ℤ) : ℚ) * P) (single t ((η : ℤ) : ℚ) * Q) := by
  obtain ⟨P', Q', hP, hQ, h⟩ := h
  exact ⟨P', Q', isNormalForm_single_mul hP ε s, isNormalForm_single_mul hQ η t, h⟩

/-- Value. Half-integral exponents: `q ^ (1 / 2) + q ^ (5 / 2)` agrees with `1 + q ^ 2` in all
coefficients. -/
theorem firstCoeffsAgree_half (n : ℕ) :
    FirstCoeffsAgree n (single (1 / 2) 1 + single (5 / 2) 1) (1 + single 2 1) := by
  have hQ := isNormalForm_ofPowerSeries (P := 1 + PowerSeries.X ^ 2) (by simp)
  rw [map_add, map_one, ofPowerSeries_X_pow] at hQ
  have h := isNormalForm_single_mul hQ 1 (1 / 2)
  rw [mul_add, mul_one, single_mul_single, Units.val_one, Int.cast_one, mul_one] at h
  norm_num at h hQ
  norm_num
  exact (firstCoeffsAgree_iff h hQ).2 fun _ _ => rfl

/-- Something that fails it: `1 + q ^ (1 / 2)` is not a power series in `q` after multiplication by
a power of `q`, and does not agree with any series. -/
theorem not_firstCoeffsAgree_one_add (n : ℕ) (Q : HahnSeries ℚ ℚ) :
    ¬ FirstCoeffsAgree n (1 + single (1 / 2) 1) Q := by
  rintro ⟨P', -, ⟨-, ε, s, hP⟩, -, -⟩
  have hε : ((ε : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Units.ne_zero ε
  rw [mul_add, mul_one, single_mul_single, mul_one] at hP
  obtain ⟨a, ha⟩ := exists_natCast_eq (P := P') (x := s) (by
    rw [hP, coeff_add, coeff_single_same, coeff_single_of_ne (by linarith), add_zero]
    exact hε)
  obtain ⟨b, hb⟩ := exists_natCast_eq (P := P') (x := s + 1 / 2) (by
    rw [hP, coeff_add, coeff_single_same, coeff_single_of_ne (by linarith), zero_add]
    exact hε)
  have : ((2 * b : ℕ) : ℚ) = ((2 * a + 1 : ℕ) : ℚ) := by push_cast; linarith
  have := Nat.cast_injective this
  omega

/-- A Laurent series in `q` as a series with rational exponents. -/
noncomputable def ofLaurent : ℚ⸨X⸩ →+* HahnSeries ℚ ℚ :=
  embDomainRingHom (Int.castAddHom ℚ) Int.cast_injective fun _ _ => Int.cast_le

/-- The coefficients of a Laurent series. -/
theorem coeff_ofLaurent (P : ℚ⸨X⸩) (m : ℤ) : (ofLaurent P).coeff m = P.coeff m :=
  embDomain_coeff (f := ⟨⟨((↑) : ℤ → ℚ), Int.cast_injective⟩, Int.cast_le⟩)

/-- Monomials of Laurent series. -/
theorem ofLaurent_single (a : ℤ) (r : ℚ) : ofLaurent (single a r) = single (a : ℚ) r :=
  embDomain_single

/-- Power series are the same, read as Laurent series first. -/
theorem ofLaurent_ofPowerSeries (P : PowerSeries ℚ) :
    ofLaurent (ofPowerSeries ℤ ℚ P) = ofPowerSeries ℚ ℚ P := by
  ext x
  by_cases hx : ∃ m : ℤ, (m : ℚ) = x
  · obtain ⟨m, rfl⟩ := hx
    rw [coeff_ofLaurent]
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [ofPowerSeries_apply_coeff, Int.cast_natCast, ofPowerSeries_apply_coeff]
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h1 := ofPowerSeries_apply_coeff (Γ := ℤ) P 0
        have h2 := ofPowerSeries_apply_coeff (Γ := ℚ) P 0
        simp only [Nat.cast_zero, neg_zero, Int.cast_zero] at h1 h2 ⊢
        rw [h1, h2]
      have h1 : (ofPowerSeries ℤ ℚ P).coeff (-(n : ℤ)) = 0 := by
        rw [ofPowerSeries_apply]
        refine embDomain_of_notMem_range fun ⟨k, hk⟩ => ?_
        change (k : ℤ) = -(n : ℤ) at hk
        omega
      rw [h1]
      by_contra h
      obtain ⟨k, hk⟩ := exists_natCast_eq (Ne.symm h)
      have : ((k : ℤ) : ℚ) = ((-(n : ℤ) : ℤ) : ℚ) := by simpa using hk
      have := Int.cast_injective this
      omega
  · have h1 : (ofLaurent (ofPowerSeries ℤ ℚ P)).coeff x = 0 :=
      embDomain_of_notMem_range (f := ⟨⟨((↑) : ℤ → ℚ), Int.cast_injective⟩, Int.cast_le⟩)
        fun ⟨m, hm⟩ => hx ⟨m, hm⟩
    rw [h1]
    by_contra h
    obtain ⟨k, hk⟩ := exists_natCast_eq (Ne.symm h)
    exact hx ⟨k, by simpa using hk⟩

/-- The sign of the lowest coefficient of a Laurent series. -/
theorem exists_sign {P : ℚ⸨X⸩} (hP : P ≠ 0) : ∃ σ : ℤˣ, 0 < ((σ : ℤ) : ℚ) * P.coeff P.order := by
  rcases lt_or_gt_of_ne (coeff_order_eq_zero.not.2 hP) with h | h
  · exact ⟨-1, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩

/-- The normal form of a Laurent series. -/
theorem isNormalForm_ofLaurent {P : ℚ⸨X⸩} {σ : ℤˣ} (h : 0 < ((σ : ℤ) : ℚ) * P.coeff P.order) :
    IsNormalForm (ofLaurent P) (PowerSeries.C ((σ : ℤ) : ℚ) * P.powerSeriesPart) := by
  refine ⟨?_, σ, -(P.order : ℚ), ?_⟩
  · rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul,
      LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero]
  · rw [← ofLaurent_ofPowerSeries, map_mul, map_mul, LaurentSeries.ofPowerSeries_powerSeriesPart,
      ofPowerSeries_C, C_apply, ofLaurent_single, map_mul, ofLaurent_single, ← mul_assoc,
      single_mul_single, Int.cast_zero, zero_add, mul_one, Int.cast_neg]

/-- Value. For two Laurent series that are not zero, the source's relation: it holds exactly when
the first `n` coefficients, counted from the lowest, agree up to a common sign. -/
theorem firstCoeffsAgree_ofLaurent_iff {P Q : ℚ⸨X⸩} (hP : P ≠ 0) (hQ : Q ≠ 0) (n : ℕ) :
    FirstCoeffsAgree n (ofLaurent P) (ofLaurent Q) ↔
      ∃ ε : ℤˣ, ∀ i : ℕ, i < n → P.coeff (P.order + i) = ((ε : ℤ) : ℚ) * Q.coeff (Q.order + i) := by
  obtain ⟨σ, hσ⟩ := exists_sign hP
  obtain ⟨τ, hτ⟩ := exists_sign hQ
  rw [firstCoeffsAgree_iff (isNormalForm_ofLaurent hσ) (isNormalForm_ofLaurent hτ)]
  simp only [PowerSeries.coeff_C_mul, LaurentSeries.powerSeriesPart_coeff]
  have hu : ∀ ε : ℤˣ, ((ε : ℤ) : ℚ) * ((ε : ℤ) : ℚ) = 1 := fun ε => by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  constructor
  · intro h
    refine ⟨σ * τ, fun i hi => ?_⟩
    rw [Units.val_mul, Int.cast_mul, mul_assoc, ← h i hi, ← mul_assoc, hu, one_mul]
  · rintro ⟨ε, h⟩ i hi
    have h0 := h 0 (by omega)
    rw [Nat.cast_zero, add_zero, add_zero] at h0
    have hε : ((σ : ℤ) : ℚ) * ((ε : ℤ) : ℚ) = ((τ : ℤ) : ℚ) := by
      rw [h0, ← mul_assoc] at hσ
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        rcases Int.units_eq_one_or ε with rfl | rfl <;>
          rcases Int.units_eq_one_or τ with rfl | rfl <;> norm_num at hσ hτ ⊢ <;> linarith
    rw [h i hi, ← mul_assoc, hε]

/-! ### The coloured Jones polynomials as series -/

/-- Rational functions of `A` at `A = q ^ (-1 / 4)`, as a homomorphism of rings. -/
noncomputable def atRoot : RatFunc ℚ →+* HahnSeries ℚ ℚ :=
  atPower (a := -(1 / 4)) (by norm_num)

/-- The homomorphism evaluates a rational function. -/
theorem atRoot_apply (f : RatFunc ℚ) : atRoot f = f.eval C (single (-(1 / 4)) 1) :=
  atPower_apply _ f

/-- Property. The library's coloured Jones polynomial, a rational function of `A`, is the same up to
a sign, which depends on the number of components. -/
theorem coloredJonesSeries_eq (D : Diagram.PD) (o : D.Orientation) {N : ℕ} (hN : 1 ≤ N) :
    coloredJonesSeries D o N = (-1) ^ ((N - 1) * (Fintype.card D.Component + 1)) *
      atRoot (LinkPoly.coloredJonesRatio D o N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [atRoot_apply, coloredJonesSeries_succ, Nat.add_sub_cancel]

/-- For a diagram with one component there is no sign. -/
theorem coloredJonesSeries_eq_of_card_component_eq_one {D : Diagram.PD} (o : D.Orientation)
    (h : Fintype.card D.Component = 1) {N : ℕ} (hN : 1 ≤ N) :
    coloredJonesSeries D o N = atRoot (LinkPoly.coloredJonesRatio D o N) := by
  rw [coloredJonesSeries_eq D o hN, h, one_add_one_eq_two, (even_two.mul_left _).neg_one_pow,
    one_mul]

/-- The value of the substitution at `A`. -/
theorem atRoot_X : atRoot RatFunc.X = single (-(1 / 4)) 1 := by
  rw [atRoot_apply, RatFunc.eval_X]

/-- The value of the substitution at the powers of `A`. -/
theorem atRoot_X_zpow (m : ℤ) : atRoot (RatFunc.X ^ m) = single (-(m : ℚ) / 4) 1 := by
  rw [map_zpow₀, atRoot_X, single_one_zpow, show (m : ℚ) * -(1 / 4) = -(m : ℚ) / 4 by ring]

/-- Property. The lowest exponent of a quotient is the difference of the lowest exponents, so it can
be found without the series. -/
theorem order_atRoot_div {f g : RatFunc ℚ} (hf : f ≠ 0) (hg : g ≠ 0) :
    (atRoot (f / g)).order = (atRoot f).order - (atRoot g).order := by
  have h := order_mul ((map_ne_zero atRoot).2 (div_ne_zero hf hg)) ((map_ne_zero atRoot).2 hg)
  rw [← map_mul, div_mul_cancel₀ _ hg] at h
  linarith

/-- Value. The formula of the source: the value of a diagram `D` with `S_{N-1}`, the closed
`N - 1`-st Jones–Wenzl idempotent, on every component is multiplied by `± A ^ s` for the writhe and
divided by the value `Δ` of the unknot, at `A = q ^ (-1 / 4)`. -/
theorem coloredJonesSeries_mul_multiBracket (D : Diagram.PD) (o : D.Orientation) {N : ℕ}
    (hN : 1 ≤ N) :
    coloredJonesSeries D o N * atRoot (LinkPoly.toRatFunc
        (LinkPoly.multiBracket LinkPoly.roundCircle fun _ =>
          Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((N : ℤ) - 1))) =
      atRoot (LinkPoly.toRatFunc ((-1) ^ ((N - 1) * (D.writhe o).natAbs) *
        LaurentPolynomial.T (-((N : ℤ) ^ 2 - 1) * D.writhe o) *
        LinkPoly.multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((N : ℤ) - 1))) := by
  have h : ∀ m : ℕ, (-1 : HahnSeries ℚ ℚ) ^ m * (-1) ^ m = 1 := fun m => by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [coloredJonesSeries_eq D o hN, mul_assoc, ← map_mul,
    LinkPoly.ColoredJonesRatioSanity.coloredJonesRatio_mul_multiBracket_roundCircle D o N hN,
    mul_assoc ((-1 : ℤ[T;T⁻¹]) ^ ((N - 1) * (Fintype.card D.Component + 1))), map_mul, map_mul,
    ← mul_assoc, map_pow, map_pow, map_neg, map_neg, map_one, map_one, h, one_mul]

/-- The powers of `q` as units. -/
noncomputable def qPow (s : ℚ) : (HahnSeries ℚ ℚ)ˣ where
  val := single s 1
  inv := single (-s) 1
  val_inv := by rw [single_mul_single, add_neg_cancel, mul_one, single_zero_one]
  inv_val := by rw [single_mul_single, neg_add_cancel, mul_one, single_zero_one]

/-- The substitution `A = q ^ (-1 / 4)` in a Laurent polynomial in the power `A ^ m`. -/
theorem atRoot_toRatFunc_eval₂ (P : ℤ[T;T⁻¹]) {u : ℤ[T;T⁻¹]ˣ} {m : ℤ}
    (hu : (u : ℤ[T;T⁻¹]) = LaurentPolynomial.T m) :
    atRoot (LinkPoly.toRatFunc (LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) u P)) =
      LaurentPolynomial.eval₂ (Int.castRingHom (HahnSeries ℚ ℚ)) (qPow (-(m : ℚ) / 4)) P := by
  have h : Units.map (atRoot.comp LinkPoly.toRatFunc).toMonoidHom u = qPow (-(m : ℚ) / 4) :=
    Units.ext (by
      change atRoot (LinkPoly.toRatFunc u) = single _ _
      rw [hu, LinkPoly.toRatFunc_T, atRoot_X_zpow])
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | C_mul_T n a =>
    rw [map_mul (LaurentPolynomial.eval₂ _ _), map_mul (LaurentPolynomial.eval₂ _ _), map_mul,
      map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C,
      LaurentPolynomial.eval₂_T, ← h, ← map_zpow, eq_intCast, eq_intCast, map_intCast, map_intCast]
    rfl

/-- Value. For `N = 2` it is the Jones polynomial of the link, with `q ^ (1 / 2)` for
`t ^ (1 / 2)`. -/
theorem coloredJonesSeries_two (D : Diagram.PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    coloredJonesSeries D o 2 = LaurentPolynomial.eval₂ (Int.castRingHom (HahnSeries ℚ ℚ))
      (qPow (1 / 2)) (LinkPoly.jones D o) := by
  have hu := (LaurentPolynomial.isUnit_T (R := ℤ) (-2)).unit_spec
  have hq : -((-2 : ℤ) : ℚ) / 4 = 1 / 2 := by norm_num
  rw [coloredJonesSeries_eq D o one_le_two,
    LinkPoly.ColoredJonesRatioSanity.coloredJonesRatio_two_eq_jones D o h _ hu, map_mul,
    atRoot_toRatFunc_eval₂ _ hu, hq, map_pow, map_neg, map_one, ← mul_assoc,
    show 2 - 1 = 1 from rfl, one_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Property. For a knot it is a Laurent polynomial in `q` with integer coefficients. -/
theorem exists_coloredJonesSeries_eq_eval₂ {D : Diagram.PD} (o : D.Orientation)
    (h : Fintype.card D.Component = 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ P : ℤ[T;T⁻¹], coloredJonesSeries D o N =
      LaurentPolynomial.eval₂ (Int.castRingHom (HahnSeries ℚ ℚ)) (qPow 1) P := by
  obtain ⟨g, hg, h4⟩ := LinkPoly.ColoredJonesRatioSanity.coloredJonesRatio_eq_toRatFunc_of_knot D
    D.isPlanar (D.card_component ▸ h) o N hN
  refine ⟨∑ k ∈ g.coeff.support, LaurentPolynomial.C (g.coeff k) * LaurentPolynomial.T (-(k / 4)),
    ?_⟩
  rw [coloredJonesSeries_eq_of_card_component_eq_one o h hN, hg]
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single g, Finsupp.sum]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨j, rfl⟩ := h4 k (Finsupp.mem_support_iff.1 hk)
  generalize g.coeff (4 * j) = a
  have hj : ((qPow 1 ^ (-(4 * j / 4)) : (HahnSeries ℚ ℚ)ˣ) : HahnSeries ℚ ℚ) =
      single (-((4 * j : ℤ) : ℚ) / 4) 1 := by
    rw [Units.val_zpow_eq_zpow_val, show ((qPow 1 : (HahnSeries ℚ ℚ)ˣ) : HahnSeries ℚ ℚ) =
      single 1 1 from rfl, single_one_zpow, Int.mul_ediv_cancel_left _ (by norm_num),
      show ((-j : ℤ) : ℚ) * 1 = -((4 * j : ℤ) : ℚ) / 4 by push_cast; ring]
  rw [LaurentPolynomial.single_eq_C_mul_T, map_mul, map_mul, map_mul, LaurentPolynomial.eval₂_C,
    LaurentPolynomial.eval₂_T, LinkPoly.toRatFunc_T, atRoot_X_zpow, hj,
    eq_intCast LaurentPolynomial.C, map_intCast, map_intCast, eq_intCast]

/-- Value. For `N = 1` it is `1`. -/
theorem coloredJonesSeries_one (D : Diagram.PD) (o : D.Orientation) :
    coloredJonesSeries D o 1 = 1 := by
  rw [coloredJonesSeries_eq D o le_rfl, LinkPoly.ColoredJonesRatioSanity.coloredJonesRatio_one,
    map_one, Nat.sub_self, zero_mul, pow_zero, mul_one]

/-- Value. The unknot has the value `1` for every colour. -/
theorem coloredJonesSeries_unknot (o : LinkPoly.roundCircle.Orientation) {N : ℕ} (hN : 1 ≤ N) :
    coloredJonesSeries LinkPoly.roundCircle o N = 1 := by
  rw [coloredJonesSeries_eq_of_card_component_eq_one o (by decide) hN,
    LinkPoly.ColoredJonesRatioSanity.coloredJonesRatio_roundCircle o N hN, map_one]

/-- Value. The Jones polynomial of the right-handed trefoil is `q + q ^ 3 - q ^ 4`, that of the
left-handed one has the inverse powers. -/
theorem coloredJonesSeries_trefoil (o : Diagram.Example.trefoilRight.Orientation)
    (o' : Diagram.Example.trefoilLeft.Orientation) :
    coloredJonesSeries Diagram.Example.trefoilRight o 2 = single 1 1 + single 3 1 - single 4 1 ∧
      coloredJonesSeries Diagram.Example.trefoilLeft o' 2 =
        single (-1) 1 + single (-3) 1 - single (-4) 1 := by
  rw [coloredJonesSeries_eq_of_card_component_eq_one o (by decide) one_le_two,
    coloredJonesSeries_eq_of_card_component_eq_one o' (by decide) one_le_two,
    LinkPoly.ColoredJonesRatioSanity.coloredJonesRatio_trefoilRight,
    LinkPoly.ColoredJonesRatioSanity.coloredJonesRatio_trefoilLeft]
  simp only [map_add, map_sub, atRoot_X_zpow]
  norm_num

/-- Value. The left-handed trefoil, given by the code of its diagram in the plane, has the Jones
polynomial `q ^ (-1) + q ^ (-3) - q ^ (-4)`. -/
theorem coloredJonesSeries_leftTrefoil :
    coloredJonesSeries (Diagram.Example.trefoilCode true)
        (Diagram.Example.trefoilCodeOrientation true) 2 =
      single (-1) 1 + single (-3) 1 - single (-4) 1 :=
  (coloredJonesSeries_trefoil Diagram.Example.trefoilRightOrientation
    (Diagram.Example.trefoilCodeOrientation true)).2

/-- Value. The Jones polynomial of the Hopf link with linking number `1` is
`-q ^ (1 / 2) - q ^ (5 / 2)`. -/
theorem coloredJonesSeries_hopf :
    coloredJonesSeries Diagram.Example.hopf Diagram.Example.hopfOrientation 2 =
      -single (1 / 2) 1 - single (5 / 2) 1 := by
  have hc : Fintype.card Diagram.Example.hopf.Component = 2 := by decide
  rw [coloredJonesSeries_eq _ _ one_le_two, hc,
    LinkPoly.ColoredJonesRatioSanity.coloredJonesRatio_hopf.1]
  simp only [map_add, atRoot_X_zpow]
  norm_num
  ring

/-- A polynomial with integer coefficients as a series is its value at `q`. -/
theorem ofPowerSeries_map (J : Polynomial ℤ) (φ : ℤ →+* HahnSeries ℚ ℚ) :
    ofPowerSeries ℚ ℚ ((J.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) =
      J.eval₂ φ (single 1 1) := by
  have h : (ofPowerSeries ℚ ℚ).comp ((Polynomial.coeToPowerSeries.ringHom (R := ℚ)).comp
      (Polynomial.mapRingHom (Int.castRingHom ℚ))) = Polynomial.eval₂RingHom φ (single 1 1) :=
    Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp)
  exact RingHom.congr_fun h J

/-- Property. The polynomial that the library obtains from a rational function of `A` by dividing it
by its lowest monomial in `q` is the normal form of its series. -/
theorem isNormalForm_of_isLowestNormalisation {f : RatFunc ℚ} {J : Polynomial ℤ}
    (h : LinkPoly.IsLowestNormalisation f J) :
    IsNormalForm (atRoot f) ((J.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) := by
  obtain ⟨h0, ε, m, rfl⟩ := h
  refine ⟨by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Polynomial.coeff_map,
      h0]
    norm_num, ε, (m : ℚ) / 4, ?_⟩
  have hε : ((ε : ℤ) : ℚ) * ((ε : ℤ) : ℚ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  have h1 : atRoot (((ε : ℤ) : RatFunc ℚ)) = single 0 ((ε : ℤ) : ℚ) := by
    rw [map_intCast, ← C_apply, map_intCast]
  have h2 : -((-4 : ℤ) : ℚ) / 4 = 1 := by norm_num
  rw [map_mul, map_mul, atRoot_X_zpow, h1, ← mul_assoc, ← mul_assoc, single_mul_single,
    single_mul_single, hε, add_zero, one_mul, show (m : ℚ) / 4 + -(m : ℚ) / 4 = 0 by ring,
    single_zero_one, one_mul, Polynomial.hom_eval₂, atRoot_X_zpow, h2]
  exact ofPowerSeries_map J _

/-- The coefficients of a Laurent polynomial in `A`, read as a series in `q`. -/
theorem coeff_atRoot_toRatFunc (f : ℤ[T;T⁻¹]) :
    (∀ i : ℤ, (atRoot (LinkPoly.toRatFunc f)).coeff (-(i : ℚ) / 4) = f.coeff i) ∧
      ∀ x, (atRoot (LinkPoly.toRatFunc f)).coeff x ≠ 0 → ∃ i : ℤ, -(i : ℚ) / 4 = x := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    refine ⟨fun i => by simp [hf.1, hg.1], fun x hx => ?_⟩
    by_contra h
    rw [map_add, map_add, coeff_add, not_not.1 fun e => h (hf.2 x e),
      not_not.1 fun e => h (hg.2 x e), add_zero] at hx
    exact hx rfl
  | C_mul_T m a =>
    have e : atRoot (LinkPoly.toRatFunc (LaurentPolynomial.C a * LaurentPolynomial.T m)) =
        single (-(m : ℚ) / 4) (a : ℚ) := by
      rw [map_mul, map_mul, LinkPoly.toRatFunc_T, atRoot_X_zpow, eq_intCast LaurentPolynomial.C,
        map_intCast, map_intCast, ← map_intCast C, C_apply, single_mul_single, zero_add, mul_one]
    rw [e, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    refine ⟨fun i => ?_, fun x hx => ⟨m, ?_⟩⟩
    · rw [Finsupp.single_apply]
      split_ifs with h
      · rw [h, coeff_single_same]
      · rw [coeff_single_of_ne fun e => h ?_, Int.cast_zero]
        have : (m : ℚ) = i := by linarith
        exact_mod_cast this
    · by_contra h
      exact hx (coeff_single_of_ne (Ne.symm h))

/-- Property. **For a knot it is a Laurent polynomial in `q` with integer coefficients**: it has
finitely many terms, and their exponents and coefficients are integers. -/
theorem isLaurent_of_knot {D : Diagram.PD} (h : D.numComponentsB = 1) (o : D.Orientation) {N : ℕ}
    (hN : 1 ≤ N) :
    (coloredJonesSeries D o N).support.Finite ∧
      (∀ x ∈ (coloredJonesSeries D o N).support, ∃ i : ℤ, (i : ℚ) = x) ∧
      ∀ x, ∃ a : ℤ, (coloredJonesSeries D o N).coeff x = a := by
  obtain ⟨f, hf, h4⟩ := LinkPoly.ColoredJonesRatioSanity.coloredJonesRatio_eq_toRatFunc_of_knot D
    D.isPlanar h o N hN
  rw [coloredJonesSeries_eq_of_card_component_eq_one o (D.card_component.trans h) hN, hf]
  obtain ⟨h1, h2⟩ := coeff_atRoot_toRatFunc f
  have key : ∀ x ∈ (atRoot (LinkPoly.toRatFunc f)).support,
      ∃ i ∈ f.coeff.support, -(i : ℚ) / 4 = x := fun x hx => by
      obtain ⟨i, rfl⟩ := h2 x hx
      exact ⟨i, Finsupp.mem_support_iff.2 fun e => hx (by rw [h1, e, Int.cast_zero]), rfl⟩
  refine ⟨(f.coeff.support.finite_toSet.image fun i : ℤ => -(i : ℚ) / 4).subset key, fun x hx => ?_,
    fun x => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := key x hx
    obtain ⟨k, rfl⟩ := h4 i (Finsupp.mem_support_iff.1 hi)
    exact ⟨-k, by push_cast; ring⟩
  · by_cases hx : (atRoot (LinkPoly.toRatFunc f)).coeff x = 0
    · exact ⟨0, by rw [hx, Int.cast_zero]⟩
    · obtain ⟨i, rfl⟩ := h2 x hx
      exact ⟨_, h1 i⟩

/-- The normal form of a Laurent polynomial in `A` with exponents congruent modulo `4`: every fourth
coefficient of the library's normalisation in `A⁻¹`, whose other coefficients are `0`. -/
theorem isNormalForm_topNormalised {f : ℤ[T;T⁻¹]} (h0 : f ≠ 0)
    (h : ∀ i j, f.coeff i ≠ 0 → f.coeff j ≠ 0 → (4 : ℤ) ∣ i - j) :
    IsNormalForm (atRoot (LinkPoly.toRatFunc f)) (PowerSeries.mk fun n =>
      ((PowerSeries.coeff (4 * n) (LinkPoly.topNormalised f) : ℤ) : ℚ)) ∧
      ∀ m, PowerSeries.coeff m (LinkPoly.topNormalised f) ≠ 0 → 4 ∣ m := by
  obtain ⟨M, hM, hM'⟩ := LinkPoly.NormalisationSanity.exists_top h0
  have hc := LinkPoly.NormalisationSanity.coeff_topNormalised hM hM'
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, (ε : ℤ) = Int.sign (f.coeff M) := by
    rcases lt_or_gt_of_ne hM with e | e
    · exact ⟨-1, (Int.sign_eq_neg_one_of_neg e).symm⟩
    · exact ⟨1, (Int.sign_eq_one_of_pos e).symm⟩
  refine ⟨⟨?_, ε, M / 4, HahnSeries.ext (funext fun x => ?_)⟩, fun m hm => ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, mul_zero]
    exact_mod_cast LinkPoly.NormalisationSanity.coeff_zero_topNormalised_pos h0
  · obtain ⟨h1, h2⟩ := coeff_atRoot_toRatFunc f
    rw [coeff_single_mul]
    by_cases hx : ∃ n : ℕ, (n : ℚ) = x
    · obtain ⟨n, rfl⟩ := hx
      have e : (n : ℚ) - M / 4 = -((M - (4 * n : ℕ) : ℤ) : ℚ) / 4 := by
        push_cast
        ring
      rw [ofPowerSeries_apply_coeff, PowerSeries.coeff_mk, hc, e, h1, hε, Int.cast_mul]
    · rw [not_not.1 fun e => hx (exists_natCast_eq e), eq_comm, mul_eq_zero]
      refine Or.inr (not_not.1 fun e => hx ?_)
      obtain ⟨i, hi⟩ := h2 _ e
      rw [← hi, h1, Int.cast_eq_zero] at e
      obtain ⟨k, hk⟩ := h M i hM e
      have hi' : i ≤ M := not_lt.1 fun hl => e (hM' i hl)
      lift k to ℕ using by omega
      refine ⟨k, ?_⟩
      have : (M : ℚ) - i = 4 * k := by exact_mod_cast hk
      linarith
  · rw [hc] at hm
    have := h M (M - m) hM (right_ne_zero_of_mul hm)
    omega

/-- Relation to `LinkPoly.topNormalised`, in the variable `A⁻¹`: two Laurent polynomials in `A`,
each with exponents congruent modulo `4`, agree in their first `n` coefficients in `q = A ^ (-4)`
exactly when their normalisations agree in the first `4 n` coefficients. -/
theorem firstCoeffsAgree_iff_topNormalised {f g : ℤ[T;T⁻¹]} (hf : f ≠ 0) (hg : g ≠ 0)
    (hf4 : ∀ i j, f.coeff i ≠ 0 → f.coeff j ≠ 0 → (4 : ℤ) ∣ i - j)
    (hg4 : ∀ i j, g.coeff i ≠ 0 → g.coeff j ≠ 0 → (4 : ℤ) ∣ i - j) (n : ℕ) :
    FirstCoeffsAgree n (atRoot (LinkPoly.toRatFunc f)) (atRoot (LinkPoly.toRatFunc g)) ↔
      ∀ i < 4 * n, PowerSeries.coeff i (LinkPoly.topNormalised f) =
        PowerSeries.coeff i (LinkPoly.topNormalised g) := by
  obtain ⟨h1, h2⟩ := isNormalForm_topNormalised hf hf4
  obtain ⟨h1', h2'⟩ := isNormalForm_topNormalised hg hg4
  rw [firstCoeffsAgree_iff h1 h1']
  simp only [PowerSeries.coeff_mk, Int.cast_inj]
  refine ⟨fun h i hi => ?_, fun h i hi => h _ (by omega)⟩
  by_cases hd : 4 ∣ i
  · obtain ⟨k, rfl⟩ := hd
    exact h k (by omega)
  · rw [not_not.1 fun e => hd (h2 i e), not_not.1 fun e => hd (h2' i e)]

/-- A diagram of a knot has one component. -/
theorem card_component_eq_one
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {D : Diagram.PD} {o : D.Orientation} (h : D.IsDiagramOf o K) :
    Fintype.card D.Component = 1 :=
  D.card_component.trans h.numComponents_eq

/-- Property. Two diagrams of a knot have the same coloured Jones polynomials. -/
theorem coloredJonesSeries_eq_of_isDiagramOf
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation}
    (h : D.IsDiagramOf o K) (h' : D'.IsDiagramOf o' K) :
    coloredJonesSeries D o = coloredJonesSeries D' o' := funext fun N => by
  rcases N.eq_zero_or_pos with rfl | hN
  · exact (coloredJonesSeries_one D o).trans (coloredJonesSeries_one D' o').symm
  rw [coloredJonesSeries_eq_of_card_component_eq_one o (card_component_eq_one h) hN,
    coloredJonesSeries_eq_of_card_component_eq_one o' (card_component_eq_one h') hN,
    LinkPoly.ColoredJonesRatioSanity.coloredJonesRatio_eq_of_isDiagramOfSphere
      (Knot.Link.IsotopicB.refl _) h.toSphere h'.toSphere N]

/-! ### Tails -/

/-- Property. The tail of a sequence is unique up to a sign and a power of `q`: there is at most one
with a positive constant term. -/
theorem isTailOfSequence_unique {J : ℕ → HahnSeries ℚ ℚ} {T T' : PowerSeries ℚ}
    (h : IsTailOfSequence J T) (h' : IsTailOfSequence J T') (h0 : 0 < PowerSeries.constantCoeff T)
    (h0' : 0 < PowerSeries.constantCoeff T') : T = T' := by
  ext i
  have hi := firstCoeffsAgree_trans (h (i + 1) (by omega))
    (firstCoeffsAgree_symm (h' (i + 1) (by omega)))
  exact (firstCoeffsAgree_iff (isNormalForm_ofPowerSeries h0)
    (isNormalForm_ofPowerSeries h0')).1 hi i (by omega)

/-- Property. The remark of the source: the tail exists exactly when the series of the colours `N`
and `N + 1` agree in their first `N` coefficients, for all `N`. -/
theorem exists_isTailOfSequence_iff (J : ℕ → HahnSeries ℚ ℚ) :
    (∃ T, IsTailOfSequence J T) ↔ ∀ N : ℕ, 1 ≤ N → FirstCoeffsAgree N (J N) (J (N + 1)) := by
  constructor
  · rintro ⟨T, hT⟩ N hN
    exact firstCoeffsAgree_trans (firstCoeffsAgree_symm (hT N hN))
      (firstCoeffsAgree_mono N.le_succ (hT (N + 1) (by omega)))
  · intro h
    have hn : ∀ N : ℕ, ∃ P' : PowerSeries ℚ, IsNormalForm (J (N + 1)) P' := fun N => by
      obtain ⟨P', -, hP, -, -⟩ := h (N + 1) (by omega)
      exact ⟨P', hP⟩
    choose P hP using hn
    have hstep : ∀ N i, i < N + 1 → PowerSeries.coeff i (P N) = PowerSeries.coeff i (P (N + 1)) :=
      fun N i hi => (firstCoeffsAgree_iff (hP N) (hP (N + 1))).1 (h (N + 1) (by omega)) i hi
    have hle : ∀ N m i, i < N + 1 →
        PowerSeries.coeff i (P N) = PowerSeries.coeff i (P (N + m)) := by
      intro N m i hi
      induction m with
      | zero => rfl
      | succ m ih => exact ih.trans (hstep (N + m) i (by omega))
    refine ⟨PowerSeries.mk fun i => PowerSeries.coeff i (P i), fun N hN => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    have hT : ∀ i, i < n + 1 →
        PowerSeries.coeff i (PowerSeries.mk fun i => PowerSeries.coeff i (P i)) =
          PowerSeries.coeff i (P n) := fun i hi => by
      rw [PowerSeries.coeff_mk]
      rcases le_total i n with hin | hni
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hin
        exact hle i m i (by omega)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hni
        exact (hle n m _ hi).symm
    refine ⟨_, _, isNormalForm_ofPowerSeries ?_, hP n, hT⟩
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hT 0 (by omega),
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (hP n).1

/-- Something that fails it: all colours `N ≥ 1` count, so a sequence whose first or second term
alone differs from `1` does not have the tail `1`. -/
theorem not_isTailOfSequence_one :
    ¬ IsTailOfSequence (fun N => if N = 1 then 2 else 1) 1 ∧
      ¬ IsTailOfSequence (fun N => if N = 2 then 1 + single 1 1 else 1) 1 := by
  have h0 : IsNormalForm (ofPowerSeries ℚ ℚ 1) 1 := isNormalForm_ofPowerSeries (by simp)
  constructor <;> intro h
  · have h1 : FirstCoeffsAgree 1 (ofPowerSeries ℚ ℚ 1) 2 := h 1 le_rfl
    have hn := isNormalForm_ofPowerSeries (P := 2) (by rw [map_ofNat]; exact two_pos)
    rw [map_ofNat] at hn
    have := (firstCoeffsAgree_iff h0 hn).1 h1 0 one_pos
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one, map_ofNat] at this
    norm_num at this
  · have h2 : FirstCoeffsAgree 2 (ofPowerSeries ℚ ℚ 1) (1 + single 1 1) := h 2 one_le_two
    have hn := isNormalForm_ofPowerSeries (P := 1 + PowerSeries.X) (by simp)
    rw [map_add, map_one, ofPowerSeries_X] at hn
    have := (firstCoeffsAgree_iff h0 hn).1 h2 1 one_lt_two
    simp [PowerSeries.coeff_one] at this

/-- Value. The colour `1`, where `J_{L,1}(q) = 1`, asks for the lowest coefficient `± 1`. -/
theorem constantCoeff_eq_one {D : Diagram.PD} {o : D.Orientation} {T : PowerSeries ℚ}
    (h : IsTailOfSequence (coloredJonesSeries D o) T) (h0 : 0 < PowerSeries.constantCoeff T) :
    PowerSeries.constantCoeff T = 1 := by
  have h1 := h 1 le_rfl
  rw [coloredJonesSeries_one, ← map_one (ofPowerSeries ℚ ℚ)] at h1
  simpa using (firstCoeffsAgree_iff (isNormalForm_ofPowerSeries h0)
    (isNormalForm_ofPowerSeries (by simp))).1 h1 0 one_pos

/-- The dimension `1` counts: it fixes the constant term, so that the series `2` is not the tail of
a sequence that begins with `1` and goes on with `2`. -/
theorem not_isTailOfSequence_two :
    ¬ IsTailOfSequence (fun N => if N = 1 then 1 else 2) 2 := by
  intro h
  have h1 : FirstCoeffsAgree 1 (ofPowerSeries ℚ ℚ 2) 1 := h 1 le_rfl
  have h2 := isNormalForm_ofPowerSeries (P := 2) (by rw [map_ofNat]; norm_num)
  have hn := isNormalForm_ofPowerSeries (P := 1) (by simp)
  rw [map_one] at hn
  have := (firstCoeffsAgree_iff h2 hn).1 h1 0 one_pos
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_ofNat, map_one] at this
  norm_num at this

/-- Property. The tail of a knot may be read on one diagram. -/
theorem isTail_iff {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {D : Diagram.PD} {o : D.Orientation} (h : D.IsDiagramOf o K) (T : PowerSeries ℚ) :
    IsTail K T ↔ IsTailOfSequence (coloredJonesSeries D o) T :=
  ⟨fun hT => hT D o h, fun hT _ _ h' => coloredJonesSeries_eq_of_isDiagramOf h h' ▸ hT⟩

/-- Value. Every further circle without crossings multiplies the value by
`(-1) ^ (N - 1) * (q ^ ((N - 1) / 2) + q ^ ((N - 3) / 2) + ⋯ + q ^ (-(N - 1) / 2))`. -/
theorem coloredJonesSeries_circles (D : Diagram.PD) (o : D.Orientation) (h : D.numCrossings = 0)
    (k : ℕ) (hk : D.loops = k + 1) {N : ℕ} (hN : 1 ≤ N) :
    coloredJonesSeries D o N =
      ((-1) ^ (N - 1) * ∑ j ∈ Finset.range N, single (-((N : ℚ) - 1) / 2 + j) 1) ^ k := by
  have hc : Fintype.card D.Component = k + 1 := by
    rw [D.card_component_of_numCrossings_eq_zero h, hk]
  have hs : (-1 : HahnSeries ℚ ℚ) ^ ((N - 1) * (k + 1 + 1)) = ((-1) ^ (N - 1)) ^ k := by
    rw [← pow_mul, show (N - 1) * (k + 1 + 1) = (N - 1) * k + (N - 1) * 2 by ring, _root_.pow_add,
      (even_two.mul_left _).neg_one_pow, mul_one]
  rw [coloredJonesSeries_eq D o hN, hc, hs,
    LinkPoly.ColoredJonesRatioSanity.coloredJonesRatio_of_numCrossings_eq_zero D o h k hk N hN,
    map_pow, map_sum, map_sum, mul_pow]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinkPoly.toRatFunc_T, atRoot_X_zpow]
  congr 2
  push_cast
  ring

/-- The series of a crossingless diagram with `k + 1` circles. -/
theorem coloredJonesSeries_of_numCrossings_eq_zero (D : Diagram.PD) (o : D.Orientation)
    (h : D.numCrossings = 0) (k : ℕ) (hk : D.loops = k + 1) {N : ℕ} (hN : 1 ≤ N) :
    IsNormalForm (coloredJonesSeries D o N)
      ((∑ j ∈ Finset.range N, (PowerSeries.X : PowerSeries ℚ) ^ j) ^ k) := by
  rw [coloredJonesSeries_eq D o hN]
  refine isNormalForm_neg_one_pow_mul ⟨?_, 1, k * ((N - 1 : ℚ) / 2), ?_⟩ _
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [Finset.sum_range_succ']
    simp
  · have e : single ((N - 1 : ℚ) / 2) (1 : ℚ) * atRoot (LinkPoly.toRatFunc
        (∑ j ∈ Finset.range N, LaurentPolynomial.T (2 * ((N : ℤ) - 1) - 4 * (j : ℤ)))) =
        ofPowerSeries ℚ ℚ (∑ j ∈ Finset.range N, (PowerSeries.X : PowerSeries ℚ) ^ j) := by
      rw [map_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinkPoly.toRatFunc_T, atRoot_X_zpow, single_mul_single, ofPowerSeries_X_pow, one_mul]
      congr 2
      push_cast
      ring
    rw [LinkPoly.ColoredJonesRatioSanity.coloredJonesRatio_of_numCrossings_eq_zero D o h k hk N hN,
      map_pow, map_pow, ← e, mul_pow, single_one_pow, Units.val_one, Int.cast_one]

/-- The trivial links have diagrams without crossings. -/
theorem exists_isDiagramOf_unlink (k : ℕ) :
    ∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o (Knot.unlink k) ∧
      D.numCrossings = 0 ∧ D.loops = k := by
  obtain ⟨D, hD, hc⟩ := Knot.exists_isDiagramOf_unlink_crossingNumber_eq_zero k
  obtain ⟨P, o, hP, hl⟩ := Diagram.PD.exists_numCrossings_eq_zero k
  exact ⟨P, o, ⟨D, Diagram.PD.presents_of_numCrossings_eq_zero P o D hP hl
    (D.crossingNumber_eq_zero_iff.1 hc), hD⟩, hP, hl⟩

/-- Value. On a diagram of the trivial link with `k + 1` components and no crossings, the tail is
`1 / (1 - q) ^ k`: two unlinked circles have `1 + q + q ^ 2 + ⋯`. -/
theorem isTailOfSequence_of_numCrossings_eq_zero (D : Diagram.PD) (o : D.Orientation)
    (h0 : D.numCrossings = 0) (k : ℕ) (hl : D.loops = k + 1) :
    IsTailOfSequence (coloredJonesSeries D o) ((PowerSeries.mk 1 : PowerSeries ℚ) ^ k) := by
  intro N hN
  have hT : IsNormalForm (ofPowerSeries ℚ ℚ ((PowerSeries.mk 1 : PowerSeries ℚ) ^ k))
      ((PowerSeries.mk 1 : PowerSeries ℚ) ^ k) := isNormalForm_ofPowerSeries (by
    rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp)
  rw [firstCoeffsAgree_iff hT
    (coloredJonesSeries_of_numCrossings_eq_zero D o h0 k hl (by omega))]
  intro i hi
  rw [← sub_eq_zero, ← map_sub]
  refine PowerSeries.X_pow_dvd_iff.1
    ((?_ : PowerSeries.X ^ N ∣ _).trans (sub_dvd_pow_sub_pow _ _ k)) i hi
  rw [PowerSeries.X_pow_dvd_iff]
  intro j hj
  rw [map_sub, PowerSeries.coeff_mk, map_sum]
  simp [PowerSeries.coeff_X_pow, hj]

/-- Value. The tail of the unknot is `1`. -/
theorem isTail_unknot : IsTail (Knot.unlink 1) 1 := by
  obtain ⟨D, o, hD, h0, hl⟩ := exists_isDiagramOf_unlink 1
  rw [isTail_iff hD]
  simpa using isTailOfSequence_of_numCrossings_eq_zero D o h0 0 hl

/-- Something that is not a tail: `1 + q` for the unknot, and `1` for two unlinked circles. -/
theorem not_isTail_unlink :
    ¬ IsTail (Knot.unlink 1) (1 + PowerSeries.X) ∧ ¬ IsTail (Knot.unlink 2) 1 := by
  constructor <;> intro h
  · obtain ⟨D, o, hD, -, -⟩ := exists_isDiagramOf_unlink 1
    have := isTailOfSequence_unique (h D o hD) (isTail_unknot D o hD) (by simp) (by simp)
    simpa [PowerSeries.coeff_one] using congrArg (PowerSeries.coeff 1) this
  · obtain ⟨D, o, hD, h0, hl⟩ := exists_isDiagramOf_unlink 2
    have := isTailOfSequence_unique (h D o hD)
      (isTailOfSequence_of_numCrossings_eq_zero D o h0 1 hl) (by simp) (by
        rw [pow_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
        simp)
    simpa [PowerSeries.coeff_one] using congrArg (PowerSeries.coeff 1) this

/-- Value. The tail of the left-handed trefoil begins with `1 - q - q ^ 2`. -/
theorem coeff_tail_leftTrefoil {T : PowerSeries ℚ} (h0 : 0 < PowerSeries.constantCoeff T)
    (h : IsTail Knot.leftTrefoil T) :
    PowerSeries.coeff 0 T = 1 ∧ PowerSeries.coeff 1 T = -1 ∧ PowerSeries.coeff 2 T = -1 := by
  have h3 := h Diagram.Example.trefoilLeft Diagram.Example.trefoilLeftOrientation
    Diagram.PD.isDiagramOf_trefoilCode_leftTrefoil 3 (by norm_num)
  have e : IsNormalForm
      (coloredJonesSeries Diagram.Example.trefoilLeft Diagram.Example.trefoilLeftOrientation 3)
      (1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.X ^ 4 +
        PowerSeries.X ^ 6 + PowerSeries.X ^ 9) := by
    refine ⟨by simp, 1, 11, ?_⟩
    rw [coloredJonesSeries_eq_of_card_component_eq_one _ (by decide) (by norm_num),
      LinkPoly.ColoredJonesRatioSanity.coloredJonesRatio_trefoilLeft_three]
    simp only [map_add, map_sub, atRoot_X_zpow, mul_add, mul_sub, single_mul_single, map_one,
      ofPowerSeries_X_pow, ofPowerSeries_X, ← single_zero_one]
    norm_num
    abel
  have key := (firstCoeffsAgree_iff (isNormalForm_ofPowerSeries h0) e).1 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [key 0 (by norm_num)]
    simp
  · rw [key 1 (by norm_num)]
    simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one]
  · rw [key 2 (by norm_num)]
    simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one, PowerSeries.coeff_X]

/-- The code of the right-handed trefoil is the mirror image of that of the left-handed one. -/
theorem mirror_trefoilCode :
    (Diagram.Example.trefoilCode true).mirror = Diagram.Example.trefoilRight := by
  have h : (fun d : Fin 3 × ZMod 4 => !(Diagram.PD.overOfOdd (fun _ => true) d)) =
      Diagram.PD.overOfOdd (fun _ => false) := funext (by decide)
  unfold Diagram.PD.mirror Diagram.Example.trefoilRight
  congr 1

/-- Value. The tail of the right-handed trefoil begins with `1 + 0 q`, so the lowest coefficients
count, and not the highest. -/
theorem coeff_tail_rightTrefoil {T : PowerSeries ℚ} (h0 : 0 < PowerSeries.constantCoeff T)
    (h : IsTail Knot.rightTrefoil T) : PowerSeries.coeff 0 T = 1 ∧ PowerSeries.coeff 1 T = 0 := by
  have h2 := h _ _ Diagram.PD.isDiagramOf_trefoilCode_leftTrefoil.mirror 2 one_le_two
  have hJ : ∀ o : (Diagram.Example.trefoilCode true).mirror.Orientation,
      LinkPoly.coloredJonesRatio (Diagram.Example.trefoilCode true).mirror o 2 =
        (RatFunc.X : RatFunc ℚ) ^ (-4 : ℤ) + RatFunc.X ^ (-12 : ℤ) - RatFunc.X ^ (-16 : ℤ) := by
    rw [mirror_trefoilCode]
    exact LinkPoly.ColoredJonesRatioSanity.coloredJonesRatio_trefoilRight
  have e : ∀ o : (Diagram.Example.trefoilCode true).mirror.Orientation,
      IsNormalForm (coloredJonesSeries (Diagram.Example.trefoilCode true).mirror o 2)
        (1 + PowerSeries.X ^ 2 - PowerSeries.X ^ 3) := fun o => by
    refine ⟨by simp, 1, -1, ?_⟩
    rw [coloredJonesSeries_eq_of_card_component_eq_one _ (by decide) one_le_two, hJ]
    simp only [map_add, map_sub, atRoot_X_zpow, mul_add, mul_sub, single_mul_single, map_one,
      ofPowerSeries_X_pow, ← single_zero_one]
    norm_num
  have key := (firstCoeffsAgree_iff (isNormalForm_ofPowerSeries h0) (e _)).1 h2
  constructor
  · rw [key 0 (by norm_num)]
    simp
  · rw [key 1 (by norm_num)]
    simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one]

end FurtherTheorems.JonesTail.Tests
