/-
The AENV conjecture for the unknot and the right-handed trefoil.
-/
import Canon.KnotContact.Proofs.AugmentationTrefoil
import Canon.KnotContact.Proofs.ConjectureProofs.Reduction
import Canon.Lemmas.Homfly.SymmetricColoured.QDeformedUnique

/-!
# The AENV conjecture for two small knots

The statement of `KnotContact.aenv_conjecture` holds for every knot isotopic to the unknot or to the
right-handed trefoil. For all other knots it stays open.

Multiplying the `n`-th coloured invariant by `a ^ (c n) q ^ (d n)` divides the shift by `a ^ c` in
the Q-deformed A-polynomial. The exponent `c` is odd, which makes up for the odd power of the root
`τ` of `Q` in the change of variables.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `ConjectureProofs.AENV.isQDeformedAPolynomial_twist`: the Q-deformed A-polynomial of the twisted
  sequence.
* `ConjectureProofs.AENV.exists_change_of_variables`: the comparison of the zero sets from one
  pair of polynomials.
* `ConjectureProofs.AENV.aenv_conjecture_of_isotopicB`: the two knots.
-/

noncomputable section

open Polynomial KnotContact
open scoped LaurentPolynomial Manifold

namespace ConjectureProofs.AENV

set_option maxSynthPendingDepth 4

/-- Scaling the variable does not raise the degree. -/
theorem natDegree_comp_C_mul_X_le {R : Type*} [CommRing R] (p : R[X]) (v : R) :
    (p.comp (C v * X)).natDegree ≤ p.natDegree :=
  natDegree_comp_le.trans (((Nat.mul_le_mul_left _
    ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans (mul_one _).le))

/-- A recursion of `f` gives one of `u ^ n f n`, the shift being divided by `u`. -/
theorem isRecursion_twist {K : Type*} [Field K] {q : K} {f : ℕ → K} {β : K[X][X]} (u : Kˣ)
    (h : QHolonomic.IsRecursion q f β) :
    QHolonomic.IsRecursion q (fun n => ((u ^ n : Kˣ) : K) * f n)
      (β.comp (C (C ((u⁻¹ : Kˣ) : K)) * X)) := by
  intro n
  have hn := h n
  rw [sum_over_range' _ (by simp) _ (Nat.lt_succ_self _)] at hn
  rw [sum_over_range' _ (by simp) _ (Nat.lt_succ_of_le (natDegree_comp_C_mul_X_le _ _)),
    ← mul_zero ((u ^ n : Kˣ) : K), ← hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu : (u : K)⁻¹ ^ i * (u : K) ^ i = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ u.ne_zero, one_pow]
  simp only [comp_C_mul_X_coeff, eval_mul, eval_pow, eval_C, smul_eq_mul, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val, pow_add, Units.val_mul]
  linear_combination (eval (q ^ n) (β.coeff i) * (u : K) ^ n * f (n + i)) * hu

/-- Scaling the variable by a unit keeps a polynomial primitive. -/
theorem isPrimitive_comp_C_mul_X {R : Type*} [CommRing R] {p : R[X]} (hp : p.IsPrimitive) {v : R}
    (hv : IsUnit v) : (p.comp (C v * X)).IsPrimitive := by
  intro r hr
  refine hp r (C_dvd_iff_dvd_coeff _ _ |>.2 fun i => ?_)
  have := (C_dvd_iff_dvd_coeff _ _).1 hr i
  rw [comp_C_mul_X_coeff] at this
  exact (hv.pow i).dvd_mul_right.1 this

/-- Multiplying the `n`-th invariant by `a ^ (c n) q ^ (d n)` divides the shift by `a ^ c` in the
Q-deformed A-polynomial. -/
theorem isQDeformedAPolynomial_twist {f : ℕ → Homfly.AQField} {A : ℤ[T;T⁻¹][X][X]}
    (hA : Homfly.IsQDeformedAPolynomial f A) (c d : ℤ) :
    Homfly.IsQDeformedAPolynomial
      (fun n => ((Homfly.AQField.a ^ (c * n) * Homfly.AQField.q ^ (d * n) : Homfly.AQFieldˣ) :
        Homfly.AQField) * f n)
      (A.comp (C (C (LaurentPolynomial.T (-c))) * X)) := by
  obtain ⟨γ, hγ, hrec, hmin, rfl⟩ := hA
  set u : Homfly.AQFieldˣ := Homfly.AQField.a ^ c * Homfly.AQField.q ^ d with hu
  have hH : (fun n : ℕ => ((Homfly.AQField.a ^ (c * n) * Homfly.AQField.q ^ (d * n) :
      Homfly.AQFieldˣ) : Homfly.AQField) * f n) =
      fun n => ((u ^ n : Homfly.AQFieldˣ) : Homfly.AQField) * f n := by
    funext n
    rw [hu, mul_pow, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  rw [hH]
  set v : ℤ[T;T⁻¹][T;T⁻¹] := LaurentPolynomial.C (LaurentPolynomial.T (-c)) *
    LaurentPolynomial.T (-d) with hv
  have hvu : IsUnit v :=
    ((LaurentPolynomial.isUnit_T (R := ℤ) (-c)).map LaurentPolynomial.C).mul
      (LaurentPolynomial.isUnit_T (-d))
  have hvι : Homfly.laurentToAQField v = ((u⁻¹ : Homfly.AQFieldˣ) : Homfly.AQField) := by
    rw [hv, Homfly.laurentToAQField, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
      LaurentPolynomial.eval₂_T, ← Units.val_mul, hu, mul_inv, zpow_neg, zpow_neg]
  refine ⟨γ.comp (C (C v) * X), isPrimitive_comp_C_mul_X hγ (hvu.map C), ?_, fun β hβ hrecβ => ?_,
    ?_⟩
  · rw [Polynomial.map_comp, Polynomial.map_mul, map_C, map_X, coe_mapRingHom, map_C, hvι]
    exact isRecursion_twist u hrec
  · have h := isRecursion_twist u⁻¹ hrecβ
    have hf : (fun n => ((u⁻¹ ^ n : Homfly.AQFieldˣ) : Homfly.AQField) *
        (((u ^ n : Homfly.AQFieldˣ) : Homfly.AQField) * f n)) = f := by
      funext n
      rw [← mul_assoc, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one, one_mul]
    rw [hf, inv_inv] at h
    refine (natDegree_comp_C_mul_X_le _ _).trans ((hmin _ (fun h0 => hβ ?_) h).trans
      (natDegree_comp_C_mul_X_le _ _))
    ext1 i
    have := congrArg (fun p => coeff p i) h0
    simp only [comp_C_mul_X_coeff, coeff_zero] at this ⊢
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ (C_ne_zero.2 u.ne_zero))
  · rw [Polynomial.map_comp, Polynomial.map_mul, map_C, map_X, coe_mapRingHom, map_C, hv, map_mul,
      LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
    simp

open Homfly in
/-- If `a⁻¹ q⁻¹ p` and `a ^ c q ^ d p` are rational functions of `a²` and `q²`, then `c` is odd. -/
theorem odd_of_mem_closure {p : AQField} (hp : p ≠ 0) {c d : ℤ}
    (h₁ : ((AQField.a⁻¹ * AQField.q⁻¹ : AQFieldˣ) : AQField) * p ∈ Subfield.closure
      ({(AQField.a : AQField) ^ 2, (AQField.q : AQField) ^ 2} : Set AQField))
    (h₂ : ((AQField.a ^ c * AQField.q ^ d : AQFieldˣ) : AQField) * p ∈ Subfield.closure
      ({(AQField.a : AQField) ^ 2, (AQField.q : AQField) ^ 2} : Set AQField)) : Odd c := by
  let j : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1]
  have hj : Function.Injective j := by
    refine Function.LeftInverse.injective (g := j) fun p => ?_
    show (j.comp j) p = AlgHom.id ℚ _ p
    congr 1
    ext i : 1
    fin_cases i <;> simp [j]
  let σ : AQField →+* AQField :=
    IsFractionRing.map (A := MvPolynomial (Fin 2) ℚ) (B := MvPolynomial (Fin 2) ℚ)
      (j := j.toRingHom) hj
  have hσ : ∀ i, σ (AQField.var i) = algebraMap _ AQField (j (MvPolynomial.X i)) := fun i => by
    simp only [σ, AQField.var, Units.val_mk0, IsFractionRing.map, IsLocalization.map_eq]
    rfl
  have ha : σ AQField.a = -AQField.a := by
    rw [AQField.a, hσ]
    simp [j, AQField.var]
  have hq : σ AQField.q = AQField.q := by
    rw [AQField.q, hσ]
    simp [j, AQField.var]
  have hfix : Subfield.closure ({(AQField.a : AQField) ^ 2, (AQField.q : AQField) ^ 2} :
      Set AQField) ≤ σ.eqLocusField (RingHom.id AQField) := by
    refine Subfield.closure_le.2 ?_
    rintro x (rfl | rfl)
    · show σ _ = _
      rw [map_pow, ha, neg_sq]
      rfl
    · show σ _ = _
      rw [map_pow, hq]
      rfl
  have e₁ : σ _ = _ := hfix h₁
  have e₂ : σ _ = _ := hfix h₂
  simp only [map_mul, Units.val_mul, Units.val_inv_eq_inv_val, map_inv₀, ha, hq, RingHom.id_apply,
    Units.val_zpow_eq_zpow_val, map_zpow₀] at e₁ e₂
  by_contra hc
  rw [(Int.not_odd_iff_even.1 hc).neg_zpow] at e₂
  rw [mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero c AQField.a.ne_zero)
    (zpow_ne_zero d AQField.q.ne_zero)) e₂, inv_neg, neg_mul, neg_mul] at e₁
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero AQField.a.ne_zero) (inv_ne_zero AQField.q.ne_zero)) hp
    (self_eq_neg.1 e₁.symm)

/-- Two parts of one polynomial that involve its variable have the same zeros. -/
theorem evalEval_part_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {p p₁ p₂ : R[X][X]} (hp : p ≠ 0)
    (h₁ : IsPartInvolvingVariable p p₁) (h₂ : IsPartInvolvingVariable p p₂) (φ : R →+* ℂ)
    (x y : ℂ) :
    (p₁.map (mapRingHom φ)).evalEval x y = 0 ↔ (p₂.map (mapRingHom φ)).evalEval x y = 0 := by
  obtain ⟨hp₁, c₁, e₁⟩ := h₁
  obtain ⟨hp₂, c₂, e₂⟩ := h₂
  have hc₁ : c₁ ≠ 0 := by
    rintro rfl
    exact hp (by rw [e₁, C_0, zero_mul])
  obtain ⟨r, hr, rfl⟩ := Homfly.SymColour.exists_unit_of_C_mul_eq hp₂ hp₁ hc₁ (e₁.symm.trans e₂)
  simp [(hr.map φ).ne_zero]

/-- Scaling the outer variable of a polynomial in two variables scales its value there. -/
theorem evalEval_map_comp {R : Type*} [CommRing R] (φ : R →+* ℂ) (p : R[X][X]) (v : R) (x y : ℂ) :
    ((p.comp (C (C v) * X)).map (mapRingHom φ)).evalEval x y =
      (p.map (mapRingHom φ)).evalEval x (φ v * y) := by
  rw [Polynomial.map_comp, evalEval, eval_comp]
  simp [evalEval]

open Homfly in
/-- **The comparison from one pair of polynomials.** Let `A₁`, `B₁` be the parts of the Q-deformed
A-polynomial of `P` and of `B` that involve their variable. If `A₁` at `y = τ ^ k λ ^ m₁₁ μ ^ m₁₂`,
`x = τ ^ (2 f) λ ^ m₂₁ μ ^ m₂₂`, `a = τ ^ ε` has the zeros of `B₁`, with `k` odd, then for odd `c`
the parts for the sequence `a ^ (c n) q ^ (d n) P n` compare as the AENV conjecture asks. -/
theorem exists_change_of_variables {P : ℕ → AQField} {A₀ A₁ : ℤ[T;T⁻¹][X][X]}
    (hA₀ : IsQDeformedAPolynomial P A₀) (hA₀' : A₀ ≠ 0) (hA₁ : IsPartInvolvingVariable A₀ A₁)
    {B B₁ : ℤ[X][X][X]} (hB : B ≠ 0) (hB₁ : IsPartInvolvingVariable B B₁)
    (m : Matrix (Fin 2) (Fin 2) ℤ) (hm : m.det = 1 ∨ m.det = -1) (ε : ℤˣ) {k : ℤ} (hk : Odd k)
    (f : ℤ) (h : ∀ lam μ τ : ℂˣ,
      (A₁.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (τ ^ (ε : ℤ))))).evalEval
          ((τ ^ (2 * f) * lam ^ m 1 0 * μ ^ m 1 1 : ℂˣ) : ℂ)
          ((τ ^ k * lam ^ m 0 0 * μ ^ m 0 1 : ℂˣ) : ℂ) = 0 ↔
        ((B₁.map (mapRingHom (eval₂RingHom (Int.castRingHom ℂ) ((τ : ℂ) ^ 2)))).evalEval
          (μ : ℂ) (lam : ℂ)) = 0)
    {c d : ℤ} (hc : Odd c) {A : ℤ[T;T⁻¹][X][X]}
    (hA : IsQDeformedAPolynomial
      (fun n => ((AQField.a ^ (c * n) * AQField.q ^ (d * n) : AQFieldˣ) : AQField) * P n) A)
    {A' : ℤ[T;T⁻¹][X][X]} (hA' : IsPartInvolvingVariable A A') {B' : ℤ[X][X][X]}
    (hB' : IsPartInvolvingVariable B B') :
    ∃ (m : Matrix (Fin 2) (Fin 2) ℤ) (s₁ s₂ ε : ℤˣ) (e f : ℤ),
      (m.det = 1 ∨ m.det = -1) ∧ ∀ lam μ τ : ℂˣ,
        let atA : ℤ[T;T⁻¹] →+* ℂ :=
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (τ ^ (ε : ℤ))
        let y : ℂ := ((s₁ : ℤ) : ℂ) * ((τ ^ (2 * e) * lam ^ m 0 0 * μ ^ m 0 1 : ℂˣ) : ℂ)
        let x : ℂ := ((s₂ : ℤ) : ℂ) * ((τ ^ (2 * f) * lam ^ m 1 0 * μ ^ m 1 1 : ℂˣ) : ℂ)
        (A'.map (mapRingHom atA)).evalEval x y = 0 ↔
          ((B'.map (mapRingHom (eval₂RingHom (Int.castRingHom ℂ) ((τ : ℂ) ^ 2)))).evalEval
            (μ : ℂ) (lam : ℂ)) = 0 := by
  have := Homfly.SymColour.uniqueFactorizationMonoid_laurentOne
  obtain ⟨e, he⟩ : Even (k + ε * c) := by
    refine hk.add_odd (Odd.mul ?_ hc)
    rcases Int.units_eq_one_or ε with rfl | rfl <;> decide
  refine ⟨m, 1, 1, ε, e, f, hm, fun lam μ τ => ?_⟩
  obtain ⟨r, hr, rfl⟩ := Homfly.SymColour.exists_unit_mul_eq_of_isQDeformedAPolynomial
    (isQDeformedAPolynomial_twist hA₀ c d) hA
  obtain ⟨hp₁, c₁, rfl⟩ := hA₁
  set v : ℤ[T;T⁻¹] := LaurentPolynomial.T (-c) with hv
  have hpart : IsPartInvolvingVariable (C (C r) * (C c₁ * A₁).comp (C (C v) * X))
      (A₁.comp (C (C v) * X)) :=
    ⟨isPrimitive_comp_C_mul_X hp₁ ((LaurentPolynomial.isUnit_T (-c)).map C), C r * c₁, by
      rw [mul_comp, C_comp, C_mul, mul_assoc]⟩
  have hne : C (C r) * (C c₁ * A₁).comp (C (C v) * X) ≠ 0 :=
    mul_ne_zero (C_ne_zero.2 (C_ne_zero.2 hr.ne_zero)) (mt (comp_C_mul_X_eq_zero_iff
      ((LaurentPolynomial.isUnit_T (-c)).map C).mem_nonZeroDivisors).1 hA₀')
  intro atA y x
  rw [evalEval_part_eq_zero_iff hne hA' hpart, evalEval_map_comp,
    evalEval_part_eq_zero_iff hB hB' hB₁, ← h lam μ τ]
  have hy : atA v * y = ((τ ^ k * lam ^ m 0 0 * μ ^ m 0 1 : ℂˣ) : ℂ) := by
    simp only [atA, hv, y, LaurentPolynomial.eval₂_T]
    rw [← zpow_mul, Units.val_one, Int.cast_one, one_mul, ← Units.val_mul, ← mul_assoc,
      ← mul_assoc, ← zpow_add]
    congr 4
    linear_combination -he
  have hx : x = ((τ ^ (2 * f) * lam ^ m 1 0 * μ ^ m 1 1 : ℂˣ) : ℂ) := by
    simp [x]
  rw [hy, hx]

section Data

open Homfly Homfly.SymColour

/-- The invariant of the right-handed trefoil in the vector representation. -/
theorem trefoilSeq_one : trefoilSeq AQField.a AQField.q 1 =
    ((AQField.a : AQField) ^ 2 - 1) * ((AQField.a : AQField) ^ 2 * ((AQField.q : AQField) ^ 4 + 1) -
      (AQField.q : AQField) ^ 2) / ((AQField.a : AQField) ^ 5 * (AQField.q : AQField) *
        ((AQField.q : AQField) ^ 2 - 1)) := by
  have hv := zpow_ne_one_of_independent independent_AQField
  have hS : shiftBrc AQField.a AQField.q (-1) ≠ 0 := shiftBrc_ne_zero independent_AQField (-1)
  have hd : ∀ t : ℕ, (AQField.q : AQField) ^ (2 * t + 2) - 1 ≠ 0 := fun t h =>
    hv ((2 * t + 2 : ℕ) : ℤ) (by omega) (Units.ext (by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_one, sub_eq_zero.1 h]))
  have hfac : ∀ t : ℕ, shiftBrc AQField.a AQField.q ((t : ℤ) - 1) /
      QHolonomic.brc AQField.q ((t : ℤ) + 1) =
        ((AQField.a : AQField) ^ 2 * (AQField.q : AQField) ^ (2 * t) - (AQField.q : AQField) ^ 2) /
          (((AQField.q : AQField) ^ (2 * t + 2) - 1) * AQField.a) := fun t => by
    have h := hd t
    have hq := AQField.q.ne_zero
    have ha := AQField.a.ne_zero
    have hx : (AQField.q : AQField) ^ t ≠ 0 := pow_ne_zero t hq
    have h' : ((AQField.q : AQField) ^ t * AQField.q) ^ 2 - 1 ≠ 0 := by
      rwa [show ((AQField.q : AQField) ^ t * AQField.q) ^ 2 = AQField.q ^ (2 * t + 2) by ring]
    rw [QHolonomic.brc, shiftBrc_eq, neg_sub, Units.val_zpow_eq_zpow_val,
      Units.val_zpow_eq_zpow_val, neg_add_rev, zpow_sub₀ hq, zpow_sub₀ hq, zpow_add₀ hq,
      zpow_add₀ hq, zpow_neg, zpow_neg, zpow_natCast, zpow_one,
      show (AQField.q : AQField) ^ (2 * t + 2) = (AQField.q ^ t * AQField.q) ^ 2 by ring,
      show (AQField.q : AQField) ^ (2 * t) = (AQField.q ^ t) ^ 2 by ring]
    generalize (AQField.q : AQField) ^ t = x at hx h' ⊢
    rw [show x * (AQField.q : AQField) - (AQField.q : AQField)⁻¹ * x⁻¹ =
      ((x * AQField.q) ^ 2 - 1) / (x * AQField.q) by field_simp]
    field_simp
  rw [trefoilSeq, torusMoment, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [torusFactor_eq_prod _ hv, hfac, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero]
  rw [shiftBrc_eq] at hS ⊢
  have h1 := hd 0
  have h2 := hd 1
  have h3 := hd 2
  set q : AQField := (AQField.q : AQField) with hqdef
  set a : AQField := (AQField.a : AQField) with hadef
  have hq : q ≠ 0 := AQField.q.ne_zero
  have ha : a ≠ 0 := AQField.a.ne_zero
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, ← hqdef, ← hadef]
  norm_num [zpow_neg, zpow_ofNat] at h1 h2 h3 hS ⊢
  rw [show a * q⁻¹ - a⁻¹ * q = (a ^ 2 - q ^ 2) / (a * q) by field_simp] at hS ⊢
  have hS' : a ^ 2 - q ^ 2 ≠ 0 := fun h => hS (by rw [h, zero_div])
  field_simp
  ring


/-- A common factor of `X - t` and of a polynomial that does not vanish at `t` is a unit. -/
theorem isUnit_of_dvd_X_sub_C {R : Type*} [CommRing R] [IsDomain R] {r p : R[X]} {t : R}
    (hr : r ∣ X - C t) (hp : r ∣ p) (ht : p.eval t ≠ 0) : IsUnit r := by
  have h : r ∣ C (p.eval t) := by
    have := dvd_sub hp (hr.trans (X_sub_C_dvd_sub_C_eval (a := t) (p := p)))
    rwa [sub_sub_cancel] at this
  have h0 : r.natDegree = 0 := by
    have := natDegree_le_of_dvd h (C_ne_zero.2 ht)
    rwa [natDegree_C, Nat.le_zero] at this
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 h0
  refine isUnit_C.2 (isUnit_of_dvd_one ?_)
  simpa using (C_dvd_iff_dvd_coeff _ _).1 hr 1

/-- The part of the polynomial of the trefoil that involves the shift. -/
def trefoilPart : ℤ[T;T⁻¹][X][X] :=
  C (C (LaurentPolynomial.T 1) * (C (LaurentPolynomial.T 1 ^ 2) * X - 1)) +
    C (1 - C (LaurentPolynomial.T 1 ^ 2) * X +
      C (2 * LaurentPolynomial.T 1 ^ 4 - 2 * LaurentPolynomial.T 1 ^ 2) * X ^ 2 -
        C (LaurentPolynomial.T 1 ^ 4) * X ^ 3 + C (LaurentPolynomial.T 1 ^ 4) * X ^ 4) * X -
      C (C (LaurentPolynomial.T 1 ^ 5) * X ^ 3 * (X - 1)) * X ^ 2

/-- The polynomial of the trefoil is a factor free of the shift times that part. -/
theorem trefoilA_eq :
    trefoilA = C (C (LaurentPolynomial.T 1 ^ 2) * X ^ 2 - 1) * trefoilPart := by
  simp only [trefoilA, trefoilOp, trefoilC₀, trefoilC₁, trefoilC₂, trefoilPart, map_one, map_mul,
    map_pow, map_sub, map_add, map_neg, map_ofNat]
  ring

/-- The coefficients of the part. -/
theorem coeff_trefoilPart :
    trefoilPart.coeff 0 = C (LaurentPolynomial.T 1) * (C (LaurentPolynomial.T 1 ^ 2) * X - 1) ∧
      trefoilPart.coeff 2 = -(C (LaurentPolynomial.T 1 ^ 5) * X ^ 3 * (X - 1)) := by
  constructor
  · simp only [trefoilPart, coeff_sub, coeff_add, mul_coeff_zero, coeff_C_zero, coeff_X_zero,
      coeff_X_pow, mul_zero, add_zero]
    simp
  · rw [trefoilPart, coeff_sub, coeff_add, coeff_C, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow]
    simp

/-- The part of the polynomial of the trefoil is primitive. -/
theorem isPrimitive_trefoilPart : trefoilPart.IsPrimitive := by
  intro r hr
  have hT : IsUnit (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) := LaurentPolynomial.isUnit_T 1
  have hTT : (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) ^ 2 * LaurentPolynomial.T (-2) = 1 := by
    rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    simp
  rw [C_dvd_iff_dvd_coeff] at hr
  have h0 : r ∣ X - C (LaurentPolynomial.T (-2)) := by
    refine ((hT.pow 3).map C).dvd_mul_left.1 ?_
    convert hr 0 using 1
    rw [coeff_trefoilPart.1]
    have := congrArg C hTT
    simp only [map_mul, map_pow, map_one] at this ⊢
    linear_combination -C (LaurentPolynomial.T 1) * this
  refine isUnit_of_dvd_X_sub_C h0 (hr 2) fun h => ?_
  have := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)) h
  rw [coeff_trefoilPart.2] at this
  simp only [eval_neg, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, map_neg, map_mul,
    map_pow, map_sub, map_one, LaurentPolynomial.eval₂_T, map_zero, Units.val_zpow_eq_zpow_val,
    Units.val_mk0] at this
  norm_num at this

/-- Sequences of coloured invariants of isotopic knots agree. -/
theorem eq_of_isotopicB {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsotopicB K') {P P' : ℕ → AQField} (hP : IsSymmetricColouredHomfly K P)
    (hP' : IsSymmetricColouredHomfly K' P') : P = P' := by
  obtain ⟨k, w, e, -, hfc, hcyc, hw⟩ :=
    exists_word_of_framing_eq_zero ⟨K'.toSphere, fun _ => 0⟩ rfl
  have hfc' : Braid.IsFramedClosure w ⟨K.toSphere, fun _ => 0⟩ e := by
    obtain ⟨f, L₀, hf, hiso, he, hfr⟩ := hfc
    exact ⟨f, L₀, hf, hK.toSphere.trans hiso, he, hfr⟩
  funext r
  obtain ⟨L, hL, hsl, hy⟩ := hP r
  obtain ⟨L', hL', hsl', hy'⟩ := hP' r
  rw [isSatelliteValue_eq_colouredSum hL (hsl 0 L rfl rfl) hfc' hcyc hw hy,
    isSatelliteValue_eq_colouredSum hL' (hsl' 0 L' rfl rfl) hfc hcyc hw hy']

/-- The polynomial of the unknot is primitive. -/
theorem isPrimitive_unknotAPoly : unknotAPoly.IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h1 : unknotAPoly.coeff 1 = X - C 1 := by
    rw [unknotAPoly, coeff_sub, coeff_C, coeff_C_mul, coeff_X]
    simp
  have h0 : unknotAPoly.coeff 0 =
      -(C (LaurentPolynomial.T 1) * X - C (LaurentPolynomial.T (-1))) := by
    rw [unknotAPoly, coeff_sub, coeff_C, coeff_C_mul, coeff_X]
    simp
  refine isUnit_of_dvd_X_sub_C (h1 ▸ hr 1) (hr 0) fun h => ?_
  have := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)) h
  rw [h0] at this
  simp only [eval_neg, eval_mul, eval_C, eval_X, eval_sub, map_neg, map_mul, map_sub, map_one,
    LaurentPolynomial.eval₂_T, map_zero, Units.val_zpow_eq_zpow_val, Units.val_mk0] at this
  norm_num at this

/-- The augmentation polynomial of the unknot in the variables `λ`, `μ`, `Q`. -/
def unknotAug : ℤ[X][X][X] := 1 - X - C X + X * C X * C (C X)

/-- The augmentation polynomial of the right-handed trefoil in the variables `λ`, `μ`, `Q`. -/
def trefoilAug : ℤ[X][X][X] :=
  C ((1 - C X * X) * X ^ 3 * C X ^ 2) * X ^ 2 +
    C (C X * (1 - X + 2 * X ^ 2 * (1 - C X) - C X * X ^ 3 + C X ^ 2 * X ^ 4)) * X - C (1 - X)

/-- The polynomial of the unknot is primitive in `λ`. -/
theorem isPrimitive_unknotAug : unknotAug.IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h0 : unknotAug.coeff 0 = -(X - C 1) := by
    simp [unknotAug]
  have h1 : unknotAug.coeff 1 = X * C X - 1 := by
    rw [unknotAug, mul_assoc, ← C_mul, coeff_add, coeff_sub, coeff_sub, coeff_mul_C, coeff_C,
      coeff_one, coeff_X]
    simp
    ring
  refine isUnit_of_dvd_X_sub_C (dvd_neg.1 (h0 ▸ hr 0)) (hr 1) ?_
  rw [h1]
  simpa using sub_ne_zero.2 (X_ne_C (1 : ℤ))

/-- The polynomial of the trefoil is primitive in `λ`. -/
theorem isPrimitive_trefoilAug : trefoilAug.IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h0 : trefoilAug.coeff 0 = X - C 1 := by
    simp [trefoilAug]
  have h2 : trefoilAug.coeff 2 = (1 - C X * X) * X ^ 3 * C X ^ 2 := by
    rw [trefoilAug, coeff_sub, coeff_add, coeff_C, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow]
    simp
  refine isUnit_of_dvd_X_sub_C (h0 ▸ hr 0) (hr 2) ?_
  rw [h2]
  simpa using sub_ne_zero.2 (X_ne_C (1 : ℤ)).symm

end Data

/-- A polynomial equal up to sign to a primitive one has it as its part. -/
theorem isPartInvolvingVariable_of_eq_or_eq_neg {R : Type*} [CommRing R] {p p₁ : R[X]}
    (hp₁ : p₁.IsPrimitive) (h : p = p₁ ∨ p = -p₁) : IsPartInvolvingVariable p p₁ := by
  refine ⟨hp₁, ?_⟩
  rcases h with rfl | rfl
  · exact ⟨1, by rw [C_1, one_mul]⟩
  · exact ⟨-1, by rw [C_neg, C_1, neg_one_mul]⟩

open Homfly Homfly.SymColour in
/-- **The AENV conjecture for the unknot and the right-handed trefoil.** The statement of
`KnotContact.aenv_conjecture` holds for a knot isotopic to one of them. At `a = τ` the polynomials
of the unknot have the same zeros for `y = τ ^ (c - 1) λ⁻¹`, `x = μ`; those of the trefoil at
`a = τ⁻¹` for `y = τ ^ (1 - c) λ`, `x = τ² μ`. -/
theorem aenv_conjecture_of_isotopicB (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsotopicB Knot.unknot ∨ K.IsotopicB Knot.rightTrefoil) :
    (∃! P, Homfly.IsSymmetricColouredHomfly K P) ∧
      ∀ P, Homfly.IsSymmetricColouredHomfly K P →
      let H : ℤ → ℤ → ℕ → Homfly.AQField := fun c d n =>
        ((Homfly.AQField.a ^ (c * n) * Homfly.AQField.q ^ (d * n) : Homfly.AQFieldˣ) :
          Homfly.AQField) * P n
      let Integral : ℤ → ℤ → Prop := fun c d => ∀ n, H c d n ∈ Subfield.closure
        ({(Homfly.AQField.a : Homfly.AQField) ^ 2, (Homfly.AQField.q : Homfly.AQField) ^ 2} :
          Set Homfly.AQField)
      (∃ c d, Integral c d) ∧
      ∀ c d, Integral c d → (∃ A, Homfly.IsQDeformedAPolynomial (H c d) A) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
        MvPolynomial.vanishingIdeal ℂ (augmentationSet n w) ≠ ⊥ →
        (MvPolynomial.purePart ℂ 3 (augmentationSet n w)).Nonempty →
        (∃ Aug, IsAugmentationPolynomial n w Aug) ∧
        ∀ Aug, IsAugmentationPolynomial n w Aug →
        ∀ A, Homfly.IsQDeformedAPolynomial (H c d) A →
        ∀ A' : ℤ[T;T⁻¹][X][X], IsPartInvolvingVariable A A' →
        ∀ B' : ℤ[X][X][X],
          IsPartInvolvingVariable (MvPolynomial.aeval ![(X : ℤ[X][X][X]), C X, 1, C (C X)] Aug) B' →
          ∃ (m : Matrix (Fin 2) (Fin 2) ℤ) (s₁ s₂ ε : ℤˣ) (e f : ℤ),
            (m.det = 1 ∨ m.det = -1) ∧ ∀ lam μ τ : ℂˣ,
              let atA : ℤ[T;T⁻¹] →+* ℂ :=
                LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (τ ^ (ε : ℤ))
              let y : ℂ := ((s₁ : ℤ) : ℂ) * ((τ ^ (2 * e) * lam ^ m 0 0 * μ ^ m 0 1 : ℂˣ) : ℂ)
              let x : ℂ := ((s₂ : ℤ) : ℂ) * ((τ ^ (2 * f) * lam ^ m 1 0 * μ ^ m 1 1 : ℂˣ) : ℂ)
              (A'.map (mapRingHom atA)).evalEval x y = 0 ↔
                ((B'.map (mapRingHom (eval₂RingHom (Int.castRingHom ℂ) ((τ : ℂ) ^ 2)))).evalEval
                  (μ : ℂ) (lam : ℂ)) = 0 := by
  refine aenv_conjecture_of_zeroLocus K fun P hP => ?_
  intro H Integral c d hcd n w hw _ _ Aug hAug A hA A' hA' B' hB'
  have h1 := hcd 1
  simp only [H, Nat.cast_one, mul_one] at h1
  have ha2 : (AQField.a : AQField) ^ 2 ∈ Subfield.closure
      ({(AQField.a : AQField) ^ 2, (AQField.q : AQField) ^ 2} : Set AQField) :=
    Subfield.subset_closure (Or.inl rfl)
  have hq2 : (AQField.q : AQField) ^ 2 ∈ Subfield.closure
      ({(AQField.a : AQField) ^ 2, (AQField.q : AQField) ^ 2} : Set AQField) :=
    Subfield.subset_closure (Or.inr rfl)
  have hclos : ∀ {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}, K.IsotopicB K' →
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K' := fun h => by
    obtain ⟨w', L, h₁, h₂, h₃⟩ := hw
    exact ⟨w', L, h₁, h₂, h₃.trans h⟩
  rcases hK with hK | hK
  · obtain rfl := eq_of_isotopicB hK hP isSymmetricColouredHomfly_unknot
    have hone : Braid.IsClosure (Braid.BraidGroup.mk 1 (FreeGroup.mk [])) Knot.unknot := by
      rw [← FreeGroup.one_eq_mk, map_one]
      exact Braid.ClosedBraid.isClosure_one_unknot
    have hP' := eq_unknotPoly_or_eq_neg
      ((isAugmentationPolynomial_iff_of_isClosure (hclos hK) hone _).1 hAug)
    have hB : MvPolynomial.aeval ![(X : ℤ[X][X][X]), C X, 1, C (C X)] Aug = unknotAug ∨
        MvPolynomial.aeval ![(X : ℤ[X][X][X]), C X, 1, C (C X)] Aug = -unknotAug := by
      refine hP'.imp (fun h => ?_) fun h => ?_ <;> rw [h] <;> simp [unknotPoly, unknotAug]
    have hc : Odd c := by
      refine odd_of_mem_closure (symmetricUnknotValue_ne_zero 1) ?_ h1
      have e : ((AQField.a⁻¹ * AQField.q⁻¹ : AQFieldˣ) : AQField) * symmetricUnknotValue 1 =
          ((AQField.a : AQField) ^ 2 - 1) /
            ((AQField.a : AQField) ^ 2 * ((AQField.q : AQField) ^ 2 - 1)) := by
        rw [symmetricUnknotValue, Finset.prod_range_one]
        have ha := AQField.a.ne_zero
        have hq := AQField.q.ne_zero
        simp only [pow_zero, mul_one, zero_add, pow_one, Units.val_mul, Units.val_inv_eq_inv_val]
        rw [show (AQField.a : AQField) - (AQField.a : AQField)⁻¹ =
              (AQField.a ^ 2 - 1) / AQField.a by field_simp,
          show (AQField.q : AQField) - (AQField.q : AQField)⁻¹ =
              (AQField.q ^ 2 - 1) / AQField.q by field_simp]
        field_simp
      rw [e]
      exact div_mem (sub_mem ha2 (one_mem _)) (mul_mem ha2 (sub_mem hq2 (one_mem _)))
    refine exists_change_of_variables isQDeformedAPolynomial_unknot
      isPrimitive_unknotAPoly.ne_zero ⟨isPrimitive_unknotAPoly, 1, by rw [C_1, one_mul]⟩ ?_
      (isPartInvolvingVariable_of_eq_or_eq_neg isPrimitive_unknotAug hB) !![-1, 0; 0, 1]
      (Or.inr (by simp)) 1 (k := -1) (by decide) 0 (fun lam μ τ => ?_) hc hA hA' hB'
    · rcases hB with h | h <;> rw [h]
      · exact isPrimitive_unknotAug.ne_zero
      · exact neg_ne_zero.2 isPrimitive_unknotAug.ne_zero
    · have key : ((μ : ℂ) - 1) * ((τ : ℂ)⁻¹ * (lam : ℂ)⁻¹) - (τ * μ - (τ : ℂ)⁻¹) =
          -((τ : ℂ) * lam)⁻¹ * (1 - lam - μ + lam * μ * (τ : ℂ) ^ 2) := by
        field_simp
        ring
      simp [unknotAPoly, unknotAug, evalEval, key]
  · obtain ⟨P', hP', -⟩ := existsUnique_isSymmetricColouredHomfly_rightTrefoil
    obtain rfl := (eq_of_isotopicB hK hP hP').trans (eq_trefoilSeq hP')
    have h3 : Braid.IsClosure (Braid.BraidGroup.mk 2 (FreeGroup.mk trefoilWord))
        Knot.rightTrefoil := by
      rw [mk_trefoilWord]
      exact Braid.ClosedBraid.isClosure_rightTrefoil
    have hP' := eq_trefoilPoly_or_eq_neg
      ((isAugmentationPolynomial_iff_of_isClosure (hclos hK) h3 _).1 hAug)
    have hB : MvPolynomial.aeval ![(X : ℤ[X][X][X]), C X, 1, C (C X)] Aug = trefoilAug ∨
        MvPolynomial.aeval ![(X : ℤ[X][X][X]), C X, 1, C (C X)] Aug = -trefoilAug := by
      refine hP'.imp (fun h => ?_) fun h => ?_ <;> rw [h] <;>
        simp [trefoilPoly, trefoilAug, map_ofNat]
    have hc : Odd c := by
      refine odd_of_mem_closure (p := trefoilSeq AQField.a AQField.q 1) ?_ ?_ h1
      · have key : ∀ p : MvPolynomial (Fin 2) ℚ, MvPolynomial.eval ![2, 3] p ≠ 0 →
            algebraMap (MvPolynomial (Fin 2) ℚ) AQField p ≠ 0 := fun p hp h => hp (by
          rw [(map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 h, map_zero])
        have hN := key ((MvPolynomial.X 0 ^ 2 - 1) * (MvPolynomial.X 0 ^ 2 *
          (MvPolynomial.X 1 ^ 4 + 1) - MvPolynomial.X 1 ^ 2)) (by simp; norm_num)
        have hD := key (MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 * (MvPolynomial.X 1 ^ 2 - 1))
          (by simp; norm_num)
        rw [trefoilSeq_one]
        simp only [map_mul, map_sub, map_add, map_pow, map_one] at hN hD
        exact div_ne_zero hN hD
      · have e : ((AQField.a⁻¹ * AQField.q⁻¹ : AQFieldˣ) : AQField) *
            trefoilSeq AQField.a AQField.q 1 = ((AQField.a : AQField) ^ 2 - 1) *
              ((AQField.a : AQField) ^ 2 * (((AQField.q : AQField) ^ 2) ^ 2 + 1) -
                (AQField.q : AQField) ^ 2) / (((AQField.a : AQField) ^ 2) ^ 3 *
                  (AQField.q : AQField) ^ 2 * ((AQField.q : AQField) ^ 2 - 1)) := by
          have ha := AQField.a.ne_zero
          have hq := AQField.q.ne_zero
          rw [trefoilSeq_one, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
          field_simp
        rw [e]
        exact div_mem (mul_mem (sub_mem ha2 (one_mem _))
          (sub_mem (mul_mem ha2 (add_mem (pow_mem hq2 2) (one_mem _))) hq2))
            (mul_mem (mul_mem (pow_mem ha2 3) hq2) (sub_mem hq2 (one_mem _)))
    refine exists_change_of_variables isQDeformedAPolynomial_trefoilSeq
      ?_ ⟨isPrimitive_trefoilPart, _, trefoilA_eq⟩ ?_
      (isPartInvolvingVariable_of_eq_or_eq_neg isPrimitive_trefoilAug hB) 1
      (Or.inl (by simp)) (-1) (k := 1) (by decide) 1 (fun lam μ τ => ?_) hc hA hA' hB'
    · rw [trefoilA_eq]
      exact mul_ne_zero (C_ne_zero.2 fun h => by simpa using congrArg (eval 0) h)
        isPrimitive_trefoilPart.ne_zero
    · rcases hB with h | h <;> rw [h]
      · exact isPrimitive_trefoilAug.ne_zero
      · exact neg_ne_zero.2 isPrimitive_trefoilAug.ne_zero
    · have key : (τ : ℂ)⁻¹ * ((μ : ℂ) - 1) + (1 - μ + (2 * ((τ : ℂ) ^ 4)⁻¹ -
            2 * ((τ : ℂ) ^ 2)⁻¹) * ((τ : ℂ) ^ 2 * μ) ^ 2 - ((τ : ℂ) ^ 4)⁻¹ *
              ((τ : ℂ) ^ 2 * μ) ^ 3 + ((τ : ℂ) ^ 4)⁻¹ * ((τ : ℂ) ^ 2 * μ) ^ 4) *
                ((τ : ℂ) * lam) - ((τ : ℂ) ^ 5)⁻¹ * ((τ : ℂ) ^ 2 * μ) ^ 3 *
                  ((τ : ℂ) ^ 2 * μ - 1) * ((τ : ℂ) * lam) ^ 2 =
          (τ : ℂ)⁻¹ * ((1 - (τ : ℂ) ^ 2 * μ) * (μ : ℂ) ^ 3 * ((τ : ℂ) ^ 2) ^ 2 * (lam : ℂ) ^ 2 +
            (τ : ℂ) ^ 2 * (1 - μ + 2 * (μ : ℂ) ^ 2 * (1 - (τ : ℂ) ^ 2) -
              (τ : ℂ) ^ 2 * (μ : ℂ) ^ 3 + ((τ : ℂ) ^ 2) ^ 2 * (μ : ℂ) ^ 4) * lam - (1 - μ)) := by
        field_simp
        ring
      simp [trefoilPart, trefoilAug, evalEval, map_ofNat, key]

end ConjectureProofs.AENV

end
