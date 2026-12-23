/-
Tests for the invariants that are rational functions of `q^(1/2)` and `λ^(1/2)`.
-/
import Canon.Homfly.TorusKnotExpansion.Sanity
import Canon.Homfly.TorusKnotFraction
import Canon.Lemmas.Homfly.TorusKnot.Rationality
import Canon.Lemmas.Homfly.TorusKnot.RegularAtRank

/-!
# Tests for `ℚ(q^(1/2), λ^(1/2))`

* `q` is `exp (g / 2)`, `a` is `l`, and the quantum dimension of a cell is
  `(a - a⁻¹) / (q - q⁻¹)`, regular at every rank;
* the element of a family is unique, and so is the family of an element; families add and multiply;
* the trefoil is an element, whose value at rank `2` is its Jones polynomial;
* a family that is zero except at one `l`, and fractions with a pole in `a`, fail;
* `1 / (a - q ^ M)` is regular at every rank but `M`, and for `M > 0` it gives a family;
* the regular elements contain the polynomials and are closed under sums and products, their
  value does not depend on the fraction, and that of the box is `[N]`.
-/

namespace Homfly.TorusKnot.FractionSanity

open MvPolynomial

/-- The polynomial `p` of `a` and `q` in the order of the lemmas, `q` before `a`. -/
theorem aeval_fieldPoint (l : ℂˣ) (p : MvPolynomial (Fin 2) ℚ) :
    aeval (fieldPoint l) p = aeval (halfPair l) (rename ![(1 : Fin 2), 0] p) := by
  rw [aeval_rename]
  congr 1
  refine algHom_ext fun i => ?_
  fin_cases i <;> simp [fieldPoint, halfPair]

/-- Values at all the points separate polynomials. -/
theorem eq_zero_of_aeval_fieldPoint {p : MvPolynomial (Fin 2) ℚ}
    (h : ∀ l : ℂˣ, aeval (fieldPoint l) p = 0) : p = 0 := by
  refine rename_injective ![(1 : Fin 2), 0] (fun i j => ?_)
    ((eq_zero_of_aeval_halfPair_eq_zero fun l => ?_).trans (map_zero _).symm)
  · fin_cases i <;> fin_cases j <;> simp
  · rw [← aeval_fieldPoint, h]

/-- A family has at most one element of the field. -/
theorem isExpansionFamily_unique {f f' : AQField} {W : ℂˣ → LaurentSeries ℂ}
    (h : IsExpansionFamily f W) (h' : IsExpansionFamily f' W) : f = f' := by
  obtain ⟨num, den, hf, hW⟩ := h
  obtain ⟨num', den', hf', hW'⟩ := h'
  have hne : ∀ p : MvPolynomial (Fin 2) ℚ, aeval (fieldPoint 1) p ≠ 0 →
      algebraMap _ AQField p ≠ 0 := fun p hp h0 =>
    hp (by rw [(map_eq_zero_iff _ (IsFractionRing.injective _ AQField)).1 h0, map_zero])
  have hkey : num * den' - num' * den = 0 := eq_zero_of_aeval_fieldPoint fun l => by
    rw [map_sub, map_mul, map_mul, ← (hW l).2, ← (hW' l).2]
    ring
  have hk := congrArg (algebraMap (MvPolynomial (Fin 2) ℚ) AQField) hkey
  rw [map_sub, map_mul, map_mul, map_zero, ← hf, ← hf'] at hk
  have h2 : (f - f') * (algebraMap _ AQField den * algebraMap _ AQField den') = 0 := by
    rw [← hk]; ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right
    (mul_ne_zero (hne _ (hW 1).1) (hne _ (hW' 1).1)))

/-- The variable `q` is `exp (g / 2)` and `a` is `l`. -/
theorem isExpansionFamily_var :
    IsExpansionFamily (AQField.q : AQField) (fun _ => qPow (1 / 2)) ∧
      IsExpansionFamily (AQField.a : AQField) (fun l => HahnSeries.C (l : ℂ)) :=
  ⟨⟨X 1, 1, by simp [AQField.q, AQField.var], fun l => by simp [fieldPoint]⟩,
    ⟨X 0, 1, by simp [AQField.a, AQField.var], fun l => by simp [fieldPoint]⟩⟩

/-- The element `(a - a⁻¹) / (q - q⁻¹)`. -/
noncomputable def boxElement : AQField :=
  ((AQField.a : AQField) - (AQField.a⁻¹ : AQFieldˣ)) /
    ((AQField.q : AQField) - (AQField.q⁻¹ : AQFieldˣ))

/-- Its numerator and denominator: `(a² - 1) q` and `a (q² - 1)`. -/
theorem boxElement_mul :
    boxElement * algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 0 * (X 1 ^ 2 - 1)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) AQField ((X 0 ^ 2 - 1) * X 1) := by
  have ha : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 0) ≠ 0 := AQField.a.ne_zero
  have hq : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 1) ≠ 0 := AQField.q.ne_zero
  have h1 : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 1 ^ 2 - 1) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective _ AQField)]
    intro h
    have h2 := congrArg (eval (fun _ => (2 : ℚ))) h
    norm_num at h2
  rw [map_sub, map_pow, map_one] at h1
  simp only [boxElement, AQField.a, AQField.q, AQField.var, Units.val_mk0, Units.val_inv_eq_inv_val,
    map_mul, map_sub, map_pow, map_one]
  field_simp

/-- The quantum dimension of a cell is this element: a value of the source's kind. -/
theorem isExpansionFamily_box :
    IsExpansionFamily boxElement fun l => quantumDimension l Sanity.box := by
  refine ⟨_, _, boxElement_mul, fun l => ?_⟩
  have hd := Sanity.sub_qPow_neg_ne_zero (a := (1 / 2 : ℂ)) (by norm_num)
  have hm : qPow (1 / 2) * qPow (-(1 / 2)) = 1 := by
    rw [← Sanity.qPow_add, add_neg_cancel, Sanity.qPow_zero]
  have hl : (HahnSeries.C (l : ℂ) : LaurentSeries ℂ) * HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have he : aeval (fieldPoint l) (X 0 * (X 1 ^ 2 - 1) : MvPolynomial (Fin 2) ℚ) =
      HahnSeries.C (l : ℂ) * qPow (1 / 2) * (qPow (1 / 2) - qPow (-(1 / 2))) := by
    simp only [map_mul, map_sub, map_pow, map_one, aeval_X, fieldPoint, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination HahnSeries.C (l : ℂ) * hm
  refine ⟨?_, ?_⟩
  · rw [he]
    exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one hl)
      (left_ne_zero_of_mul_eq_one hm)) hd
  · rw [he]
    simp only [quantumDimension, Sanity.small_diagrams.1, Finset.prod_singleton,
      Sanity.small_diagrams.2.2.2.1, Nat.cast_one, Nat.cast_zero, sub_zero, zero_div, neg_zero,
      Sanity.qPow_zero, mul_one, map_mul, map_sub, map_pow, map_one, aeval_X, fieldPoint,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    linear_combination -(qPow (1 / 2)) * hl

/-- An element has at most one family: the series do not depend on the fraction. -/
theorem isExpansionFamily_values_unique {f : AQField} {W W' : ℂˣ → LaurentSeries ℂ}
    (h : IsExpansionFamily f W) (h' : IsExpansionFamily f W') : W = W' := by
  obtain ⟨num, den, hf, hW⟩ := h
  obtain ⟨num', den', hf', hW'⟩ := h'
  have hkey : num * den' = num' * den := by
    refine IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField ?_
    rw [map_mul, map_mul, ← hf, ← hf']
    ring
  funext l
  have h1 := congrArg (aeval (fieldPoint l)) hkey
  rw [map_mul, map_mul, ← (hW l).2, ← (hW' l).2] at h1
  refine mul_right_cancel₀ (mul_ne_zero (hW l).1 (hW' l).1) ?_
  linear_combination h1

/-- Families add and multiply with their elements. -/
theorem isExpansionFamily_add_mul {f g : AQField} {W V : ℂˣ → LaurentSeries ℂ}
    (hf : IsExpansionFamily f W) (hg : IsExpansionFamily g V) :
    IsExpansionFamily (f + g) (fun l => W l + V l) ∧
      IsExpansionFamily (f * g) (fun l => W l * V l) := by
  obtain ⟨a, b, hab, hW⟩ := hf
  obtain ⟨c, d, hcd, hV⟩ := hg
  refine ⟨⟨a * d + c * b, b * d, ?_, fun l => ⟨?_, ?_⟩⟩, ⟨a * c, b * d, ?_, fun l => ⟨?_, ?_⟩⟩⟩
  · rw [map_add, map_mul, map_mul, map_mul, ← hab, ← hcd]
    ring
  · rw [map_mul]
    exact mul_ne_zero (hW l).1 (hV l).1
  · rw [map_add, map_mul, map_mul, map_mul, ← (hW l).2, ← (hV l).2]
    ring
  · rw [map_mul, map_mul, ← hab, ← hcd]
    ring
  · rw [map_mul]
    exact mul_ne_zero (hW l).1 (hV l).1
  · rw [map_mul, map_mul, ← (hW l).2, ← (hV l).2]
    ring

/-- The invariant of the trefoil `T(2, 3)` in the colour of one cell is the element
`a (a² (q⁴ + 1) - q²) (a² - 1) / (q (q² - 1))`. At rank `2` it becomes
`q³ (q² + 1) (q⁶ + q² - 1)`, which is `q¹² (q + q⁻¹)` times the Jones polynomial `t + t³ - t⁴` at
`t = q⁻²`. -/
theorem isExpansionFamily_trefoil :
    let num : MvPolynomial (Fin 2) ℚ := X 0 * (X 0 ^ 2 * (X 1 ^ 4 + 1) - X 1 ^ 2) * (X 0 ^ 2 - 1)
    let den : MvPolynomial (Fin 2) ℚ := X 1 * (X 1 ^ 2 - 1)
    IsExpansionFamily (algebraMap _ AQField num / algebraMap _ AQField den)
        (fun l => colouredTorusKnot 2 3 l Sanity.box) ∧
      aeval ![Polynomial.X ^ 2, (Polynomial.X : Polynomial ℚ)] num =
        Polynomial.X ^ 3 * (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 6 + Polynomial.X ^ 2 - 1) *
          aeval ![Polynomial.X ^ 2, (Polynomial.X : Polynomial ℚ)] den := by
  intro num den
  have hden : algebraMap _ AQField den ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective _ AQField)]
    intro h
    have h2 := congrArg (eval (fun _ => (2 : ℚ))) h
    norm_num [den] at h2
  refine ⟨⟨num, den, div_mul_cancel₀ _ hden, fun l => ?_⟩, ?_⟩
  · have hd := Sanity.sub_qPow_neg_ne_zero (a := (1 / 2 : ℂ)) (by norm_num)
    have hm : qPow (1 / 2) * qPow (-(1 / 2)) = 1 := by
      rw [← Sanity.qPow_add, add_neg_cancel, Sanity.qPow_zero]
    have hl : (HahnSeries.C (l : ℂ) : LaurentSeries ℂ) * HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have e1 : qPow 1 = qPow (1 / 2) ^ 2 := by rw [sq, ← Sanity.qPow_add]; norm_num
    have e2 : qPow (-1) = qPow (-(1 / 2)) ^ 2 := by rw [sq, ← Sanity.qPow_add]; norm_num
    have he : aeval (fieldPoint l) den = qPow (1 / 2) ^ 2 * (qPow (1 / 2) - qPow (-(1 / 2))) := by
      simp only [den, map_mul, map_sub, map_pow, map_one, aeval_X, fieldPoint,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination qPow (1 / 2) * hm
    rw [he]
    refine ⟨mul_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul_eq_one hm)) hd, ?_⟩
    beta_reduce
    rw [Sanity.colouredTorusKnot_trefoil, Sanity.quantumDimension_box, e1, e2]
    simp only [num, map_mul, map_add, map_sub, map_pow, map_one, aeval_X, fieldPoint,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    generalize qPow (1 / 2) = x at *
    generalize qPow (-(1 / 2)) = y at *
    generalize (HahnSeries.C (l : ℂ) : LaurentSeries ℂ) = a at *
    generalize (HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ) : LaurentSeries ℂ) = b at *
    field_simp
    linear_combination (x * y + 1) * (a ^ 5 - a ^ 3 * (a * b)) * hm +
      (-a ^ 3 * x ^ 2 - a ^ 3 * x ^ 4 - a ^ 3 + a * x ^ 2 * (a * b + 1)) * hl
  · simp only [num, den, map_mul, map_add, map_sub, map_pow, map_one, aeval_X,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

/-- The element is regular at every rank. -/
theorem isRegularAtRank_box (N : ℕ) : IsRegularAtRank N boxElement := by
  refine ⟨_, _, ?_, boxElement_mul⟩
  have h : (Polynomial.X : Polynomial ℚ) ^ 2 - 1 ≠ 0 := fun h => by
    simpa using congrArg (Polynomial.eval 0) h
  simpa using h

/-- A family that is zero except at `l = 1` is no element. -/
theorem not_isExpansionFamily_jump (f : AQField) :
    ¬ IsExpansionFamily f fun l => if l = 1 then 1 else 0 := by
  rintro ⟨num, den, -, h⟩
  have h0 : num * (X 0 - 1) = 0 := eq_zero_of_aeval_fieldPoint fun l => by
    rcases eq_or_ne l 1 with rfl | hl
    · simp [fieldPoint]
    · rw [map_mul, ← (h l).2]
      simp [if_neg hl]
  have h1 : num = 0 := (mul_eq_zero.1 h0).resolve_right fun h => by
    simpa using congrArg (eval (fun _ => (0 : ℚ))) h
  exact (h 1).1 (by simpa [h1] using (h 1).2)

/-- The element `1 / (a - 1)` has a pole at `l = 1` and gives no family. -/
theorem not_isExpansionFamily_pole (W : ℂˣ → LaurentSeries ℂ) :
    ¬ IsExpansionFamily ((AQField.a : AQField) - 1)⁻¹ W := by
  rintro ⟨num, den, hf, h⟩
  have hne : (AQField.a : AQField) - 1 ≠ 0 := sub_ne_zero.2 fun he => by
    have h2 := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField
      (he.trans (map_one _).symm)
    simpa using congrArg (eval (fun _ => (0 : ℚ))) h2
  have hden : den = (X 0 - 1) * num := by
    refine IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField ?_
    rw [map_mul, map_sub, map_one, ← hf]
    exact (mul_inv_cancel_left₀ hne _).symm
  exact (h 1).1 (by rw [hden, map_mul, map_sub, map_one, aeval_X]; simp [fieldPoint])

/-- The element `1 / (a - q ^ M)` has a pole at rank `M`, and at no other rank. -/
theorem isRegularAtRank_inv_sub_iff (M N : ℕ) :
    IsRegularAtRank N ((AQField.a : AQField) - (AQField.q : AQField) ^ M)⁻¹ ↔ M ≠ N := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField
  have he : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 0 - X 1 ^ M) =
      (AQField.a : AQField) - (AQField.q : AQField) ^ M := by
    rw [map_sub, map_pow]
    rfl
  have hne : (AQField.a : AQField) - (AQField.q : AQField) ^ M ≠ 0 := fun h => by
    have h1 := hinj (he.trans (h.trans (map_zero _).symm))
    have h2 := congrArg (eval (![2, 1] : Fin 2 → ℚ)) h1
    norm_num at h2
  constructor
  · rintro ⟨num, den, hd, hf⟩ rfl
    have hden : den = (X 0 - X 1 ^ M) * num := by
      refine hinj ?_
      rw [map_mul, he, ← hf]
      exact (mul_inv_cancel_left₀ hne _).symm
    exact hd (by simp [hden])
  · refine fun h => ⟨1, X 0 - X 1 ^ M, ?_, by rw [he, inv_mul_cancel₀ hne, map_one]⟩
    rw [map_sub, map_pow, aeval_X, aeval_X]
    refine sub_ne_zero.2 fun h0 => h ?_
    simpa using (congrArg Polynomial.natDegree h0).symm

/-- For `M > 0` the element `1 / (a - q ^ M)` gives a family, in spite of its pole at rank `M`: no
number `l` is `exp (M g / 2)`. -/
theorem isExpansionFamily_inv_sub {M : ℕ} (hM : 0 < M) :
    IsExpansionFamily ((AQField.a : AQField) - (AQField.q : AQField) ^ M)⁻¹
      fun l => (HahnSeries.C (l : ℂ) - qPow (M / 2))⁻¹ := by
  have hp : ∀ n : ℕ, qPow (1 / 2) ^ n = qPow (n / 2) := fun n => by
    induction n with
    | zero => simp [Sanity.qPow_zero]
    | succ n ih =>
      rw [pow_succ, ih, ← Sanity.qPow_add]
      congr 1
      push_cast
      ring
  have he : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 0 - X 1 ^ M) =
      (AQField.a : AQField) - (AQField.q : AQField) ^ M := by
    rw [map_sub, map_pow]
    rfl
  have hv : ∀ l : ℂˣ, aeval (fieldPoint l) (X 0 - X 1 ^ M : MvPolynomial (Fin 2) ℚ) =
      HahnSeries.C (l : ℂ) - qPow (M / 2) := fun l => by
    simp only [map_sub, map_pow, aeval_X, fieldPoint, Matrix.cons_val_zero, Matrix.cons_val_one, hp]
  have hne : ∀ l : ℂˣ, (HahnSeries.C (l : ℂ) - qPow (M / 2) : LaurentSeries ℂ) ≠ 0 := fun l h => by
    have h1 := congrArg (fun f : LaurentSeries ℂ => f.coeff ((1 : ℕ) : ℤ)) (sub_eq_zero.1 h)
    simp only [Sanity.coeff_qPow] at h1
    have h2 : (0 : ℂ) = M / 2 := by simpa [HahnSeries.C_apply] using h1
    exact div_ne_zero (Nat.cast_ne_zero.2 hM.ne') two_ne_zero h2.symm
  refine ⟨1, X 0 - X 1 ^ M, ?_, fun l => ⟨?_, ?_⟩⟩
  · rw [he, map_one]
    refine inv_mul_cancel₀ fun h => hne 1 ?_
    rw [← hv, (map_eq_zero_iff _ (IsFractionRing.injective _ AQField)).1 (he.trans h), map_zero]
  · rw [hv]
    exact hne l
  · rw [hv, map_one]
    exact inv_mul_cancel₀ (hne l)

/-- The element `1 / (a - q²)` has a pole at rank `2`. -/
theorem not_isRegularAtRank_two :
    ¬ IsRegularAtRank 2 ((AQField.a : AQField) - (AQField.q : AQField) ^ 2)⁻¹ :=
  fun h => (isRegularAtRank_inv_sub_iff 2 2).1 h rfl

/-- The regular elements form a subring that contains the polynomials. -/
theorem isRegularAtRank_subring (N : ℕ) :
    (∀ p : MvPolynomial (Fin 2) ℚ,
        IsRegularAtRank N (algebraMap (MvPolynomial (Fin 2) ℚ) AQField p)) ∧
      ∀ f g : AQField, IsRegularAtRank N f → IsRegularAtRank N g →
        IsRegularAtRank N (f + g) ∧ IsRegularAtRank N (f * g) :=
  ⟨isRegularAtRank_algebraMap N, fun _ _ hf hg => ⟨hf.add hg, hf.mul hg⟩⟩

/-- Two fractions of one element have equal values at rank `N`. -/
theorem isRegularAtRank_value_unique (N : ℕ) {f : AQField} {a b c d : MvPolynomial (Fin 2) ℚ}
    (hab : f * algebraMap (MvPolynomial (Fin 2) ℚ) AQField b = algebraMap _ _ a)
    (hcd : f * algebraMap (MvPolynomial (Fin 2) ℚ) AQField d = algebraMap _ _ c) :
    aeval ![Polynomial.X ^ N, (Polynomial.X : Polynomial ℚ)] a *
        aeval ![Polynomial.X ^ N, (Polynomial.X : Polynomial ℚ)] d =
      aeval ![Polynomial.X ^ N, (Polynomial.X : Polynomial ℚ)] c *
        aeval ![Polynomial.X ^ N, (Polynomial.X : Polynomial ℚ)] b :=
  specialise_cross N hab hcd

/-- The value of the box at rank `N` is `[N] = q^(1 - N) + q^(3 - N) + ⋯ + q^(N - 1)`. -/
theorem isRegularAtRank_box_value (N : ℕ) :
    boxElement * algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X 0 * (X 1 ^ 2 - 1)) =
        algebraMap _ _ ((X 0 ^ 2 - 1) * X 1 : MvPolynomial (Fin 2) ℚ) ∧
      aeval ![Polynomial.X ^ N, (Polynomial.X : Polynomial ℚ)]
          ((X 0 ^ 2 - 1) * X 1 : MvPolynomial (Fin 2) ℚ) * Polynomial.X ^ (N - 1) =
        aeval ![Polynomial.X ^ N, (Polynomial.X : Polynomial ℚ)]
            (X 0 * (X 1 ^ 2 - 1) : MvPolynomial (Fin 2) ℚ) *
          ∑ i ∈ Finset.range N, (Polynomial.X : Polynomial ℚ) ^ (2 * i) :=
  ⟨boxElement_mul, specialise_box N⟩

end Homfly.TorusKnot.FractionSanity
