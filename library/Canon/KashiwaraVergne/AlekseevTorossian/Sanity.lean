import Canon.KashiwaraVergne.AlekseevTorossian
import Canon.KashiwaraVergne.SolutionPair.Sanity
import Canon.Associator.DrinfeldSeries.Sanity
import Canon.Lemmas.KashiwaraVergne.AlekseevTorossian

/-!
# Tests for the Alekseev–Torossian map

Values and properties of `KV.IsAlekseevTorossianPair`: every Drinfel'd series has a pair, by the
theorem of Alekseev, Enriquez and Torossian, and so does the Knizhnik–Zamolodchikov associator
with both letters divided by `2 π i`; the conjugating series of a pair are invertible, and the
conditions are written out with the inverses `Φ(x, z)⁻¹ = Φ(z, x)` and
`(e^{z / 2} Φ(y, z))⁻¹ = Φ(z, y) e^{-z / 2}`, `z = -(x + y)`; the
automorphism of a pair sends `log (e^x e^y)` to `x + y`, its inverse sends `x + y` to
`log (e^x e^y)` and is, with `-a`, a solution pair of the generalized Kashiwara–Vergne problem
(`KV.IsSolutionPair`); the values `F(y) = y - [x, y] / 2 + ⋯`, `F(x) = x + [x, [x, y]] / 24 + ⋯`
and the coefficients `-1 / 48` of `s ^ 2` and `1 / 5760` of `s ^ 4` of `a`, which all pairs
share; the Drinfel'd series determines the automorphism, and the series `a` exactly up to its
linear term. Against this: the series `1` has no pair, the identity, a solution of the
Kashiwara–Vergne problem and the inverse of the automorphism of a pair are the automorphism of
no pair, and the second member can be changed neither by `s ^ 2`, nor in its sign, nor by a
constant.
-/

namespace KV.AlekseevTorossianSanity

open KV Ass KV.SolutionSanity

variable {K : Type*} [Field K] [CharZero K] {Φ : Ass K (Fin 2)} {u : tder K 2}
  {a : PowerSeries K}

/-! ### Every Drinfel'd series has a pair -/

/-- The theorem of Alekseev, Enriquez and Torossian: every Drinfel'd series is the first member
of a pair, and the power series of the pair can be taken without linear term. -/
theorem exists_isAlekseevTorossianPair (h : Associator.IsDrinfeldSeries Φ) :
    ∃ (u : tder K 2) (a : PowerSeries K),
      IsAlekseevTorossianPair Φ u a ∧ PowerSeries.coeff 1 a = 0 := by
  obtain ⟨w, a, hw, hx, hy, -, ha, hj⟩ := exists_tder_conj_of_isDrinfeldAssociator_one h
  refine ⟨⟨w, hw⟩, a, ⟨h, hx, hy, ?_, hj⟩, PowerSeries.X_pow_dvd_iff.1 ha 1 (by norm_num)⟩
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact PowerSeries.X_pow_dvd_iff.1 ha 0 (by norm_num)

/-- The pair of the Knizhnik–Zamolodchikov associator over the complex numbers: the series
`Φ(A, B) = Φ_KZ(A / (2 π i), B / (2 π i))` is the first member of a pair. -/
theorem exists_isAlekseevTorossianPair_kz :
    ∃ (Φ : Ass ℂ (Fin 2)) (u : tder ℂ 2) (a : PowerSeries ℂ),
      IsAlekseevTorossianPair Φ u a ∧
        ∀ {S : Type*} [Ring S] [Algebra ℂ S] (p q : S),
          Associator.eval Φ p q = Associator.eval KZ.phi
            ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • p) ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • q) := by
  obtain ⟨Φ, hΦ, hval⟩ := Associator.IsDrinfeldSeriesSanity.exists_isDrinfeldSeries_kz
  obtain ⟨u, a, h, -⟩ := exists_isAlekseevTorossianPair hΦ
  exact ⟨Φ, u, a, h, hval⟩

/-! ### The conditions written out -/

/-- The inverses of the two conjugating series of a Drinfel'd series `Φ`, with `z = -(x + y)`:
`Φ(x, z)⁻¹ = Φ(z, x)` and `(e^{z / 2} Φ(y, z))⁻¹ = Φ(z, y) e^{-z / 2}`. In particular both
series are invertible. -/
theorem ringInverse_conj (h : Associator.IsDrinfeldSeries Φ) :
    Ring.inverse (subst ![gen 0, -(gen 0 + gen 1)] Φ : Ass K (Fin 2)) =
        subst ![-(gen 0 + gen 1), gen 0] Φ ∧
      Ring.inverse (GradedCompletion.exp (-(1 / 2 : K) • (gen 0 + gen 1)) *
          subst ![gen 1, -(gen 0 + gen 1)] Φ : Ass K (Fin 2)) =
        subst ![-(gen 0 + gen 1), gen 1] Φ *
          GradedCompletion.exp ((1 / 2 : K) • (gen 0 + gen 1)) := by
  have h0 : coeff [] (gen 0 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have h1 : coeff [] (gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hz : coeff [] (-(gen 0 + gen 1) : Ass K (Fin 2)) = 0 := by
    rw [map_neg, map_add, h0, h1, add_zero, neg_zero]
  have hs : coeff [] ((1 / 2 : K) • (gen 0 + gen 1) : Ass K (Fin 2)) = 0 := by
    rw [map_smul, map_add, h0, h1, add_zero, smul_zero]
  constructor
  · exact Ring.inverse_unit ⟨_, _, swap_mul_subst h hz h0, swap_mul_subst h h0 hz⟩
  · refine Ring.inverse_unit ⟨_, _, ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc (subst ![gen 1, -(gen 0 + gen 1)] Φ), swap_mul_subst h hz h1,
        one_mul, neg_smul, exp_neg_mul_exp hs]
    · rw [mul_assoc, ← mul_assoc (GradedCompletion.exp ((1 / 2 : K) • (gen 0 + gen 1))),
        neg_smul, exp_mul_exp_neg hs, one_mul, swap_mul_subst h h1 hz]

/-- The two conjugating series of a pair are invertible, so the inverses in the conditions on a
pair are inverses, not default values. -/
theorem isUnit_conj_of_isAlekseevTorossianPair (h : IsAlekseevTorossianPair Φ u a) :
    IsUnit (subst ![gen 0, -(gen 0 + gen 1)] Φ : Ass K (Fin 2)) ∧
      IsUnit (GradedCompletion.exp (-(1 / 2 : K) • (gen 0 + gen 1)) *
        subst ![gen 1, -(gen 0 + gen 1)] Φ : Ass K (Fin 2)) := by
  have h0 : coeff [] (gen 0 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have h1 : coeff [] (gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hz : coeff [] (-(gen 0 + gen 1) : Ass K (Fin 2)) = 0 := by
    rw [map_neg, map_add, h0, h1, add_zero, neg_zero]
  have hs : coeff [] ((1 / 2 : K) • (gen 0 + gen 1) : Ass K (Fin 2)) = 0 := by
    rw [map_smul, map_add, h0, h1, add_zero, smul_zero]
  refine ⟨IsUnit.of_mul_eq_one _ (swap_mul_subst h.1 hz h0), IsUnit.mul ?_ ?_⟩
  · rw [neg_smul]
    exact IsUnit.of_mul_eq_one _ (exp_neg_mul_exp hs)
  · exact IsUnit.of_mul_eq_one _ (swap_mul_subst h.1 hz h1)

/-- The conditions on a pair with the inverses written out, as the page has them: with
`z = -(x + y)`, `F(x) = Φ(x, z) x Φ(z, x)` and `F(y) = e^{z / 2} Φ(y, z) y Φ(z, y) e^{-z / 2}`,
the series `a` has no constant term, and `j(F) = tr (a(x)) + tr (a(y)) - tr (a(x + y))`. -/
theorem isAlekseevTorossianPair_iff (Φ : Ass K (Fin 2)) (u : tder K 2) (a : PowerSeries K) :
    IsAlekseevTorossianPair Φ u a ↔
      Associator.IsDrinfeldSeries Φ ∧
        tanExp (u : Fin 2 → Ass K (Fin 2)) (gen 0) =
          subst ![gen 0, -(gen 0 + gen 1)] Φ * gen 0 * subst ![-(gen 0 + gen 1), gen 0] Φ ∧
        tanExp (u : Fin 2 → Ass K (Fin 2)) (gen 1) =
          GradedCompletion.exp (-(1 / 2 : K) • (gen 0 + gen 1)) *
              subst ![gen 1, -(gen 0 + gen 1)] Φ * gen 1 *
            (subst ![-(gen 0 + gen 1), gen 1] Φ *
              GradedCompletion.exp ((1 / 2 : K) • (gen 0 + gen 1))) ∧
        PowerSeries.coeff 0 a = 0 ∧
        jac (u : Fin 2 → Ass K (Fin 2)) =
          tr.mk (evalSeries a (gen 0)) + tr.mk (evalSeries a (gen 1)) -
            tr.mk (evalSeries a (gen 0 + gen 1)) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← map_add, ← map_sub]
  constructor
  · rintro ⟨h, hx, hy, ha, hj⟩
    obtain ⟨e1, e2⟩ := ringInverse_conj h
    rw [e1] at hx
    rw [e2] at hy
    exact ⟨h, hx, hy, ha, hj⟩
  · rintro ⟨h, hx, hy, ha, hj⟩
    obtain ⟨e1, e2⟩ := ringInverse_conj h
    rw [← e1] at hx
    rw [← e2] at hy
    exact ⟨h, hx, hy, ha, hj⟩

/-! ### What the page says of the pair -/

/-- The automorphism `F` of a pair sends the Campbell–Hausdorff series `log (e^x e^y)` to
`x + y`. -/
theorem apply_ch_of_isAlekseevTorossianPair (h : IsAlekseevTorossianPair Φ u a) :
    tanExp (u : Fin 2 → Ass K (Fin 2)) (ch (gen 0) (gen 1)) = gen 0 + gen 1 :=
  (isDufloFunction_neg_of_conj h.1 h.2.1 h.2.2.1 h.2.2.2.2).1

/-- The inverse of the automorphism `F = exp u` of a pair is `exp (-u)`, and it sends `x + y` to
the Campbell–Hausdorff series `log (e^x e^y)`. -/
theorem inverse_apply_add_of_isAlekseevTorossianPair (h : IsAlekseevTorossianPair Φ u a) :
    tanExp ((-u : tder K 2) : Fin 2 → Ass K (Fin 2)) * tanExp (u : Fin 2 → Ass K (Fin 2)) = 1 ∧
      tanExp (u : Fin 2 → Ass K (Fin 2)) * tanExp ((-u : tder K 2) : Fin 2 → Ass K (Fin 2)) = 1 ∧
      tanExp ((-u : tder K 2) : Fin 2 → Ass K (Fin 2)) (gen 0 + gen 1) = ch (gen 0) (gen 1) := by
  refine ⟨?_, ?_, (isDufloFunction_neg_of_conj h.1 h.2.1 h.2.2.1 h.2.2.2.2).2.1⟩
  · rw [Submodule.coe_neg]
    exact tanExp_neg_mul_tanExp _
  · rw [Submodule.coe_neg]
    exact tanExp_mul_tanExp_neg _

/-- The inverse of the automorphism of a pair `(F, a)`, together with `-a` without its linear
term, is a solution of the generalized Kashiwara–Vergne problem with its Duflo function. -/
theorem isSolutionPair_neg_sub_of_isAlekseevTorossianPair (h : IsAlekseevTorossianPair Φ u a) :
    IsSolutionPair (-u) (-(a - PowerSeries.coeff 1 a • PowerSeries.X)) := by
  obtain ⟨-, h2, h3⟩ := isDufloFunction_neg_of_conj h.1 h.2.1 h.2.2.1 h.2.2.2.2
  have h0 : PowerSeries.coeff 0 a = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact h.2.2.2.1
  rw [h0, map_zero, sub_zero] at h3
  exact ⟨h2, h3⟩

/-- For a pair `(F, a)` whose series `a` has no linear term, the inverse of `F` together with
`-a` is a solution of the generalized Kashiwara–Vergne problem, and `-a` is its Duflo
function. -/
theorem isSolutionPair_neg_of_isAlekseevTorossianPair (h : IsAlekseevTorossianPair Φ u a)
    (h1 : PowerSeries.coeff 1 a = 0) : IsSolutionPair (-u) (-a) := by
  have h2 := isSolutionPair_neg_sub_of_isAlekseevTorossianPair h
  rwa [h1, zero_smul, sub_zero] at h2

/-! ### Values -/

/-- The series `a` of every pair has the coefficient `-1 / 48` of `s ^ 2`. -/
theorem coeff_two_of_isAlekseevTorossianPair (h : IsAlekseevTorossianPair Φ u a) :
    PowerSeries.coeff 2 a = -1 / 48 :=
  coeff_two_of_conj h.1 h.2.1 h.2.2.1 h.2.2.2.2

/-- The series `a` of every pair has the coefficient `1 / 5760` of `s ^ 4`: its even part is
`-(1 / 2) log ((e^{s/2} - e^{-s/2}) / s) = -s ^ 2 / 48 + s ^ 4 / 5760 - ⋯`. -/
theorem coeff_four_of_isAlekseevTorossianPair (h : IsAlekseevTorossianPair Φ u a) :
    PowerSeries.coeff 4 a = 1 / 5760 := by
  have h2 := SolutionPairSanity.coeff_four_of_isSolutionPair
    (isSolutionPair_neg_sub_of_isAlekseevTorossianPair h)
  rw [map_neg, map_sub, map_smul, PowerSeries.coeff_X, if_neg (by norm_num), smul_zero,
    sub_zero] at h2
  linear_combination -h2

/-- The terms of degree one of the tangential derivation `u = (p y + ⋯, q x + ⋯)` of a pair
satisfy `q - p = 1 / 2`. -/
theorem coeff_sub_coeff_of_isAlekseevTorossianPair (h : IsAlekseevTorossianPair Φ u a) :
    coeff [0] ((u : Fin 2 → Ass K (Fin 2)) 1) - coeff [1] ((u : Fin 2 → Ass K (Fin 2)) 0) =
      1 / 2 := by
  have h2 := SolutionPairSanity.coeff_sub_coeff_of_isSolutionPair
    (isSolutionPair_neg_sub_of_isAlekseevTorossianPair h)
  rw [Submodule.coe_neg, Pi.neg_apply, Pi.neg_apply, map_neg, map_neg] at h2
  linear_combination h2

/-- The automorphism of every pair sends `y` to `y - [x, y] / 2 + ⋯`: in `F(y)` the coefficient
of `x y` is `-1 / 2` and the coefficient of `y x` is `1 / 2`. -/
theorem coeff_tanExp_gen_one_of_isAlekseevTorossianPair (h : IsAlekseevTorossianPair Φ u a) :
    coeff [0, 1] (tanExp (u : Fin 2 → Ass K (Fin 2)) (gen 1)) = -(1 / 2) ∧
      coeff [1, 0] (tanExp (u : Fin 2 → Ass K (Fin 2)) (gen 1)) = 1 / 2 := by
  obtain ⟨h0, hlin, -⟩ := coeff_of_isDrinfeldAssociator_one h.1
  have hb : ∀ p, coeff [] ((![gen 1, -(gen 0 + gen 1)] : Fin 2 → Ass K (Fin 2)) p) = 0 := by
    intro p
    fin_cases p <;> simp [coeff_gen]
  have e := coeff_exp_smul_mul_subst_mul_gen_one_mul_inverse h0 hlin hb (-(1 / 2 : K))
    (-(1 / 2 : K))
  rw [← h.2.2.1, neg_neg] at e
  exact e

/-- The automorphism of every pair sends `x` to `x + [x, [x, y]] / 24 + ⋯`: the coefficient of
`x y x` in `F(x)` is `-1 / 12`. -/
theorem coeff_tanExp_gen_zero_of_isAlekseevTorossianPair (h : IsAlekseevTorossianPair Φ u a) :
    coeff [0, 1, 0] (tanExp (u : Fin 2 → Ass K (Fin 2)) (gen 0)) = -(1 / 12) := by
  obtain ⟨h0, hlin, h01, h10, h00, h11⟩ := coeff_of_isDrinfeldAssociator_one h.1
  have hb : ∀ p, coeff [] ((![gen 0, -(gen 0 + gen 1)] : Fin 2 → Ass K (Fin 2)) p) = 0 := by
    intro p
    fin_cases p <;> simp [coeff_gen]
  rw [h.2.1, coeff_subst_conj_gen_zero h0 hlin hb]
  simp [Fin.sum_univ_two, coeff_gen, h01, h10, h00, h11]
  norm_num

/-- A pair over the complex numbers exists whose automorphism sends `y` to
`y - [x, y] / 2 + ⋯`. -/
theorem exists_isAlekseevTorossianPair_coeff_tanExp_gen_one :
    ∃ (Φ : Ass ℂ (Fin 2)) (u : tder ℂ 2) (a : PowerSeries ℂ), IsAlekseevTorossianPair Φ u a ∧
      coeff [0, 1] (tanExp (u : Fin 2 → Ass ℂ (Fin 2)) (gen 1)) = -(1 / 2) ∧
      coeff [1, 0] (tanExp (u : Fin 2 → Ass ℂ (Fin 2)) (gen 1)) = 1 / 2 := by
  obtain ⟨Φ, u, a, h, -⟩ := exists_isAlekseevTorossianPair_kz.{0}
  exact ⟨Φ, u, a, h, coeff_tanExp_gen_one_of_isAlekseevTorossianPair h⟩

/-- A pair over the complex numbers exists whose automorphism sends `x` to
`x + [x, [x, y]] / 24 + ⋯`. -/
theorem exists_isAlekseevTorossianPair_coeff_tanExp_gen_zero :
    ∃ (Φ : Ass ℂ (Fin 2)) (u : tder ℂ 2) (a : PowerSeries ℂ), IsAlekseevTorossianPair Φ u a ∧
      coeff [0, 1, 0] (tanExp (u : Fin 2 → Ass ℂ (Fin 2)) (gen 0)) = -(1 / 12) := by
  obtain ⟨Φ, u, a, h, -⟩ := exists_isAlekseevTorossianPair_kz.{0}
  exact ⟨Φ, u, a, h, coeff_tanExp_gen_zero_of_isAlekseevTorossianPair h⟩

/-- A pair over the complex numbers exists whose series `a` has the coefficient `-1 / 48` of
`s ^ 2`. -/
theorem exists_isAlekseevTorossianPair_coeff_two :
    ∃ (Φ : Ass ℂ (Fin 2)) (u : tder ℂ 2) (a : PowerSeries ℂ),
      IsAlekseevTorossianPair Φ u a ∧ PowerSeries.coeff 2 a = -1 / 48 := by
  obtain ⟨Φ, u, a, h, -⟩ := exists_isAlekseevTorossianPair_kz.{0}
  exact ⟨Φ, u, a, h, coeff_two_of_isAlekseevTorossianPair h⟩

/-- A pair over the complex numbers exists whose automorphism sends `log (e^x e^y)` to `x + y`. -/
theorem exists_isAlekseevTorossianPair_apply_ch :
    ∃ (Φ : Ass ℂ (Fin 2)) (u : tder ℂ 2) (a : PowerSeries ℂ), IsAlekseevTorossianPair Φ u a ∧
      tanExp (u : Fin 2 → Ass ℂ (Fin 2)) (ch (gen 0) (gen 1)) = gen 0 + gen 1 := by
  obtain ⟨Φ, u, a, h, -⟩ := exists_isAlekseevTorossianPair_kz.{0}
  exact ⟨Φ, u, a, h, apply_ch_of_isAlekseevTorossianPair h⟩

/-- A pair over the complex numbers exists whose series `a` has the coefficient `1 / 5760` of
`s ^ 4`. -/
theorem exists_isAlekseevTorossianPair_coeff_four :
    ∃ (Φ : Ass ℂ (Fin 2)) (u : tder ℂ 2) (a : PowerSeries ℂ),
      IsAlekseevTorossianPair Φ u a ∧ PowerSeries.coeff 4 a = 1 / 5760 := by
  obtain ⟨Φ, u, a, h, -⟩ := exists_isAlekseevTorossianPair_kz.{0}
  exact ⟨Φ, u, a, h, coeff_four_of_isAlekseevTorossianPair h⟩

/-! ### What the associator determines, and what it leaves free -/

/-- The automorphism of a pair is determined by the Drinfel'd series. -/
theorem eq_of_isAlekseevTorossianPair {u' : tder K 2} {a' : PowerSeries K}
    (h : IsAlekseevTorossianPair Φ u a) (h' : IsAlekseevTorossianPair Φ u' a') : u = u' := by
  apply Subtype.ext
  refine eq_of_tanExp_gen_eq u.2 u'.2 fun i => ?_
  fin_cases i
  · exact h.2.1.trans h'.2.1.symm
  · exact h.2.2.1.trans h'.2.2.1.symm

/-- The series `a` of a pair is determined modulo its linear term: two pairs with the same
Drinfel'd series differ by a multiple of `s` in their second members. -/
theorem eq_add_smul_X_of_isAlekseevTorossianPair {u' : tder K 2} {a' : PowerSeries K}
    (h : IsAlekseevTorossianPair Φ u a) (h' : IsAlekseevTorossianPair Φ u' a') :
    a' = a + (PowerSeries.coeff 1 a' - PowerSeries.coeff 1 a) • PowerSeries.X := by
  obtain rfl := eq_of_isAlekseevTorossianPair h h'
  have e := IsDufloFunction.unique (isSolutionPair_neg_sub_of_isAlekseevTorossianPair h).2
    (isSolutionPair_neg_sub_of_isAlekseevTorossianPair h').2
  rw [neg_inj] at e
  rw [sub_smul]
  linear_combination -e

/-- The linear term of the series of a pair is free: adding a multiple of `s` to the second
member of a pair gives a pair. -/
theorem isAlekseevTorossianPair_add_smul_X (h : IsAlekseevTorossianPair Φ u a) (c : K) :
    IsAlekseevTorossianPair Φ u (a + c • PowerSeries.X) := by
  have hx : coeff [] (gen 0 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hy : coeff [] (gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hs : coeff [] (gen 0 + gen 1 : Ass K (Fin 2)) = 0 := by rw [map_add, hx, hy, add_zero]
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
  · rw [map_add, h.2.2.2.1, zero_add]
    simp
  · rw [h.2.2.2.2]
    congr 1
    rw [evalSeries_add, evalSeries_add, evalSeries_add, evalSeries_smul, evalSeries_smul,
      evalSeries_smul, evalSeries_X hx, evalSeries_X hy, evalSeries_X hs, smul_add]
    abel

/-! ### Pairs that are not images of the map -/

/-- The trivial series `1` has no pair: it is not a Drinfel'd series. -/
theorem not_isAlekseevTorossianPair_one :
    ¬ IsAlekseevTorossianPair (1 : Ass K (Fin 2)) u a :=
  fun h => Associator.IsDrinfeldSeriesSanity.not_isDrinfeldSeries_one h.1

/-- The identity is the automorphism of no pair: it fixes `y`, while the automorphism of a
pair sends `y` to `y - [x, y] / 2 + ⋯`. -/
theorem not_isAlekseevTorossianPair_zero : ¬ IsAlekseevTorossianPair Φ (0 : tder K 2) a := by
  intro h
  have h1 := coeff_sub_coeff_of_isAlekseevTorossianPair h
  simp at h1

/-- A solution of the generalized Kashiwara–Vergne problem is the automorphism of no pair: the
automorphism of a pair is the inverse of a solution, and the inverse of a solution is not a
solution. -/
theorem not_isAlekseevTorossianPair_of_isSolution (hu : IsSolution u) :
    ¬ IsAlekseevTorossianPair Φ u a := by
  intro h
  have h1 := coeff_sub_coeff_of_isAlekseevTorossianPair h
  have h2 := IsSolution.coeff_sub_coeff hu
  have h3 : (1 / 2 : K) = 0 := by linear_combination -(1 / 2 : K) * h1 - (1 / 2 : K) * h2
  norm_num at h3

/-- The inverse of the automorphism of a pair is the automorphism of no pair. -/
theorem not_isAlekseevTorossianPair_neg (h : IsAlekseevTorossianPair Φ u a)
    (b : PowerSeries K) : ¬ IsAlekseevTorossianPair Φ (-u) b :=
  not_isAlekseevTorossianPair_of_isSolution
    ⟨(isSolutionPair_neg_sub_of_isAlekseevTorossianPair h).1, _,
      (isSolutionPair_neg_sub_of_isAlekseevTorossianPair h).2⟩

/-- The second member of a pair cannot be changed in degree two: with `a + s ^ 2` in place of
`a` the pair is lost. -/
theorem not_isAlekseevTorossianPair_add_X_sq (h : IsAlekseevTorossianPair Φ u a) :
    ¬ IsAlekseevTorossianPair Φ u (a + PowerSeries.X ^ 2) := by
  intro h'
  have h2 := coeff_two_of_isAlekseevTorossianPair h
  have h2' := coeff_two_of_isAlekseevTorossianPair h'
  rw [map_add, h2, PowerSeries.coeff_X_pow, if_pos rfl] at h2'
  norm_num at h2'

/-- The sign of the second member matters: with `-a` in place of `a` the pair is lost. -/
theorem not_isAlekseevTorossianPair_neg_series (h : IsAlekseevTorossianPair Φ u a) :
    ¬ IsAlekseevTorossianPair Φ u (-a) := by
  intro h'
  have h2 := coeff_two_of_isAlekseevTorossianPair h
  have h2' := coeff_two_of_isAlekseevTorossianPair h'
  rw [map_neg, h2] at h2'
  norm_num at h2'

/-- A constant term in the second member keeps the equation on the Jacobian cocycle, as the
map `tr` kills the constants, but the new pair is excluded. -/
theorem not_isAlekseevTorossianPair_add_one (h : IsAlekseevTorossianPair Φ u a) :
    jac (u : Fin 2 → Ass K (Fin 2)) =
        tr.mk (evalSeries (a + 1) (gen 0) + evalSeries (a + 1) (gen 1) -
          evalSeries (a + 1) (gen 0 + gen 1)) ∧
      ¬ IsAlekseevTorossianPair Φ u (a + 1) := by
  constructor
  · rw [h.2.2.2.2, ← map_one PowerSeries.C, tr.mk_evalSeries_add_C]
  · intro h'
    have h0 := h'.2.2.2.1
    rw [map_add, h.2.2.2.1, map_one, zero_add] at h0
    exact one_ne_zero h0

end KV.AlekseevTorossianSanity
