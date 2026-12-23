import Canon.KashiwaraVergne.SolutionPair
import Canon.KashiwaraVergne.Solution.Sanity

/-!
# Tests for solution pairs of the generalized Kashiwara–Vergne problem

Values and properties of `KV.IsSolutionPair`: the pairs are the solutions of the library
(`KV.IsSolution`) together with their Duflo function (`KV.IsDufloFunction`); the conditions
written out with the vanishing of the constant and linear terms and three separate classes in
`tr_2`; a pair with rational coefficients and the coefficients `1 / 48` of `s ^ 2` and
`-1 / 5760` of `s ^ 4` of its Duflo function, which every pair shares; pairs over every field of
characteristic zero; the relation `p - q = 1 / 2` on the terms of degree one of the first
member; the second member is determined by the first, while the coefficient of `s ^ 3` takes
every value among the pairs; the involution `τ` preserves pairs. Against this: the identity is
the first member of no pair, the inner automorphisms `exp(α t)` satisfy the second condition
with the zero series but not the first, a solution with the zero series fails the second, and
adding a linear term to the second member keeps both equations but leaves `s² K[[s]]`.
-/

namespace KV.SolutionPairSanity

open KV Ass KV.SolutionSanity

variable {K : Type*} [Field K] [CharZero K]

/-! ### The pairs and the solutions of the library -/

/-- A pair `(F, a)` is a solution exactly when `F` solves the generalized Kashiwara–Vergne
problem and `a` is a Duflo function of `F`. -/
theorem isSolutionPair_iff_isSolution_and (u : tder K 2) (a : PowerSeries K) :
    IsSolutionPair u a ↔ IsSolution u ∧ IsDufloFunction u a :=
  ⟨fun h => ⟨⟨h.1, a, h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- A tangential automorphism solves the generalized Kashiwara–Vergne problem exactly when it
is the first member of a solution pair. -/
theorem isSolution_iff_exists_isSolutionPair (u : tder K 2) :
    IsSolution u ↔ ∃ a : PowerSeries K, IsSolutionPair u a :=
  ⟨fun h => h.2.imp fun _ ha => ⟨h.1, ha⟩, fun ⟨a, h⟩ => ⟨h.1, a, h.2⟩⟩

/-- The conditions on a pair written out: the constant and the linear term of `a` vanish,
`F (x + y) = ch(x, y)`, and `j(F) = tr (a(x)) + tr (a(y)) - tr (a(ch(x, y)))`. -/
theorem isSolutionPair_iff_equations (u : tder K 2) (a : PowerSeries K) :
    IsSolutionPair u a ↔
      (PowerSeries.coeff 0 a = 0 ∧ PowerSeries.coeff 1 a = 0) ∧
        tanExp (u : Fin 2 → Ass K (Fin 2)) (gen 0 + gen 1) = ch (gen 0) (gen 1) ∧
        jac (u : Fin 2 → Ass K (Fin 2)) =
          tr.mk (evalSeries a (gen 0)) + tr.mk (evalSeries a (gen 1)) -
            tr.mk (evalSeries a (ch (gen 0) (gen 1))) := by
  have hX : PowerSeries.X ^ 2 ∣ a ↔ PowerSeries.coeff 0 a = 0 ∧ PowerSeries.coeff 1 a = 0 := by
    rw [PowerSeries.X_pow_dvd_iff]
    constructor
    · exact fun h => ⟨h 0 (by norm_num), h 1 (by norm_num)⟩
    · rintro ⟨h0, h1⟩ m hm
      interval_cases m
      · exact h0
      · exact h1
  unfold IsSolutionPair IsDufloFunction
  rw [hX, map_sub, map_add]
  tauto

/-! ### A pair with rational coefficients, and the values that all pairs share -/

/-- The Duflo function of a solution pair has no terms of degree `0` and `1`. -/
theorem coeff_zero_one_of_isSolutionPair {u : tder K 2} {a : PowerSeries K}
    (h : IsSolutionPair u a) : PowerSeries.coeff 0 a = 0 ∧ PowerSeries.coeff 1 a = 0 :=
  IsDufloFunction.coeff_zero_one h.2

/-- The Duflo function of every solution pair has the coefficient `1 / 48` of `s ^ 2`. -/
theorem coeff_two_of_isSolutionPair {u : tder K 2} {a : PowerSeries K}
    (h : IsSolutionPair u a) : PowerSeries.coeff 2 a = 1 / 48 :=
  IsSolution.coeff_two ⟨h.1, a, h.2⟩ h.2

/-- The Duflo function of every solution pair has the coefficient `-1 / 5760` of `s ^ 4`: its
even part is `(1 / 2) log ((e^{s/2} - e^{-s/2}) / s) = s ^ 2 / 48 - s ^ 4 / 5760 + ⋯`. -/
theorem coeff_four_of_isSolutionPair {u : tder K 2} {a : PowerSeries K}
    (h : IsSolutionPair u a) : PowerSeries.coeff 4 a = -1 / 5760 :=
  IsSolution.coeff_four ⟨h.1, a, h.2⟩ h.2

/-- A solution pair with rational coefficients exists, and the coefficient of `s ^ 2` of its
Duflo function is `1 / 48`. -/
theorem exists_isSolutionPair_coeff_two_rat :
    ∃ (u : tder ℚ 2) (a : PowerSeries ℚ), IsSolutionPair u a ∧ PowerSeries.coeff 2 a = 1 / 48 := by
  obtain ⟨u, a, hu, ha, -⟩ := exists_isSolution_coeff_four_rat
  exact ⟨u, a, ⟨hu.1, ha⟩, IsSolution.coeff_two hu ha⟩

/-- A solution pair with rational coefficients exists, and the coefficient of `s ^ 4` of its
Duflo function is `-1 / 5760`. -/
theorem exists_isSolutionPair_coeff_four_rat :
    ∃ (u : tder ℚ 2) (a : PowerSeries ℚ),
      IsSolutionPair u a ∧ PowerSeries.coeff 4 a = -1 / 5760 := by
  obtain ⟨u, a, hu, ha, h4⟩ := exists_isSolution_coeff_four_rat
  exact ⟨u, a, ⟨hu.1, ha⟩, h4⟩

/-- Solution pairs exist over every field of characteristic zero: the pair of the
Knizhnik–Zamolodchikov associator over the complex numbers descends to the rationals and
extends from there. -/
theorem exists_isSolutionPair (K : Type*) [Field K] [CharZero K] :
    ∃ (u : tder K 2) (a : PowerSeries K), IsSolutionPair u a := by
  have hμ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hΦ := isDrinfeldAssociator_subst_swap_smul hμ Associator.isDrinfeldAssociator_phi
  obtain ⟨w, -, -, hs, -, ht⟩ := exists_solution_of_isDrinfeldAssociator _ hΦ
  obtain ⟨u, hu, -⟩ := exists_symmetric_solution_of_complex ⟨w, hs, ht⟩ K
  obtain ⟨a, ha⟩ := hu.2
  exact ⟨u, a, hu.1, ha⟩

/-- The first condition in degree two: if `u = (p y + ⋯, q x + ⋯)` is the first member of a
solution pair, then `p - q = 1 / 2`. -/
theorem coeff_sub_coeff_of_isSolutionPair {u : tder K 2} {a : PowerSeries K}
    (h : IsSolutionPair u a) :
    coeff [1] ((u : Fin 2 → Ass K (Fin 2)) 0) - coeff [0] ((u : Fin 2 → Ass K (Fin 2)) 1) =
      1 / 2 :=
  IsSolution.coeff_sub_coeff ⟨h.1, a, h.2⟩

/-- A solution pair with rational coefficients whose first member `u = (p y + ⋯, q x + ⋯)` has
`p - q = 1 / 2` exists. -/
theorem exists_isSolutionPair_coeff_sub_coeff_rat :
    ∃ (u : tder ℚ 2) (a : PowerSeries ℚ), IsSolutionPair u a ∧
      coeff [1] ((u : Fin 2 → Ass ℚ (Fin 2)) 0) - coeff [0] ((u : Fin 2 → Ass ℚ (Fin 2)) 1) =
        1 / 2 := by
  obtain ⟨u, a, hu, ha, -⟩ := exists_isSolution_coeff_four_rat
  exact ⟨u, a, ⟨hu.1, ha⟩, IsSolution.coeff_sub_coeff hu⟩

/-! ### What the first member determines, and what it leaves free -/

/-- The second member of a solution pair is determined by the first: a tangential automorphism
has at most one Duflo function. -/
theorem eq_of_isSolutionPair {u : tder K 2} {a b : PowerSeries K} (ha : IsSolutionPair u a)
    (hb : IsSolutionPair u b) : a = b :=
  IsDufloFunction.unique ha.2 hb.2

/-- The odd part of the Duflo function is not determined by the problem: every rational number
is the coefficient of `s ^ 3` in the second member of some solution pair. -/
theorem exists_isSolutionPair_coeff_three_rat (c : ℚ) :
    ∃ (u : tder ℚ 2) (a : PowerSeries ℚ), IsSolutionPair u a ∧ PowerSeries.coeff 3 a = c := by
  obtain ⟨u, a, hu, ha, h3⟩ := exists_isSolution_coeff_three_rat c
  exact ⟨u, a, ⟨hu.1, ha⟩, h3⟩

/-- The involution `τ(F) = R F^{2,1} e^{-t/2}` preserves solution pairs and their second
member. -/
theorem exists_isSolutionPair_tau {u : tder K 2} {a : PowerSeries K} (h : IsSolutionPair u a) :
    ∃ w : tder K 2,
      tanExp (w : Fin 2 → Ass K (Fin 2)) = tau (tanExp (u : Fin 2 → Ass K (Fin 2))) ∧
        IsSolutionPair w a := by
  obtain ⟨w, hw, hs, hd⟩ := IsSolution.tau_tanExp ⟨h.1, a, h.2⟩
  exact ⟨w, hw, hs.1, hd a h.2⟩

/-! ### Pairs that are not solutions -/

/-- The identity is the first member of no solution pair: `ch(x, y)` is not `x + y`. -/
theorem not_isSolutionPair_zero (a : PowerSeries K) : ¬ IsSolutionPair (0 : tder K 2) a :=
  fun h => not_isSolution_zero ⟨h.1, a, h.2⟩

/-- The identity with the zero series is no solution pair over the rational numbers, although
the zero series is the Duflo function of the identity. -/
theorem not_isSolutionPair_zero_zero_rat :
    IsDufloFunction (0 : tder ℚ 2) 0 ∧ ¬ IsSolutionPair (0 : tder ℚ 2) 0 :=
  ⟨isDufloFunction_zero_zero, not_isSolutionPair_zero 0⟩

/-- The inner automorphism `exp(α t)`, `t = (y, x)`, with the zero series satisfies the second
condition and fails the first: it fixes `x + y`. -/
theorem not_isSolutionPair_smul_t (α : K) :
    IsDufloFunction (⟨_, smul_t_mem_tder α⟩ : tder K 2) 0 ∧
      ¬ IsSolutionPair (⟨_, smul_t_mem_tder α⟩ : tder K 2) 0 := by
  refine ⟨isDufloFunction_smul_t α, fun h => ?_⟩
  have h1 := coeff_sub_coeff_of_isSolutionPair h
  simp [coeff_gen] at h1

/-- A solution of the generalized Kashiwara–Vergne problem with the zero series is no solution
pair: the first condition holds and the second fails, as the Duflo function of a solution
starts with `s ^ 2 / 48`. -/
theorem not_isSolutionPair_zero_series {u : tder K 2} :
    ¬ IsSolutionPair u (0 : PowerSeries K) := by
  intro h
  have h2 := coeff_two_of_isSolutionPair h
  simp at h2

/-- Adding the linear term `s` to the second member of a solution pair keeps both equations,
as the class of `ch(x, y)` in `tr_2` is the class of `x + y`, but the new series is not in
`s² K[[s]]`, and the new pair is no solution. -/
theorem not_isSolutionPair_add_X {u : tder K 2} {a : PowerSeries K} (h : IsSolutionPair u a) :
    jac (u : Fin 2 → Ass K (Fin 2)) =
        tr.mk (evalSeries (a + PowerSeries.X) (gen 0) + evalSeries (a + PowerSeries.X) (gen 1) -
          evalSeries (a + PowerSeries.X) (ch (gen 0) (gen 1))) ∧
      ¬ IsSolutionPair u (a + PowerSeries.X) := by
  constructor
  · have h0 := (coeff_zero_one_of_isSolutionPair h).1
    have h1 := (coeff_zero_one_of_isSolutionPair h).2
    have e := tr.mk_duflo_sub_terms (a + PowerSeries.X)
    have e' : a + PowerSeries.X - PowerSeries.C (PowerSeries.coeff 0 (a + PowerSeries.X)) -
        PowerSeries.coeff 1 (a + PowerSeries.X) • PowerSeries.X = a := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
      simp [h0, h1]
    rw [e'] at e
    rw [← e]
    exact h.2.2
  · intro h'
    have h1 := (coeff_zero_one_of_isSolutionPair h).2
    have h2 := (coeff_zero_one_of_isSolutionPair h').2
    simp [h1] at h2

end KV.SolutionPairSanity
