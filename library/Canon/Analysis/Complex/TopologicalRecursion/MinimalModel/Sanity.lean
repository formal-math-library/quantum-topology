import Canon.Analysis.Complex.TopologicalRecursion.MinimalModel

noncomputable section

open Polynomial TopologicalRecursion

namespace TopologicalRecursion.MinimalModelSanity

theorem eval_singularSpectralCurve (Q P : ℂ[X]) (a b : ℂ) :
    MvPolynomial.eval ![a, b] (singularSpectralCurve Q P) =
      (Q - C a).resultant (P - C b) Q.natDegree P.natDegree := by
  have hmap : ∀ (F : ℂ[X]) (i : Fin 2),
      (F.map MvPolynomial.C - C (MvPolynomial.X i)).map (MvPolynomial.eval ![a, b]) =
        F - C (![a, b] i) := by
    intro F i
    rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_C]
    congr 1
    · ext n
      simp [Polynomial.coeff_map]
    · simp
  rw [singularSpectralCurve, ← Polynomial.resultant_map_map, hmap, hmap]
  simp

theorem coeff_subst_C_mul_X_sq (d : ℂ) (f : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (f.subst (PowerSeries.C d * PowerSeries.X ^ 2 : PowerSeries ℂ)) =
      if 2 ∣ n then d ^ (n / 2) * PowerSeries.coeff (n / 2) f else 0 := by
  have hs : PowerSeries.HasSubst (PowerSeries.C d * PowerSeries.X ^ 2 : PowerSeries ℂ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hpow : ∀ j : ℕ,
      PowerSeries.coeff n ((PowerSeries.C d * PowerSeries.X ^ 2 : PowerSeries ℂ) ^ j) =
        if n = 2 * j then d ^ j else 0 := by
    intro j
    rw [mul_pow, ← map_pow, ← pow_mul, PowerSeries.coeff_C_mul_X_pow]
  rw [PowerSeries.coeff_subst' hs]
  simp_rw [hpow]
  split_ifs with h
  · rw [finsum_eq_single _ (n / 2)]
    · rw [if_pos (Nat.mul_div_cancel' h).symm, smul_eq_mul, mul_comm]
    · intro j hj
      rw [if_neg (by omega), smul_zero]
  · exact finsum_eq_zero_of_forall_eq_zero fun j => by rw [if_neg (by omega), smul_zero]

theorem choose_two_eq (r : ℂ) : Ring.choose r 2 = r * (r - 1) / 2 := by
  have h := Ring.choose_smul_choose r (show 1 ≤ 2 by norm_num)
  simp at h
  rw [eq_div_iff two_ne_zero]
  linear_combination h

theorem reverse_X_sq_sub_C (c : ℂ) : (X ^ 2 - C c : ℂ[X]).reverse = 1 + C (-c) * X ^ 2 := by
  have h2 : (X ^ 2 : ℂ[X]).reverse = 1 := by
    have := reverse_X_pow_mul (1 : ℂ[X]) 2
    rwa [mul_one, ← C_1, reverse_C, C_1] at this
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C, h2, natDegree_X_pow]

theorem coeff_fracPowSeries_X_sq_sub_C (c r : ℂ) (k : ℕ) :
    PowerSeries.coeff (2 * k) (fracPowSeries (X ^ 2 - C c) r) = (-c) ^ k * Ring.choose r k := by
  rw [fracPowSeries, reverse_X_sq_sub_C,
    show ((1 + C (-c) * X ^ 2 : ℂ[X]) : PowerSeries ℂ) - 1 =
      PowerSeries.C (-c) * PowerSeries.X ^ 2 by simp,
    coeff_subst_C_mul_X_sq, if_pos (dvd_mul_right 2 k), Nat.mul_div_cancel_left k two_pos,
    PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]

theorem coeff_fracPowSeries_X_sq_sub_C_odd (c r : ℂ) (k : ℕ) :
    PowerSeries.coeff (2 * k + 1) (fracPowSeries (X ^ 2 - C c) r) = 0 := by
  rw [fracPowSeries, reverse_X_sq_sub_C,
    show ((1 + C (-c) * X ^ 2 : ℂ[X]) : PowerSeries ℂ) - 1 =
      PowerSeries.C (-c) * PowerSeries.X ^ 2 by simp,
    coeff_subst_C_mul_X_sq, if_neg (by omega)]

theorem coeff_fracPowSeries_X (r : ℂ) (n : ℕ) :
    PowerSeries.coeff n (fracPowSeries X r) = if n = 0 then 1 else 0 := by
  have hrev : (X : ℂ[X]).reverse = 1 := by
    have := reverse_X_mul (1 : ℂ[X])
    rwa [mul_one, ← C_1, reverse_C, C_1] at this
  rw [fracPowSeries, hrev,
    show ((1 : ℂ[X]) : PowerSeries ℂ) - 1 = PowerSeries.C 0 * PowerSeries.X ^ 2 by simp,
    coeff_subst_C_mul_X_sq]
  rcases n with _ | _ | n
  · simp
  · simp
  · have hn : n + 1 + 1 ≠ 0 := by omega
    rw [if_neg hn]
    split_ifs
    · rw [zero_pow (by omega), zero_mul]
    · rfl

/-- The Airy curve `x = ζ² + t`, `y = ζ` of Eq. (10-53). Its `Q` has degree 2, so as a minimal
model in the convention `deg Q = q`, `deg P = p` it is `(p, q) = (1, 2)`. -/
def airy (t : ℂ) : MinimalModelCurve 1 2 where
  Q := X ^ 2 + C t
  P := X
  degree_Q := by compute_degree!
  degree_P := by compute_degree!
  t₁ := t
  poisson := by
    refine Polynomial.funext fun z => ?_
    simp only [derivative_add, derivative_X_pow, derivative_C, derivative_X, eval_sub, eval_mul,
      eval_C, eval_pow, eval_X, eval_add, eval_zero, eval_one, Nat.cast_ofNat, Nat.cast_one]
    ring

/-- Test (10-52): the Airy minimal model has curve `E(x, y) = y² + t₁ - x`. -/
theorem eval_spectralCurve_airy (t a b : ℂ) :
    MvPolynomial.eval ![a, b] (airy t).spectralCurve = b ^ 2 + t - a := by
  show MvPolynomial.eval ![a, b] (singularSpectralCurve (X ^ 2 + C t) X) = _
  rw [eval_singularSpectralCurve, natDegree_X_pow_add_C, natDegree_X,
    resultant_X_sub_C_right _ _ _ (by compute_degree)]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_C]
  ring

/-- The Poisson equation pins the time: a `(1, 2)` model with `Q = ζ² + c`, `P = ζ` has `t₁ = c`
(Eq. (10-53)). -/
theorem t₁_eq_of_airy (M : MinimalModelCurve 1 2) (c : ℂ) (hQ : M.Q = X ^ 2 + C c)
    (hP : M.P = X) : M.t₁ = c := by
  have h := congrArg (Polynomial.eval 0) M.poisson
  rw [hQ, hP] at h
  simp only [derivative_add, derivative_X_pow, derivative_C, derivative_X, eval_sub, eval_mul,
    eval_C, eval_pow, eval_X, eval_add, eval_zero, eval_one, Nat.cast_ofNat, Nat.cast_one] at h
  linear_combination (-1 / 2 : ℂ) * h

/-- Non-instance: `Q = ζ²`, `P = ζ³ + ζ²` violates the Poisson equation (`q Q P' - p P Q' = -2ζ³`
is not constant), so it is not a `(3, 2)` minimal model. -/
theorem not_exists_X_sq_X_cube_add (M : MinimalModelCurve 3 2) :
    ¬ (M.Q = X ^ 2 ∧ M.P = X ^ 3 + X ^ 2) := by
  rintro ⟨hQ, hP⟩
  have h0 := congrArg (Polynomial.eval 0) M.poisson
  have h1 := congrArg (Polynomial.eval 1) M.poisson
  rw [hQ, hP] at h0 h1
  simp only [derivative_add, derivative_X_pow, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
    eval_add, Nat.cast_ofNat] at h0 h1
  have : (2 : ℂ) = 0 := by linear_combination h0 - h1
  norm_num at this

theorem eq_quadratic (F : ℂ[X]) (h : F.natDegree = 2) :
    F = C (F.coeff 2) * X ^ 2 + C (F.coeff 1) * X + C (F.coeff 0) := by
  conv_lhs => rw [F.as_sum_range_C_mul_X_pow, h]
  simp [Finset.sum_range_succ]
  ring

/-- Degenerate `p = q ≥ 2`, at `p = q = 2`: the Poisson law forces `t₁ = 0` (the Wronskian of two
quadratics is constant only when it vanishes). -/
theorem t₁_eq_zero_of_two_two (M : MinimalModelCurve 2 2) : M.t₁ = 0 := by
  have hQ := eq_quadratic M.Q (natDegree_eq_of_degree_eq_some M.degree_Q)
  have hP := eq_quadratic M.P (natDegree_eq_of_degree_eq_some M.degree_P)
  have ha : M.Q.coeff 2 ≠ 0 := coeff_ne_zero_of_eq_degree M.degree_Q
  have e0 := congrArg (eval 0) M.poisson
  have e1 := congrArg (eval 1) M.poisson
  have e2 := congrArg (eval (-1)) M.poisson
  rw [hQ, hP] at e0 e1 e2
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    eval_sub, eval_mul, eval_add, eval_C, eval_pow, eval_X, eval_zero, eval_one,
    Nat.cast_ofNat] at e0 e1 e2
  set a := M.Q.coeff 2
  set b := M.Q.coeff 1
  set c := M.Q.coeff 0
  have h : a * M.t₁ = 0 := by
    linear_combination (-(a / 3) + c / 3) * e0 + (-(c / 6) + b / 12) * e1 +
      (-(c / 6) - b / 12) * e2
  exact (mul_eq_zero.mp h).resolve_left ha

/-- The `(1, 1)` model `Q = ζ`, `P = ζ + 1`: here `q Q P' - p P Q' = -1 = t₁`. -/
def curve11 : MinimalModelCurve 1 1 where
  Q := X
  P := X + 1
  degree_Q := by compute_degree!
  degree_P := by compute_degree!
  t₁ := -1
  poisson := by
    refine Polynomial.funext fun z => ?_
    simp only [derivative_add, derivative_X, derivative_one, eval_sub, eval_mul, eval_C, eval_X,
      eval_add, eval_one, eval_zero, Nat.cast_one]
    ring

/-- Degenerate `p = q = 1`: unlike `p = q ≥ 2`, the Poisson law does not force `t₁ = 0`. -/
theorem exists_t₁_ne_zero_of_one_one : ∃ M : MinimalModelCurve 1 1, M.t₁ ≠ 0 :=
  ⟨curve11, by norm_num [curve11]⟩

/-- Pure gravity at `v = 1` (`Q = ζ² - 2`) is in the normalised gauge `Q₁ = 0`, `Q₀ = -2 Q₂`. -/
theorem isNormalized_pureGravity_one : (MinimalModelCurve.pureGravity 1).IsNormalized := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp [MinimalModelCurve.pureGravity]

/-- The Airy model `Q = ζ² + t` is normalised exactly when `t = -2` (`Q₀ = -q Q_q`, `q = 2`). -/
theorem isNormalized_airy_iff (t : ℂ) : (airy t).IsNormalized ↔ t = -2 := by
  simp [MinimalModelCurve.IsNormalized, airy]

/-- The `(2, 1)` model `Q = ζ`, `P = ζ² - 1`: here `q Q P' - p P Q' = 2 = 2 t₁` with `t₁ = 1`. -/
def curve21 : MinimalModelCurve 2 1 where
  Q := X
  P := X ^ 2 - 1
  degree_Q := by compute_degree!
  degree_P := by compute_degree!
  t₁ := 1
  poisson := by
    refine Polynomial.funext fun z => ?_
    simp only [derivative_sub, derivative_X_pow, derivative_one, derivative_X, eval_sub,
      eval_mul, eval_C, eval_pow, eval_X, eval_one, eval_zero, Nat.cast_ofNat, Nat.cast_one]
    ring

/-- Degenerate `q = 1`, outside the source: the `(10-46)` consequence `P_{p-2} = -p P_p` needs
`2 ≤ q`. `curve21` is normalised (`Q₀ = 0`, the only gauge imposed at `q = 1`), but
`P₀ = -1 ≠ -2 = -2 P₂`. -/
theorem exists_isNormalized_P_coeff_ne_of_two_one :
    ∃ M : MinimalModelCurve 2 1, M.IsNormalized ∧ M.P.coeff 0 ≠ -2 * M.P.coeff 2 := by
  refine ⟨curve21, ⟨fun _ => ?_, fun h => absurd h (by norm_num)⟩, ?_⟩
  · simp only [curve21, Nat.sub_self, coeff_X_zero]
  · simp only [curve21, coeff_sub, coeff_X_pow, coeff_one]
    norm_num

/-- `(Q^{q/q})₊ = Q`: the polynomial part of `(ζ² - c)^{2/2}` is `ζ² - c`. -/
theorem fracPowPosPart_X_sq_sub_C (c : ℂ) : fracPowPosPart (X ^ 2 - C c) 2 = X ^ 2 - C c := by
  have hdeg : (X ^ 2 - C c : ℂ[X]).natDegree = 2 := by compute_degree!
  have c0 := coeff_fracPowSeries_X_sq_sub_C c ((2 : ℕ) / (2 : ℕ)) 0
  have c1 := coeff_fracPowSeries_X_sq_sub_C_odd c ((2 : ℕ) / (2 : ℕ)) 0
  have c2 := coeff_fracPowSeries_X_sq_sub_C c ((2 : ℕ) / (2 : ℕ)) 1
  rw [Nat.mul_zero] at c0
  rw [Nat.mul_zero, Nat.zero_add] at c1
  rw [Nat.mul_one] at c2
  rw [fracPowPosPart, hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    c0, c1, c2]
  refine Polynomial.funext fun z => ?_
  simp
  ring

/-- Failing case `q < 2`: there is no deformed model at `q = 0` or at `q = 1`, by the field
`two_le_q`. Eq. (10-49) names `t₁` among the `q - 1` parameters `t₁, …, t_{q-1}` of `Q`; the page
prints no range, and `2 ≤ q` is the reading taken in the structure. -/
theorem isEmpty_deformed_of_lt_two (p q : ℕ) (hq : q < 2) : IsEmpty (DeformedMinimalModel p q) :=
  ⟨fun M => absurd M.two_le_q (by omega)⟩

/-- `(Q^{1/2})₊ = ζ` for `Q = ζ² - c`. -/
theorem fracPowPosPart_X_sq_sub_C_one (c : ℂ) : fracPowPosPart (X ^ 2 - C c) 1 = X := by
  have hdeg : (X ^ 2 - C c : ℂ[X]).natDegree = 2 := by compute_degree!
  have c0 := coeff_fracPowSeries_X_sq_sub_C c ((1 : ℕ) / (2 : ℕ)) 0
  have c1 := coeff_fracPowSeries_X_sq_sub_C_odd c ((1 : ℕ) / (2 : ℕ)) 0
  rw [Nat.mul_zero] at c0
  rw [Nat.mul_zero, Nat.zero_add] at c1
  rw [fracPowPosPart, hdeg, Finset.sum_range_succ, Finset.sum_range_one, c0, c1]
  refine Polynomial.funext fun z => ?_
  simp

/-- A deformed `(2, 2)` model with the time `t₂ = t`: `Q = ζ² - c`, `t₁ = 0` (Eq. (10-49) at
`k = 1`: `Q^{2/2} = Q` has no `ζ⁻¹` term), every other time zero. `p = q = 2` is a term of the
structure and not a coprime pair. It is here to read the index of the times in Eq. (10-50) on a
model whose `t_q` is not zero. -/
def deformedTwoTwo (c t : ℂ) : DeformedMinimalModel 2 2 where
  time := fun k => if k = 2 then t else 0
  time_eq_zero := fun k hk => if_neg (by omega)
  Q := X ^ 2 - C c
  monic := by monicity!
  natDegree_Q := by compute_degree!
  two_le_q := le_refl 2
  coeff_Q := by simp
  negPart := fun k hk hk2 => by
    obtain rfl : k = 1 := by omega
    rw [show (2 + 1 : ℕ) = 2 * 1 + 1 from rfl, coeff_fracPowSeries_X_sq_sub_C_odd,
      Finset.Icc_eq_empty (show ¬ (1 ≤ 2 - 2) by norm_num)]
    simp

/-- Test (10-50) at `p = q = 2`: `P = (Q^{2/2})₊ - ((1+q)/q) t_{q+1-1} (Q^{1/2})₊
= ζ² - c - (3/2) t₂ ζ`. The `j = 1` term carries the time `t_{q+j-1} = t₂`, not `t₃`. -/
theorem deformedTwoTwo_P (c t : ℂ) :
    (deformedTwoTwo c t).P = X ^ 2 - C c - C (3 / 2 * t) * X := by
  have hP : (deformedTwoTwo c t).P = fracPowPosPart (deformedTwoTwo c t).Q 2 -
      ∑ j ∈ Finset.Icc (1 : ℕ) (2 - 1),
        C (((j : ℂ) + ((2 : ℕ) : ℂ)) / ((2 : ℕ) : ℂ) * (deformedTwoTwo c t).time (2 + j - 1)) *
          fracPowPosPart (deformedTwoTwo c t).Q j :=
    rfl
  have ht : (deformedTwoTwo c t).time (2 + 1 - 1) = t := by simp [deformedTwoTwo]
  have hQ : (deformedTwoTwo c t).Q = X ^ 2 - C c := rfl
  rw [hP, show Finset.Icc (1 : ℕ) (2 - 1) = {1} from rfl, Finset.sum_singleton, ht, hQ,
    fracPowPosPart_X_sq_sub_C, fracPowPosPart_X_sq_sub_C_one]
  refine Polynomial.funext fun z => ?_
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- `(ζ^{-q} ζ^q)^r = 1`: the series `fracPowSeries (ζ^q) r` is the constant `1`. -/
theorem coeff_fracPowSeries_X_pow (q : ℕ) (r : ℂ) (n : ℕ) :
    PowerSeries.coeff n (fracPowSeries ((X : ℂ[X]) ^ q) r) = if n = 0 then 1 else 0 := by
  have hrev : ((X : ℂ[X]) ^ q).reverse = 1 := by
    have := reverse_X_pow_mul (1 : ℂ[X]) q
    rwa [mul_one, ← C_1, reverse_C, C_1] at this
  rw [fracPowSeries, hrev,
    show ((1 : ℂ[X]) : PowerSeries ℂ) - 1 = PowerSeries.C 0 * PowerSeries.X ^ 2 by simp,
    coeff_subst_C_mul_X_sq]
  rcases n with _ | _ | n
  · simp
  · simp
  · have hn : n + 1 + 1 ≠ 0 := by omega
    rw [if_neg hn]
    split_ifs
    · rw [zero_pow (by omega), zero_mul]
    · rfl

/-- The deformed `(4, 3)` model with `Q = ζ³` and every time zero: the Ising data
`Q = ζ³ - 3vζ - 3w` of Eq. (10-56) at `v = w = 0`. The structure still has a term at `(4, 3)`. -/
def deformedMonomialFourThree : DeformedMinimalModel 4 3 where
  time := fun _ => 0
  time_eq_zero := fun _ _ => rfl
  Q := X ^ 3
  monic := monic_X_pow 3
  natDegree_Q := natDegree_X_pow 3
  two_le_q := by norm_num
  coeff_Q := by simp
  negPart := by
    intro k _ _
    rw [coeff_fracPowSeries_X_pow, if_neg (by omega)]
    simp

/-- The structure has a term at `(p, q) = (4, 3)`. -/
theorem nonempty_deformed_four_three : Nonempty (DeformedMinimalModel 4 3) :=
  ⟨deformedMonomialFourThree⟩

/-- Test (10-54): the pure-gravity data `Q = ζ² - 2v`, `t₁ = 3v²`, `t₂ = t₃ = 0` solve
Eq. (10-49) and give `P = ζ³ - 3vζ`. -/
theorem exists_deformed_pureGravity (v : ℂ) :
    ∃ M : DeformedMinimalModel 3 2, M.Q = X ^ 2 - C (2 * v) ∧ M.time 1 = 3 * v ^ 2 ∧
      (∀ k, k ≠ 1 → M.time k = 0) ∧ M.P = X ^ 3 - C (3 * v) * X := by
  have hdeg : (X ^ 2 - C (2 * v) : ℂ[X]).natDegree = 2 := by compute_degree!
  let M : DeformedMinimalModel 3 2 :=
    { time := fun k => if k = 1 then 3 * v ^ 2 else 0
      time_eq_zero := fun k hk => if_neg (by omega)
      Q := X ^ 2 - C (2 * v)
      monic := by monicity!
      natDegree_Q := hdeg
      two_le_q := le_refl 2
      coeff_Q := by simp
      negPart := fun k hk hk2 => by
        obtain rfl : k = 1 := by omega
        rw [show (3 + 1 : ℕ) = 2 * 2 from rfl, coeff_fracPowSeries_X_sq_sub_C, choose_two_eq,
          Finset.Icc_eq_empty (show ¬ (1 ≤ 2 - 2) by norm_num)]
        simp
        ring }
  refine ⟨M, rfl, by simp [M], fun k hk => if_neg hk, ?_⟩
  have hP : M.P = fracPowPosPart M.Q 3 - ∑ j ∈ Finset.Icc (1 : ℕ) (3 - 1),
      C (((j : ℂ) + ((2 : ℕ) : ℂ)) / ((2 : ℕ) : ℂ) * M.time (2 + j - 1)) * fracPowPosPart M.Q j :=
    rfl
  have hsum : ∑ j ∈ Finset.Icc (1 : ℕ) (3 - 1),
      C (((j : ℂ) + ((2 : ℕ) : ℂ)) / ((2 : ℕ) : ℂ) * M.time (2 + j - 1)) * fracPowPosPart M.Q j
        = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have : 2 + j - 1 ≠ 1 := by simp at hj; omega
    show C (_ * (if 2 + j - 1 = 1 then 3 * v ^ 2 else 0)) * _ = 0
    rw [if_neg this, mul_zero, map_zero, zero_mul]
  have c0 := coeff_fracPowSeries_X_sq_sub_C (2 * v) ((3 : ℕ) / (2 : ℕ)) 0
  have c1 := coeff_fracPowSeries_X_sq_sub_C_odd (2 * v) ((3 : ℕ) / (2 : ℕ)) 0
  have c2 := coeff_fracPowSeries_X_sq_sub_C (2 * v) ((3 : ℕ) / (2 : ℕ)) 1
  have c3 := coeff_fracPowSeries_X_sq_sub_C_odd (2 * v) ((3 : ℕ) / (2 : ℕ)) 1
  rw [Nat.mul_zero] at c0
  rw [Nat.mul_zero, Nat.zero_add] at c1
  rw [Nat.mul_one] at c2 c3
  rw [hP, hsum, sub_zero]
  show fracPowPosPart (X ^ 2 - C (2 * v)) 3 = _
  rw [fracPowPosPart, hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, c0, c1, c2, c3]
  refine Polynomial.funext fun z => ?_
  simp
  ring

/-- Test (10-62) at `q = 1`: `E_(2,1)(x, y) = T₂(x) - T₁(y) = x² - 2 - y` with the monic
Chebyshev polynomials. -/
theorem eval_unitaryMinimalModelCurve_one (a b : ℂ) :
    MvPolynomial.eval ![a, b] (unitaryMinimalModelCurve 1) = a ^ 2 - 2 - b := by
  have h1 : Chebyshev.C ℂ ((1 : ℕ) : ℤ) = X := by simp
  have h2 : Chebyshev.C ℂ (((1 : ℕ) : ℤ) + 1) = X ^ 2 - 2 := by simpa using Chebyshev.C_two ℂ
  have hd : (X ^ 2 - 2 : ℂ[X]).natDegree = 2 := by compute_degree!
  rw [unitaryMinimalModelCurve, h1, h2, eval_singularSpectralCurve, natDegree_X, hd,
    resultant_X_sub_C_left _ _ _ (by compute_degree)]
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]

/-- At `q = 2` the unitary model is pure gravity at `v = 1`: `T₂ = ζ² - 2`, `T₃ = ζ³ - 3ζ`. -/
theorem unitaryMinimalModelCurve_two :
    unitaryMinimalModelCurve 2 = (MinimalModelCurve.pureGravity 1).spectralCurve := by
  have h2 : Chebyshev.C ℂ ((2 : ℕ) : ℤ) = X ^ 2 - 2 := by simpa using Chebyshev.C_two ℂ
  have h3 : Chebyshev.C ℂ (((2 : ℕ) : ℤ) + 1) = X ^ 3 - 3 * X := by
    have := Chebyshev.C_add_two ℂ 1
    norm_num at this ⊢
    rw [this, Chebyshev.C_two]
    ring
  have hQ : (MinimalModelCurve.pureGravity 1).Q = X ^ 2 - 2 := by
    show X ^ 2 - C (2 * 1) = _
    rw [mul_one, map_ofNat]
  have hP : (MinimalModelCurve.pureGravity 1).P = X ^ 3 - 3 * X := by
    show X ^ 3 - C (3 * 1) * X = _
    rw [mul_one, map_ofNat]
  rw [unitaryMinimalModelCurve, h2, h3, MinimalModelCurve.spectralCurve, hQ, hP]

/-- Test (10-55), up to the overall sign of the resultant convention:
`E_(3,2)(x, y) = y² - (x³ - 3v² x + 2v³)`. -/
theorem eval_spectralCurve_pureGravity (v a b : ℂ) :
    MvPolynomial.eval ![a, b] (MinimalModelCurve.pureGravity v).spectralCurve =
      b ^ 2 - (a ^ 3 - 3 * v ^ 2 * a + 2 * v ^ 3) := by
  show MvPolynomial.eval ![a, b] (singularSpectralCurve (X ^ 2 - C (2 * v)) (X ^ 3 - C (3 * v) * X))
    = _
  have hQ : (X ^ 2 - C (2 * v) : ℂ[X]).natDegree = 2 := by compute_degree!
  have hP : (X ^ 3 - C (3 * v) * X : ℂ[X]).natDegree = 3 := by compute_degree!
  have hf : (X ^ 2 - C (2 * v) - C a : ℂ[X]).natDegree ≤ 2 := by compute_degree
  have hc2 : (X ^ 2 - C (2 * v) - C a : ℂ[X]).coeff 2 = 1 := by simp
  have hsplit : (X ^ 3 - C (3 * v) * X - C b : ℂ[X]) =
      (C (a - v) * X - C b) + (X ^ 2 - C (2 * v) - C a) * X := by
    simp only [map_sub, map_mul, map_ofNat]
    ring
  rw [eval_singularSpectralCurve, hQ, hP, hsplit,
    resultant_add_mul_right _ _ _ _ _ (by simp) hf, show (3 : ℕ) = 1 + 2 from rfl,
    resultant_add_right_deg (k := 2) (n := 1), hc2]
  · by_cases hc : a - v = 0
    · have hav : a = v := sub_eq_zero.mp hc
      subst hav
      rw [hc, map_zero, zero_mul, zero_sub, ← map_neg, resultant_C_right, hc2]
      ring
    · have hlin : C (a - v) * X - C b = C (a - v) * (X - C (b / (a - v))) := by
        rw [mul_sub, ← map_mul, mul_div_assoc', mul_div_cancel_left₀ b hc]
      rw [hlin, resultant_C_mul_right, resultant_X_sub_C_right _ _ _ hf]
      simp only [eval_sub, eval_pow, eval_X, eval_C]
      field_simp
      ring
  · compute_degree

/-- The rescaling `ζ = √v p` of §10.6: `x = v (p² - 2)` and `y = v^{3/2} (p³ - 3p)`. -/
theorem pureGravity_comp_rescale (v s : ℂ) (hs : s ^ 2 = v) :
    (MinimalModelCurve.pureGravity v).Q.comp (C s * X) = C v * (X ^ 2 - 2) ∧
      (MinimalModelCurve.pureGravity v).P.comp (C s * X) = C (s ^ 3) * (X ^ 3 - 3 * X) := by
  subst hs
  constructor <;> refine Polynomial.funext fun z => ?_ <;>
    simp [MinimalModelCurve.pureGravity] <;> ring

/-- The `(3, 2)` pure-gravity minimal model at `v = 1`: `Q = T₂(ζ) = ζ² - 2`,
`P = T₃(ζ) = ζ³ - 3ζ`, `t₁ = 3` — Eynard–Orantin's Eq. (10-54) at `v = 1`, i.e. the unitary
`(3, 2)` model of Eq. (10-62) with the monic Chebyshev polynomials. Not degenerate: `deg Q = 2`,
`deg P = 3`, and `x = ζ² - 2` has the branch point `ζ = 0`. -/
def chebyshev32 : MinimalModelCurve 3 2 where
  Q := X ^ 2 - 2
  P := X ^ 3 - 3 * X
  degree_Q := by compute_degree!
  degree_P := by compute_degree!
  t₁ := 3
  poisson := by
    refine Polynomial.funext fun z => ?_
    simp only [derivative_sub, derivative_mul, derivative_X_pow, derivative_X,
      derivative_ofNat, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_zero,
      eval_one, eval_ofNat, Nat.cast_ofNat]
    ring

/-- `chebyshev32` is the Chebyshev pair `Q = T₂`, `P = T₃` (Mathlib's `Chebyshev.C`). -/
theorem chebyshev32_Q_P :
    chebyshev32.Q = Chebyshev.C ℂ 2 ∧ chebyshev32.P = Chebyshev.C ℂ 3 := by
  have h3 : Chebyshev.C ℂ 3 = X ^ 3 - 3 * X := by
    have := Chebyshev.C_add_two ℂ 1
    norm_num at this
    rw [this, Chebyshev.C_two]
    ring
  refine ⟨?_, ?_⟩
  · show (X ^ 2 - 2 : ℂ[X]) = _
    rw [Chebyshev.C_two]
  · show (X ^ 3 - 3 * X : ℂ[X]) = _
    rw [h3]

/-- Test (10-62)-(10-63) at `q = 2`: the spectral curve of `chebyshev32` is the unitary `(3, 2)`
curve `Res_ζ(T₂(ζ) - x, T₃(ζ) - y)`. -/
theorem chebyshev32_spectralCurve : chebyshev32.spectralCurve = unitaryMinimalModelCurve 2 := by
  rw [unitaryMinimalModelCurve_two]
  show singularSpectralCurve (X ^ 2 - 2) (X ^ 3 - 3 * X) =
    singularSpectralCurve (X ^ 2 - C (2 * 1)) (X ^ 3 - C (3 * 1) * X)
  simp only [mul_one, map_ofNat]

/-- Test (10-55) at `v = 1`: `E_(3,2)(x, y) = y² - (x³ - 3x + 2)` for `chebyshev32`. -/
theorem eval_spectralCurve_chebyshev32 (a b : ℂ) :
    MvPolynomial.eval ![a, b] chebyshev32.spectralCurve = b ^ 2 - (a ^ 3 - 3 * a + 2) := by
  rw [chebyshev32_spectralCurve, unitaryMinimalModelCurve_two, eval_spectralCurve_pureGravity]
  ring

/-- The Airy curve `x = ζ²`, `y = ζ` of Eq. (10-53) at `t₁ = 0`: the `(1, 2)` minimal model (in
the module's convention `deg Q = q = 2`, `deg P = p = 1`). The parameter `p = 1` is the honest
degree of `y = ζ`, not a degeneracy: `x = ζ²` has degree 2 and the branch point `ζ = 0`. -/
def airyZero : MinimalModelCurve 1 2 := airy 0

/-- The Airy curve is not a point — `x = ζ²` has degree 2 and `dx/dζ = 2ζ` vanishes at
`ζ = 0`, the branch point of Eq. (10-53). -/
theorem airy_natDegree_Q_branch (t : ℂ) :
    (airy t).Q.natDegree = 2 ∧ (derivative (airy t).Q).eval 0 = 0 :=
  ⟨natDegree_eq_of_degree_eq_some (airy t).degree_Q, by simp [airy]⟩

/-- Test (10-52) at `t₁ = 0`: `airyZero` has curve `y² - x`. -/
theorem eval_spectralCurve_airyZero (a b : ℂ) :
    MvPolynomial.eval ![a, b] airyZero.spectralCurve = b ^ 2 - a := by
  rw [airyZero, eval_spectralCurve_airy]
  ring

/-- The pure-gravity data of Eq. (10-54) as a `(3, 2)` minimal model with times: `Q = ζ² - 2v`,
`t₁ = 3v²`, `t₂ = t₃ = 0`. Eq. (10-49) at `k = 1` reads `(2v)² · C(3/2, 2) = 3v²/2 = t₁/2`: the
`ζ⁻¹`-coefficient of `(ζ² - 2v)^{3/2}` is `t₁/2` (binomial coefficient `C(3/2, 2) = 3/8`). -/
def deformedPureGravity (v : ℂ) : DeformedMinimalModel 3 2 where
  time := fun k => if k = 1 then 3 * v ^ 2 else 0
  time_eq_zero := fun k hk => if_neg (by omega)
  Q := X ^ 2 - C (2 * v)
  monic := by monicity!
  natDegree_Q := by compute_degree!
  two_le_q := le_refl 2
  coeff_Q := by simp
  negPart := fun k hk hk2 => by
    obtain rfl : k = 1 := by omega
    rw [show (3 + 1 : ℕ) = 2 * 2 from rfl, coeff_fracPowSeries_X_sq_sub_C, choose_two_eq,
      Finset.Icc_eq_empty (show ¬ (1 ≤ 2 - 2) by norm_num)]
    simp
    ring

/-- The deformed pure-gravity model at `v = 1`: `Q = ζ² - 2 = T₂(ζ)`, `t₁ = 3`, all other times
zero; a closed term of `DeformedMinimalModel 3 2`. Not degenerate: `Q` has degree 2 and the
model's `P = ζ³ - 3ζ` has degree 3 (`deformedPureGravity_P`). -/
def deformedPureGravityOne : DeformedMinimalModel 3 2 := deformedPureGravity 1

/-- Test (10-50) on the data (10-54): `P = (Q^{3/2})₊ = ζ³ - 3vζ` — the time `t₂ = t₃ = 0`
sum of Eq. (10-50) vanishes and the polynomial part of `(ζ² - 2v)^{3/2}` is `ζ³ - 3vζ`. -/
theorem deformedPureGravity_P (v : ℂ) :
    (deformedPureGravity v).P = X ^ 3 - C (3 * v) * X := by
  have hdeg : (X ^ 2 - C (2 * v) : ℂ[X]).natDegree = 2 := by compute_degree!
  have hP : (deformedPureGravity v).P = fracPowPosPart (deformedPureGravity v).Q 3 -
      ∑ j ∈ Finset.Icc (1 : ℕ) (3 - 1),
        C (((j : ℂ) + ((2 : ℕ) : ℂ)) / ((2 : ℕ) : ℂ) * (deformedPureGravity v).time (2 + j - 1)) *
          fracPowPosPart (deformedPureGravity v).Q j :=
    rfl
  have hsum : ∑ j ∈ Finset.Icc (1 : ℕ) (3 - 1),
      C (((j : ℂ) + ((2 : ℕ) : ℂ)) / ((2 : ℕ) : ℂ) * (deformedPureGravity v).time (2 + j - 1)) *
        fracPowPosPart (deformedPureGravity v).Q j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have : 2 + j - 1 ≠ 1 := by simp at hj; omega
    show C (_ * (if 2 + j - 1 = 1 then 3 * v ^ 2 else 0)) * _ = 0
    rw [if_neg this, mul_zero, map_zero, zero_mul]
  have c0 := coeff_fracPowSeries_X_sq_sub_C (2 * v) ((3 : ℕ) / (2 : ℕ)) 0
  have c1 := coeff_fracPowSeries_X_sq_sub_C_odd (2 * v) ((3 : ℕ) / (2 : ℕ)) 0
  have c2 := coeff_fracPowSeries_X_sq_sub_C (2 * v) ((3 : ℕ) / (2 : ℕ)) 1
  have c3 := coeff_fracPowSeries_X_sq_sub_C_odd (2 * v) ((3 : ℕ) / (2 : ℕ)) 1
  rw [Nat.mul_zero] at c0
  rw [Nat.mul_zero, Nat.zero_add] at c1
  rw [Nat.mul_one] at c2 c3
  rw [hP, hsum, sub_zero]
  show fracPowPosPart (X ^ 2 - C (2 * v)) 3 = _
  rw [fracPowPosPart, hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, c0, c1, c2, c3]
  refine Polynomial.funext fun z => ?_
  simp
  ring

/-- The times of the deformed pure-gravity model are `t₁ = 3v²` and nothing else. -/
theorem deformedPureGravity_time (v : ℂ) :
    (deformedPureGravity v).time 1 = 3 * v ^ 2 ∧
      ∀ k, k ≠ 1 → (deformedPureGravity v).time k = 0 :=
  ⟨by simp [deformedPureGravity], fun _ hk => by simp [deformedPureGravity, hk]⟩

/-- Test (§10.3.2): the deformed pure-gravity model has the same spectral curve as the
undeformed pure-gravity model of Eq. (10-54). -/
theorem deformedPureGravity_spectralCurve (v : ℂ) :
    (deformedPureGravity v).spectralCurve = (MinimalModelCurve.pureGravity v).spectralCurve := by
  show singularSpectralCurve (X ^ 2 - C (2 * v)) (deformedPureGravity v).P =
    singularSpectralCurve (X ^ 2 - C (2 * v)) (X ^ 3 - C (3 * v) * X)
  rw [deformedPureGravity_P]

/-- Test (10-55) at `v = 1` for the closed deformed model: `E(x, y) = y² - (x³ - 3x + 2)`. -/
theorem eval_spectralCurve_deformedPureGravityOne (a b : ℂ) :
    MvPolynomial.eval ![a, b] deformedPureGravityOne.spectralCurve =
      b ^ 2 - (a ^ 3 - 3 * a + 2) := by
  rw [deformedPureGravityOne, deformedPureGravity_spectralCurve, eval_spectralCurve_pureGravity]
  ring

/-- The deformed pure-gravity `(3, 2)` model at `v = 1` (`deformedPureGravityOne`) under a short
name: `Q = ζ² - 2`, `t₁ = 3`, `P = ζ³ - 3ζ`, curve
`y² - (x³ - 3x + 2)` (`eval_spectralCurve_deformedPG`). A closed, non-degenerate term.
Catalogue: qt-def-p-q-minimal-model-with-times-deformed-minimal-model. -/
def deformedPG : DeformedMinimalModel 3 2 := deformedPureGravityOne

/-- Test (10-55) at `v = 1` for `deformedPG`: `E(x, y) = y² - (x³ - 3x + 2)`, so the witness is
the genuine pure-gravity curve (non-zero `t₁ = 3`, `deg Q = 2`, `deg P = 3`). -/
theorem eval_spectralCurve_deformedPG (a b : ℂ) :
    MvPolynomial.eval ![a, b] deformedPG.spectralCurve = b ^ 2 - (a ^ 3 - 3 * a + 2) :=
  eval_spectralCurve_deformedPureGravityOne a b

end TopologicalRecursion.MinimalModelSanity
