import Canon.KnotResurgence.QDifference
import Canon.Lemmas.FurtherTheory.KnotResurgence.FiveTwoExpansion
import Canon.Lemmas.KnotResurgence.CasoratianBasis
import Canon.Lemmas.FurtherTheory.KnotResurgence.FigureEightMatrix
import Canon.Lemmas.FurtherTheory.KnotResurgence.FiveTwoDescendant
import Canon.Lemmas.FurtherTheory.KnotResurgence.FiveTwoMatrix
import Canon.Lemmas.QHolonomic.Action
import Canon.Published3.Algebra.IntegerPochhammer
import Canon.QHolonomic.OneVariable
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Tests: q-difference equations and deformed sums

* `J(N) = q^N` has the minimal recursion `J(N + 1) = q J(N)`, `J(N) = q^(N(N-1)/2)` one with the
  coefficient `x`; the zero coefficients are no recursion, and a recursion padded by a zero is not
  minimal; `q^N` at even colours alone has a minimal recursion of order two and none of order one;
* some recursion exists exactly when the function is `q`-holonomic;
* `q^m` and `q^(m(m-1)/2)` solve these equations at every nome, and at all integers `m`;
* the q-series `G⁰` solves the second order equation of the figure-eight knot inside the disc;
* the deformed sum of the figure-eight knot has the summand
  `(-1)^n p^(n(n+1)/2 + k n) / (p; p)_n^2` at `ε = 0`;
* the sums `F_{A,B}` of the state integrals are deformed sums, and for `(A, B) = (2, 3)` their
  series at `ε = 0` is `H⁺₀`, a solution of the equation of the knot `5₂`, with the printed
  expansion;
* at the inverse nome and at `x⁻¹` the summand of `F_{A,B}` is that of the deformed sum with
  `B - A` for `A`, and a factor obeys its functional equation in `L`, at every `ε`;
* at every `ε` the summand of `F_{A,B}` is the term `(-x)^(A n) q^(A n(n+1)/2) / (q x; q)_n^B` of
  the series of the state integral at `x = e^ε`, times `q^(k n) x^k`; the prefactor is
  `((q x; q)_∞ / (q; q)_∞)^B` for `|q| < 1`, with `(q x; q)_∞` continued to `1 / (x; q⁻¹)_∞` for
  `|q| > 1`, and it is `1` at `ε = 0`;
* the value of a factor is `1 / (p x; p)_L` at every integer `L`; times `(p x; p)_∞ / (p; p)_∞`
  it is `φ_L / (p; p)_L`, with the Lambert sums `E₁⁽ⁿ⁾` as first derivatives;
* the derivatives of the deformed sums of `5₂` begin as GGM print `H⁺ j` inside the unit circle and
  `H⁻ j` at the inverse nomes, and in every order the summands have the symmetry `(-1)^j`; the
  summands of the descendants of the Kashaev invariant of `4₁` are deformed ones;
* `p^k` and `k p^k` are the first two derivatives of `p^k e^(k ε)`; a total with a pole at `ε = 0`
  has none, and as there are only countably many lists of sums some families are derivatives of
  none;
* a fundamental system gives all solutions on every stretch free of singular arguments, is a
  basis with nowhere vanishing Casoratian where there are none, and past a singular argument its
  Casoratian vanishes only where those of all solutions do;
* `1`, `k` are fundamental for the second difference in both regimes, `p^k` for `y(k+1) = q y(k)`
  in the regime `|q| < 1` alone, and two equal members never are;
* GGM's matrices of `4₁` and `5₂`, with the printed series and signs on both sides of the unit
  circle, are fundamental systems of deformed sums, and so is `q^k`; `2 q^k` outside with `q^k`
  inside, some multiple of `q^k` with any sums, and powers of the inverse nome are none.
-/

noncomputable section

open Complex Filter LaurentPolynomial

open scoped Real Topology

namespace QDifference.Sanity

/-! ### Recursions -/

theorem val_unit_zpow (a n : ℤ) :
    (((isUnit_T (R := ℤ) a).unit ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (a * n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]; ring_nf
  | pred i ih =>
    have h : (((isUnit_T (R := ℤ) a).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-a) :=
      Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, ← T_add, add_neg_cancel, T_zero])
    rw [zpow_sub_one, Units.val_mul, ih, h, ← T_add]; ring_nf

/-- The inner variable is the nome and the outer one `x`. -/
theorem coefficientAt_monomial {R : Type*} [CommRing R] (q x : Rˣ) (n a b : ℤ) :
    coefficientAt q x (C (C n * T a) * T b) = n * (q ^ a : Rˣ) * (x ^ b : Rˣ) := by
  simp [coefficientAt]

/-- The equation `y(k + 1) = q y(k)`. -/
def geometricEquation : Fin (1 + 1) → ℤ[T;T⁻¹][T;T⁻¹] := ![-C (T 1 : ℤ[T;T⁻¹]), 1]

/-- The equation `y(k + 1) = x y(k)`. -/
def triangularEquation : Fin (1 + 1) → ℤ[T;T⁻¹][T;T⁻¹] := ![-T 1, 1]

theorem coefficientAt_geometric {R : Type*} [CommRing R] (q x : Rˣ) :
    coefficientAt q x (geometricEquation 0) = -(q : R) ∧
      coefficientAt q x (geometricEquation 1) = 1 := by
  simp [coefficientAt, geometricEquation]

theorem coefficientAt_triangular {R : Type*} [CommRing R] (q x : Rˣ) :
    coefficientAt q x (triangularEquation 0) = -(x : R) ∧
      coefficientAt q x (triangularEquation 1) = 1 := by
  simp [coefficientAt, triangularEquation]

theorem isRecursion_geometric :
    IsRecursion (fun N => T (4 * (N : ℤ))) geometricEquation := by
  refine ⟨fun h => by simpa [geometricEquation] using congrFun h 1, fun N _ => ?_⟩
  obtain ⟨h0, h1⟩ := coefficientAt_geometric (isUnit_T (R := ℤ) 4).unit
    (isUnit_T (R := ℤ) (4 * (N : ℤ))).unit
  refine (Fin.sum_univ_two _).trans ?_
  simp only [h0, h1, IsUnit.unit_spec, one_mul, neg_mul, ← T_add, Fin.val_zero,
    Fin.val_one, add_zero, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- `x` is `q^N` at the argument of the first term of the recursion. -/
theorem isRecursion_triangular :
    IsRecursion (fun N => T (2 * (N : ℤ) * (N - 1))) triangularEquation := by
  refine ⟨fun h => by simpa [triangularEquation] using congrFun h 1, fun N _ => ?_⟩
  obtain ⟨h0, h1⟩ := coefficientAt_triangular (isUnit_T (R := ℤ) 4).unit
    (isUnit_T (R := ℤ) (4 * (N : ℤ))).unit
  refine (Fin.sum_univ_two _).trans ?_
  simp only [h0, h1, IsUnit.unit_spec, one_mul, neg_mul, ← T_add, Fin.val_zero,
    Fin.val_one, add_zero, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- Only colours `N ≥ 1` count. -/
theorem isRecursion_ignores_zero :
    IsRecursion (fun N => if N = 0 then 0 else T (4 * (N : ℤ))) geometricEquation := by
  refine ⟨isRecursion_geometric.1, fun N hN => ?_⟩
  have h0 : N ≠ 0 := by omega
  refine (Fin.sum_univ_two _).trans ?_
  simpa [h0] using (Fin.sum_univ_two _).symm.trans (isRecursion_geometric.2 N hN)

/-- The colour `N = 1` counts: there the sum is `J 2 = q ^ 2`. -/
theorem not_isRecursion_first_colour :
    ¬ IsRecursion (fun N => if N = 1 then 0 else T (4 * (N : ℤ))) geometricEquation := by
  intro h
  have h2 := (Fin.sum_univ_two _).symm.trans (h.2 1 le_rfl)
  have h3 := (coefficientAt_geometric (isUnit_T (R := ℤ) 4).unit
    (isUnit_T (R := ℤ) (4 * ((1 : ℕ) : ℤ))).unit).2
  exact (isUnit_T (R := ℤ) (4 * 2)).ne_zero (by simpa [h3] using h2)

theorem not_isRecursion_zero : ¬ IsRecursion (fun N => T (4 * (N : ℤ))) (0 : Fin (1 + 1) → _) :=
  fun h => h.1 rfl

theorem not_isRecursion_difference :
    ¬ IsRecursion (fun N => T (4 * (N : ℤ))) (![-1, 1] : Fin (1 + 1) → _) := by
  intro h
  have := congrArg degree (eq_of_sub_eq_zero
    (show (T (4 * 2) : ℤ[T;T⁻¹]) - T (4 * 1) = 0 by
      simpa [coefficientAt, sub_eq_neg_add] using (Fin.sum_univ_two _).symm.trans (h.2 1 le_rfl)))
  norm_num [degree_T] at this

theorem eval₂_four_injective :
    Function.Injective (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨n, P, hP⟩ := exists_T_pow c
  have h : Polynomial.toLaurent (Polynomial.expand ℤ 4 P) = 0 := by
    have h2 := congrArg (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit) hP
    rw [eval₂_toLaurent, map_mul, hc, zero_mul] at h2
    rw [← h2]
    have he : (Polynomial.toLaurent : Polynomial ℤ →+* ℤ[T;T⁻¹]).comp
        (Polynomial.expand ℤ 4).toRingHom = Polynomial.eval₂RingHom (Int.castRingHom ℤ[T;T⁻¹])
          ((isUnit_T (R := ℤ) 4).unit : ℤ[T;T⁻¹]) :=
      Polynomial.ringHom_ext (fun a => by simp) (by simp [Polynomial.toLaurent_X_pow])
    exact DFunLike.congr_fun he P
  have hP0 : P = 0 := Polynomial.expand_injective (by norm_num : 0 < 4)
    (by simpa using Polynomial.toLaurent_injective (h.trans (map_zero _).symm))
  rw [hP0, map_zero, eq_comm] at hP
  exact (isUnit_T _).mul_left_eq_zero.mp hP

/-- A coefficient is determined by its values at `x = q^N` on infinitely many colours. -/
theorem eq_zero_of_coefficientAt_comp_eq_zero {c : ℤ[T;T⁻¹][T;T⁻¹]} {g : ℕ → ℕ}
    (hg : Function.Injective g)
    (h : ∀ k : ℕ,
      coefficientAt (isUnit_T (4 : ℤ)).unit (isUnit_T (4 * (g k : ℤ))).unit c = (0 : ℤ[T;T⁻¹])) :
    c = 0 := by
  obtain ⟨n, P, hP⟩ := exists_T_pow c
  set f := eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit
  have hroot : ∀ k : ℕ, (P.map f).IsRoot (T (4 * (g k : ℤ))) := fun k => by
    have h2 := congrArg (eval₂ f (isUnit_T (R := ℤ) (4 * (g k : ℤ))).unit) hP
    rw [eval₂_toLaurent, map_mul,
      show eval₂ f _ c = 0 from h k, zero_mul, IsUnit.unit_spec] at h2
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact_mod_cast h2
  have hmap : P.map f = 0 := Polynomial.eq_zero_of_infinite_isRoot _
    (Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => (T (4 * (g k : ℤ)) : ℤ[T;T⁻¹]))
      (fun a b hab => hg (by
        have := congrArg degree hab
        simp only [degree_T, WithBot.coe_inj] at this
        omega)) hroot)
  have hP0 : P = 0 := Polynomial.map_injective f eval₂_four_injective
    (hmap.trans (Polynomial.map_zero f).symm)
  rw [hP0, map_zero, eq_comm] at hP
  exact (isUnit_T _).mul_left_eq_zero.mp hP

/-- A coefficient is determined by its values at `x = q^N`, `N ≥ 1`. -/
theorem eq_zero_of_coefficientAt_eq_zero {c : ℤ[T;T⁻¹][T;T⁻¹]}
    (h : ∀ N : ℕ, 1 ≤ N →
      coefficientAt (isUnit_T (4 : ℤ)).unit (isUnit_T (4 * (N : ℤ))).unit c = (0 : ℤ[T;T⁻¹])) :
    c = 0 :=
  eq_zero_of_coefficientAt_comp_eq_zero (fun _ _ hab => Nat.succ_injective hab)
    fun k => h (k + 1) k.succ_pos

/-! ### Recursions and `q`-holonomicity -/

section QHolonomicLink

open QHolonomic QWeylAlgebra

/-- The value at `q = T ^ 4` of a coefficient in `q` lies in the subring of the powers of `q`. -/
theorem eval₂_four_mem (c : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit c ∈ fourthPowerSubring := by
  induction c using LaurentPolynomial.induction_on' with
  | add p p' hp hp' => rw [map_add]; exact add_mem hp hp'
  | C_mul_T n a =>
    rw [map_mul, eval₂_C, eval₂_T, val_unit_zpow]
    exact mul_mem (intCast_mem _ a) (Subring.subset_closure ⟨n, rfl⟩)

theorem exists_eval₂_four_eq (c : fourthPowerSubring) :
    ∃ l, eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit l = c := by
  have h : fourthPowerSubring ≤
      (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit).range := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨T k, by rw [eval₂_T, val_unit_zpow]⟩
  exact h c.2

theorem coe_fourthPower_pow (n : ℕ) :
    ((fourthPower ^ n : fourthPowerSubring) : ℤ[T;T⁻¹]) = T (4 * (n : ℤ)) := by
  simp [fourthPower, T_pow, mul_comm]

theorem exists_isRecursion_of_isQHolonomicFunction {J : ℕ → ℤ[T;T⁻¹]}
    (h : IsQHolonomicFunction J) :
    ∃ r, ∃ a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹], IsRecursion J a := by
  classical
  obtain ⟨P, hP, hP0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    ((span_Q_pow_mul_E_pow (R := fourthPowerSubring) (q := fourthPower) (ι := Unit)).symm ▸
      Submodule.mem_top (x := P))
  rw [Finsupp.sum] at hP hP0
  choose l hl using fun p => exists_eval₂_four_eq (c p)
  set r := c.support.sup Prod.snd
  set a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹] :=
    fun j => ∑ p ∈ c.support with p.2 = (j : ℕ), C (l p) * T (p.1 : ℤ) with ha
  refine ⟨r, a, fun hz => ?_, fun N _ => ?_⟩
  · obtain ⟨p₀, hp₀⟩ : c.support.Nonempty := by
      refine Finset.nonempty_of_ne_empty fun he => hP0 ?_
      simp [he]
    have := congrArg (fun b : ℤ[T;T⁻¹][T;T⁻¹] => b.coeff (p₀.1 : ℤ))
      (congrFun hz ⟨p₀.2, Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp₀)⟩)
    simp only [ha, Pi.zero_apply, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_sum,
      Finset.sum_apply', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      AddMonoidAlgebra.coeff_single] at this
    rw [Finset.sum_eq_single p₀] at this
    · rw [Finsupp.single_eq_same] at this
      have e := hl p₀
      rw [this, map_zero] at e
      exact Finsupp.mem_support_iff.1 hp₀ (Subtype.ext e.symm)
    · intro p hp hne
      refine Finsupp.single_eq_of_ne fun he => hne (Prod.ext ?_ (Finset.mem_filter.1 hp).2)
      exact (Int.natCast_inj.1 he).symm
    · exact fun h => (h (Finset.mem_filter.2 ⟨hp₀, rfl⟩)).elim
  · have hv := congrFun hP fun _ => N
    rw [toEnd_sum_monomials_apply] at hv
    calc ∑ j : Fin (r + 1), coefficientAt (isUnit_T (4 : ℤ)).unit
          (isUnit_T (4 * (N : ℤ))).unit (a j) * J (N + j)
        = ∑ j : Fin (r + 1), ∑ p ∈ c.support with p.2 = (j : ℕ),
            (c p * fourthPower ^ (p.1 * N) : fourthPowerSubring) • J (N + p.2) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ha, coefficientAt, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [map_mul, eval₂_C, eval₂_T, val_unit_zpow, hl, (Finset.mem_filter.1 hp).2,
            Subring.smul_def, smul_eq_mul, Subring.coe_mul, coe_fourthPower_pow]
          push_cast
          ring_nf
      _ = ∑ p ∈ c.support, (c p * fourthPower ^ (p.1 * N) : fourthPowerSubring) • J (N + p.2) := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun p : ℕ × ℕ => (⟨min p.2 r, by omega⟩ : Fin (r + 1)))
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr ?_ fun _ _ => rfl
          ext p
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro hp
          have : p.2 ≤ r := Finset.le_sup (f := Prod.snd) hp
          simp [Fin.ext_iff, min_eq_left this]
      _ = 0 := by simpa using hv

theorem isQHolonomicFunction_of_isRecursion {J : ℕ → ℤ[T;T⁻¹]} {r : ℕ}
    {a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]} (h : IsRecursion J a) : IsQHolonomicFunction J := by
  classical
  choose n P hP using fun j => exists_T_pow (a j)
  set K := Finset.univ.sup n
  let φ : ℤ[T;T⁻¹] →+* fourthPowerSubring :=
    (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit).codRestrict _ eval₂_four_mem
  let g : Fin (r + 1) → Polynomial fourthPowerSubring := fun j =>
    (Polynomial.X - 1) * (Polynomial.X ^ (K - n j) * P j).map φ
  have hval : ∀ j (N : ℕ), (((g j).eval (fourthPower ^ N) : fourthPowerSubring) : ℤ[T;T⁻¹]) =
      (T (4 * (N : ℤ)) - 1) * (coefficientAt (isUnit_T (4 : ℤ)).unit
        (isUnit_T (4 * (N : ℤ))).unit (a j) * T (4 * (N : ℤ) * K)) := by
    intro j N
    set f := eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit
    have h1 := congrArg (eval₂ f (isUnit_T (R := ℤ) (4 * (N : ℤ))).unit) (hP j)
    rw [eval₂_toLaurent, map_mul, eval₂_T, val_unit_zpow, IsUnit.unit_spec] at h1
    have hn : n j ≤ K := Finset.le_sup (f := n) (Finset.mem_univ j)
    have hmap : ((((P j).map φ).eval (fourthPower ^ N) : fourthPowerSubring) : ℤ[T;T⁻¹]) =
        (P j).eval₂ f (T (4 * (N : ℤ))) := by
      rw [Polynomial.eval_map, ← Subring.coe_subtype, Polynomial.hom_eval₂, Subring.coe_subtype,
        coe_fourthPower_pow]
      rfl
    simp only [g, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow,
      Subring.coe_mul, AddSubgroupClass.coe_sub, Subring.coe_one, SubmonoidClass.coe_pow,
      hmap, h1]
    simp only [coefficientAt, ← mul_assoc]
    rw [mul_assoc (T _ - 1), mul_comm _ (eval₂ f _ (a j)), mul_assoc, mul_assoc,
      show ((fourthPower : ℤ[T;T⁻¹]) ^ N) ^ (K - n j) * T (4 * (N : ℤ) * n j) =
        T (4 * (N : ℤ) * K) by
        rw [show (fourthPower : ℤ[T;T⁻¹]) = T 4 from rfl, T_pow, T_pow, ← T_add]
        push_cast [Nat.cast_sub hn]
        ring_nf]
    rw [show ((fourthPower : ℤ[T;T⁻¹]) ^ N) = T (4 * (N : ℤ)) by
      rw [← coe_fourthPower_pow, SubmonoidClass.coe_pow]]
    simp only [f]
    ring
  rw [IsQHolonomicFunction, Submodule.ne_bot_iff]
  refine ⟨∑ j, Polynomial.aeval (Q fourthPower ()) (g j) * E fourthPower () ^ (j : ℕ), ?_, ?_⟩
  · refine mem_recursionIdeal.2 (funext fun n => ?_)
    simp only [map_sum, map_mul, LinearMap.sum_apply, Module.End.mul_apply, Finset.sum_apply,
      toEnd_aeval_Q_apply, toEnd_E_pow_apply, Subring.smul_def, smul_eq_mul, hval,
      Pi.add_apply, Pi.single_eq_same, Pi.zero_apply]
    rcases Nat.eq_zero_or_pos (n ()) with h0 | h0
    · simp [h0]
    · rw [← mul_zero ((T (4 * (n () : ℤ)) - 1) * T (4 * (n () : ℤ) * K)), ← h.2 (n ()) h0,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  · intro hz
    refine h.1 (funext fun j => eq_zero_of_coefficientAt_eq_zero fun N hN => ?_)
    have h1 := congrArg (fun A => toEnd ℤ[T;T⁻¹] fourthPower A
      (fun m : Unit → ℕ => if m () = N + j then 1 else 0) (fun _ => N)) hz
    simp only [map_sum, map_mul, LinearMap.sum_apply, Module.End.mul_apply, Finset.sum_apply,
      toEnd_aeval_Q_apply, toEnd_E_pow_apply, Subring.smul_def, smul_eq_mul, hval,
      Pi.add_apply, Pi.single_eq_same, map_zero, LinearMap.zero_apply, Pi.zero_apply,
      add_right_inj, Fin.val_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h1
    have hN' : (T (4 * (N : ℤ)) : ℤ[T;T⁻¹]) - 1 ≠ 0 := by
      rw [sub_ne_zero, ← T_zero]
      intro he
      have := congrArg degree he
      simp only [degree_T, WithBot.coe_inj] at this
      omega
    exact (isUnit_T _).mul_left_eq_zero.mp (mul_left_cancel₀ hN' (h1.trans (mul_zero _).symm))

/-- Some recursion exists exactly when the function is `q`-holonomic. -/
theorem exists_isRecursion_iff_isQHolonomicFunction (J : ℕ → ℤ[T;T⁻¹]) :
    (∃ r, ∃ a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹], IsRecursion J a) ↔ IsQHolonomicFunction J :=
  ⟨fun ⟨_, _, h⟩ => isQHolonomicFunction_of_isRecursion h,
    exists_isRecursion_of_isQHolonomicFunction⟩

end QHolonomicLink

theorem isMinimalRecursion_geometric :
    IsMinimalRecursion (fun N => T (4 * (N : ℤ))) geometricEquation := by
  refine ⟨isRecursion_geometric, fun s hs b hb => hb.1 ?_⟩
  obtain rfl : s = 0 := by omega
  funext j
  fin_cases j
  refine eq_zero_of_coefficientAt_eq_zero fun N hN => ?_
  have := (Fin.sum_univ_one _).symm.trans (hb.2 N hN)
  exact (isUnit_T _).mul_left_eq_zero.mp this

/-- The equation `y(k + 1) = (1 - q x) y(k)` of the q-Pochhammer symbol. -/
def pochhammerEquation : Fin (1 + 1) → ℤ[T;T⁻¹][T;T⁻¹] := ![C (T 1 : ℤ[T;T⁻¹]) * T 1 - 1, 1]

/-- **Example:** `N ↦ (q; q)_N` satisfies `y(N + 1) = (1 - q^(N + 1)) y(N)`, whose coefficient
involves `x = q^N`, and no recursion of order zero. -/
theorem isMinimalRecursion_pochhammer :
    IsMinimalRecursion (fun N => ∏ i ∈ Finset.range N, (1 - T (4 * ((i : ℤ) + 1))))
      pochhammerEquation := by
  refine ⟨⟨fun h => by simpa [pochhammerEquation] using congrFun h 1, fun N _ => ?_⟩,
    fun s hs b hb => hb.1 ?_⟩
  · refine (Fin.sum_univ_two _).trans ?_
    simp only [Fin.val_zero, Fin.val_one, add_zero, Finset.prod_range_succ]
    rw [show 4 * ((N : ℤ) + 1) = 4 + 4 * N by ring, T_add]
    simp only [pochhammerEquation, coefficientAt, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_sub, map_mul, map_one, eval₂_C, eval₂_T, zpow_one, IsUnit.unit_spec]
    ring
  · obtain rfl : s = 0 := by omega
    funext j
    fin_cases j
    refine eq_zero_of_coefficientAt_eq_zero fun N hN => ?_
    have := (Fin.sum_univ_one _).symm.trans (hb.2 N hN)
    refine (mul_eq_zero.mp this).resolve_right (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    rw [sub_ne_zero, ← T_zero]
    intro h
    have := (AddMonoidAlgebra.single_left_inj (one_ne_zero : (1 : ℤ) ≠ 0)).1 h.symm
    omega

theorem not_isMinimalRecursion_padded :
    ¬ IsMinimalRecursion (fun N => T (4 * (N : ℤ)))
      (![-C (T 1 : ℤ[T;T⁻¹]), 1, 0] : Fin (2 + 1) → _) :=
  fun h => h.2 1 one_lt_two geometricEquation isRecursion_geometric

/-- A minimal recursion has a non-zero top coefficient. -/
theorem top_ne_zero_of_isMinimalRecursion {r : ℕ} {J : ℕ → ℤ[T;T⁻¹]}
    {a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]} (ha : IsMinimalRecursion J a) :
    a (Fin.last r) ≠ 0 := fun h => by
  cases r with
  | zero =>
    exact ha.1.1 (funext fun j => (congrArg a (Fin.ext (by omega) : j = Fin.last 0)).trans h)
  | succ s =>
    refine ha.2 s s.lt_succ_self (fun j => a j.castSucc) ⟨fun h' => ha.1.1 ?_, fun N hN => ?_⟩
    · funext j
      induction j using Fin.lastCases with
      | last => exact h
      | cast i => exact congrFun h' i
    · refine Eq.trans ?_ (ha.1.2 N hN)
      rw [Fin.sum_univ_castSucc (n := s + 1), h]
      simp [coefficientAt]

/-- **A minimal recursion is determined up to a common factor**: two of them are proportional, so
asking the least order alone leaves only the normalisation free. -/
theorem isMinimalRecursion_proportional {r : ℕ} {J : ℕ → ℤ[T;T⁻¹]}
    {a b : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]} (ha : IsMinimalRecursion J a)
    (hb : IsMinimalRecursion J b) (j : Fin (r + 1)) :
    b (Fin.last r) * a j = a (Fin.last r) * b j := by
  induction j using Fin.lastCases with
  | last => ring
  | cast i =>
    cases r with
    | zero => exact i.elim0
    | succ s =>
      by_contra hne
      refine ha.2 s s.lt_succ_self
        (fun k => b (Fin.last (s + 1)) * a k.castSucc - a (Fin.last (s + 1)) * b k.castSucc)
        ⟨fun h => hne (sub_eq_zero.mp (congrFun h i)), fun N hN => ?_⟩
      have h1 := ha.1.2 N hN
      have h2 := hb.1.2 N hN
      rw [Fin.sum_univ_castSucc (n := s + 1)] at h1 h2
      simp only [coefficientAt, map_sub, map_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib,
        ← Finset.mul_sum] at h1 h2 ⊢
      simp only [Fin.val_castSucc] at h1 h2
      linear_combination (eval₂ _ _ (b (Fin.last (s + 1)))) * h1 -
        (eval₂ _ _ (a (Fin.last (s + 1)))) * h2

/-- The sequence `q^N` at even `N`, `0` at odd `N`. -/
def evenPowers (N : ℕ) : ℤ[T;T⁻¹] :=
  if Even N then T (4 * (N : ℤ)) else 0

/-- The equation `y(k + 2) = q² y(k)`. -/
def secondOrderEquation : Fin (2 + 1) → ℤ[T;T⁻¹][T;T⁻¹] := ![-C (T 2 : ℤ[T;T⁻¹]), 0, 1]

theorem coefficientAt_secondOrder {R : Type*} [CommRing R] (q x : Rˣ) :
    coefficientAt q x (secondOrderEquation 0) = -((q ^ (2 : ℤ) : Rˣ) : R) ∧
      coefficientAt q x (secondOrderEquation 1) = 0 ∧
      coefficientAt q x (secondOrderEquation 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coefficientAt, secondOrderEquation]

theorem isRecursion_secondOrder : IsRecursion evenPowers secondOrderEquation := by
  refine ⟨fun h => by simpa [secondOrderEquation] using congrFun h 2, fun N _ => ?_⟩
  obtain ⟨h0, h1, h2⟩ := coefficientAt_secondOrder (isUnit_T (R := ℤ) 4).unit
    (isUnit_T (R := ℤ) (4 * (N : ℤ))).unit
  rw [Fin.sum_univ_three]
  simp only [h0, h1, h2, val_unit_zpow, zero_mul, one_mul, neg_mul, add_zero, evenPowers,
    Fin.val_zero, Fin.val_two]
  rcases Nat.even_or_odd N with hN | hN
  · rw [if_pos hN, if_pos (hN.add even_two), ← T_add, neg_add_eq_zero]
    exact congrArg T (by push_cast; ring)
  · have hN' : ¬ Even N := Nat.not_even_iff_odd.mpr hN
    rw [if_neg hN', if_neg (by simpa [parity_simps] using hN'), mul_zero, neg_zero, add_zero]

/-- A function with no recursion of order `0` or `1` but one of order `2`: the latter is then
minimal, so the order is not bounded by one. -/
theorem isMinimalRecursion_secondOrder : IsMinimalRecursion evenPowers secondOrderEquation := by
  refine ⟨isRecursion_secondOrder, fun s hs b hb => hb.1 ?_⟩
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · funext j
    fin_cases j
    refine eq_zero_of_coefficientAt_comp_eq_zero (g := fun k => 2 * (k + 1))
      (fun a b hab => by simpa using hab) fun k => ?_
    have h := (Fin.sum_univ_one _).symm.trans (hb.2 (2 * (k + 1)) (by omega))
    exact (isUnit_T _).mul_left_eq_zero.mp (by simpa [evenPowers] using h)
  · funext j
    fin_cases j
    · refine eq_zero_of_coefficientAt_comp_eq_zero (g := fun k => 2 * (k + 1))
        (fun a b hab => by simpa using hab) fun k => ?_
      have h := (Fin.sum_univ_two _).symm.trans (hb.2 (2 * (k + 1)) (by omega))
      exact (isUnit_T _).mul_left_eq_zero.mp (by simpa [evenPowers, parity_simps] using h)
    · refine eq_zero_of_coefficientAt_comp_eq_zero (g := fun k => 2 * k + 1)
        (fun a b hab => by simpa using hab) fun k => ?_
      have h := (Fin.sum_univ_two _).symm.trans (hb.2 (2 * k + 1) (by omega))
      exact (isUnit_T _).mul_left_eq_zero.mp (by simpa [evenPowers, parity_simps] using h)

/-- The function with a minimal recursion of order two has no recursion of order one. -/
theorem not_isRecursion_firstOrder (b : Fin (1 + 1) → ℤ[T;T⁻¹][T;T⁻¹]) :
    ¬ IsRecursion evenPowers b :=
  isMinimalRecursion_secondOrder.2 1 one_lt_two b

/-! ### Solutions -/

theorem isSolution_geometric (q : ℂˣ) :
    IsSolution geometricEquation q fun m => ((q ^ m : ℂˣ) : ℂ) := fun m => by
  refine (Fin.sum_univ_two _).trans ?_
  simp [ coefficientAt_geometric, zpow_add_one, mul_comm]

theorem isSolution_triangular (q : ℂˣ) :
    IsSolution triangularEquation q fun m => ((q ^ (m * (m - 1) / 2) : ℂˣ) : ℂ) := fun m => by
  have h : (m + 1) * (m + 1 - 1) / 2 = m * (m - 1) / 2 + m := by
    rw [show (m + 1) * (m + 1 - 1) = m * (m - 1) + m * 2 by ring,
      Int.add_mul_ediv_right _ _ two_ne_zero]
  refine (Fin.sum_univ_two _).trans ?_
  simp only [coefficientAt_triangular, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, add_zero, h, zpow_add, Units.val_mul, one_mul]
  ring

/-- The equation `x y(k + 1) = y(k)`, whose coefficient in `x` is that of the later term. -/
def shiftedEquation : Fin (1 + 1) → ℤ[T;T⁻¹][T;T⁻¹] := ![-1, T 1]

/-- The coefficient of `J(N + 1)` is read at `x = q^N`, not at `q^(N + 1)`. -/
theorem isRecursion_shifted :
    IsRecursion (fun N => T (-2 * (N : ℤ) * (N - 1))) shiftedEquation := by
  refine ⟨fun h => by simpa [shiftedEquation] using congrFun h 0, fun N _ => ?_⟩
  refine (Fin.sum_univ_two _).trans ?_
  simp only [shiftedEquation, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    coefficientAt, map_neg, map_one, eval₂_T, val_unit_zpow, neg_mul, one_mul, Fin.val_zero,
    Fin.val_one, add_zero, Nat.cast_add, Nat.cast_one, ← T_add]
  ring_nf

/-- The coefficient of `y(m + 1)` is read at `x = q^m`, not at `q^(m + 1)`. -/
theorem isSolution_shifted (q : ℂˣ) :
    IsSolution shiftedEquation q fun m => ((q ^ (-(m * (m - 1) / 2)) : ℂˣ) : ℂ) := fun m => by
  have h : (m + 1) * (m + 1 - 1) / 2 = m * (m - 1) / 2 + m := by
    rw [show (m + 1) * (m + 1 - 1) = m * (m - 1) + m * 2 by ring,
      Int.add_mul_ediv_right _ _ two_ne_zero]
  refine (Fin.sum_univ_two _).trans ?_
  simp only [shiftedEquation, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    coefficientAt, map_neg, map_one, eval₂_T, zpow_one, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, add_zero, h, neg_mul, one_mul, ← Units.val_mul, ← zpow_add]
  ring_nf

/-- The equation `y (m+2) - (2 - q x) y (m+1) + y m = 0` of the figure-eight knot. -/
def figureEightEquation : Fin (2 + 1) → ℤ[T;T⁻¹][T;T⁻¹] :=
  ![1, C (T 1 : ℤ[T;T⁻¹]) * T 1 - 2, 1]

/-- The q-series of the figure-eight knot solves its equation at every nome in the disc. -/
theorem isSolution_figureEight (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    IsSolution figureEightEquation q (FigureEightDescendant.gZero q) :=
  FurtherTheory.FigureEightMatrix.isSolution_gZero q hq

/-- The powers of the inverse do not solve the equation at the nome `2`. -/
theorem not_isSolution_inverse :
    ¬ IsSolution geometricEquation (Units.mk0 2 two_ne_zero) fun m => (2 : ℂ) ^ (-m) := fun h => by
  have := (Fin.sum_univ_two _).symm.trans (h 0)
  simp [ coefficientAt_geometric] at this
  norm_num at this

/-- The equation holds at negative `m` too. -/
theorem not_isSolution_half_line :
    ¬ IsSolution geometricEquation (Units.mk0 2 two_ne_zero)
      fun m => if 0 ≤ m then (2 : ℂ) ^ m else 0 := fun h => by
  have := (Fin.sum_univ_two _).symm.trans (h (-1))
  simp [ coefficientAt_geometric] at this

/-! ### Deformed sums -/

/-- A sum over one index for the figure-eight knot. -/
abbrev figureEightSum : DeformedSum where
  s := 1
  coeff := 1
  quad := ![![0, 1], ![0, 1]]
  lin := 0
  const := 0
  sign := ![0, 1]
  weight := ![1, 0]
  factors := [{ form := ![0, 1], shift := 0, slope := 1, power := 2 }]

theorem one_sub_pow_ne_zero {p : ℂ} (hp : ‖p‖ < 1) {m : ℕ} (hm : 1 ≤ m) : 1 - p ^ m ≠ 0 :=
  sub_ne_zero.mpr fun h => by
    have := congrArg (‖·‖) h
    simp only [norm_one, norm_pow] at this
    exact absurd this (pow_lt_one₀ (norm_nonneg p) hp (by omega)).ne'

theorem tprod_one_sub_pow_ne_zero {p : ℂ} (hp : ‖p‖ < 1) {m : ℕ} (hm : 1 ≤ m) :
    ∏' j : ℕ, (1 - p ^ (j + m)) ≠ 0 := by
  simp only [sub_eq_add_neg]
  refine tprod_one_add_ne_zero_of_summable (fun j => ?_) (by
    simpa [pow_add] using (summable_geometric_of_lt_one (norm_nonneg p) hp).mul_right (‖p‖ ^ m))
  simpa [sub_eq_add_neg] using one_sub_pow_ne_zero hp (show 1 ≤ j + m by omega)

/-- At `ε = 0` the denominators are the powers of `(p; p)_n`. -/
theorem summand_figureEight (p : ℂ) (k : ℤ) (n : ℕ) :
    figureEightSum.summand p 0 (figureEightSum.index k ![n]) =
      (-1) ^ n * p ^ ((n : ℤ) * (n + 1) / 2 + k * n) /
        (∏ i ∈ Finset.range n, (1 - p ^ (i + 1))) ^ 2 := by
  have hexp : figureEightSum.exponent (figureEightSum.index k ![n]) =
      (n : ℤ) * (n + 1) / 2 + k * n := by
    simp [DeformedSum.exponent, DeformedSum.index, figureEightSum, Fin.sum_univ_succ,
      show Finset.Ioi (0 : Fin (1 + 1)) = {1} by decide]
  rw [DeformedSum.summand, hexp]
  simp [figureEightSum, Factor.value, DeformedSum.index, Fin.sum_univ_succ, div_eq_mul_inv]

/-- A factor `(1; p)_∞` with `e^ε`, at the nome `0`. -/
abbrev epsilonFactor : DeformedSum where
  s := 0
  coeff := 1
  quad := 0
  lin := 0
  const := 0
  sign := 0
  weight := 0
  factors := [{ form := 0, shift := -1, slope := 1, power := 1 }]

theorem summand_epsilonFactor (ε : ℂ) (k : ℤ) :
    epsilonFactor.summand 0 ε (epsilonFactor.index k ![]) = 1 - exp ε := by
  simp [DeformedSum.summand, Factor.value, DeformedSum.exponent, epsilonFactor]

/-- A factor may have any power, so `(p; p)_k` occurs in numerators and in denominators. -/
theorem exists_factor_pochhammer (e : ℤ) :
    ∃ F : Factor 0, F.power = -e ∧ ∀ (p : ℂ) (k : ℕ),
      DeformedSum.summand ⟨0, 1, 0, 0, 0, 0, 0, [F]⟩ p 0 ![(k : ℤ)] =
        (∏ i ∈ Finset.range k, (1 - p ^ (i + 1))) ^ e := by
  refine ⟨⟨fun _ => 1, 0, 0, -e⟩, rfl, fun p k => ?_⟩
  simp [DeformedSum.summand, Factor.value, DeformedSum.exponent]

/-- A single term `3 (-1)^k p^(k(k+1)/2 + 5k + 7) e^(2 k ε)`. -/
abbrev singleTerm : DeformedSum where
  s := 0
  coeff := 3
  quad := fun _ _ => 1
  lin := fun _ => 5
  const := 7
  sign := fun _ => 1
  weight := fun _ => 2
  factors := []

theorem summand_singleTerm (p ε : ℂ) (k : ℤ) :
    singleTerm.summand p ε (singleTerm.index k ![]) =
      3 * (-1) ^ k * p ^ (k * (k + 1) / 2 + 5 * k + 7) * exp (ε * (2 * k)) := by
  simp [DeformedSum.summand, DeformedSum.exponent, DeformedSum.index, singleTerm]

/-- The series `F_{A,B,k}` of the state integrals has the summands
`(-1)^(A n) q^(A n(n+1)/2 + k n) / (q; q)ₙ^B`. -/
theorem summand_stateIntegralSum (q : ℂ) (A B k : ℤ) (n : ℕ) :
    (FurtherTheory.FiveTwoDescendant.stateIntegralSum A B).summand q 0
        ((FurtherTheory.FiveTwoDescendant.stateIntegralSum A B).index k ![n]) =
      (-1) ^ (A * n) * q ^ (A * ((n : ℤ) * (n + 1) / 2) + k * n) /
        (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) ^ B :=
  FurtherTheory.FiveTwoDescendant.summand_stateIntegralSum q A B k n

/-- For `(A, B) = (2, 3)` their total is `H⁺₀`, which solves the equation of the knot `5₂`. -/
theorem isSolution_fiveTwo (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    IsSolution FurtherTheory.FiveTwoDescendant.equation q fun k => ∑' n : ℕ,
      (FurtherTheory.FiveTwoDescendant.stateIntegralSum 2 3).summand q 0
        ((FurtherTheory.FiveTwoDescendant.stateIntegralSum 2 3).index k ![n]) := by
  simp only [FurtherTheory.FiveTwoDescendant.summand_two_three]
  exact FurtherTheory.FiveTwoDescendant.isSolution_hZero q hq

/-- At `k = -1` it begins `1 + q + 3 q² + 6 q³ + 11 q⁴ + 18 q⁵`, the printed expansion. -/
theorem isBigO_fiveTwo :
    (fun q : ℂ => ∑' n : ℕ, (FurtherTheory.FiveTwoDescendant.stateIntegralSum 2 3).summand q 0
        ((FurtherTheory.FiveTwoDescendant.stateIntegralSum 2 3).index (-1) ![n]) -
      (1 + q + 3 * q ^ 2 + 6 * q ^ 3 + 11 * q ^ 4 + 18 * q ^ 5))
      =O[𝓝[≠] 0] fun q => q ^ 6 := by
  refine FurtherTheory.FiveTwoDescendant.isBigO_hZero_sub.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun q => ?_
  simp only [FurtherTheory.FiveTwoDescendant.hZero,
    FurtherTheory.FiveTwoDescendant.summand_two_three]

/-- **The inversion relation** `F_{A,B,λ}(q⁻¹, x) = F̃_{A,B,-λ}(q, x)`, coefficient by coefficient:
the summand of the deformed sum with `B - A` for `A`, at `-k`, is the coefficient of `F_{A,B,k}` at
the inverse nome. -/
theorem summand_stateIntegralSum_inv {q : ℂ} (hq0 : q ≠ 0) (A B k : ℤ) (n : ℕ) :
    (FurtherTheory.FiveTwoDescendant.stateIntegralSum (B - A) B).summand q 0
        ((FurtherTheory.FiveTwoDescendant.stateIntegralSum (B - A) B).index (-k) ![n]) =
      (-1) ^ (A * n) * q⁻¹ ^ (A * ((n : ℤ) * (n + 1) / 2) + k * n) /
        (∏ i ∈ Finset.range n, (1 - q⁻¹ ^ (i + 1))) ^ B := by
  have hp : ∀ N : ℕ, ∏ i ∈ Finset.range N, (1 - q⁻¹ ^ (i + 1)) =
      (-1) ^ (N : ℤ) * q ^ (-((N : ℤ) * (N + 1) / 2)) *
        ∏ i ∈ Finset.range N, (1 - q ^ (i + 1)) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih,
        show -(((N + 1 : ℕ) : ℤ) * (((N + 1 : ℕ) : ℤ) + 1) / 2) =
          -((N : ℤ) * (N + 1) / 2) + -(((N + 1 : ℕ) : ℤ)) by
        push_cast
        rw [show ((N : ℤ) + 1) * ((N : ℤ) + 1 + 1) = (N : ℤ) * (N + 1) + (N + 1) * 2 by ring,
          Int.add_mul_ediv_right _ _ two_ne_zero]
        ring,
        zpow_add₀ hq0, zpow_neg q ((N + 1 : ℕ) : ℤ), zpow_natCast q (N + 1), inv_pow,
        Nat.cast_add, Nat.cast_one, zpow_add_one₀ (neg_ne_zero.2 (one_ne_zero (α := ℂ)))]
      have := pow_ne_zero (N + 1) hq0
      field_simp
      ring
  rw [summand_stateIntegralSum, hp, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, inv_zpow',
    sub_mul, sub_eq_add_neg, zpow_add₀ (neg_ne_zero.2 (one_ne_zero (α := ℂ))), mul_comm A (n : ℤ),
    mul_comm B (n : ℤ),
    show (B - A) * ((n : ℤ) * (n + 1) / 2) + -k * n =
      B * ((n : ℤ) * (n + 1) / 2) + -(A * ((n : ℤ) * (n + 1) / 2) + k * n) by ring,
    zpow_add₀ hq0 (B * _), neg_mul ((n : ℤ) * (n + 1) / 2), zpow_neg q (_ * B),
    mul_comm _ B, show (-1 : ℂ) ^ (-((n : ℤ) * A)) = (-1) ^ ((n : ℤ) * A) by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]]
  rw [mul_comm B (n : ℤ)]
  rcases Int.even_or_odd ((n : ℤ) * B) with h | h <;>
    simp [h.neg_one_zpow] <;> field_simp <;> rw [mul_comm _ B]

/-- `H⁺₀ m = H⁻₀ (-m)` at the inverse nome, the relation of the two sides for `5₂` in the first
column. -/
theorem tsum_fiveTwo_inv {q : ℂ} (hq0 : q ≠ 0) (k : ℤ) :
    (∑' n : ℕ, (FurtherTheory.FiveTwoDescendant.stateIntegralSum 2 3).summand q 0
        ((FurtherTheory.FiveTwoDescendant.stateIntegralSum 2 3).index (-k) ![n])) =
      ∑' n : ℕ, (-1) ^ (n : ℤ) * q⁻¹ ^ ((n : ℤ) * (n + 1) / 2 + k * n) /
        (∏ i ∈ Finset.range n, (1 - q⁻¹ ^ (i + 1))) ^ (3 : ℤ) :=
  tsum_congr fun n => by
    have h := summand_stateIntegralSum_inv hq0 1 3 k n
    simpa using h

/-- **The functional equation of the q-Pochhammer symbol** `(y; p)_{L+1} = (y; p)_L (1 - y p^L)`,
at every integer `L`, positive or not, and every nome. -/
theorem value_shift {s : ℕ} (F : Factor s) (p ε : ℂ) (v : Fin (s + 1) → ℤ) (L : ℤ)
    (hL : ∑ i, F.form i * v i + F.shift = L) (h : 1 ≤ L → 1 - p ^ L * exp (F.slope * ε) ≠ 0) :
    Factor.value { F with shift := F.shift - 1 } p ε v =
      (1 - p ^ L * exp (F.slope * ε)) ^ F.power * F.value p ε v := by
  have hL' : ∑ i, F.form i * v i + (F.shift - 1) = L - 1 := by rw [← hL]; ring
  simp only [Factor.value, hL, hL', ← mul_zpow]
  refine congrArg (· ^ F.power) ?_
  rcases le_or_gt 1 L with h1 | h1
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, L = (n : ℤ) + 1 := ⟨(L - 1).toNat, by omega⟩
    have hne : 1 - p ^ (n + 1) * exp (F.slope * ε) ≠ 0 := by
      have := h h1
      rwa [← zpow_natCast, Nat.cast_add, Nat.cast_one]
    rw [show ((n : ℤ) + 1 - 1).toNat = n by omega, show ((n : ℤ) + 1).toNat = n + 1 by omega,
      show (-((n : ℤ) + 1 - 1)).toNat = 0 by omega, show (-((n : ℤ) + 1)).toNat = 0 by omega,
      show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by simp, zpow_natCast, Finset.prod_range_succ]
    simp only [Finset.range_zero, Finset.prod_empty]
    rw [← mul_div_assoc, mul_one, mul_comm (∏ i ∈ Finset.range n, _), div_mul_cancel_left₀ hne,
      one_div]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, L = -(m : ℤ) := ⟨(-L).toNat, by omega⟩
    rw [show (-(m : ℤ) - 1).toNat = 0 by omega, show (-(m : ℤ)).toNat = 0 by omega,
      show (- -(m : ℤ)).toNat = m by omega, show (-(-(m : ℤ) - 1)).toNat = m + 1 by omega,
      Finset.prod_range_succ]
    simp only [Finset.range_zero, Finset.prod_empty, div_one]
    ring

/-- **A factor is a power of the symbol** `(p x; p)_L`, `x = e^(slope ε)`, with an integer as
subscript. -/
theorem value_eq_qPochhammerInt {s : ℕ} (F : Factor s) {p : ℂ} (hp : p ≠ 0) (ε : ℂ)
    (v : Fin (s + 1) → ℤ) :
    F.value p ε v = Published3.qPochhammerInt (p * exp (F.slope * ε)) p
      (∑ i, F.form i * v i + F.shift) ^ (-F.power) := by
  simp only [Factor.value]
  rcases ∑ i, F.form i * v i + F.shift with n | m
  · simp [Published3.qPochhammerInt, Ring.qPochhammer, pow_succ', mul_right_comm]
  · rw [show (-Int.negSucc m).toNat = m + 1 from rfl, show (Int.negSucc m).toNat = 0 from rfl,
      Finset.prod_range_zero, div_one, ← Finset.prod_range_reflect, Published3.qPochhammerInt,
      inv_zpow, zpow_neg, inv_inv, Ring.qPochhammer]
    refine congrArg (· ^ F.power) (Finset.prod_congr rfl fun i hi => ?_)
    have hi := Finset.mem_range.1 hi
    have e : p ^ (-((m + 1 - 1 - i : ℕ) : ℤ)) = p * p ^ (-(m + 1 : ℤ)) * p ^ i := by
      rw [← zpow_one_add₀ hp, ← zpow_natCast, ← zpow_add₀ hp]
      congr 1
      omega
    rw [e]
    ring

/-- The factors come in pairs `ε ↦ -ε`, as the two sides of the unit circle need: every factor has
one that takes at `-ε` the value of the first at `ε`. -/
theorem exists_factor_value_neg {s : ℕ} (F : Factor s) :
    ∃ G : Factor s, ∀ (p ε : ℂ) (v : Fin (s + 1) → ℤ), G.value p (-ε) v = F.value p ε v :=
  ⟨{ F with slope := -F.slope }, fun p ε v => by simp [Factor.value]⟩

/-- At the nome `0` a factor can be `1 / (1 - e^ε)`, with a pole at `ε = 0`, as descendants with a
negative starting order need. -/
theorem exists_factor_inv : ∃ F : Factor 0, ∀ ε : ℂ, F.value 0 ε ![0] = (1 - exp ε)⁻¹ := by
  refine ⟨⟨0, -1, 1, -1⟩, fun ε => ?_⟩
  simp [Factor.value]

/-- A factor sees the indices only through `L = form·v + shift`. -/
theorem factor_value_add {s : ℕ} (F : Factor s) (p ε : ℂ) (v w : Fin (s + 1) → ℤ) :
    F.value p ε (v + w) =
      Factor.value { F with shift := F.shift + ∑ i, F.form i * w i } p ε v := by
  have e : ∑ i, F.form i * (v + w) i + F.shift =
      ∑ i, F.form i * v i + (F.shift + ∑ i, F.form i * w i) := by
    simp [mul_add, Finset.sum_add_distrib]; ring
  simp only [Factor.value, e]

/-- **The deformed summand at `x = e^ε`** is the term
`(-x)^(A n) q^(A n(n+1)/2) / (q x; q)ₙ^B` of the series `g_n(x, q)` of the state integral, times
`q^(k n) x^k`, at every nome and every `ε`. -/
theorem summand_stateIntegralSum_deformed (q : ℂ) (A B : ℕ) (k : ℤ) (n : ℕ) (ε : ℂ) :
    (FurtherTheory.FiveTwoDescendant.stateIntegralSum A B).summand q ε
        ((FurtherTheory.FiveTwoDescendant.stateIntegralSum A B).index k ![n]) =
      (-exp ε) ^ (A * n) * q ^ (((A * (n * (n + 1) / 2) : ℕ) : ℤ) + k * n) * exp ((k : ℂ) * ε) /
        (∏ i ∈ Finset.range n, (1 - q ^ (i + 1) * exp ε)) ^ B := by
  have hexp : (FurtherTheory.FiveTwoDescendant.stateIntegralSum A B).exponent
      ((FurtherTheory.FiveTwoDescendant.stateIntegralSum A B).index k ![n]) =
      ((A * (n * (n + 1) / 2) : ℕ) : ℤ) + k * n := by
    simp [DeformedSum.exponent, DeformedSum.index,
      FurtherTheory.FiveTwoDescendant.stateIntegralSum, Fin.sum_univ_succ,
      show Finset.Ioi (0 : Fin (1 + 1)) = {1} by decide]
  have hsign : ∑ i, (FurtherTheory.FiveTwoDescendant.stateIntegralSum A B).sign i *
      (FurtherTheory.FiveTwoDescendant.stateIntegralSum A B).index k ![n] i =
        ((A * n : ℕ) : ℤ) := by
    simp [DeformedSum.index, Fin.sum_univ_succ]
  have hw : ε * ∑ i, ((FurtherTheory.FiveTwoDescendant.stateIntegralSum A B).weight i *
      (FurtherTheory.FiveTwoDescendant.stateIntegralSum A B).index k ![n] i : ℂ) =
        ε * ((k : ℂ) + A * n) := by
    simp [DeformedSum.index, Fin.sum_univ_succ]
  have hx : exp (ε * ((k : ℂ) + A * n)) = exp ((k : ℂ) * ε) * exp ε ^ (A * n) := by
    rw [← exp_nat_mul, ← exp_add]; push_cast; ring_nf
  have hval : ((FurtherTheory.FiveTwoDescendant.stateIntegralSum A B).factors.map fun F =>
      F.value q ε ((FurtherTheory.FiveTwoDescendant.stateIntegralSum A B).index k ![n])).prod =
      ((∏ i ∈ Finset.range n, (1 - q ^ (i + 1) * exp ε)) ^ B)⁻¹ := by
    simp [Factor.value, DeformedSum.index, Fin.sum_univ_succ]
  rw [DeformedSum.summand, hexp, hsign, hw, zpow_natCast, hx, hval, neg_pow (exp ε),
    div_eq_mul_inv]
  simp only [Rat.cast_one]
  ring

/-- For `|q| < 1` the prefactor of `F_{A,B}` is the power `B` of `(q x; q)_∞ / (q; q)_∞`, free of
`n`. -/
theorem prefactor_stateIntegralSum {q : ℂ} (hq : ‖q‖ < 1) (A B : ℕ) (ε : ℂ) :
    (FurtherTheory.FiveTwoDescendant.stateIntegralSum A B).prefactor q ε =
      ((∏' i : ℕ, (1 - q ^ (i + 1) * exp ε)) / ∏' i : ℕ, (1 - q ^ (i + 1))) ^ B := by
  simp [DeformedSum.prefactor, normalisedProduct, hq]

/-- For `|q| > 1` the symbol `(q x; q)_∞` is continued to `1 / (x; q⁻¹)_∞` and divided by its
leading term `-1 / (ε (q⁻¹; q⁻¹)_∞)`. -/
theorem normalisedProduct_outside {q : ℂ} (hq : 1 < ‖q‖) {ε : ℂ} (hε : ε ≠ 0) :
    normalisedProduct q ε =
      -ε * (∏' i : ℕ, (1 - q⁻¹ ^ (i + 1))) / ∏' i : ℕ, (1 - q⁻¹ ^ i * exp ε) := by
  have h := tprod_eq_zero_mul' (f := fun i : ℕ => 1 - q⁻¹ ^ i * exp ε)
    ((StateIntegralDescendant.multipliable_shifted
      (FurtherTheory.StateIntegralExpansion.norm_inv_lt hq) 0 ε).congr fun i => by ring_nf)
  rw [normalisedProduct, if_neg (not_lt.2 hq.le), h, dslope_of_ne _ hε, slope_def_field, exp_zero,
    sub_zero, inv_div, pow_zero, one_mul, div_mul_div_comm, ← neg_sub 1 (exp ε), neg_mul, neg_mul,
    div_neg, neg_div]

/-- At `ε = 0` every prefactor is `1`. -/
theorem prefactor_zero (D : DeformedSum) {p : ℂ} (hp : ‖p‖ ≠ 1) : D.prefactor p 0 = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨F, -, rfl⟩ := List.mem_map.1 hx
    rcases lt_or_gt_of_ne hp with hp | hp
    · simp [normalisedProduct, hp, tprod_one_sub_pow_ne_zero hp le_rfl]
    · have := tprod_one_sub_pow_ne_zero (FurtherTheory.StateIntegralExpansion.norm_inv_lt hp) le_rfl
      simp only [inv_pow] at this
      simp [normalisedProduct, not_lt.2 hp.le, this]

/-- **The inversion relation at every `ε`**: the summand of the deformed sum with `A'` for `A`,
`A + A' = B`, at `-k`, is that of `F_{A,B,k}` at the inverse nome and `x = e^(-ε)`: as rational
functions of `q` and `x`, `g_n^±` are interchanged by inversion. -/
theorem summand_stateIntegralSum_deformed_inv {q : ℂ} (hq0 : q ≠ 0) (A A' : ℕ)
    (k : ℤ) (n : ℕ) (ε : ℂ) :
    (FurtherTheory.FiveTwoDescendant.stateIntegralSum A' (A + A' : ℕ)).summand q ε
        ((FurtherTheory.FiveTwoDescendant.stateIntegralSum A' (A + A' : ℕ)).index (-k) ![n]) =
      (-exp (-ε)) ^ (A * n) * q⁻¹ ^ (((A * (n * (n + 1) / 2) : ℕ) : ℤ) + k * n) *
          exp ((k : ℂ) * -ε) /
        (∏ i ∈ Finset.range n, (1 - q⁻¹ ^ (i + 1) * exp (-ε))) ^ (A + A') := by
  have hp : ∀ N : ℕ, ∏ i ∈ Finset.range N, (1 - q⁻¹ ^ (i + 1) * exp (-ε)) =
      (-exp (-ε)) ^ N * q⁻¹ ^ (N * (N + 1) / 2) *
        ∏ i ∈ Finset.range N, (1 - q ^ (i + 1) * exp ε) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih,
        show (N + 1) * (N + 1 + 1) / 2 = N * (N + 1) / 2 + (N + 1) by
          rw [show (N + 1) * (N + 1 + 1) = N * (N + 1) + (N + 1) * 2 by ring,
            Nat.add_mul_div_right _ _ two_pos],
        pow_succ (-exp (-ε)), exp_neg]
      simp only [inv_pow, pow_add, pow_one]
      have := pow_ne_zero N hq0
      have := pow_ne_zero (N * (N + 1) / 2) hq0
      have := exp_ne_zero ε
      field_simp
      ring_nf
  have e1 : (-exp ε) ^ (A' * n) * (-exp (-ε)) ^ (n * (A + A')) = (-exp (-ε)) ^ (A * n) := by
    rw [show n * (A + A') = A' * n + A * n by ring, pow_add, ← mul_assoc, ← mul_pow, neg_mul_neg,
      ← exp_add, add_neg_cancel, exp_zero, one_pow, one_mul]
  have e2 : q ^ (((A' * (n * (n + 1) / 2) : ℕ) : ℤ) + -k * n) *
      q⁻¹ ^ (n * (n + 1) / 2 * (A + A')) =
      q⁻¹ ^ (((A * (n * (n + 1) / 2) : ℕ) : ℤ) + k * n) := by
    rw [← zpow_natCast q⁻¹, inv_zpow', inv_zpow', ← zpow_add₀ hq0]
    generalize n * (n + 1) / 2 = T
    congr 1
    push_cast
    ring
  have e3 : exp (((-k : ℤ) : ℂ) * ε) = exp ((k : ℂ) * -ε) := by push_cast; ring_nf
  have hc : ((-exp (-ε)) ^ n * q⁻¹ ^ (n * (n + 1) / 2)) ^ (A + A') ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 (exp_ne_zero _)))
      (pow_ne_zero _ (inv_ne_zero hq0)))
  rw [summand_stateIntegralSum_deformed, e3, hp,
    mul_pow _ (∏ i ∈ Finset.range n, (1 - q ^ (i + 1) * exp ε)), ← e1, ← e2,
    ← mul_div_mul_left _ _ hc, mul_pow, ← pow_mul, ← pow_mul]
  ring

/-- The summation indices start at `0`, after the exponent of `x`. -/
theorem index_figureEightSum (k : ℤ) (n : ℕ) : figureEightSum.index k ![n] = ![k, (n : ℤ)] := by
  funext i
  fin_cases i <;> rfl

/-! ### Descendant systems -/

/-- `f` gives the `ε`-derivatives of fixed deformed sums at all nomes of the disc. -/
def IsDescendantSeries {r : ℕ} (f : Fin r → ℂ → ℤ → ℂ) : Prop :=
  ∃ sums : List DeformedSum, ∀ p : ℂ, p ≠ 0 → ‖p‖ < 1 → ∀ k : ℤ,
    HasDerivatives sums p k fun j => f j p k

/-- The derivatives are determined by the sums. -/
theorem hasDerivatives_unique {r : ℕ} {sums : List DeformedSum} {p : ℂ} {k : ℤ}
    {c c' : Fin r → ℂ} (h : HasDerivatives sums p k c) (h' : HasDerivatives sums p k c') :
    c = c' := by
  obtain ⟨g, hg, e, hc⟩ := h
  obtain ⟨g', hg', e', hc'⟩ := h'
  have hgg : g =ᶠ[𝓝[≠] 0] g' := by
    filter_upwards [e, e'] with ε h h' using h.2.symm.trans h'.2
  have hnhds : g =ᶠ[𝓝 0] g' :=
    (hg.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hg'.continuousAt).1 hgg
  funext j
  rw [hc, hc', hnhds.iteratedDeriv_eq]

/-! ### Factors and the printed coefficients -/

/-- The rule starts from `(y; p)₀ = 1`; the symbols at `L = 1, 2` are `1 - p x` and
`(1 - p x) (1 - p² x)`, in a denominator, and those at `L = -1, -2` give `1 - x` and
`(1 - x) (1 - x / p)`. -/
theorem value_first (p ε : ℂ) :
    let F := ({ form := ![1], shift := 0, slope := 1, power := 1 } : Factor 0)
    F.value p ε ![0] = 1 ∧ F.value p ε ![1] = (1 - p * exp ε)⁻¹ ∧
      F.value p ε ![2] = ((1 - p * exp ε) * (1 - p ^ 2 * exp ε))⁻¹ ∧
      F.value p ε ![-1] = 1 - exp ε ∧ F.value p ε ![-2] = (1 - exp ε) * (1 - p⁻¹ * exp ε) := by
  simp [Factor.value, Finset.prod_range_succ, pow_two, mul_comm]

/-- **A factor deformed as in a summand is `φ_L / (p; p)_L`**: at every integer `L` its value times
`((p x; p)_∞ / (p; p)_∞)^power` is the power of `(p^(L+1) x; p)_∞ / (p; p)_∞`. -/
theorem value_mul_normalisation {s : ℕ} (F : Factor s) {p : ℂ} (hp : ‖p‖ < 1) (ε : ℂ)
    (v : Fin (s + 1) → ℤ)
    (h : ∀ i : ℕ, (i : ℤ) < ∑ i, F.form i * v i + F.shift →
      1 - p ^ (i + 1) * exp (F.slope * ε) ≠ 0) :
    F.value p ε v * ((∏' j : ℕ, (1 - p ^ (j + 1) * exp (F.slope * ε))) /
        ∏' j : ℕ, (1 - p ^ (j + 1))) ^ F.power =
      ((∏' j : ℕ, (1 - p ^ (∑ i, F.form i * v i + F.shift + 1 + j) * exp (F.slope * ε))) /
        ∏' j : ℕ, (1 - p ^ (j + 1))) ^ F.power := by
  set x := exp (F.slope * ε)
  have hm : ∀ n : ℕ, Multipliable fun j : ℕ => 1 - p ^ (j + n + 1) * x := fun n =>
    (StateIntegralDescendant.multipliable_shifted hp n (F.slope * ε)).congr fun j => by
      simp [x, show n + 1 + j = j + n + 1 by ring]
  simp only [Factor.value, ← mul_zpow]
  refine congrArg (· ^ F.power) ?_
  rw [← mul_div_assoc]
  refine congrArg (· / ∏' j : ℕ, (1 - p ^ (j + 1))) ?_
  generalize hL : ∑ i, F.form i * v i + F.shift = L at h ⊢
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg L
  · have hne : ∏ i ∈ Finset.range n, (1 - p ^ (i + 1) * x) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi => h i (by exact_mod_cast Finset.mem_range.1 hi)
    have hsplit := Multipliable.prod_mul_tprod_nat_mul' (f := fun j : ℕ => 1 - p ^ (j + 1) * x)
      (k := n) (hm n)
    rw [← hsplit]
    simp only [Int.toNat_natCast, Int.toNat_neg_natCast, Finset.range_zero, Finset.prod_empty]
    rw [← mul_assoc, one_div_mul_cancel hne, one_mul]
    exact tprod_congr fun j => by rw [← zpow_natCast]; push_cast; ring_nf
  · have e : ∀ j : ℕ, 1 - p ^ (-(n : ℤ) + 1 + ((j + n : ℕ) : ℤ)) * x = 1 - p ^ (j + 1) * x :=
      fun j => by rw [← zpow_natCast]; push_cast; ring_nf
    have hsplit := Multipliable.prod_mul_tprod_nat_mul'
      (f := fun j : ℕ => 1 - p ^ (-(n : ℤ) + 1 + j) * x) (k := n)
      ((hm 0).congr fun j => by rw [add_zero]; exact (e j).symm)
    rw [← hsplit, tprod_congr e]
    simp only [neg_neg, Int.toNat_natCast, Int.toNat_neg_natCast, Finset.range_zero,
      Finset.prod_empty, div_one]
    refine congrArg (· * _) ((Finset.prod_range_reflect _ n).symm.trans
      (Finset.prod_congr rfl fun i hi => ?_))
    have := Finset.mem_range.1 hi
    rw [show -((n - 1 - i : ℕ) : ℤ) = -(n : ℤ) + 1 + i by omega]

/-- At a negative `L` and `ε = 0` a factor vanishes, as `1 / (p; p)_L` does. -/
theorem value_negative (p : ℂ) (m : ℕ) :
    Factor.value ({ form := ![1], shift := 0, slope := 1, power := 1 } : Factor 0) p 0
      ![-((m : ℤ) + 1)] = 0 := by
  simp [Factor.value, Finset.prod_range_succ']

/-- The first `ε`-coefficient of a deformed factor at `L = n` inserts
`-E₁⁽ⁿ⁾ = -∑_{i>n} p^i/(1 - p^i)`, as in GGM's `p⁽¹⁾`. -/
theorem deriv_value {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (n : ℕ) :
    deriv (fun ε => Factor.value ({ form := ![1], shift := 0, slope := 1, power := 1 } : Factor 0)
        p ε ![(n : ℤ)] * ((∏' j : ℕ, (1 - p ^ (j + 1) * exp ε)) / ∏' j : ℕ, (1 - p ^ (j + 1)))) 0 =
      -(∑' i : ℕ, p ^ (n + 1 + i) / (1 - p ^ (n + 1 + i))) /
        ∏ i ∈ Finset.range n, (1 - p ^ (i + 1)) := by
  have he : (fun ε => Factor.value ({ form := ![1], shift := 0, slope := 1, power := 1 } : Factor 0)
      p ε ![(n : ℤ)] * ((∏' j : ℕ, (1 - p ^ (j + 1) * exp ε)) / ∏' j : ℕ, (1 - p ^ (j + 1))))
        =ᶠ[𝓝 0] StateIntegralDescendant.tail p n := by
    filter_upwards [FurtherTheory.StateIntegralExpansion.eventually_norm_mul_exp_lt hp 1] with ε hε
    rw [one_mul] at hε
    have hne := FurtherTheory.StateIntegralExpansion.prod_ne_zero hp hε n
    have h := FurtherTheory.StateIntegralExpansion.tail_mul_prod hp n ε
    have e : (∏' j : ℕ, (1 - p ^ (j + 1) * exp ε)) / ∏' j : ℕ, (1 - p ^ (j + 1)) =
        StateIntegralDescendant.tail p 0 ε := by
      simp [StateIntegralDescendant.tail, add_comm 1]
    rw [e, ← h, mul_comm]
    simp [Factor.value, hne]
  rw [he.deriv_eq,
    (StateIntegralDescendant.eventually_hasDerivAt_tail hp0 hp n).self_of_nhds.deriv,
    StateIntegralDescendant.tailLogDeriv_zero,
    FurtherTheory.StateIntegralExpansion.tail_at_zero hp n, StateIntegralDescendant.lambertOne]
  ring

/-- The derivatives of the deformed series of `F_{2,3}` are `H⁺ 0`, `H⁺ 1 - H⁺ 0` and the
combination of GGM's `p⁽²⁾`. -/
theorem deriv_tsum_stateIntegralSum {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℤ) :
    let S := fun ε : ℂ => (FurtherTheory.FiveTwoDescendant.stateIntegralSum 2 3).prefactor q ε *
      ∑' n : ℕ, (FurtherTheory.FiveTwoDescendant.stateIntegralSum 2 3).summand q ε
        ((FurtherTheory.FiveTwoDescendant.stateIntegralSum 2 3).index k ![n])
    FurtherTheory.FiveTwoMatrix.hPlus 0 q k = S 0 ∧
      FurtherTheory.FiveTwoMatrix.hPlus 1 q k = S 0 + deriv S 0 ∧
      FurtherTheory.FiveTwoMatrix.hPlus 2 q k =
        (5 / 6 + 4 * StateIntegralDescendant.lambertTwo q 0) * S 0 +
          2 * deriv S 0 + deriv (deriv S) 0 := by
  have hS : (fun ε : ℂ => (FurtherTheory.FiveTwoDescendant.stateIntegralSum 2 3).prefactor q ε *
      ∑' n : ℕ, (FurtherTheory.FiveTwoDescendant.stateIntegralSum 2 3).summand q ε
        ((FurtherTheory.FiveTwoDescendant.stateIntegralSum 2 3).index k ![n])) =ᶠ[𝓝 0]
      StateIntegralDescendant.series 2 3 q k := by
    filter_upwards [FurtherTheory.StateIntegralExpansion.eventually_norm_mul_exp_lt hq 1] with ε hε
    rw [one_mul] at hε
    rw [← FurtherTheory.StateIntegralExpansion.normalisedSeries_of_norm_lt hq hε,
      FurtherTheory.StateIntegralExpansion.normalisedSeries]
    refine congrArg₂ (· * ·) (by simp [DeformedSum.prefactor]) (tsum_congr fun n => ?_)
    refine (summand_stateIntegralSum_deformed q 2 3 k n ε).trans ?_
    rw [FurtherTheory.StateIntegralExpansion.rationalTerm, neg_pow (exp ε), ← exp_nat_mul]
    have : exp (ε * (k + (2 : ℕ) * n)) = exp (((2 * n : ℕ) : ℂ) * ε) * exp (k * ε) := by
      rw [← exp_add]; push_cast; ring_nf
    rw [this]
    ring
  intro S
  have := FurtherTheory.FiveTwoMatrix.hPlus_eq hq0 hq k
  simpa [S, hS.eq_of_nhds, hS.deriv_eq, hS.deriv.deriv_eq, StateIntegralDescendant.derivative,
    iteratedDeriv_succ', iteratedDeriv_zero, iteratedDeriv_one] using this

/-- **The printed expansions of `H⁺ 0`, `H⁺ 1`, `H⁺ 2` at `λ = 0`**: the derivatives of the deformed
sums of `5₂` inside the unit circle begin `1`, `1 - 3 q` and `5/6 - 5 q`. -/
theorem isBigO_derivatives_fiveTwo_plus {c : ℂ → Fin 3 → ℂ}
    (hc : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → HasDerivatives FurtherTheory.FiveTwoMatrix.sums q 0 (c q)) :
    (fun q => c q 0 - 1) =O[𝓝[≠] (0 : ℂ)] (fun q => q ^ 2) ∧
      (fun q => c q 1 - (1 - 3 * q)) =O[𝓝[≠] (0 : ℂ)] (fun q => q ^ 2) ∧
      (fun q => c q 2 - (5 / 6 - 5 * q)) =O[𝓝[≠] (0 : ℂ)] (fun q => q ^ 2) := by
  have e : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ j, c q j = FurtherTheory.FiveTwoMatrix.hPlus j q 0 := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hq1
    have hq' : ‖q‖ < 1 := by simpa using hq1
    exact congrFun (hasDerivatives_unique (hc q hq hq')
      (FurtherTheory.FiveTwoMatrix.hasDerivatives_plus hq hq' 0))
  refine ⟨?_, ?_, ?_⟩
  · refine (FurtherTheory.FiveTwoExpansion.isBigO_hPlus 0).congr' ?_ EventuallyEq.rfl
    filter_upwards [e] with q h; simp [h]
  · refine (FurtherTheory.FiveTwoExpansion.isBigO_hPlus 1).congr' ?_ EventuallyEq.rfl
    filter_upwards [e] with q h; simp [h]; ring
  · refine (FurtherTheory.FiveTwoExpansion.isBigO_hPlus 2).congr' ?_ EventuallyEq.rfl
    filter_upwards [e] with q h; simp [h]; ring

/-- **The printed expansions of `H⁻ 0`, `H⁻ 1`, `H⁻ 2` at `μ = 0`**: with the signs `(-1)^j`, the
derivatives of the same sums at the inverse nome begin `1 - q`, `1/2 - 9/2 q` and
`1/6 - 37/6 q`. -/
theorem isBigO_derivatives_fiveTwo_minus {c : ℂ → Fin 3 → ℂ}
    (hc : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → HasDerivatives FurtherTheory.FiveTwoMatrix.sums q⁻¹ 0 (c q)) :
    (fun q => c q 0 - (1 - q)) =O[𝓝[≠] (0 : ℂ)] (fun q => q ^ 2) ∧
      (fun q => -c q 1 - (1 / 2 - 9 / 2 * q)) =O[𝓝[≠] (0 : ℂ)] (fun q => q ^ 2) ∧
      (fun q => c q 2 - (1 / 6 - 37 / 6 * q)) =O[𝓝[≠] (0 : ℂ)] (fun q => q ^ 2) := by
  have e : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ j, c q j =
      (-1) ^ (j : ℕ) * FurtherTheory.FiveTwoMatrix.hMinus j q 0 := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hq1
    have hq' : ‖q‖ < 1 := by simpa using hq1
    have hq'' : 1 < ‖q⁻¹‖ := by
      rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hq)).2 hq'
    simpa using congrFun (hasDerivatives_unique (hc q hq hq')
      (FurtherTheory.FiveTwoMatrix.hasDerivatives_minus (inv_ne_zero hq) hq'' 0))
  refine ⟨?_, ?_, ?_⟩
  · refine (FurtherTheory.FiveTwoExpansion.isBigO_hMinus 0).congr' ?_ EventuallyEq.rfl
    filter_upwards [e] with q h; simp [h]; ring
  · refine (FurtherTheory.FiveTwoExpansion.isBigO_hMinus 1).congr' ?_ EventuallyEq.rfl
    filter_upwards [e] with q h; simp [h]; ring
  · refine (FurtherTheory.FiveTwoExpansion.isBigO_hMinus 2).congr' ?_ EventuallyEq.rfl
    filter_upwards [e] with q h; simp [h]; ring

/-- **The symmetry `H⁺ j λ (q⁻¹) = (-1)^j H⁻ j (-λ) (q)`, summand by summand in every order `j`**:
the `n`-th summand of the deformed sum of `H⁻` at `-k` is the rational function `t_n(q⁻¹)` of `H⁺`
at `-ε`, so their derivatives differ by `(-1)^j`. -/
theorem iteratedDeriv_summand_fiveTwo_symm {q : ℂ} (hq0 : q ≠ 0) (k : ℤ) (n j : ℕ) :
    iteratedDeriv j (fun ε : ℂ => (FurtherTheory.FiveTwoDescendant.stateIntegralSum 1 3).summand q ε
        ((FurtherTheory.FiveTwoDescendant.stateIntegralSum 1 3).index (-k) ![n])) 0 =
      (-1) ^ j * iteratedDeriv j (fun ε : ℂ => exp ε ^ (2 * n) *
        q⁻¹ ^ ((n : ℤ) * (n + 1) + k * n) * exp ((k : ℂ) * ε) /
        (∏ i ∈ Finset.range n, (1 - q⁻¹ ^ (i + 1) * exp ε)) ^ 3) 0 := by
  have e : (((2 * (n * (n + 1) / 2) : ℕ) : ℤ) + k * n) = (n : ℤ) * (n + 1) + k * n := by
    rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd]; push_cast; ring
  set g := fun ε : ℂ => exp ε ^ (2 * n) *
    q⁻¹ ^ ((n : ℤ) * (n + 1) + k * n) * exp ((k : ℂ) * ε) /
    (∏ i ∈ Finset.range n, (1 - q⁻¹ ^ (i + 1) * exp ε)) ^ 3 with hg
  rw [funext fun ε => show (FurtherTheory.FiveTwoDescendant.stateIntegralSum 1 3).summand q ε
        ((FurtherTheory.FiveTwoDescendant.stateIntegralSum 1 3).index (-k) ![n]) = g (-ε) from by
      have h := summand_stateIntegralSum_deformed_inv hq0 2 1 k n ε
      rw [e] at h
      simp only [hg]
      rw [neg_pow (exp (-ε)) (2 * n)] at h
      simpa [pow_mul] using h,
    iteratedDeriv_comp_neg, neg_zero, smul_eq_mul]

/-- The descendants of the Kashaev invariant of `4₁` have the summands
`(q; q)ₙ (q⁻¹; q⁻¹)ₙ q^(m n)`, those of the deformed sum with `(A, B) = (-1, -2)`. -/
theorem summand_kashaev {q : ℂ} (hq0 : q ≠ 0) (m : ℤ) (n : ℕ) :
    (FurtherTheory.FiveTwoDescendant.stateIntegralSum (-1) (-2)).summand q 0
        ((FurtherTheory.FiveTwoDescendant.stateIntegralSum (-1) (-2)).index m ![n]) =
      (∏ i ∈ Finset.range n, ((1 - q ^ (i + 1)) * (1 - q⁻¹ ^ (i + 1)))) * q ^ (m * n) := by
  have hp : ∀ N : ℕ, ∏ i ∈ Finset.range N, ((1 - q ^ (i + 1)) * (1 - q⁻¹ ^ (i + 1))) =
      (-1) ^ N * q ^ (-((N : ℤ) * (N + 1) / 2)) *
        (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih,
        show -(((N + 1 : ℕ) : ℤ) * (((N + 1 : ℕ) : ℤ) + 1) / 2) =
          -((N : ℤ) * (N + 1) / 2) + -(((N + 1 : ℕ) : ℤ)) by
        push_cast
        rw [show ((N : ℤ) + 1) * ((N : ℤ) + 1 + 1) = (N : ℤ) * (N + 1) + (N + 1) * 2 by ring,
          Int.add_mul_ediv_right _ _ two_ne_zero]
        ring,
        zpow_add₀ hq0, zpow_neg q ((N + 1 : ℕ) : ℤ), zpow_natCast, inv_pow]
      have := pow_ne_zero (N + 1) hq0
      field_simp
      ring
  rw [summand_stateIntegralSum, hp, zpow_add₀ hq0, zpow_neg _ 2, div_inv_eq_mul, zpow_ofNat,
    neg_one_mul, neg_one_mul, zpow_neg (-1 : ℂ) (n : ℤ), zpow_natCast]
  rw [← inv_pow (-1 : ℂ), inv_neg, inv_one]
  ring

/-- Every monomial `c p^(l k + d) e^(w k ε)` with rational `c` and integers `l`, `d`, `w`, also
negative ones, is a single term without products, at every nome in the punctured disc. -/
theorem exists_monomial (c : ℚ) (l d w : ℤ) :
    ∃ D : DeformedSum, D.s = 0 ∧ D.factors = [] ∧
      ∀ p : ℂ, p ≠ 0 → ‖p‖ < 1 → ∀ (ε : ℂ) (v : Fin (D.s + 1) → ℤ),
        D.summand p ε v = c * p ^ (l * v 0 + d) * exp (ε * (w * v 0)) :=
  ⟨⟨0, c, 0, fun _ => l, d, 0, fun _ => w, []⟩, rfl, rfl, fun p _ _ ε v => by
    simp [DeformedSum.summand, DeformedSum.exponent]⟩

/-! ### Monomials and systems -/

/-- The term `p^(l k) e^(k ε)`. -/
abbrev monomialSum (l : ℤ) : DeformedSum where
  s := 0
  coeff := 1
  quad := 0
  lin := fun _ => l
  const := 0
  sign := 0
  weight := fun _ => 1
  factors := []

theorem tsum_monomialSum (l : ℤ) (p ε : ℂ) (k : ℤ) :
    ∑' n : Fin 0 → ℕ, (monomialSum l).summand p ε ((monomialSum l).index k n) =
      p ^ (l * k) * exp (k * ε) := by
  rw [tsum_eq_single default fun n hn => absurd (Subsingleton.elim _ _) hn]
  simp [DeformedSum.summand, DeformedSum.exponent, DeformedSum.index, monomialSum,
    mul_comm ε]

theorem coefficient_exp (c d : ℂ) (j : ℕ) :
    iteratedDeriv j (fun ε : ℂ => c * exp (d * ε)) 0 = c * d ^ j := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
  simp

theorem analyticAt_const_mul_exp (c d : ℂ) : AnalyticAt ℂ (fun ε : ℂ => c * exp (d * ε)) 0 :=
  Differentiable.analyticAt (by fun_prop) 0

/-- A monomial has a function holomorphic at `0` as total. -/
theorem hasDerivatives_monomialSum {r : ℕ} (l : ℤ) (p : ℂ) (k : ℤ) :
    HasDerivatives [monomialSum l] p k fun j : Fin r => p ^ (l * k) * (k : ℂ) ^ (j : ℕ) := by
  refine ⟨fun ε => p ^ (l * k) * exp (k * ε), analyticAt_const_mul_exp _ _,
    Eventually.of_forall fun ε => ⟨fun D hD => ?_, ?_⟩, fun j => (coefficient_exp _ _ _).symm⟩
  · obtain rfl := List.mem_singleton.mp hD
    exact (hasSum_fintype (β := Fin 0 → ℕ) _).summable
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_nil, add_zero,
      DeformedSum.prefactor, tsum_monomialSum, one_mul]

/-- The members are the consecutive derivatives. -/
theorem isDescendantSeries_powers (l : ℤ) :
    IsDescendantSeries fun (j : Fin 2) p k => p ^ (l * k) * (k : ℂ) ^ (j : ℕ) :=
  ⟨[monomialSum l], fun p _ _ k => hasDerivatives_monomialSum l p k⟩

/-- The one term `1 / (1 - e^ε)`. -/
abbrev poleSum : DeformedSum where
  s := 0
  coeff := 1
  quad := 0
  lin := 0
  const := 0
  sign := 0
  weight := 0
  factors := [{ form := 0, shift := -1, slope := 1, power := -1 },
    { form := 0, shift := 0, slope := 1, power := 1 }]

/-- A total with a pole at `ε = 0` has no derivatives there. -/
theorem not_hasDerivatives_poleSum {p : ℂ} (hp : ‖p‖ ≠ 1) (k : ℤ) (c : Fin 1 → ℂ) :
    ¬HasDerivatives [poleSum] p k c := by
  rintro ⟨g, hg, e, -⟩
  have h : Tendsto (fun ε : ℂ => (1 - exp ε) * g ε) (𝓝[≠] 0) (𝓝 0) := by
    have := ((continuousAt_const (y := (1 : ℂ))).sub continuous_exp.continuousAt).mul
      hg.continuousAt
    simpa [Pi.mul_def] using this.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h)
  filter_upwards [e, (FurtherTheory.StateIntegralExpansion.eventually_normalisedProduct_ne_zero hp 1
    ).filter_mono nhdsWithin_le_nhds,
    (hasDerivAt_exp (0 : ℂ)).eventually_ne (c := 1) (exp_ne_zero 0)] with ε h1 h2 h3
  rw [← h1.2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [tsum_eq_single ![] fun n hn => absurd (Subsingleton.elim _ _) hn]
  rw [one_mul] at h2
  have h4 : 1 - exp ε ≠ 0 := sub_ne_zero.2 h3.symm
  simp [DeformedSum.prefactor, DeformedSum.summand, DeformedSum.exponent, Factor.value, h2, h4]

/-- The one term `(1 - e^ε) / (1 - e^ε)`. -/
abbrev quotientSum : DeformedSum where
  s := 0
  coeff := 1
  quad := 0
  lin := 0
  const := 0
  sign := 0
  weight := 0
  factors := [{ form := 0, shift := -1, slope := 1, power := 1 },
    { form := 0, shift := -1, slope := 1, power := -1 }]

/-- The total is compared near `ε = 0` and not at it: this one is `1` with a gap at `ε = 0`. -/
theorem hasDerivatives_quotientSum {p : ℂ} (hp : ‖p‖ ≠ 1) (k : ℤ) :
    HasDerivatives [quotientSum] p k fun _ : Fin 1 => 1 := by
  refine ⟨fun _ => 1, analyticAt_const, ?_, fun j => by fin_cases j; simp⟩
  filter_upwards [(FurtherTheory.StateIntegralExpansion.eventually_normalisedProduct_ne_zero hp 1
    ).filter_mono nhdsWithin_le_nhds,
    (hasDerivAt_exp (0 : ℂ)).eventually_ne (c := 1) (exp_ne_zero 0)] with ε h2 h3
  refine ⟨fun D hD => ?_, ?_⟩
  · obtain rfl := List.mem_singleton.mp hD
    exact (hasSum_fintype (β := Fin 0 → ℕ) _).summable
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [tsum_eq_single ![] fun n hn => absurd (Subsingleton.elim _ _) hn]
  rw [one_mul] at h2
  have h4 : 1 - exp ε ≠ 0 := sub_ne_zero.2 h3.symm
  simp [DeformedSum.prefactor, DeformedSum.summand, DeformedSum.exponent, Factor.value, h2, h4]

/-- The sum over `n` of `(1 - e^ε) p^(-n(n+1)/2)`. -/
abbrev divergentSum : DeformedSum where
  s := 1
  coeff := 1
  quad := ![0, ![0, -1]]
  lin := 0
  const := 0
  sign := 0
  weight := 0
  factors := [{ form := 0, shift := -1, slope := 1, power := 1 }]

/-- Convergence is asked near `ε = 0`: this sum converges at `ε = 0`, where its terms vanish, and
diverges beside it. -/
theorem not_hasDerivatives_divergentSum {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (k : ℤ)
    (c : Fin 1 → ℂ) : ¬HasDerivatives [divergentSum] p k c := by
  rintro ⟨g, -, e, -⟩
  obtain ⟨ε, h, h3⟩ := (e.and
    ((hasDerivAt_exp (0 : ℂ)).eventually_ne (c := 1) (exp_ne_zero 0))).exists
  have h4 : 0 < ‖1 - exp ε‖ := norm_pos_iff.2 (sub_ne_zero.2 h3.symm)
  have h5 := ((h.1 _ (List.mem_singleton_self _)).comp_injective
    (Equiv.funUnique (Fin 1) ℕ).symm.injective).tendsto_atTop_zero
  obtain ⟨n, hn⟩ := (h5.eventually_lt_const h4).exists
  have h6 : divergentSum.summand p ε (divergentSum.index k fun _ => n) =
      p ^ (-((n : ℤ) * (n + 1) / 2)) * (1 - exp ε) := by
    have h7 : Finset.Ioi (1 : Fin 2) = ∅ := rfl
    simp [DeformedSum.summand, DeformedSum.exponent, DeformedSum.index, Factor.value,
      Fin.sum_univ_two, h7]
  refine hn.not_ge ?_
  change _ ≤ ‖divergentSum.summand p ε (divergentSum.index k fun _ => n)‖
  rw [h6, norm_mul, norm_zpow]
  exact le_mul_of_one_le_left h4.le (one_le_zpow_of_nonpos₀ (norm_pos_iff.2 hp0) hp.le
    (neg_nonpos.2 (Int.ediv_nonneg (by positivity) zero_le_two)))

/-- The sum over `n` of `p^(k + n) e^(n ε)`. -/
abbrev seriesSum : DeformedSum where
  s := 1
  coeff := 1
  quad := 0
  lin := ![1, 1]
  const := 0
  sign := 0
  weight := ![0, 1]
  factors := []

/-- An infinite sum: `∑ p^(k + n) e^(n ε)` has the derivatives `p^k / (1 - p)` and
`p^(k + 1) / (1 - p)^2`. -/
theorem isDescendantSeries_series :
    IsDescendantSeries fun (j : Fin 2) p k => p ^ (k + (j : ℕ)) / (1 - p) ^ ((j : ℕ) + 1) := by
  refine ⟨[seriesSum], fun p hp0 hp k => ?_⟩
  set g := fun ε : ℂ => p ^ k * (1 - p * exp ε)⁻¹
  have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ‖p * exp ε‖ < 1 :=
    (by fun_prop : Continuous fun ε : ℂ => ‖p * exp ε‖).continuousAt.eventually_lt
      continuousAt_const (by simpa using hp)
  have hterm : ∀ (ε : ℂ) (n : Fin 1 → ℕ),
      seriesSum.summand p ε (seriesSum.index k n) = p ^ k * (p * exp ε) ^ n 0 := fun ε n => by
    simp [DeformedSum.summand, DeformedSum.exponent, DeformedSum.index, Fin.sum_univ_succ,
      zpow_add₀ hp0, mul_pow, ← exp_nat_mul, mul_comm ε]
    ring
  have hne0 : (1 : ℂ) - p ≠ 0 := sub_ne_zero.mpr fun h => by simp [← h] at hp
  have hne : (1 : ℂ) - p * exp 0 ≠ 0 := by simpa using hne0
  have hg : AnalyticAt ℂ g 0 :=
    analyticAt_const.mul ((analyticAt_const.sub (analyticAt_const.mul analyticAt_cexp)).inv hne)
  refine ⟨g, hg, ?_, fun j => ?_⟩
  · filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with ε hε
    refine ⟨fun D hD => ?_, ?_⟩
    · obtain rfl := List.mem_singleton.mp hD
      change Summable fun n : Fin 1 → ℕ => _
      simp only [hterm, norm_mul, norm_pow]
      have hsum := (summable_geometric_of_lt_one (mul_nonneg (norm_nonneg p) (norm_nonneg (exp ε)))
        (by simpa using hε)).mul_left ‖p ^ k‖
      exact (hsum.comp_injective (Equiv.funUnique (Fin 1) ℕ).injective).congr fun n => by simp
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_nil, add_zero,
        DeformedSum.prefactor, one_mul, g, hterm]
      rw [tsum_mul_left, ← tsum_geometric_of_norm_lt_one hε]
      exact congrArg _ ((Equiv.funUnique (Fin 1) ℕ).tsum_eq fun m => (p * exp ε) ^ m)
  · have hd : deriv g 0 = p ^ k * p / (1 - p) ^ 2 := by
      have := ((((hasDerivAt_exp (0 : ℂ)).const_mul p).const_sub 1).inv hne).const_mul (p ^ k)
      refine this.deriv.trans ?_
      simp [mul_div_assoc]
    fin_cases j
    · simp [g, div_eq_mul_inv]
    · simp [iteratedDeriv_one, hd, zpow_add_one₀ hp0, div_eq_mul_inv]

theorem countable_deformedSum : Countable DeformedSum := by
  have : ∀ s, Countable (Factor s) := fun s =>
    Function.Injective.countable (f := fun F : Factor s => (F.form, F.shift, F.slope, F.power))
      (by rintro ⟨⟩ ⟨⟩ h; cases h; rfl)
  exact Function.Injective.countable (f := fun D : DeformedSum =>
    (⟨D.s, D.coeff, D.quad, D.lin, D.const, D.sign, D.weight, D.factors⟩ :
      Σ s : ℕ, ℚ × (Fin (s + 1) → Fin (s + 1) → ℤ) × (Fin (s + 1) → ℤ) × ℤ ×
        (Fin (s + 1) → ℤ) × (Fin (s + 1) → ℤ) × List (Factor s)))
    (by rintro ⟨⟩ ⟨⟩ h; cases h; rfl)

/-- Nothing is asked outside the punctured disc. -/
theorem isDescendantSeries_inside (z : ℂ) :
    IsDescendantSeries fun (_ : Fin 1) p _ => if ‖p‖ < 1 then 1 else z := by
  refine ⟨[monomialSum 0], fun p _ hp k => ?_⟩
  convert hasDerivatives_monomialSum (r := 1) 0 p k using 2 with j
  fin_cases j
  simp [hp]

/-- The deformed product `(p e^ε; p)_∞ / (p; p)_∞`, one factor with no index. -/
abbrev eulerFactor : DeformedSum where
  s := 0
  coeff := 1
  quad := 0
  lin := 0
  const := 0
  sign := 0
  weight := 0
  factors := [{ form := 0, shift := 0, slope := 1, power := 1 }]

/-- The prefactor of one factor with `L = 0` is the deformed product itself. -/
theorem prefactor_eulerFactor {p : ℂ} (hp : ‖p‖ < 1) (ε : ℂ) :
    eulerFactor.prefactor p ε =
      (∏' j : ℕ, (1 - p ^ (j + 1) * exp ε)) / ∏' j : ℕ, (1 - p ^ (j + 1)) := by
  simp [DeformedSum.prefactor, eulerFactor, normalisedProduct, hp]

theorem multipliable_eulerFactor {p : ℂ} (hp : ‖p‖ < 1) :
    MultipliableLocallyUniformlyOn (fun (j : ℕ) (ε : ℂ) => 1 - p ^ (j + 1) * exp ε)
      (Metric.ball 0 1) := by
  simp only [sub_eq_add_neg]
  refine Summable.multipliableLocallyUniformlyOn_nat_one_add Metric.isOpen_ball
    (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg p) hp)).mul_right
      (Real.exp 1)) (Eventually.of_forall fun j ε hε => ?_) fun _ => by fun_prop
  rw [norm_neg, norm_mul, norm_pow, norm_exp]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ((re_le_norm ε).trans (mem_ball_zero_iff.mp hε).le)) (by positivity)

theorem differentiableOn_eulerFactor {p : ℂ} (hp : ‖p‖ < 1) :
    DifferentiableOn ℂ (fun ε : ℂ => ∏' j : ℕ, (1 - p ^ (j + 1) * exp ε)) (Metric.ball 0 1) :=
  (multipliable_eulerFactor hp).hasProdLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun _ => DifferentiableOn.fun_finsetProd fun _ _ => by fun_prop)
    Metric.isOpen_ball

/-- The first `ε`-derivative of the deformed product is the Eisenstein series
`-∑ p^(i+1) / (1 - p^(i+1))`, as in GGM's second solution for the figure-eight knot. -/
theorem hasDerivAt_prefactor_eulerFactor (p : ℂ) (hp : ‖p‖ < 1) :
    HasDerivAt (fun ε => eulerFactor.prefactor p ε)
      (-∑' i : ℕ, p ^ (i + 1) / (1 - p ^ (i + 1))) 0 := by
  simp only [prefactor_eulerFactor hp]
  set g := fun ε : ℂ => ∏' j : ℕ, (1 - p ^ (j + 1) * exp ε)
  have h0 : g 0 = ∏' j : ℕ, (1 - p ^ (j + 1)) := by simp [g]
  have hne : g 0 ≠ 0 := h0 ▸ tprod_one_sub_pow_ne_zero hp le_rfl
  have hd : DifferentiableAt ℂ g 0 :=
    (differentiableOn_eulerFactor hp).differentiableAt (Metric.ball_mem_nhds 0 one_pos)
  have hl : ∀ i : ℕ, logDeriv (fun ε : ℂ => 1 - p ^ (i + 1) * exp ε) 0 =
      -(p ^ (i + 1) / (1 - p ^ (i + 1))) := fun i => by
    simp [logDeriv_apply, neg_div]
  have hsum : Summable fun i : ℕ => p ^ (i + 1) / (1 - p ^ (i + 1)) := by
    refine Summable.of_norm_bounded
      (g := fun i => ‖p‖ ^ (i + 1) / (1 - ‖p‖)) ?_ fun i => ?_
    · exact ((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (norm_nonneg p) hp)).div_const _
    · rw [norm_div, norm_pow]
      refine div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hp) ?_
      calc 1 - ‖p‖ ≤ 1 - ‖p ^ (i + 1)‖ := by
            rw [norm_pow]
            exact sub_le_sub_left (pow_le_of_le_one (norm_nonneg p) hp.le (by omega)) _
        _ ≤ ‖1 - p ^ (i + 1)‖ := by simpa using norm_sub_norm_le (1 : ℂ) (p ^ (i + 1))
  have hlog : logDeriv g 0 = -∑' i : ℕ, p ^ (i + 1) / (1 - p ^ (i + 1)) := by
    rw [logDeriv_tprod_eq_tsum Metric.isOpen_ball (Metric.mem_ball_self one_pos)
      (fun i => by simpa using one_sub_pow_ne_zero hp (show 1 ≤ i + 1 by omega))
      (fun i => by fun_prop) (by simpa only [hl] using hsum.neg) (multipliable_eulerFactor hp) hne,
      tsum_congr hl, tsum_neg]
  have hder : deriv g 0 = g 0 * logDeriv g 0 := by rw [logDeriv_apply]; field_simp
  refine (hd.hasDerivAt.div_const (∏' j : ℕ, (1 - p ^ (j + 1)))).congr_deriv ?_
  rw [hder, hlog, ← h0, mul_div_cancel_left₀ _ hne]

/-- The prefactor enters the totals: a sum with the one term `1` has `1` and the Eisenstein series
as derivatives. -/
theorem hasDerivatives_eulerFactor {p : ℂ} (hp : ‖p‖ < 1) (k : ℤ) :
    HasDerivatives [eulerFactor] p k ![1, -∑' i : ℕ, p ^ (i + 1) / (1 - p ^ (i + 1))] := by
  set g := fun ε : ℂ => eulerFactor.prefactor p ε
  have hg : AnalyticAt ℂ g 0 := by
    refine DifferentiableOn.analyticAt (s := Metric.ball 0 1) ?_ (Metric.ball_mem_nhds 0 one_pos)
    simp only [g, prefactor_eulerFactor hp]
    exact (differentiableOn_eulerFactor hp).div_const _
  refine ⟨g, hg, Eventually.of_forall fun ε => ⟨fun D hD => ?_, ?_⟩, fun j => ?_⟩
  · obtain rfl := List.mem_singleton.mp hD
    exact (hasSum_fintype (β := Fin 0 → ℕ) _).summable
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [tsum_eq_single ![] fun n hn => absurd (Subsingleton.elim _ _) hn]
    simp [g, DeformedSum.summand, DeformedSum.exponent, Factor.value, eulerFactor]
  · fin_cases j
    · simp [g, prefactor_zero eulerFactor hp.ne]
    · simp [iteratedDeriv_one, (hasDerivAt_prefactor_eulerFactor p hp).deriv, g]

/-- An example with a factor: `1` and the Eisenstein series are consecutive derivatives. -/
theorem isDescendantSeries_eulerFactor :
    IsDescendantSeries fun (j : Fin 2) p _ =>
      (![1, -∑' i : ℕ, p ^ (i + 1) / (1 - p ^ (i + 1))] : Fin 2 → ℂ) j :=
  ⟨[eulerFactor], fun _ _ hp k => hasDerivatives_eulerFactor hp k⟩

/-- GGM's pair of the figure-eight knot. -/
abbrev figureEightPair : Fin 2 → ℂ → ℤ → ℂ :=
  ![FigureEightDescendant.gZero, FigureEightDescendant.gOne]

/-- The deformed sum of the figure-eight knot, whose q-series GGM use, with the summand
`(-1)^n p^(n(n+1)/2 + k n) e^(2(k + n)ε) / (p e^(2ε); p)ₙ²`.  The factors without an index enter the
prefactor alone. -/
abbrev descendantSum : DeformedSum where
  s := 1
  coeff := 1
  quad := ![![0, 1], ![0, 1]]
  lin := 0
  const := 0
  sign := ![0, 1]
  weight := ![2, 2]
  factors := [{ form := ![0, 1], shift := 0, slope := 2, power := 2 },
    { form := 0, shift := 0, slope := 2, power := -1 },
    { form := 0, shift := 0, slope := -2, power := -1 }]

/-- The product of `descendantSum` with `-(1 - e^ε)`; added to it, it multiplies it by `e^ε`. -/
abbrev descendantCorrection : DeformedSum where
  s := 1
  coeff := -1
  quad := ![![0, 1], ![0, 1]]
  lin := 0
  const := 0
  sign := ![0, 1]
  weight := ![2, 2]
  factors := [{ form := ![0, 1], shift := 0, slope := 2, power := 2 },
    { form := 0, shift := 0, slope := 2, power := -1 },
    { form := 0, shift := 0, slope := -2, power := -1 },
    { form := 0, shift := -1, slope := 1, power := 1 },
    { form := 0, shift := 0, slope := 1, power := -1 }]

/-- The deformed sums of the figure-eight knot. -/
abbrev figureEightSums : List DeformedSum := [descendantSum, descendantCorrection]

theorem figureEightSums_eq : figureEightSums =
    FurtherTheory.StateIntegralExpansion.expansionSums 1 (1 + 1) 2 (-1) [(-1, 1)] := rfl

/-- GGM's pair by the derivatives of the deformed series of `F_{1,2}`. -/
theorem figureEightPair_eq {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (k : ℤ) :
    figureEightPair 0 p k = StateIntegralDescendant.derivative 1 2 p 0 k ∧
      figureEightPair 1 p k = StateIntegralDescendant.derivative 1 2 p 0 k +
        2 * StateIntegralDescendant.derivative 1 2 p 1 k :=
  FurtherTheory.FigureEightMatrix.pair_eq hp0 hp k

/-- **The derivatives of the deformed sums of the figure-eight knot** are GGM's pair `G⁰, G¹`
inside the unit circle, and outside its values at the inverse nome and `-k`, with the signs
`1, -1`. -/
theorem hasDerivatives_figureEight {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (k : ℤ) :
    (HasDerivatives figureEightSums p k fun j => figureEightPair j p k) ∧
      HasDerivatives figureEightSums p⁻¹ k fun j =>
        (-1) ^ (j : ℕ) * figureEightPair j p (-k) :=
  FurtherTheory.FigureEightMatrix.hasDerivatives_pair hp0 hp k

/-- GGM's pair `G⁰, G¹` consists of consecutive derivatives. -/
theorem isDescendantSeries_figureEight : IsDescendantSeries figureEightPair :=
  ⟨figureEightSums, fun _ hp0 hp k => (hasDerivatives_figureEight hp0 hp k).1⟩

/-- There are countably many lists of deformed sums, so some constant on the negative `k` occurs in
none. -/
theorem exists_not_isDescendantSeries :
    ∃ z : ℂ, ¬ IsDescendantSeries fun (_ : Fin 1) _ k => if k < 0 then z else 1 := by
  by_contra! hall
  choose sums h using hall
  have := countable_deformedSum
  have hinj : Function.Injective sums := fun z z' he => by
    have h1 := h z (1 / 2) (by norm_num) (by norm_num) (-1)
    have h2 := h z' (1 / 2) (by norm_num) (by norm_num) (-1)
    rw [he] at h1
    simpa using congrFun (hasDerivatives_unique h1 h2) 0
  exact not_countable_complex (Set.countable_univ_iff.mpr hinj.countable)

/-! ### Fundamental systems -/

/-- The equation of second differences. -/
def secondDifference : Fin (2 + 1) → ℤ[T;T⁻¹][T;T⁻¹] := ![1, -2, 1]

theorem secondDifference_outer :
    secondDifference 0 ≠ 0 ∧ secondDifference (Fin.last 2) ≠ 0 :=
  ⟨one_ne_zero, one_ne_zero⟩

theorem geometricEquation_outer :
    geometricEquation 0 ≠ 0 ∧ geometricEquation (Fin.last 1) ≠ 0 :=
  ⟨neg_ne_zero.mpr ((isUnit_T (R := ℤ) 1).map C).ne_zero, one_ne_zero⟩

theorem isFundamentalSystem_secondDifference (U : Set ℂ) :
    IsFundamentalSystem secondDifference U
      fun (j : Fin 2) p k => p ^ ((0 : ℤ) * k) * (k : ℂ) ^ (j : ℕ) := by
  refine ⟨secondDifference_outer, fun p _ =>
    ⟨fun j m => ?_, clauses_of_casoratian_ne_zero fun m => ?_⟩⟩
  · refine (Fin.sum_univ_three _).trans ?_
    simp only [secondDifference]
    fin_cases j <;> simp [coefficientAt, map_ofNat] <;> ring
  · simp [Matrix.det_fin_two]

theorem casoratian_zpow {p : ℂ} (hp : p ≠ 0) (l : ℤ) (m : ℤ) :
    (Matrix.of fun (i : Fin 1) (_ : Fin 1) => p ^ (l * (m + i))).det ≠ 0 := by
  simp [zpow_ne_zero _ hp]

/-- `p^k` in the regime `|q| < 1`. -/
theorem isFundamentalSystem_geometric :
    IsFundamentalSystem geometricEquation {q | ‖q‖ < 1}
      fun (_ : Fin 1) p k => p ^ ((1 : ℤ) * k) := by
  exact ⟨geometricEquation_outer, fun p _ =>
    ⟨fun _ => by simpa using isSolution_geometric p,
      clauses_of_casoratian_ne_zero (casoratian_zpow p.ne_zero 1)⟩⟩

/-- The values outside the set of nomes play no role. -/
theorem isFundamentalSystem_inside :
    IsFundamentalSystem geometricEquation {q | ‖q‖ < 1}
      fun (_ : Fin 1) p k => if ‖p‖ < 1 then p ^ k else 1 := by
  refine ⟨geometricEquation_outer, fun p hp =>
    ⟨fun _ => ?_, clauses_of_casoratian_ne_zero fun m => ?_⟩⟩
  · simpa [Set.mem_ofPred_eq.mp hp] using isSolution_geometric p
  · simpa [Set.mem_ofPred_eq.mp hp] using casoratian_zpow p.ne_zero 1 m

/-- `q^k` in the regime `|q| > 1`, the power `p^(-k)` of `p = q⁻¹`. -/
theorem isFundamentalSystem_geometric_inv :
    IsFundamentalSystem geometricEquation {q | 1 < ‖q‖}
      fun (_ : Fin 1) q k => q⁻¹ ^ ((-1 : ℤ) * k) := by
  refine ⟨geometricEquation_outer, fun q _ =>
    ⟨fun _ => ?_, clauses_of_casoratian_ne_zero fun m => ?_⟩⟩
  · simpa [zpow_neg, inv_zpow'] using isSolution_geometric q
  · simpa using casoratian_zpow (inv_ne_zero q.ne_zero) (-1) m

theorem not_isFundamentalSystem_geometric_inv :
    ¬ IsFundamentalSystem geometricEquation {q | 1 < ‖q‖}
      fun (_ : Fin 1) q k => q⁻¹ ^ ((1 : ℤ) * k) := by
  intro h
  have := (Fin.sum_univ_two _).symm.trans
    ((h.2 (Units.mk0 2 two_ne_zero) (by norm_num)).1 0 0)
  simp [coefficientAt_geometric] at this
  norm_num at this

/-- A basis is asked at every nome of the set: a member that vanishes at the nome `1 / 2` alone is
no fundamental system, although it solves the equation everywhere. -/
theorem not_isFundamentalSystem_exceptional :
    ¬ IsFundamentalSystem geometricEquation {q | ‖q‖ < 1}
      fun (_ : Fin 1) p k => if p = 1 / 2 then 0 else p ^ k := fun h => by
  exact (h.2 (Units.mk0 (1 / 2) (by norm_num)) (by norm_num)).2.1.ne_zero 0
    (funext fun k => by simp)

/-- The equation `(1 - q x) (y(k + 1) - y(k)) = 0`. -/
def halfLineEquation : Fin (1 + 1) → ℤ[T;T⁻¹][T;T⁻¹] :=
  ![-(1 - C (T 1) * T 1), 1 - C (T 1) * T 1]

/-- One argument with non-zero Casoratian is not enough, nor one window: where an outer
coefficient vanishes, a solution can be zero on a half-line on which others are not. -/
theorem not_isFundamentalSystem_halfLine :
    ¬ IsFundamentalSystem halfLineEquation {q | ‖q‖ < 1}
      fun (_ : Fin 1) _ k => if 0 ≤ k then 1 else 0 := fun h => by
  have hy : IsSolution halfLineEquation (Units.mk0 (1 / 2 : ℂ) (by norm_num))
      fun k => if 0 ≤ k then 0 else 1 := fun m => by
    refine (Fin.sum_univ_two _).trans ?_
    rcases lt_trichotomy m (-1) with hm | rfl | hm
    · simp [halfLineEquation, coefficientAt, show ¬0 ≤ m by omega, show ¬0 ≤ m + 1 by omega]
    · simp [halfLineEquation, coefficientAt]
    · simp [show 0 ≤ m by omega, show 0 ≤ m + 1 by omega]
  obtain ⟨c, hc⟩ := (h.2 (Units.mk0 (1 / 2) (by norm_num)) (by norm_num)).2.2 _ hy (-1)
  simpa using hc 0

/-- A window has as many arguments as the order: the constants span the values of the solutions of
this equation at each single argument, though a solution may jump from one to the next. -/
theorem isFundamentalSystem_halfLine_const :
    IsFundamentalSystem halfLineEquation {q | ‖q‖ < 1} fun (_ : Fin 1) _ _ => (1 : ℂ) := by
  have hc : (1 - C (T 1) * T 1 : ℤ[T;T⁻¹][T;T⁻¹]) ≠ 0 := fun e => by
    have := congrArg (eval₂ (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) 1) e
    norm_num at this
  refine ⟨⟨neg_ne_zero.mpr hc, hc⟩, fun p _ => ⟨fun _ m => ?_,
    .of_subsingleton 0 one_ne_zero, fun y _ m => ⟨fun _ => y m, fun i => ?_⟩⟩⟩
  · simp [halfLineEquation, coefficientAt, Fin.sum_univ_two]
  · obtain rfl := Subsingleton.elim i 0
    simp

/-- The equation `(x - 1) y(k) + (x - q²) y(k + 1) = 0`. -/
def gapEquation : Fin (1 + 1) → ℤ[T;T⁻¹][T;T⁻¹] := ![T 1 - 1, T 1 - C (T 2)]

/-- A solution of `gapEquation` that vanishes at `1` and `2` alone. -/
def gapSolution (q : ℂ) (k : ℤ) : ℂ :=
  (-(q ^ 2)⁻¹) ^ k * ((q ^ (k - 1) - 1) * (q ^ (k - 2) - 1))

theorem isSolution_gapSolution (q : ℂˣ) : IsSolution gapEquation q (gapSolution q) := by
  intro m
  refine (Fin.sum_univ_two _).trans ?_
  have hq := q.ne_zero
  have hm : (-((q : ℂ) ^ 2)⁻¹) ^ (m + 1) = (-((q : ℂ) ^ 2)⁻¹) ^ m * (-((q : ℂ) ^ 2)⁻¹) :=
    zpow_add_one₀ (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hq))) m
  simp [gapEquation, gapSolution, coefficientAt, hm, zpow_sub₀ hq, zpow_add₀ hq]
  field_simp
  ring

/-- In the disc no power of the nome but the zeroth is `1`. -/
theorem zpow_ne_one_of_norm_lt {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {n : ℤ} (hn : n ≠ 0) :
    q ^ n ≠ 1 := fun e => by
  have h1 := congrArg (‖·‖) e
  simp only [norm_zpow, norm_one] at h1
  exact hn ((zpow_right_injective₀ (norm_pos_iff.mpr hq0) hq.ne) (h1.trans (zpow_zero _).symm))

/-- The Casoratian may vanish where all solutions are forced to: every solution of `gapEquation` is
zero at `1` and `2`, and `gapSolution`, zero there alone, is a fundamental system. -/
theorem isFundamentalSystem_gap :
    IsFundamentalSystem gapEquation {q | ‖q‖ < 1} fun (_ : Fin 1) => gapSolution := by
  refine ⟨⟨fun e => ?_, fun e => ?_⟩, fun q hq => ⟨fun _ => isSolution_gapSolution q, ?_⟩⟩
  · have := congrArg (eval₂ (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero))
      (Units.mk0 (2 : ℚ) two_ne_zero)) e
    norm_num [gapEquation] at this
  · have := congrArg (eval₂ (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero))
      (Units.mk0 (2 : ℚ) two_ne_zero)) e
    norm_num [gapEquation, Fin.last] at this
  have hne : ∀ k : ℤ, k ≠ 1 → k ≠ 2 →
      (Matrix.of fun i (_ : Fin 1) => gapSolution q (k + (i : Fin 1))).det ≠ 0 := fun k h1 h2 => by
    simp [gapSolution, zpow_ne_zero, q.ne_zero, sub_eq_zero,
      zpow_ne_one_of_norm_lt q.ne_zero hq (show k - 1 ≠ 0 by omega),
      zpow_ne_one_of_norm_lt q.ne_zero hq (show k - 2 ≠ 0 by omega)]
  refine ⟨linearIndependent_of_casoratian_ne_zero (hne 0 (by omega) (by omega)), fun y hy m => ?_⟩
  by_cases hm : m = 1 ∨ m = 2
  · have e0 := (Fin.sum_univ_two _).symm.trans (hy 0)
    have e1 := (Fin.sum_univ_two _).symm.trans (hy 1)
    have hq2 : (1 : ℂ) - (q : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 fun e =>
      zpow_ne_one_of_norm_lt q.ne_zero hq two_ne_zero (by exact_mod_cast e.symm)
    have hq1 : (q : ℂ) - (q : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 fun e =>
      zpow_ne_one_of_norm_lt q.ne_zero hq one_ne_zero (by
        rw [pow_two] at e; simpa using (mul_right_eq_self₀.1 e.symm).resolve_right q.ne_zero)
    simp [gapEquation, coefficientAt, hq2] at e0
    simp [gapEquation, coefficientAt, e0, hq1] at e1
    refine ⟨0, fun i => ?_⟩
    obtain rfl := Subsingleton.elim i 0
    rcases hm with rfl | rfl <;> simp [e0, e1]
  · exact exists_combination_of_casoratian_ne_zero (hne m (fun e => hm (.inl e))
      fun e => hm (.inr e)) fun i : Fin 1 => y (m + i)

/-- The equation `y(k + 1) = (1 - x) y(k)`, with the singular argument `x = 1`. -/
def singularEquation : Fin (1 + 1) → ℤ[T;T⁻¹][T;T⁻¹] := ![T 1 - 1, 1]

theorem singularEquation_outer :
    singularEquation 0 ≠ 0 ∧ singularEquation (Fin.last 1) ≠ 0 := by
  refine ⟨fun e => ?_, one_ne_zero⟩
  have := congrArg (eval₂ (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero))
    (Units.mk0 (2 : ℚ) two_ne_zero)) e
  norm_num [singularEquation] at this

/-- The solution `1 / ∏ (1 - q^i)`, the product over `k ≤ i < 0`, for `k ≤ 0`, and `0` after. -/
def singularSolution (q : ℂ) (k : ℤ) : ℂ :=
  if k ≤ 0 then (∏ i ∈ Finset.range (-k).toNat, (1 - q ^ (-((i : ℤ) + 1))))⁻¹ else 0

/-- Past a zero of an outer coefficient all solutions may vanish, for ever: an equation with a
singular argument still has a fundamental system. -/
theorem isFundamentalSystem_singular :
    IsFundamentalSystem singularEquation {q | ‖q‖ < 1} fun (_ : Fin 1) => singularSolution := by
  refine ⟨singularEquation_outer, fun q hq => ?_⟩
  have hfac : ∀ i : ℕ, (1 : ℂ) - (q : ℂ) ^ (-((i : ℤ) + 1)) ≠ 0 := fun i => sub_ne_zero.2 fun e =>
    zpow_ne_one_of_norm_lt q.ne_zero hq (by omega) e.symm
  have hsol : IsSolution singularEquation q (singularSolution q) := fun m => by
    refine (Fin.sum_univ_two _).trans ?_
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · obtain ⟨N, rfl⟩ : ∃ N : ℕ, m = -((N : ℤ) + 1) := ⟨(-m - 1).toNat, by omega⟩
      have e1 : singularSolution q (-((N : ℤ) + 1)) = ((∏ i ∈ Finset.range N,
          (1 - (q : ℂ) ^ (-((i : ℤ) + 1)))) * (1 - (q : ℂ) ^ (-((N : ℤ) + 1))))⁻¹ := by
        rw [singularSolution, if_pos (by omega), show (-(-((N : ℤ) + 1))).toNat = N + 1 by omega,
          Finset.prod_range_succ]
      have e2 : singularSolution q (-((N : ℤ) + 1) + 1) = (∏ i ∈ Finset.range N,
          (1 - (q : ℂ) ^ (-((i : ℤ) + 1))))⁻¹ := by
        rw [singularSolution, if_pos (by omega), show (-(-((N : ℤ) + 1) + 1)).toNat = N by omega]
      have h := mul_inv_cancel₀ (hfac N)
      simp only [singularEquation, coefficientAt, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, add_zero, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_one,
        eval₂_T, zpow_one, Units.val_zpow_eq_zpow_val, one_mul, mul_inv]
      linear_combination -(∏ i ∈ Finset.range N, (1 - (q : ℂ) ^ (-((i : ℤ) + 1))))⁻¹ * h
    · simp [singularEquation, coefficientAt, singularSolution]
    · simp [singularSolution, show ¬m ≤ 0 by omega, show ¬m + 1 ≤ 0 by omega]
  have hne : ∀ k : ℤ, k ≤ 0 →
      (Matrix.of fun i (_ : Fin 1) => singularSolution q (k + (i : Fin 1))).det ≠ 0 :=
      fun k hk => by
    simpa [singularSolution, hk, Finset.prod_eq_zero_iff] using fun i _ => hfac i
  refine ⟨fun _ => hsol, linearIndependent_of_casoratian_ne_zero (hne 0 le_rfl), fun y hy m => ?_⟩
  rcases le_or_gt m 0 with hm | hm
  · exact exists_combination_of_casoratian_ne_zero (hne m hm) fun i : Fin 1 => y (m + i)
  · have hz : ∀ N : ℕ, y ((N : ℤ) + 1) = 0 := fun N => by
      induction N with
      | zero => simpa [singularEquation, coefficientAt] using
          (Fin.sum_univ_two _).symm.trans (hy 0)
      | succ N ih => simpa [singularEquation, coefficientAt, ih] using
          (Fin.sum_univ_two _).symm.trans (hy ((N : ℤ) + 1))
    refine ⟨0, fun i => ?_⟩
    obtain rfl := Subsingleton.elim i 0
    have := hz (m - 1).toNat
    rw [show ((m - 1).toNat : ℤ) + 1 = m by omega] at this
    simp [this]

/-- The members are independent: at the nome `-1` the equation `y(k + 1) = (1 - x) y(k)` has the
solution `0` alone, and so no fundamental system. -/
theorem not_isFundamentalSystem_no_solution :
    ¬ IsFundamentalSystem singularEquation {-1} fun (_ : Fin 1) _ _ => (0 : ℂ) := fun h =>
  (h.2 (-1) (by simp)).2.1.ne_zero 0 rfl

/-- **The basis law**: on a stretch free of singular arguments every solution is a combination of a
fundamental system, a unique one where the Casoratian is not zero; where there is no singular
argument the Casoratian vanishes nowhere and this holds on all of `ℤ`. -/
theorem existsUnique_combination_of_isFundamentalSystem {r : ℕ}
    {a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]} {U : Set ℂ} {f : Fin r → ℂ → ℤ → ℂ}
    (h : IsFundamentalSystem a U f) {q : ℂˣ} (hq : (q : ℂ) ∈ U) {y : ℤ → ℂ}
    (hy : IsSolution a q y) :
    (∀ A B : ℤ, A < B → (∀ n, A ≤ n → n < B → coefficientAt q (q ^ n) (a 0) ≠ 0 ∧
        coefficientAt q (q ^ n) (a (Fin.last r)) ≠ 0) →
      (∃ c : Fin r → ℂ, ∀ k, A ≤ k → k < B + r → y k = ∑ j, c j * f j q k) ∧
        ((Matrix.of fun i j : Fin r => f j q (A + i)).det ≠ 0 →
          ∃! c : Fin r → ℂ, ∀ k, A ≤ k → k < B + r → y k = ∑ j, c j * f j q k)) ∧
    ((∀ n : ℤ, coefficientAt q (q ^ n) (a 0) ≠ 0 ∧
        coefficientAt q (q ^ n) (a (Fin.last r)) ≠ 0) →
      (∀ m : ℤ, (Matrix.of fun i j : Fin r => f j q (m + i)).det ≠ 0) ∧
        ∃! c : Fin r → ℂ, ∀ k, y k = ∑ j, c j * f j q k) := by
  refine ⟨fun A B hAB ha => ⟨?_, fun hd =>
    existsUnique_combination_of_casoratian_ne_zero (h.2 q hq).1 le_rfl hAB.le ha hd hy⟩,
    fun ha => ⟨h.casoratian_ne_zero hq ha, h.existsUnique_combination hq ha hy⟩⟩
  obtain ⟨c, hc⟩ := (h.2 q hq).2.2 y hy A
  exact ⟨c, fun k h1 h2 => sub_eq_zero.1 ((hy.sub (IsSolution.sum (h.2 q hq).1 c)).eq_zero_of_window
    le_rfl hAB.le ha (fun i => by simp [hc i]) h1 h2)⟩

/-- The Casoratian is non-zero wherever solutions take arbitrary values on the window. -/
theorem casoratian_ne_zero_of_windows {r : ℕ}
    {a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]} {U : Set ℂ} {f : Fin r → ℂ → ℤ → ℂ}
    (h : IsFundamentalSystem a U f) {q : ℂˣ} (hq : (q : ℂ) ∈ U) (m : ℤ)
    (hw : ∀ v : Fin r → ℂ, ∃ y, IsSolution a q y ∧ ∀ i : Fin r, y (m + i) = v i) :
    (Matrix.of fun i j : Fin r => f j q (m + i)).det ≠ 0 := by
  refine ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.mulVec_surjective_iff_isUnit.1 fun v => ?_)).ne_zero
  obtain ⟨y, hy, hv⟩ := hw v
  obtain ⟨c, hc⟩ := (h.2 q hq).2.2 y hy m
  exact ⟨c, funext fun i => by simp [← hv i, hc i, Matrix.mulVec, dotProduct, mul_comm]⟩

/-- **The source's setting**: without singular arguments a fundamental system is the same as a
family of solutions whose Casoratian vanishes nowhere. -/
theorem isFundamentalSystem_iff_casoratian {r : ℕ}
    {a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]} {U : Set ℂ} (f : Fin r → ℂ → ℤ → ℂ)
    (h0 : a 0 ≠ 0 ∧ a (Fin.last r) ≠ 0)
    (ha : ∀ q : ℂˣ, (q : ℂ) ∈ U → ∀ n : ℤ, coefficientAt q (q ^ n) (a 0) ≠ 0 ∧
      coefficientAt q (q ^ n) (a (Fin.last r)) ≠ 0) :
    IsFundamentalSystem a U f ↔ ∀ q : ℂˣ, (q : ℂ) ∈ U → (∀ j, IsSolution a q (f j q)) ∧
      ∀ m : ℤ, (Matrix.of fun i j : Fin r => f j q (m + i)).det ≠ 0 :=
  ⟨fun h q hq => ⟨(h.2 q hq).1, h.casoratian_ne_zero hq (ha q hq)⟩,
    fun h => ⟨h0, fun q hq => ⟨(h q hq).1, clauses_of_casoratian_ne_zero (h q hq).2⟩⟩⟩

/-- Two equal members are no fundamental system. -/
theorem not_isFundamentalSystem_equal :
    ¬ IsFundamentalSystem secondDifference {q | ‖q‖ < 1} fun (_ : Fin 2) _ _ => (1 : ℂ) :=
  fun h => zero_ne_one ((h.2 (Units.mk0 (1 / 2) (by norm_num)) (by norm_num)).2.1.injective
    (show (fun _ : ℤ => (1 : ℂ)) = fun _ => 1 from rfl) : (0 : Fin 2) = 1)

/-- The Casoratian of the pair of the figure-eight knot is `2`, as GGM's determinant. -/
theorem casoratian_figureEightPair (p : ℂˣ) (hp : ‖(p : ℂ)‖ < 1) (m : ℤ) :
    figureEightPair 0 p m * figureEightPair 1 p (m + 1) -
      figureEightPair 1 p m * figureEightPair 0 p (m + 1) = 2 :=
  FigureEightDescendant.casoratian p.ne_zero hp m

/-- GGM's pair is a fundamental system of their equation in the regime `|q| < 1`. -/
theorem isFundamentalSystem_figureEight :
    IsFundamentalSystem figureEightEquation {q | ‖q‖ < 1} figureEightPair :=
  FurtherTheory.FigureEightMatrix.isFundamentalSystem_pair

/-- GGM's symmetry `m ↦ -m` gives a fundamental system in the regime `|q| > 1`, where
`p = q⁻¹`. -/
theorem isFundamentalSystem_figureEight_inv :
    IsFundamentalSystem figureEightEquation {q | 1 < ‖q‖}
      ![fun q k => FigureEightDescendant.gZero q⁻¹ (-k),
        fun q k => -FigureEightDescendant.gOne q⁻¹ (-k)] :=
  FurtherTheory.FigureEightMatrix.isFundamentalSystem_pair_inv

theorem triangularEquation_outer :
    triangularEquation 0 ≠ 0 ∧ triangularEquation (Fin.last 1) ≠ 0 :=
  ⟨neg_ne_zero.mpr (isUnit_T 1).ne_zero, one_ne_zero⟩

/-- An example with `x` in a coefficient: `p^(k(k-1)/2)` is fundamental for `y(k+1) = x y(k)`. -/
theorem isFundamentalSystem_triangular :
    IsFundamentalSystem triangularEquation {q | ‖q‖ < 1}
      fun (_ : Fin 1) p k => p ^ (k * (k - 1) / 2) := by
  exact ⟨triangularEquation_outer, fun p _ => ⟨fun _ => by simpa using isSolution_triangular p,
    clauses_of_casoratian_ne_zero fun m => by simp [zpow_ne_zero _ p.ne_zero]⟩⟩

/-- An equation whose top coefficient is zero has not the order `1`: at the nome `1` every sequence
solves `(x - 1) y(k) = 0`, but none is a fundamental system. -/
theorem not_isFundamentalSystem_top_zero :
    ¬ IsFundamentalSystem (![T 1 - 1, 0] : Fin (1 + 1) → ℤ[T;T⁻¹][T;T⁻¹]) {1}
      fun (_ : Fin 1) _ _ => (1 : ℂ) := fun h => h.1.2 rfl

/-- The zero equation has no fundamental system: it has no order. -/
theorem not_isFundamentalSystem_zero :
    ¬ IsFundamentalSystem (0 : Fin (1 + 1) → ℤ[T;T⁻¹][T;T⁻¹]) {q | ‖q‖ < 1}
      fun (_ : Fin 1) p k => p ^ ((1 : ℤ) * k) := fun h => h.1.1 rfl

/-- Evaluation of coefficients is multiplicative and kills `0`. -/
theorem coefficientAt_mul_zero {R : Type*} [CommRing R] (q x : Rˣ) (c d : ℤ[T;T⁻¹][T;T⁻¹]) :
    coefficientAt q x (c * d) = coefficientAt q x c * coefficientAt q x d ∧
      coefficientAt q x 0 = 0 :=
  ⟨map_mul _ c d, map_zero _⟩

/-- There is a substitution `x ↦ x / q` of coefficients. -/
theorem exists_shift :
    ∃ σ : ℤ[T;T⁻¹][T;T⁻¹] →+* ℤ[T;T⁻¹][T;T⁻¹], ∀ (N : ℤ) (c : ℤ[T;T⁻¹][T;T⁻¹]),
      coefficientAt (isUnit_T (R := ℤ) 4).unit (isUnit_T (R := ℤ) (4 * N)).unit (σ c) =
        coefficientAt (isUnit_T (R := ℤ) 4).unit (isUnit_T (R := ℤ) (4 * (N - 1))).unit c := by
  set u := ((isUnit_T (R := ℤ) (-1)).map (C : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹][T;T⁻¹])).mul
    (isUnit_T (R := ℤ[T;T⁻¹]) 1)
  refine ⟨eval₂ (C : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹][T;T⁻¹]) u.unit, fun N c => ?_⟩
  set E := eval₂ (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit)
    (isUnit_T (R := ℤ) (4 * N)).unit
  have hu : Units.map (E : ℤ[T;T⁻¹][T;T⁻¹] →* ℤ[T;T⁻¹]) u.unit =
      (isUnit_T (R := ℤ) (4 * (N - 1))).unit := by
    ext1
    show E (C (T (-1)) * T 1) = T (4 * (N - 1))
    simp only [E, map_mul, eval₂_C, eval₂_T, val_unit_zpow, ← T_add]
    ring_nf
  change E (eval₂ _ u.unit c) = eval₂ _ _ c
  induction c using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n c =>
    rw [eval₂_C_mul_T, map_mul, eval₂_C_mul_T, ← hu, ← map_zpow, Units.coe_map]
    simp [E]

/-- The outer coefficients of a minimal recursion do not vanish, so it may have fundamental
systems. -/
theorem outer_ne_zero_of_isMinimalRecursion {r : ℕ} {J : ℕ → ℤ[T;T⁻¹]}
    {a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]} (h : IsMinimalRecursion J a) :
    a 0 ≠ 0 ∧ a (Fin.last r) ≠ 0 := by
  rcases r with - | r
  · have h0 : a 0 ≠ 0 := fun h0 => h.1.1 (funext fun j => by rw [Fin.fin_one_eq_zero j]; exact h0)
    exact ⟨h0, by simpa using h0⟩
  refine ⟨fun h0 => ?_, fun hl => ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_shift
    refine h.2 r (Nat.lt_succ_self r) (fun j => (T 1 - C (T 1)) * σ (a j.succ))
      ⟨fun hb => h.1.1 (funext fun j => ?_), fun N hN => ?_⟩
    · refine Fin.cases h0 (fun j => ?_) j
      refine eq_zero_of_coefficientAt_eq_zero fun N hN => ?_
      have hb' := congrArg (coefficientAt (isUnit_T (R := ℤ) 4).unit
        (isUnit_T (R := ℤ) (4 * (((N + 1 : ℕ) : ℤ)))).unit) (congrFun hb j)
      have hne : coefficientAt (isUnit_T (R := ℤ) 4).unit
          (isUnit_T (R := ℤ) (4 * (((N + 1 : ℕ) : ℤ)))).unit (T 1 - C (T 1)) ≠ 0 := by
        simp only [coefficientAt, map_sub, eval₂_T, eval₂_C, zpow_one, IsUnit.unit_spec,
          sub_ne_zero]
        exact fun he => by
          have := congrArg degree he
          simp only [degree_T, WithBot.coe_inj] at this
          omega
      rw [Pi.zero_apply, (coefficientAt_mul_zero _ _ _ _).1,
        (coefficientAt_mul_zero (isUnit_T (R := ℤ) 4).unit _ 0 0).2] at hb'
      have := (mul_eq_zero.mp hb').resolve_left hne
      rw [hσ] at this
      simpa using this
    · simp only [(coefficientAt_mul_zero _ _ _ _).1, hσ, mul_assoc]
      rw [← Finset.mul_sum]
      rcases eq_or_lt_of_le hN with rfl | hN'
      · simp [coefficientAt]
      · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        have hrec := h.1.2 M (by omega)
        rw [Fin.sum_univ_succ, h0, (coefficientAt_mul_zero (isUnit_T (R := ℤ) 4).unit _ 0 0).2,
          zero_mul, zero_add] at hrec
        refine mul_eq_zero_of_right _ (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hrec)
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        ring_nf
  · refine h.2 r (Nat.lt_succ_self r) (fun j => a j.castSucc)
      ⟨fun hb => h.1.1 (funext (Fin.lastCases hl fun j => congrFun hb j)), fun N hN => ?_⟩
    have hrec := h.1.2 N hN
    rw [Fin.sum_univ_castSucc, hl, (coefficientAt_mul_zero (isUnit_T (R := ℤ) 4).unit _ 0 0).2,
      zero_mul, add_zero] at hrec
    exact hrec

/-! ### Fundamental matrices on both sides of the circle -/

/-- GGM's matrix of the figure-eight knot on both sides of the circle: `G⁰, G¹` inside, and their
values at `q⁻¹` and `-m`, with the signs `1, -1`, outside. -/
def figureEightMatrix : Fin 2 → ℂ → ℤ → ℂ := fun j q k =>
  if ‖q‖ < 1 then figureEightPair j q k else (-1) ^ (j : ℕ) * figureEightPair j q⁻¹ (-k)

/-- **Example:** GGM's matrix of the figure-eight knot. -/
theorem isFundamentalSystemOfDeformedSums_figureEight :
    IsFundamentalSystemOfDeformedSums figureEightEquation figureEightSums figureEightMatrix :=
  FurtherTheory.FigureEightMatrix.isFundamentalSystemOfDeformedSums_matrix

/-- **Example:** GGM's matrix of `5₂`, with the printed series `H⁺ j` inside and
`(-1)^j H⁻ j (1/q, -m)` outside. -/
theorem isFundamentalSystemOfDeformedSums_fiveTwo :
    IsFundamentalSystemOfDeformedSums FurtherTheory.FiveTwoDescendant.equation
      FurtherTheory.FiveTwoMatrix.sums FurtherTheory.FiveTwoMatrix.matrix :=
  FurtherTheory.FiveTwoMatrix.isFundamentalSystemOfDeformedSums_matrix

/-- The one term `q^k` is fundamental for `y(k + 1) = q y(k)` on both sides. -/
theorem isFundamentalSystemOfDeformedSums_geometric :
    IsFundamentalSystemOfDeformedSums geometricEquation [monomialSum 1]
      fun (_ : Fin 1) q k => q ^ k := by
  refine ⟨fun q _ _ m => ?_, geometricEquation_outer, fun q _ =>
    ⟨fun _ => by simpa using isSolution_geometric q,
      clauses_of_casoratian_ne_zero (by simpa using casoratian_zpow q.ne_zero 1)⟩⟩
  convert hasDerivatives_monomialSum (r := 1) 1 q m using 2 with j
  fin_cases j
  simp

/-- The sums are the same on both sides: `2 q^k` outside is a solution, but not the total of the
sums that give `q^k` inside. -/
theorem not_isFundamentalSystemOfDeformedSums_twice :
    ¬IsFundamentalSystemOfDeformedSums geometricEquation [monomialSum 1]
      fun (_ : Fin 1) q k => if ‖q‖ < 1 then q ^ k else 2 * q ^ k := fun h => by
  have h1 := h.1 2 two_ne_zero (by norm_num) 0
  have h2 := hasDerivatives_monomialSum (r := 1) 1 2 0
  have := congrFun (hasDerivatives_unique h1 h2) 0
  norm_num at this

/-- There are countably many lists of sums, so a column cannot be rescaled at will: for some
`z ≠ 0` the solution `z q^k` is no fundamental system of deformed sums. -/
theorem exists_ne_zero_not_isFundamentalSystemOfDeformedSums :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ sums, ¬IsFundamentalSystemOfDeformedSums geometricEquation sums
      fun (_ : Fin 1) q k => z * q ^ k := by
  by_contra! hall
  choose sums h using fun z : {z : ℂ // z ≠ 0} => hall z z.2
  have := countable_deformedSum
  have hinj : Function.Injective sums := fun z z' he => by
    have h1 := (h z).1 (1 / 2) (by norm_num) (by norm_num) 0
    have h2 := (h z').1 (1 / 2) (by norm_num) (by norm_num) 0
    rw [he] at h1
    exact Subtype.ext (by simpa using congrFun (hasDerivatives_unique h1 h2) 0)
  have hc : {z : ℂ | z ≠ 0}.Countable := Set.countable_coe_iff.mp hinj.countable
  exact not_countable_complex ((hc.union (Set.countable_singleton 0)).mono
    fun z _ => (em (z = 0)).elim Or.inr Or.inl)

/-- The powers of the inverse nome outside are no fundamental system, whatever the sums: outside
they do not solve the equation. -/
theorem not_isFundamentalSystemOfDeformedSums_geometric (sums : List DeformedSum) :
    ¬IsFundamentalSystemOfDeformedSums geometricEquation sums
      fun (_ : Fin 1) q k => if ‖q‖ < 1 then q ^ k else q⁻¹ ^ k := fun h => by
  have h1 := (h.2.2 (Units.mk0 (2 : ℂ) (by norm_num)) (by simp)).1 0 0
  obtain ⟨h0, h1'⟩ := coefficientAt_geometric
    (Units.mk0 (2 : ℂ) (by norm_num)) ((Units.mk0 (2 : ℂ) (by norm_num)) ^ (0 : ℤ))
  rw [Fin.sum_univ_two, h0, h1'] at h1
  norm_num at h1

/-- Nor are those inside. -/
theorem not_isFundamentalSystemOfDeformedSums_inside (sums : List DeformedSum) :
    ¬IsFundamentalSystemOfDeformedSums geometricEquation sums
      fun (_ : Fin 1) q k => if ‖q‖ < 1 then q ^ (-k) else q ^ k := fun h => by
  have h1 := (h.2.2 (Units.mk0 (1 / 2 : ℂ) (by norm_num)) (by norm_num)).1 0 0
  obtain ⟨h0, h1'⟩ := coefficientAt_geometric
    (Units.mk0 (1 / 2 : ℂ) (by norm_num)) ((Units.mk0 (1 / 2 : ℂ) (by norm_num)) ^ (0 : ℤ))
  rw [Fin.sum_univ_two, h0, h1'] at h1
  norm_num at h1

/-- The derivatives are asked at every exponent `m`: the columns `1`, `2 m` solve the equation of
second differences and are right at `m = 0`, and are not the derivatives `1`, `m` of `e^(m ε)`. -/
theorem not_isFundamentalSystemOfDeformedSums_secondDifference :
    ¬IsFundamentalSystemOfDeformedSums secondDifference [monomialSum 0]
      fun (j : Fin 2) _ k => (2 * k : ℂ) ^ (j : ℕ) := fun h => by
  have h1 := h.1 2 two_ne_zero (by norm_num) 1
  have := congrFun (hasDerivatives_unique h1 (hasDerivatives_monomialSum (r := 2) 0 2 1)) 1
  norm_num at this

end QDifference.Sanity

end
