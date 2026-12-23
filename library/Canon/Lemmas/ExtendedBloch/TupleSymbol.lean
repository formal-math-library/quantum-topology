import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.RingTheory.KTheory.PreBloch
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Symbols of quadruples of points of the Riemann sphere

The symbol of the cross-ratio of four points of `ℂ ∪ {∞}` in the pre-Bloch group, extended by zero
to the quadruples of points that are not distinct. Permuting the points multiplies it by the sign
of the permutation, Möbius transformations do not change it, and the five-term relation holds for
all 5-tuples.

## Main definitions

* `PreBloch.tupleSymbol`: the symbol of four points, zero unless they are distinct.

## Main results

* `PreBloch.tupleSymbol_comp_perm`, `PreBloch.tupleSymbol_moebius`,
  `PreBloch.sum_tupleSymbol_eq_zero`.
-/

open scoped MatrixGroups OnePoint

namespace PreBloch

open Classical in
/-- The symbol of the cross-ratio of four points of `ℂ ∪ {∞}`, zero unless they are distinct. -/
noncomputable def tupleSymbol (a : Fin 4 → OnePoint ℂ) : Group :=
  if h : Function.Injective a then Group.symbol (shape a h) else 0

/-- The symbol of four distinct points. -/
theorem tupleSymbol_of_injective {a : Fin 4 → OnePoint ℂ} (h : Function.Injective a) :
    tupleSymbol a = Group.symbol (shape a h) :=
  dif_pos h

/-- The symbol of four points that are not distinct is zero. -/
theorem tupleSymbol_of_not_injective {a : Fin 4 → OnePoint ℂ} (h : ¬ Function.Injective a) :
    tupleSymbol a = 0 :=
  dif_neg h

/-- Four points are distinct exactly when the expression for their cross-ratio is neither `0`
nor `1`. -/
theorem injective_iff_crossRatio (a : Fin 4 → OnePoint ℂ) : Function.Injective a ↔
    crossRatio (a 0) (a 1) (a 2) (a 3) ≠ 0 ∧ crossRatio (a 0) (a 1) (a 2) (a 3) ≠ 1 := by
  refine ⟨fun h => (shape a h).2, fun ⟨h0, h1⟩ => ?_⟩
  rw [crossRatio] at h0
  obtain ⟨⟨n30, n21⟩, n31, n20⟩ : (det (a 3) (a 0) ≠ 0 ∧ det (a 2) (a 1) ≠ 0) ∧
      det (a 3) (a 1) ≠ 0 ∧ det (a 2) (a 0) ≠ 0 := by
    simpa only [ne_eq, div_eq_zero_iff, mul_eq_zero, not_or] using h0
  have n01 : a 0 ≠ a 1 := fun e => h1 (by
    rw [crossRatio, ← e, div_self (mul_ne_zero n30 n20)])
  have n23 : a 2 ≠ a 3 := fun e => h1 (by
    rw [crossRatio, ← e, mul_comm, div_self (mul_ne_zero n21 n20)])
  rw [ne_eq, det_eq_zero_iff] at n30 n21 n31 n20
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- The symbol of four points depends on the value of their cross-ratio alone. -/
theorem tupleSymbol_congr {a b : Fin 4 → OnePoint ℂ}
    (h : crossRatio (a 0) (a 1) (a 2) (a 3) = crossRatio (b 0) (b 1) (b 2) (b 3)) :
    tupleSymbol a = tupleSymbol b := by
  by_cases ha : Function.Injective a
  · have hb : Function.Injective b := by
      rwa [injective_iff_crossRatio, ← h, ← injective_iff_crossRatio]
    rw [tupleSymbol_of_injective ha, tupleSymbol_of_injective hb]
    exact congrArg Group.symbol (Subtype.ext h)
  · have hb : ¬ Function.Injective b := by
      rwa [injective_iff_crossRatio, ← h, ← injective_iff_crossRatio]
    rw [tupleSymbol_of_not_injective ha, tupleSymbol_of_not_injective hb]

/-- The symbol of four points is unchanged by a Möbius transformation. -/
theorem tupleSymbol_moebius (g : SL(2, ℂ)) (a : Fin 4 → OnePoint ℂ) :
    tupleSymbol (fun i => Hyperbolic.moebiusAtInfinity g (a i)) = tupleSymbol a :=
  tupleSymbol_congr (Hyperbolic.crossRatio_moebiusAtInfinity g (a 0) (a 1) (a 2) (a 3))

/-- The five-term relation for five distinct points. -/
theorem sum_tupleSymbol_of_injective {x : Fin 5 → OnePoint ℂ} (hx : Function.Injective x) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • tupleSymbol (x ∘ i.succAbove) = 0 := by
  simp only [tupleSymbol_of_injective (hx.comp Fin.succAbove_right_injective), Group.symbol,
    ← map_zsmul, ← map_sum]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨x, hx, rfl⟩)

/-- The five terms of the relation for five distinct points. -/
theorem fiveTerm_tupleSymbol {a b c d e : OnePoint ℂ} (h : Function.Injective ![a, b, c, d, e]) :
    tupleSymbol ![b, c, d, e] - tupleSymbol ![a, c, d, e] + tupleSymbol ![a, b, d, e] -
      tupleSymbol ![a, b, c, e] + tupleSymbol ![a, b, c, d] = 0 := by
  have H := sum_tupleSymbol_of_injective h
  have e₀ : ![a, b, c, d, e] ∘ Fin.succAbove 0 = ![b, c, d, e] :=
    funext fun i => by fin_cases i <;> rfl
  have e₁ : ![a, b, c, d, e] ∘ Fin.succAbove 1 = ![a, c, d, e] :=
    funext fun i => by fin_cases i <;> rfl
  have e₂ : ![a, b, c, d, e] ∘ Fin.succAbove 2 = ![a, b, d, e] :=
    funext fun i => by fin_cases i <;> rfl
  have e₃ : ![a, b, c, d, e] ∘ Fin.succAbove 3 = ![a, b, c, e] :=
    funext fun i => by fin_cases i <;> rfl
  have e₄ : ![a, b, c, d, e] ∘ Fin.succAbove 4 = ![a, b, c, d] :=
    funext fun i => by fin_cases i <;> rfl
  rw [Fin.sum_univ_five, e₀, e₁, e₂, e₃, e₄] at H
  rw [← H]
  norm_num [pow_succ]
  abel

/-- Interchanging the first two points changes the sign of the symbol. -/
theorem tupleSymbol_swap_left (a b c d : OnePoint ℂ) :
    tupleSymbol ![b, a, c, d] = -tupleSymbol ![a, b, c, d] := by
  have c₁ : ∀ c d : ℂ, crossRatio (0 : ℂ) ∞ c d = d / c := fun c d => by
    simp [crossRatio, det, coord]
  have c₂ : ∀ c d : ℂ, crossRatio ∞ (0 : ℂ) c d = c / d := fun c d => by
    simp [crossRatio, det, coord]
  let f : ℂ → ℂ → Group := fun c d =>
    tupleSymbol ![(0 : ℂ), ∞, c, d] + tupleSymbol ![∞, (0 : ℂ), c, d]
  have congr : ∀ {c d c' d' : ℂ}, d / c = d' / c' → f c d = f c' d' := fun {c d c' d'} h =>
    congrArg₂ (· + ·) (tupleSymbol_congr ((c₁ c d).trans (h.trans (c₁ c' d').symm)))
      (tupleSymbol_congr ((c₂ c d).trans
        ((by rw [← inv_div, h, inv_div] : c / d = c' / d').trans (c₂ c' d').symm)))
  have comm : ∀ c d, f c d = f d c := fun c d => (add_comm _ _).trans <|
    congrArg₂ (· + ·) (tupleSymbol_congr ((c₂ c d).trans (c₁ d c).symm))
      (tupleSymbol_congr ((c₁ c d).trans (c₂ d c).symm))
  have zero : ∀ z, f 1 z = 0 := fun z => by
    by_cases hz : z ≠ 0 ∧ z ≠ 1
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
      have s0 : s ≠ 0 := fun h => hz.1 (by rw [← hs, h, zero_pow two_ne_zero])
      have s1 : s ≠ 1 := fun h => hz.2 (by rw [← hs, h, one_pow])
      have zs : z ≠ s := fun h => s1 (mul_left_cancel₀ s0 (by rw [← sq, hs, h, mul_one]))
      have i₁ : Function.Injective ![((0 : ℂ) : OnePoint ℂ), ∞, (1 : ℂ), z, s] := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp_all
      have i₂ : Function.Injective ![∞, ((0 : ℂ) : OnePoint ℂ), (1 : ℂ), z, s] := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp_all
      have h : f z s - f 1 s + f 1 z = 0 := by
        linear_combination (norm := (simp only [f]; abel))
          fiveTerm_tupleSymbol i₁ + fiveTerm_tupleSymbol i₂
      have e : z / s = s / 1 := by rw [← hs, sq, mul_div_cancel_right₀ s s0, div_one]
      rwa [comm z s, congr e, sub_self, zero_add] at h
    · have n₁ : ¬ Function.Injective ![((0 : ℂ) : OnePoint ℂ), ∞, (1 : ℂ), z] := by
        rw [injective_iff_crossRatio]
        change ¬ (crossRatio (0 : ℂ) ∞ (1 : ℂ) z ≠ 0 ∧ crossRatio (0 : ℂ) ∞ (1 : ℂ) z ≠ 1)
        rwa [c₁, div_one]
      have n₂ : ¬ Function.Injective ![∞, ((0 : ℂ) : OnePoint ℂ), (1 : ℂ), z] := by
        rw [injective_iff_crossRatio]
        change ¬ (crossRatio ∞ (0 : ℂ) (1 : ℂ) z ≠ 0 ∧ crossRatio ∞ (0 : ℂ) (1 : ℂ) z ≠ 1)
        rwa [c₂, one_div, ne_eq, inv_eq_zero, ne_eq, inv_eq_one]
      simp only [f, tupleSymbol_of_not_injective n₁, tupleSymbol_of_not_injective n₂, add_zero]
  rw [eq_neg_iff_add_eq_zero, add_comm, ← zero (crossRatio a b c d)]
  exact congrArg₂ (· + ·) (tupleSymbol_congr ((c₁ 1 _).trans (div_one _)).symm)
    (tupleSymbol_congr ((one_div_div _ _).symm.trans (c₂ 1 _).symm))

/-- Interchanging the last two points changes the sign of the symbol. -/
theorem tupleSymbol_swap_right (a b c d : OnePoint ℂ) :
    tupleSymbol ![a, b, d, c] = -tupleSymbol ![a, b, c, d] := by
  rw [← tupleSymbol_swap_left]
  refine tupleSymbol_congr ?_
  change det c a * det d b / (det c b * det d a) = det d b * det c a / (det d a * det c b)
  rw [mul_comm, mul_comm (det c b)]

/-- Interchanging the middle points changes the sign of the symbol. -/
theorem tupleSymbol_swap_middle (a b c d : OnePoint ℂ) :
    tupleSymbol ![a, c, b, d] = -tupleSymbol ![a, b, c, d] := by
  by_cases h : Function.Injective ![a, b, c, d]
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) two_pos
    -- at a root `w` of `w ^ 2 - w + 1` the exchange inverts the cross-ratio
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w * (w - 1) = -1 := ⟨(1 + s) / 2, by linear_combination hs / 4⟩
    have w0 : w ≠ 0 := by rintro rfl; simp at hw
    have w1 : w ≠ 1 := by rintro rfl; simp at hw
    have c₁ : ∀ z : ℂ, crossRatio (0 : ℂ) ∞ (1 : ℂ) z = z := fun z => by
      simp [crossRatio, det, coord]
    have c₂ : ∀ z : ℂ, crossRatio (0 : ℂ) (1 : ℂ) ∞ z = z / (z - 1) := fun z => by
      simp [crossRatio, det, coord]
    let g : ℂ → Group := fun z =>
      tupleSymbol ![(0 : ℂ), ∞, (1 : ℂ), z] + tupleSymbol ![(0 : ℂ), (1 : ℂ), ∞, z]
    have gw : g w = 0 := by
      have e : tupleSymbol ![(0 : ℂ), (1 : ℂ), ∞, w] = tupleSymbol ![∞, (0 : ℂ), (1 : ℂ), w] := by
        refine tupleSymbol_congr ((c₂ w).trans ?_)
        have e : crossRatio ∞ (0 : ℂ) (1 : ℂ) w = 1 / w := by simp [crossRatio, det, coord]
        refine Eq.trans ?_ e.symm
        rw [div_eq_div_iff (sub_ne_zero.2 w1) w0]
        linear_combination hw
      simp only [g]
      rw [e, tupleSymbol_swap_left, neg_add_cancel]
    have const : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → g z = 0 := fun z z0 z1 => by
      by_cases zw : z = w
      · rw [zw, gw]
      have i₁ : Function.Injective ![((0 : ℂ) : OnePoint ℂ), ∞, (1 : ℂ), z, w] := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp_all
      have i₂ : Function.Injective ![((0 : ℂ) : OnePoint ℂ), (1 : ℂ), ∞, z, w] := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp_all
      rw [← gw]
      linear_combination (norm := (simp only [g]; abel))
        fiveTerm_tupleSymbol i₁ + fiveTerm_tupleSymbol i₂ -
          tupleSymbol_swap_left ∞ (1 : ℂ) z w
    obtain ⟨z0, z1, hz⟩ := crossRatio_spec h
    have n : det d b * det c a ≠ 0 := fun e => z0 (by rw [crossRatio, e, div_zero])
    have e : crossRatio a c b d = crossRatio a b c d / (crossRatio a b c d - 1) := by
      rw [← neg_sub (1 : ℂ), div_neg, hz, crossRatio, crossRatio,
        div_div_div_cancel_right₀ n, ← neg_div]
      congr 1 <;> simp only [det] <;> ring
    rw [eq_neg_iff_add_eq_zero, add_comm, ← const _ z0 z1]
    exact congrArg₂ (· + ·) (tupleSymbol_congr (c₁ _).symm)
      (tupleSymbol_congr (e.trans (c₂ _).symm))
  · have e : ![a, c, b, d] = ![a, b, c, d] ∘ Equiv.swap 1 2 :=
      funext fun i => by fin_cases i <;> rfl
    rw [e, tupleSymbol_of_not_injective h,
      tupleSymbol_of_not_injective (mt ((Equiv.swap 1 2).injective_comp _).1 h), neg_zero]

/-- Permuting four points multiplies their symbol by the sign of the permutation. -/
theorem tupleSymbol_comp_perm (a : Fin 4 → OnePoint ℂ) (σ : Equiv.Perm (Fin 4)) :
    tupleSymbol (a ∘ σ) = (Equiv.Perm.sign σ : ℤ) • tupleSymbol a := by
  have swap : ∀ (a : Fin 4 → OnePoint ℂ) (i : Fin 3),
      tupleSymbol (a ∘ Equiv.swap i.castSucc i.succ) = -tupleSymbol a := by
    intro a i
    have e : a = ![a 0, a 1, a 2, a 3] := funext fun i => by fin_cases i <;> rfl
    rw [e]
    fin_cases i
    · rw [← tupleSymbol_swap_left]
      congr 1
      ext i
      fin_cases i <;> rfl
    · rw [← tupleSymbol_swap_middle]
      congr 1
      ext i
      fin_cases i <;> rfl
    · rw [← tupleSymbol_swap_right]
      congr 1
      ext i
      fin_cases i <;> rfl
  have key : ∀ τ ∈ Submonoid.closure (Set.range fun i : Fin 3 =>
      Equiv.swap i.castSucc i.succ), ∀ a : Fin 4 → OnePoint ℂ,
      tupleSymbol (a ∘ τ) = (Equiv.Perm.sign τ : ℤ) • tupleSymbol a := by
    intro τ hτ
    induction hτ using Submonoid.closure_induction_left with
    | one => exact fun a => by simp
    | mul_left s hs τ _ ih =>
      intro a
      obtain ⟨i, rfl⟩ := hs
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ih, swap, map_mul,
        Equiv.Perm.sign_swap (Fin.castSucc_lt_succ).ne]
      simp
  exact key σ (by rw [Equiv.Perm.mclosure_swap_castSucc_succ 3]; trivial) a

/-- Leaving out the place `j` of five and reading `j` for `i` is, up to a permutation of sign
`-(-1) ^ (i + j)`, leaving out the place `i`. -/
theorem exists_perm_succAbove (i j : Fin 5) (h : i < j) :
    ∃ σ : Equiv.Perm (Fin 4), (∀ k, i.succAbove (σ k) =
        if j.succAbove k = i then j else j.succAbove k) ∧
      (-1 : ℤ) ^ (j : ℕ) * Equiv.Perm.sign σ = -(-1) ^ (i : ℕ) := by
  revert i j
  set_option maxRecDepth 100000 in
  decide

/-- **The five-term relation** holds for any five points of `ℂ ∪ {∞}`, distinct or not. -/
theorem sum_tupleSymbol_eq_zero (x : Fin 5 → OnePoint ℂ) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • tupleSymbol (x ∘ i.succAbove) = 0 := by
  by_cases hx : Function.Injective x
  · exact sum_tupleSymbol_of_injective hx
  · obtain ⟨i, j, hij, hxij⟩ : ∃ i j : Fin 5, i < j ∧ x i = x j := by
      simp only [Function.Injective, not_forall] at hx
      obtain ⟨i, j, e, hne⟩ := hx
      rcases lt_or_gt_of_ne hne with h | h
      exacts [⟨i, j, h, e⟩, ⟨j, i, h, e.symm⟩]
    obtain ⟨σ, hσ, hs⟩ := exists_perm_succAbove i j hij
    have e : x ∘ j.succAbove = (x ∘ i.succAbove) ∘ σ := funext fun k => by
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, hσ]
      split_ifs with hk
      · rw [hk, hxij]
      · rfl
    rw [Finset.sum_eq_add i j hij.ne (fun k _ hk => ?_) (by simp) (by simp)]
    · rw [e, tupleSymbol_comp_perm, smul_smul, hs, neg_smul, add_neg_cancel]
    · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hk.1.symm
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hk.2.symm
      rw [tupleSymbol_of_not_injective, smul_zero]
      intro h
      have hab : a = b := h (by rw [Function.comp_apply, Function.comp_apply, ha, hb, hxij])
      exact hij.ne (by rw [← ha, ← hb, hab])

end PreBloch
