import Canon.RingTheory.MvPowerSeries.MultiIndex
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Substitution and congruence modulo a degree

Two tuples `φ`, `ψ` of power series without constant term which agree in degrees below `N` are
carried by a power series `f` to series which agree in degrees below `N`, and below `N + 1` if `f`
has no linear term.
-/

open Finset MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

variable {κ τ R : Type*} [CommRing R] {N : ℕ}

/-- Congruence modulo a degree is symmetric. -/
theorem modEqDegree_symm {f g : MvPowerSeries τ R} (h : ModEqDegree N f g) : ModEqDegree N g f :=
  fun n hn ↦ (h n hn).symm

/-- Congruence modulo a degree is transitive. -/
theorem modEqDegree_trans {f g k : MvPowerSeries τ R} (h : ModEqDegree N f g)
    (h' : ModEqDegree N g k) : ModEqDegree N f k :=
  fun n hn ↦ (h n hn).trans (h' n hn)

/-- Congruence to an indeterminate modulo a degree is stable under ring maps. -/
theorem modEqDegree_map_X {S : Type*} [CommRing S] (ρ : R →+* S) {f : MvPowerSeries τ R} {j : τ}
    (h : ModEqDegree N f (X j)) : ModEqDegree N (MvPowerSeries.map ρ f) (X j) := fun n hn ↦ by
  rw [coeff_map, h n hn, ← coeff_map, map_X]

/-- Congruence modulo a degree is compatible with products. -/
theorem modEqDegree_mul {f f' g g' : MvPowerSeries τ R} (hf : ModEqDegree N f f')
    (hg : ModEqDegree N g g') : ModEqDegree N (f * g) (f' * g') := by
  classical
  intro n hn
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx ↦ ?_
  have hd : x.1.degree + x.2.degree = n.degree := by rw [← map_add, mem_antidiagonal.1 hx]
  rw [hf _ (by omega), hg _ (by omega)]

/-- For series without constant term, products gain one degree of congruence. -/
theorem modEqDegree_mul_succ {f f' g g' : MvPowerSeries τ R} (hf : ModEqDegree N f f')
    (hg : ModEqDegree N g g') (hf0 : constantCoeff f = 0) (hf0' : constantCoeff f' = 0)
    (hg0 : constantCoeff g = 0) (hg0' : constantCoeff g' = 0) :
    ModEqDegree (N + 1) (f * g) (f' * g') := by
  classical
  intro n hn
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx ↦ ?_
  have hd : x.1.degree + x.2.degree = n.degree := by rw [← map_add, mem_antidiagonal.1 hx]
  rcases eq_or_ne x.1 0 with h1 | h1
  · rw [h1, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hf0, hf0',
      zero_mul, zero_mul]
  rcases eq_or_ne x.2 0 with h2 | h2
  · rw [h2, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hg0, hg0',
      mul_zero, mul_zero]
  have := Nat.pos_of_ne_zero fun h ↦ h1 ((Finsupp.degree_eq_zero_iff _).1 h)
  have := Nat.pos_of_ne_zero fun h ↦ h2 ((Finsupp.degree_eq_zero_iff _).1 h)
  rw [hf _ (by omega), hg _ (by omega)]

/-- Congruence modulo a degree is compatible with powers. -/
theorem modEqDegree_pow {f f' : MvPowerSeries τ R} (hf : ModEqDegree N f f') (k : ℕ) :
    ModEqDegree N (f ^ k) (f' ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact fun _ _ ↦ rfl
  | succ k ih => simpa only [pow_succ] using modEqDegree_mul ih hf

variable {φ ψ : κ → MvPowerSeries τ R}

/-- Congruence modulo a degree is compatible with monomials. -/
theorem modEqDegree_prod (h : ∀ j, ModEqDegree N (φ j) (ψ j)) (n : κ →₀ ℕ) :
    ModEqDegree N (n.prod fun s e ↦ φ s ^ e) (n.prod fun s e ↦ ψ s ^ e) := by
  classical
  rw [Finsupp.prod, Finsupp.prod]
  induction n.support using Finset.induction_on with
  | empty => exact fun _ _ ↦ rfl
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact modEqDegree_mul (modEqDegree_pow (h a) _) ih

/-- A nonconstant monomial in series without constant term has no constant term. -/
theorem constantCoeff_prod_eq_zero (h : ∀ j, constantCoeff (φ j) = 0) {n : κ →₀ ℕ} (hn : n ≠ 0) :
    constantCoeff (n.prod fun s e ↦ φ s ^ e) = 0 := by
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.2 hn
  rw [Finsupp.prod, map_prod]
  refine prod_eq_zero hj ?_
  rw [map_pow, h, zero_pow (Finsupp.mem_support_iff.1 hj)]

/-- A monomial of degree at least `2` in series without constant term gains one degree of
congruence. -/
theorem modEqDegree_prod_succ (h : ∀ j, ModEqDegree N (φ j) (ψ j))
    (hφ : ∀ j, constantCoeff (φ j) = 0) (hψ : ∀ j, constantCoeff (ψ j) = 0) {n : κ →₀ ℕ}
    (hn : 2 ≤ n.degree) :
    ModEqDegree (N + 1) (n.prod fun s e ↦ φ s ^ e) (n.prod fun s e ↦ ψ s ^ e) := by
  classical
  obtain ⟨a, ha⟩ : n.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    simp at hn
  have hle : Finsupp.single a 1 ≤ n := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 ha)
  obtain ⟨m, rfl⟩ := exists_add_of_le hle
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hn
  have hsplit (χ : κ → MvPowerSeries τ R) :
      ((Finsupp.single a 1 + m).prod fun s e ↦ χ s ^ e) = χ a * m.prod fun s e ↦ χ s ^ e := by
    rw [Finsupp.prod_add_index' (h := fun s e ↦ χ s ^ e) (fun _ ↦ pow_zero _)
      fun _ _ _ ↦ pow_add _ _ _, Finsupp.prod_single_index (h := fun s e ↦ χ s ^ e) (pow_zero _),
      pow_one]
  rw [hsplit, hsplit]
  exact modEqDegree_mul_succ (h a) (modEqDegree_prod h m) (hφ a) (hψ a)
    (constantCoeff_prod_eq_zero hφ hm) (constantCoeff_prod_eq_zero hψ hm)

/-- The coefficient of `Y^e` in a product `W^n` vanishes if the degree of `e` is less than that of
`n` and `W` has no constant term. -/
theorem coeff_prod_pow_eq_zero {W : κ → MvPowerSeries τ R} (hW : ∀ j, constantCoeff (W j) = 0)
    {n : κ →₀ ℕ} {e : τ →₀ ℕ} (h : e.degree < n.degree) :
    coeff e (n.prod fun s m ↦ W s ^ m) = 0 := by
  refine coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.2 h) ?_)
  refine le_trans ?_ (le_order_prod (fun s ↦ W s ^ n s) n.support)
  rw [Finsupp.degree_apply, Nat.cast_sum]
  exact sum_le_sum fun j _ ↦ le_order_pow_of_constantCoeff_eq_zero _ (hW j)

variable [Finite κ]

/-- Substitution into congruent series. -/
theorem modEqDegree_subst_left {δ δ' : MvPowerSeries κ R} (hδ : ModEqDegree N δ δ')
    (hφ : ∀ j, constantCoeff (φ j) = 0) : ModEqDegree N (δ.subst φ) (δ'.subst φ) := by
  intro e he
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hφ),
    coeff_subst (hasSubst_of_constantCoeff_zero hφ)]
  refine finsum_congr fun n ↦ ?_
  rcases lt_or_ge n.degree N with hn | hn
  · rw [hδ n hn]
  · rw [coeff_prod_pow_eq_zero hφ (by omega), smul_zero, smul_zero]

/-- Substitution respects congruence modulo a degree. -/
theorem modEqDegree_subst (h : ∀ j, ModEqDegree N (φ j) (ψ j))
    (hφ : ∀ j, constantCoeff (φ j) = 0) (hψ : ∀ j, constantCoeff (ψ j) = 0)
    (f : MvPowerSeries κ R) : ModEqDegree N (f.subst φ) (f.subst ψ) := by
  intro e he
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hφ),
    coeff_subst (hasSubst_of_constantCoeff_zero hψ)]
  exact finsum_congr fun n ↦ by rw [modEqDegree_prod h n e he]

/-- Substitution into a series without constant and linear terms gains one degree of congruence. -/
theorem modEqDegree_subst_succ (h : ∀ j, ModEqDegree N (φ j) (ψ j))
    (hφ : ∀ j, constantCoeff (φ j) = 0) (hψ : ∀ j, constantCoeff (ψ j) = 0)
    {f : MvPowerSeries κ R} (hf : ∀ n : κ →₀ ℕ, n.degree < 2 → coeff n f = 0) :
    ModEqDegree (N + 1) (f.subst φ) (f.subst ψ) := by
  intro e he
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hφ),
    coeff_subst (hasSubst_of_constantCoeff_zero hψ)]
  refine finsum_congr fun n ↦ ?_
  rcases lt_or_ge n.degree 2 with hn | hn
  · rw [hf n hn, zero_smul, zero_smul]
  · rw [modEqDegree_prod_succ h hφ hψ hn e he]

end ComplementaryLemmas.FunctionalEquation
