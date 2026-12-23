import Canon.GukovManolescu.Expansion
import Canon.GukovManolescu.Zhat
import Canon.Lemmas.Inertia.Basic
import Mathlib.Tactic
import Canon.Lemmas.ComplementaryLemmas.PartialDefinite

/-!
# Tests of the q-series of plumbings and of the Laplace transform

The 3-sphere as the vertex `-1` and as the vertex `+1` has the series `-2 q^{-1/2} + 2 q^{1/2}`;
the lens spaces of the vertex `-3` and of the path `-3, -3`; a coefficient of a star with a vertex
of degree `3`; the printed series of `Σ(2, 3, 7)`; independence of the representative of a label,
symmetry under the sign of a label, and finiteness of the sums for weakly negative definite graphs;
the transform of the unknot's series `x^{1/2} - x^{-1/2}`, which gives back the two series of
vertices; monomials; the source's formula for the coefficient `-1/r`; and a series whose transform
is not defined.
-/

namespace GukovManolescu.ZhatTests

open scoped LaurentPolynomial
open LaurentPolynomial Plumbing

/-- The graph with one vertex of weight `w`. -/
def point (w : ℤ) : Graph 1 := ⟨⊥, fun _ => w⟩

theorem linkingMatrix_point (w : ℤ) : (point w).linkingMatrix = Matrix.of fun _ _ => w := by
  ext i j
  fin_cases i; fin_cases j
  simp [Graph.linkingMatrix, point]

theorem coeff_expansionAtOrigin (a : LaurentPolynomial ℚ) (k : ℤ) :
    (expansionAtOrigin a).coeff k = a.coeff k := by
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n r =>
    rw [expansionAtOrigin, eval₂_C_mul_T, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      ← RatFunc.single_zpow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one,
      ← single_eq_C_mul_T, HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases h : k = n
    · simp [h]
    · simp [h, Ne.symm h]

theorem sq_eq : ((T 1 - T (-1) : ℚ[T;T⁻¹]) ^ 2) = T 2 - 2 * T 0 + T (-2) := by
  have h : ∀ a b : ℤ, (T a : ℚ[T;T⁻¹]) * T b = T (a + b) := fun a b => (T_add a b).symm
  rw [sq, sub_mul, mul_sub, mul_sub, h, h, h, h]
  norm_num
  ring

theorem balancedExpansion_one_right (a : LaurentPolynomial ℚ) (k : ℤ) :
    balancedExpansion a 1 k = a.coeff k := by
  simp [balancedExpansion, coeff_expansionAtOrigin]

theorem coeff_T (i l : ℤ) : (T i : ℚ[T;T⁻¹]).coeff l = if l = i then 1 else 0 := by
  rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- An isolated vertex gives `(z - 1/z)² = z² - 2 + z⁻²`. -/
theorem vertexCoeff_zero (l : ℤ) :
    vertexCoeff 0 l = (if l = 2 then 1 else 0) - (if l = 0 then 2 else 0) +
      (if l = -2 then 1 else 0) := by
  rw [vertexCoeff, Nat.zero_sub, pow_zero, balancedExpansion_one_right, Nat.sub_zero, sq_eq,
    two_mul]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, coeff_T]
  split_ifs <;> norm_num

/-- An end of a leg gives `z - 1/z`, a vertex in the middle `1`. -/
theorem vertexCoeff_one_two :
    vertexCoeff 1 1 = 1 ∧ vertexCoeff 1 (-1) = -1 ∧ vertexCoeff 1 0 = 0 ∧ vertexCoeff 2 0 = 1 := by
  have h (l : ℤ) : vertexCoeff 1 l = (if l = 1 then 1 else 0) - (if l = -1 then 1 else 0) := by
    rw [vertexCoeff, show 1 - 2 = 0 from rfl, pow_zero, balancedExpansion_one_right,
      show 2 - 1 = 1 from rfl, pow_one]
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_T]
  refine ⟨by norm_num [h], by norm_num [h], by norm_num [h], ?_⟩
  rw [vertexCoeff, Nat.sub_self, pow_zero, balancedExpansion_one_right]
  simp

theorem expansion_inv (k : ℤ) :
    ((expansionAtOrigin (T 1 - T (-1)))⁻¹).coeff k = if 0 ≤ k ∧ k % 2 = 1 then -1 else 0 := by
  set S : LaurentSeries ℚ := HahnSeries.ofPowerSeries ℤ ℚ
    (PowerSeries.mk fun n => if n % 2 = 1 then (-1 : ℚ) else 0)
  have hS : ∀ k : ℤ, S.coeff k = if 0 ≤ k ∧ k % 2 = 1 then -1 else 0 := fun k => by
    rcases le_or_gt 0 k with hk | hk
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      simp [S, HahnSeries.ofPowerSeries_apply_coeff]
      congr 1
      simp only [eq_iff_iff]
      omega
    · rw [if_neg (by omega)]
      simp only [S, HahnSeries.ofPowerSeries_apply]
      rw [HahnSeries.embDomain_of_notMem_range]
      rintro ⟨n, hn⟩
      simp at hn
      omega
  have hT : ∀ e : ℤ, expansionAtOrigin (T e) = HahnSeries.single e (1 : ℚ) := fun e => by
    rw [expansionAtOrigin, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      ← RatFunc.single_zpow]
  have hmul : expansionAtOrigin (T 1 - T (-1)) * S = 1 := by
    ext k
    rw [map_sub, hT, hT, sub_mul, HahnSeries.coeff_sub, show k = (k - 1) + 1 by ring,
      HahnSeries.coeff_single_mul_add, show k - 1 + 1 = (k + 1) + (-1) by ring,
      HahnSeries.coeff_single_mul_add, show k + 1 + -1 = k by ring, hS, hS, HahnSeries.coeff_one]
    simp only [one_mul]
    split_ifs <;> first | (norm_num; done) | omega
  rw [← eq_inv_of_mul_eq_one_right hmul, hS]

/-- A vertex of degree `3` gives the average of `-(z + z³ + ⋯)` and `z⁻¹ + z⁻³ + ⋯`. -/
theorem vertexCoeff_three_of_odd {l : ℤ} (hl : Odd l) : vertexCoeff 3 l = -l.sign / 2 := by
  have hinv : invert (T 1 - T (-1) : ℚ[T;T⁻¹]) = -(T 1 - T (-1)) := by
    rw [map_sub, invert_T, invert_T, neg_neg, neg_sub]
  have hX : ∀ X : LaurentSeries ℚ, 1 / -X = -X⁻¹ := fun X => by
    rw [one_div]
    exact inv_neg
  rw [vertexCoeff, show 2 - 3 = 0 from rfl, pow_zero, show 3 - 2 = 1 from rfl, pow_one,
    balancedExpansion, hinv, map_neg, map_one invert, map_one expansionAtOrigin, hX, one_div,
    HahnSeries.coeff_neg, expansion_inv, expansion_inv]
  obtain ⟨j, rfl⟩ := hl
  rcases lt_or_ge j 0 with h | h
  · rw [if_neg (by omega), if_pos (by omega), Int.sign_eq_neg_one_of_neg (by omega)]
    norm_num
  · rw [if_pos (by omega), if_neg (by omega), Int.sign_eq_one_of_pos (by omega)]
    norm_num

theorem vertexCoeff_three : vertexCoeff 3 1 = -1 / 2 ∧ vertexCoeff 3 (-1) = 1 / 2 :=
  ⟨by simp [vertexCoeff_three_of_odd odd_one], by simp [vertexCoeff_three_of_odd odd_neg_one]⟩

theorem coeff_expansion_mul (A : LaurentSeries ℚ) (l : ℤ) :
    (expansionAtOrigin (T 1 - T (-1)) * A).coeff l = A.coeff (l - 1) - A.coeff (l + 1) := by
  have hT : ∀ e : ℤ, expansionAtOrigin (T e) = HahnSeries.single e (1 : ℚ) := fun e => by
    rw [expansionAtOrigin, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      ← RatFunc.single_zpow]
  rw [map_sub, hT, hT, sub_mul, HahnSeries.coeff_sub]
  nth_rw 1 [show l = l - 1 + 1 by ring]
  nth_rw 2 [show l = l + 1 + -1 by ring]
  rw [HahnSeries.coeff_single_mul_add, HahnSeries.coeff_single_mul_add, one_mul, one_mul]

theorem vertexCoeff_eq_zpow (d : ℕ) (l : ℤ) :
    vertexCoeff d l = ((expansionAtOrigin (T 1 - T (-1)) ^ (2 - d : ℤ)).coeff l +
      ((-expansionAtOrigin (T 1 - T (-1))) ^ (2 - d : ℤ)).coeff (-l)) / 2 := by
  have hinv : invert (T 1 - T (-1) : ℚ[T;T⁻¹]) = -(T 1 - T (-1)) := by
    rw [map_sub, invert_T, invert_T, neg_neg, neg_sub]
  have h : ∀ X : LaurentSeries ℚ, X ^ (2 - d) / X ^ (d - 2) = X ^ (2 - d : ℤ) := fun X => by
    rcases le_total d 2 with hd | hd
    · rw [Nat.sub_eq_zero_of_le hd, pow_zero, div_one, ← zpow_natCast, Nat.cast_sub hd]
      rfl
    · rw [Nat.sub_eq_zero_of_le hd, pow_zero, one_div, ← zpow_natCast, Nat.cast_sub hd, ← zpow_neg,
        neg_sub]
      rfl
  rw [vertexCoeff, balancedExpansion]
  simp only [map_pow, hinv, map_neg, h]

theorem expansion_ne_zero : expansionAtOrigin (T 1 - T (-1)) ≠ 0 := fun h => by
  have h1 := coeff_expansion_mul 1 1
  rw [h, zero_mul] at h1
  simp [HahnSeries.coeff_one] at h1

/-- **One more edge at a vertex divides its factor by `z - 1/z`**. -/
theorem vertexCoeff_succ (d : ℕ) (l : ℤ) :
    vertexCoeff (d + 1) (l - 1) - vertexCoeff (d + 1) (l + 1) = vertexCoeff d l := by
  have h : ∀ X : LaurentSeries ℚ, X ≠ 0 → X ^ (2 - d : ℤ) = X * X ^ (2 - (d + 1 : ℕ) : ℤ) :=
    fun X hX => by
      rw [← zpow_one_add₀ hX]
      congr 1
      push_cast
      ring
  rw [vertexCoeff_eq_zpow, vertexCoeff_eq_zpow, vertexCoeff_eq_zpow, h _ expansion_ne_zero,
    h _ (neg_ne_zero.2 expansion_ne_zero), neg_mul, HahnSeries.coeff_neg, coeff_expansion_mul,
    coeff_expansion_mul, show -(l - 1) = -l + 1 by ring, show -(l + 1) = -l - 1 by ring]
  ring

/-- **A vertex of degree `4`** gives the average of `z² + 2 z⁴ + ⋯` and `z⁻² + 2 z⁻⁴ + ⋯`. -/
theorem vertexCoeff_four (k : ℤ) : vertexCoeff 4 (2 * k) = |(k : ℚ)| / 2 := by
  have h0 : vertexCoeff 4 0 = 0 := by
    have h : ((expansionAtOrigin (T 1 - T (-1)))⁻¹ * (expansionAtOrigin (T 1 - T (-1)))⁻¹).coeff 0 =
        0 := by
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ij hij => ?_
      have hij' := (Finset.mem_antidiagonal.1 hij).2.2
      rw [expansion_inv, expansion_inv]
      split_ifs <;> first | omega | simp
    have hX : ∀ X : LaurentSeries ℚ, X ^ (2 - (4 : ℕ) : ℤ) = X⁻¹ * X⁻¹ := fun X => by
      rw [show (2 - (4 : ℕ) : ℤ) = -2 by norm_num, zpow_neg, zpow_two, mul_inv]
    have hn : ∀ X : LaurentSeries ℚ, (-X)⁻¹ = -X⁻¹ := fun X => inv_neg
    rw [vertexCoeff_eq_zpow, hX, hX, hn, neg_mul_neg, neg_zero, h]
    norm_num
  have hs : ∀ j : ℤ, vertexCoeff 4 (2 * j) - vertexCoeff 4 (2 * (j + 1)) =
      -((2 * j + 1 : ℤ).sign : ℚ) / 2 := fun j => by
    rw [← vertexCoeff_three_of_odd ⟨j, rfl⟩, ← vertexCoeff_succ 3 (2 * j + 1)]
    congr 2 <;> ring
  induction k using Int.induction_on with
  | zero => simpa using h0
  | succ i hi =>
    have h := hs i
    rw [Int.sign_eq_one_of_pos (by omega), hi] at h
    rw [abs_of_nonneg (by positivity)] at h ⊢
    push_cast at h ⊢
    linarith
  | pred i hi =>
    have h := hs (-i - 1)
    rw [Int.sign_eq_neg_one_of_neg (by omega), sub_add_cancel, hi] at h
    rw [abs_of_nonpos (by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℚ) ≤ i)])] at h ⊢
    push_cast at h ⊢
    linarith

theorem signature_point (w : ℤ) :
    ((point w).linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia = (if 0 < w then 1 else 0) ∧
      ((point w).linkingMatrix.map (Int.cast : ℤ → ℝ)).signature = w.sign := by
  have h : (point w).linkingMatrix.map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun _ => (w : ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [linkingMatrix_point]
  rw [h, Matrix.signature, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal,
    Fintype.card_subtype, Fintype.card_subtype]
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have h1 : ¬ (0 : ℝ) < (w : ℝ) := not_lt.2 (by exact_mod_cast hw.le)
    have h2 : (w : ℝ) < 0 := by exact_mod_cast hw
    simp [h1, h2, Int.sign_eq_neg_one_of_neg hw, hw.not_gt]
  · simp
  · have h1 : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
    simp [h1, h1.not_gt, Int.sign_eq_one_of_pos hw, hw]

/-- The exponent at `ℓ` for one vertex: `(3 sgn w - w) / 4 - ℓ² / (4 w)`. -/
theorem zhatExponent_point (w : ℤ) (hw : w ≠ 0) (l : Fin 1 → ℤ) :
    (point w).zhatExponent l = ((3 * w.sign : ℤ) - (w : ℚ)) / 4 - (l 0 : ℚ) ^ 2 / w / 4 := by
  have hinv : (((point w).linkingMatrix.map (Int.cast : ℤ → ℚ)))⁻¹ =
      Matrix.of fun _ _ => (w : ℚ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp [linkingMatrix_point, Matrix.mul_apply, hw]
  rw [Graph.zhatExponent, hinv, (signature_point w).2]
  simp [dotProduct, Matrix.mulVec, point]
  ring

/-- The series of one vertex, as a sum over the vectors `a + 2 w n`. -/
theorem zhatCoeff_point (w : ℤ) (hw : w ≠ 0) (a : ℤ) (e : ℚ) :
    (point w).zhatCoeff (fun _ => a) e = (-1) ^ (if 0 < w then 1 else 0 : ℕ) *
      ∑ᶠ n : ℤ, if ((3 * w.sign : ℤ) - (w : ℚ)) / 4 - ((a + 2 * (w * n) : ℤ) : ℚ) ^ 2 / w / 4 = e
        then vertexCoeff 0 (a + 2 * (w * n)) else 0 := by
  rw [Graph.zhatCoeff, (signature_point w).1,
    ← finsum_comp_equiv (Equiv.funUnique (Fin 1) ℤ)]
  congr 1
  refine finsum_congr fun n => ?_
  rw [zhatExponent_point w hw]
  have hmul : ((fun _ => a : Fin 1 → ℤ) + 2 • (point w).linkingMatrix.mulVec n) 0 =
      a + 2 * (w * n 0) := by
    simp [linkingMatrix_point, Matrix.mulVec, dotProduct]
  have hd : (point w).degree 0 = 0 := by simp [Graph.degree, point, SimpleGraph.neighborSet]
  simp only [Fin.prod_univ_one, hmul, hd, Equiv.funUnique_apply, Fin.default_eq_zero]

theorem finsum_three {g : ℤ → ℚ} (h : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → n ≠ -1 → g n = 0) :
    ∑ᶠ n, g n = g 0 + g 1 + g (-1) := by
  rw [finsum_eq_sum_of_support_subset g (s := {0, 1, -1}) fun n hn => by
    by_contra hn'
    simp at hn'
    exact hn (h n hn'.1 hn'.2.1 hn'.2.2)]
  simp [add_assoc]

theorem vertexCoeff_far (l : ℤ) (h : l < -2 ∨ 2 < l) : vertexCoeff 0 l = 0 := by
  rw [vertexCoeff_zero, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  ring

/-- The 3-sphere as the vertex `-1`: `-2 q^{-1/2} + 2 q^{1/2}`. -/
theorem zhatCoeff_neg_one : (point (-1)).zhatCoeff (fun _ => 0) (-1 / 2) = -2 ∧
    (point (-1)).zhatCoeff (fun _ => 0) (1 / 2) = 2 := by
  constructor <;>
  · rw [zhatCoeff_point _ (by norm_num), finsum_three (fun n h0 h1 h2 => by
      rw [vertexCoeff_far _ (by omega), ite_self])]
    norm_num [vertexCoeff_zero]

/-- The same series from the vertex `+1`: the signature and the sign `(-1)^π` are needed. -/
theorem zhatCoeff_one : (point 1).zhatCoeff (fun _ => 0) (-1 / 2) = -2 ∧
    (point 1).zhatCoeff (fun _ => 0) (1 / 2) = 2 := by
  constructor <;>
  · rw [zhatCoeff_point _ (by norm_num), finsum_three (fun n h0 h1 h2 => by
      rw [vertexCoeff_far _ (by omega), ite_self])]
    norm_num [vertexCoeff_zero]

/-- The lens space of the vertex `-3`: the label `2` has `q^{1/3}`, the label `0` `-2`. -/
theorem zhatCoeff_neg_three : (point (-3)).zhatCoeff (fun _ => 2) (1 / 3) = 1 ∧
    (point (-3)).zhatCoeff (fun _ => 2) 0 = 0 ∧
    (point (-3)).zhatCoeff (fun _ => 0) 0 = -2 ∧
    (point (-3)).zhatCoeff (fun _ => 8) (1 / 3) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [zhatCoeff_point _ (by norm_num), finsum_three (fun n h0 h1 h2 => by
      rw [vertexCoeff_far _ (by omega), ite_self])]
    norm_num [vertexCoeff_zero]

/-- The path with two vertices of weight `-3`. -/
def path33 : Graph 2 := ⟨⊤, fun _ => -3⟩

theorem linkingMatrix_path33 : path33.linkingMatrix = !![-3, 1; 1, -3] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Graph.linkingMatrix, path33]

theorem inertia_path33 :
    (path33.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia = 0 ∧
      (path33.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature = -2 := by
  have hM : path33.linkingMatrix.map (Int.cast : ℤ → ℝ) = !![(-3 : ℝ), 1; 1, -3] := by
    rw [linkingMatrix_path33]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hH : (!![(-3 : ℝ), 1; 1, -3]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hP : IsUnit (!![(1 : ℝ), 1 / 3; 0, 1]).det := by
    rw [Matrix.det_fin_two_of]; norm_num
  have hc : (!![(1 : ℝ), 1 / 3; 0, 1]).transpose * !![(-3 : ℝ), 1; 1, -3] *
      !![(1 : ℝ), 1 / 3; 0, 1] = Matrix.diagonal ![(-3 : ℝ), -8 / 3] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hM, ← hH.posInertia_congr _ hP, ← hH.signature_congr _ hP, hc, Matrix.signature,
    Matrix.posInertia_diagonal, Matrix.negInertia_diagonal, Fintype.card_subtype,
    Fintype.card_subtype]
  have h1 : (Finset.univ.filter fun i : Fin 2 => 0 < ![(-3 : ℝ), -8 / 3] i) = ∅ := by
    ext i; fin_cases i <;> norm_num
  have h2 : (Finset.univ.filter fun i : Fin 2 => ![(-3 : ℝ), -8 / 3] i < 0) = Finset.univ := by
    ext i; fin_cases i <;> norm_num
  simp [h1, h2]

theorem degree_path33 (v : Fin 2) : path33.degree v = 1 := by
  fin_cases v
  · have h : path33.graph.neighborSet 0 = {1} := by
      ext j; fin_cases j <;> simp [path33]
    simp [Graph.degree, h]
  · have h : path33.graph.neighborSet 1 = {0} := by
      ext j; fin_cases j <;> simp [path33]
    simp [Graph.degree, h]

theorem vertexCoeff_one_far (l : ℤ) (h : l ≠ 1) (h' : l ≠ -1) : vertexCoeff 1 l = 0 := by
  rw [vertexCoeff, show 1 - 2 = 0 from rfl, pow_zero, balancedExpansion_one_right,
    show 2 - 1 = 1 from rfl, pow_one]
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_T, if_neg h, if_neg h', sub_zero]

/-- The lens space of the path `-3, -3`: the edge enters the exponent, `q^{1/4}` at the label
`(1, 1)` and `q^{1/8}` with the coefficient `-1` at `(1, -1)`. -/
theorem zhatCoeff_path33 :
    path33.zhatCoeff ![1, 1] (1 / 4) = 1 ∧ path33.zhatCoeff ![1, -1] (1 / 8) = -1 := by
  have hinv : ((path33.linkingMatrix.map (Int.cast : ℤ → ℚ)))⁻¹ =
      !![(-3 / 8 : ℚ), -1 / 8; -1 / 8, -3 / 8] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [linkingMatrix_path33]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have key : ∀ (a₀ a₁ : ℤ), (a₀ = 1 ∧ (a₁ = 1 ∨ a₁ = -1)) → ∀ e : ℚ,
      path33.zhatCoeff ![a₀, a₁] e =
        if path33.zhatExponent ![a₀, a₁] = e then vertexCoeff 1 a₀ * vertexCoeff 1 a₁ else 0 := by
    intro a₀ a₁ ha e
    rw [Graph.zhatCoeff, inertia_path33.1, pow_zero, one_mul, finsum_eq_single _ 0]
    · simp [Fin.prod_univ_two, degree_path33]
    · intro n hn
      have hval : ![a₀, a₁] + 2 • path33.linkingMatrix.mulVec n =
          ![a₀ + 2 * (-3 * n 0 + n 1), a₁ + 2 * (n 0 - 3 * n 1)] := by
        funext i; fin_cases i <;>
          simp [linkingMatrix_path33, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
      rw [hval]
      have hne : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hn (funext fun i => by fin_cases i <;> simp [h.1, h.2])
      split_ifs
      · rw [Fin.prod_univ_two, degree_path33, degree_path33]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        by_cases h0 : a₀ + 2 * (-3 * n 0 + n 1) = 1 ∨ a₀ + 2 * (-3 * n 0 + n 1) = -1
        · have h1 : ¬ (a₁ + 2 * (n 0 - 3 * n 1) = 1 ∨ a₁ + 2 * (n 0 - 3 * n 1) = -1) := by omega
          push Not at h1
          rw [vertexCoeff_one_far _ h1.1 h1.2, mul_zero]
        · push Not at h0
          rw [vertexCoeff_one_far _ h0.1 h0.2, zero_mul]
      · rfl
  constructor
  · rw [key 1 1 ⟨rfl, Or.inl rfl⟩, Graph.zhatExponent, hinv, inertia_path33.2]
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_two, path33, vertexCoeff_one_two.1]
  · rw [key 1 (-1) ⟨rfl, Or.inr rfl⟩, Graph.zhatExponent, hinv, inertia_path33.2]
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_two, path33, vertexCoeff_one_two.1,
      vertexCoeff_one_two.2.1]

theorem vertexCoeff_two_far (l : ℤ) (h : l ≠ 0) : vertexCoeff 2 l = 0 := by
  rw [vertexCoeff, Nat.sub_self, pow_zero, balancedExpansion_one_right, ← T_zero, coeff_T, if_neg h]

/-- The coefficients have the parity of the degree. -/
theorem vertexCoeff_neg (d : ℕ) (l : ℤ) : vertexCoeff d (-l) = (-1) ^ d * vertexCoeff d l := by
  have h1 (j : ℕ) : expansionAtOrigin (invert ((T 1 - T (-1) : ℚ[T;T⁻¹]) ^ j)) =
      HahnSeries.C ((-1 : ℚ) ^ j) * expansionAtOrigin ((T 1 - T (-1)) ^ j) := by
    rw [map_pow, map_sub, invert_T, invert_T, neg_neg, ← neg_sub, neg_pow, map_mul, map_pow,
      map_neg, map_one, map_pow (HahnSeries.C), map_neg, map_one]
  have h2 : (-1 : ℚ) ^ (2 - d) / (-1) ^ (d - 2) = (-1) ^ d := by
    rcases Nat.lt_or_ge d 2 with h | h
    · interval_cases d <;> norm_num
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      simp [pow_add, ← inv_pow]
  have h3 : ((-1 : ℚ) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; norm_num
  have h4 (m : ℤ) : (expansionAtOrigin (invert ((T 1 - T (-1) : ℚ[T;T⁻¹]) ^ (2 - d))) /
        expansionAtOrigin (invert ((T 1 - T (-1)) ^ (d - 2)))).coeff m =
      (-1) ^ d * (expansionAtOrigin ((T 1 - T (-1)) ^ (2 - d)) /
        expansionAtOrigin ((T 1 - T (-1)) ^ (d - 2))).coeff m := by
    rw [h1, h1, mul_div_mul_comm, ← map_div₀, h2, HahnSeries.C_apply,
      HahnSeries.coeff_single_zero_mul]
  simp only [vertexCoeff, balancedExpansion, h4, neg_neg]
  linear_combination ((expansionAtOrigin ((T 1 - T (-1) : ℚ[T;T⁻¹]) ^ (2 - d)) /
    expansionAtOrigin ((T 1 - T (-1)) ^ (d - 2))).coeff (-l) / 2) * (-h3)

/-- The series depends only on the class of the label modulo `2 M ℤˢ`. -/
theorem zhatCoeff_add_two_mulVec {s : ℕ} (Γ : Graph s) (a m : Fin s → ℤ) (e : ℚ) :
    Γ.zhatCoeff (a + 2 • Γ.linkingMatrix.mulVec m) e = Γ.zhatCoeff a e := by
  rw [Graph.zhatCoeff, Graph.zhatCoeff]
  congr 1
  exact finsum_eq_of_bijective (· + m) (Equiv.addRight m).bijective fun n => by
    rw [add_assoc, ← smul_add, ← Matrix.mulVec_add, add_comm m n]

/-- **Opposite labels** have the same series: the degrees have an even sum. -/
theorem zhatCoeff_opposite {s : ℕ} (Γ : Graph s) (a : Fin s → ℤ) (e : ℚ) :
    Γ.zhatCoeff (-a) e = Γ.zhatCoeff a e := by
  classical
  have hdeg : Even (∑ i, Γ.degree i) := by
    have h (i : Fin s) : Γ.degree i = Γ.graph.degree i := by
      rw [Graph.degree, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        SimpleGraph.card_neighborSet_eq_degree]
    simp only [h, SimpleGraph.sum_degrees_eq_twice_card_edges, even_two_mul]
  have hexp (l : Fin s → ℤ) : Γ.zhatExponent (-l) = Γ.zhatExponent l := by
    have h : (fun i => ((-l) i : ℚ)) = -fun i => (l i : ℚ) := funext fun i => by simp
    rw [Graph.zhatExponent, h, Matrix.mulVec_neg, neg_dotProduct_neg, Graph.zhatExponent]
  rw [Graph.zhatCoeff, Graph.zhatCoeff]
  congr 1
  refine finsum_eq_of_bijective (-·) (Equiv.neg _).bijective fun n => ?_
  have h : -a + 2 • Γ.linkingMatrix.mulVec n = -(a + 2 • Γ.linkingMatrix.mulVec (-n)) := by
    rw [Matrix.mulVec_neg, smul_neg, neg_add, neg_neg]
  simp only [h, hexp, Pi.neg_apply, vertexCoeff_neg, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg.neg_one_pow, one_mul]

/-- For a **weakly negative definite** graph finitely many vectors contribute up to any exponent:
the sums that define the coefficients are finite, and the exponents are bounded below. -/
theorem finite_zhat_summands {s : ℕ} {Γ : Graph s} (h : Γ.IsWeaklyNegativeDefinite)
    (a : Fin s → ℤ) (e : ℚ) :
    {n : Fin s → ℤ | Γ.zhatExponent (a + 2 • Γ.linkingMatrix.mulVec n) ≤ e ∧
      ∏ v, vertexCoeff (Γ.degree v) ((a + 2 • Γ.linkingMatrix.mulVec n) v) ≠ 0}.Finite := by
  classical
  have hsymm : (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹).transpose =
      -(Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ := by
    rw [Matrix.transpose_neg, Matrix.transpose_nonsing_inv]
    congr 2
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · simp only [Graph.linkingMatrix, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply,
        if_neg hij, if_neg (Ne.symm hij)]
      rw [if_congr (Γ.graph.adj_comm j i) rfl rfl]
  refine Set.Finite.of_injOn (f := fun n => a + 2 • Γ.linkingMatrix.mulVec n) ?_ ?_
    (ComplementaryLemmas.finite_setOf_dotProduct_le hsymm {v | Γ.degree v < 3} (fun x hx hx0 => ?_) 2
      (4 * (e - (3 * ((Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature : ℚ) -
        ∑ v, (Γ.weight v : ℚ)) / 4)))
  · rintro n ⟨hn, hp⟩
    refine ⟨fun v hv => ?_, ?_⟩
    · have hv0 := Finset.prod_ne_zero_iff.1 hp v (Finset.mem_univ v)
      have hv : Γ.degree v < 3 := hv
      show |(a + 2 • Γ.linkingMatrix.mulVec n) v| ≤ 2
      by_contra hl
      rw [not_le, lt_abs] at hl
      refine hv0 ?_
      interval_cases Γ.degree v
      · exact vertexCoeff_far _ (by omega)
      · exact vertexCoeff_one_far _ (by omega) (by omega)
      · exact vertexCoeff_two_far _ (by omega)
    · rw [Graph.zhatExponent] at hn
      rw [Matrix.neg_mulVec, dotProduct_neg]
      linarith
  · rintro n - n' - hn
    have h2 : Γ.linkingMatrix.mulVec n = Γ.linkingMatrix.mulVec n' := funext fun v => by
      have h3 : a v + 2 • Γ.linkingMatrix.mulVec n v = a v + 2 • Γ.linkingMatrix.mulVec n' v :=
        congrFun hn v
      simp only [nsmul_eq_mul, Nat.cast_ofNat] at h3
      omega
    rw [← sub_eq_zero, ← Matrix.mulVec_sub] at h2
    exact sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero h.1 h2)
  · rw [Matrix.neg_mulVec, dotProduct_neg]
    exact neg_pos.2 (h.2 x hx hx0)

/-- The star with a centre and three leaves, all of weight `-3`. -/
def star3 : Graph 4 := ⟨SimpleGraph.fromRel fun i j => i = 0 ∧ j ≠ 0, fun _ => -3⟩

theorem linkingMatrix_star3 :
    star3.linkingMatrix = !![-3, 1, 1, 1; 1, -3, 0, 0; 1, 0, -3, 0; 1, 0, 0, -3] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Graph.linkingMatrix, star3]

theorem degree_star3 : star3.degree 0 = 3 ∧ ∀ v : Fin 4, v ≠ 0 → star3.degree v = 1 := by
  constructor
  · have h : star3.graph.neighborSet 0 = {1, 2, 3} := by
      ext j; fin_cases j <;> simp [star3]
    simp [Graph.degree, h]
  · intro v hv
    have h : star3.graph.neighborSet v = {0} := by
      ext j; fin_cases v <;> fin_cases j <;> simp [star3] at hv ⊢
    simp [Graph.degree, h]

theorem inertia_star3 :
    (star3.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia = 0 ∧
      (star3.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature = -4 := by
  have hM : star3.linkingMatrix.map (Int.cast : ℤ → ℝ) =
      !![(-3 : ℝ), 1, 1, 1; 1, -3, 0, 0; 1, 0, -3, 0; 1, 0, 0, -3] := by
    rw [linkingMatrix_star3]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hH : (!![(-3 : ℝ), 1, 1, 1; 1, -3, 0, 0; 1, 0, -3, 0; 1, 0, 0, -3]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hP : IsUnit (!![(1 : ℝ), 0, 0, 0; 1 / 3, 1, 0, 0; 1 / 3, 0, 1, 0; 1 / 3, 0, 0, 1]).det := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have hc : (!![(1 : ℝ), 0, 0, 0; 1 / 3, 1, 0, 0; 1 / 3, 0, 1, 0; 1 / 3, 0, 0, 1]).transpose *
      !![(-3 : ℝ), 1, 1, 1; 1, -3, 0, 0; 1, 0, -3, 0; 1, 0, 0, -3] *
      !![(1 : ℝ), 0, 0, 0; 1 / 3, 1, 0, 0; 1 / 3, 0, 1, 0; 1 / 3, 0, 0, 1] =
        Matrix.diagonal ![(-2 : ℝ), -3, -3, -3] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  rw [hM, ← hH.posInertia_congr _ hP, ← hH.signature_congr _ hP, hc, Matrix.signature,
    Matrix.posInertia_diagonal, Matrix.negInertia_diagonal, Fintype.card_subtype,
    Fintype.card_subtype]
  have h1 : (Finset.univ.filter fun i : Fin 4 => 0 < ![(-2 : ℝ), -3, -3, -3] i) = ∅ := by
    ext i; fin_cases i <;> norm_num
  have h2 : (Finset.univ.filter fun i : Fin 4 => ![(-2 : ℝ), -3, -3, -3] i < 0) = Finset.univ := by
    ext i; fin_cases i <;> norm_num
  simp [h1, h2]

/-- A vertex of degree `3`: the coefficient of `q^{3/4}` at the label `(1, 1, 1, 1)` of the star is
`-1/2`, half of what the expansion at `0` alone would give. -/
theorem zhatCoeff_star3 : star3.zhatCoeff (fun _ => 1) (3 / 4) = -1 / 2 := by
  have hinv : ((star3.linkingMatrix.map (Int.cast : ℤ → ℚ)))⁻¹ =
      !![(-1 / 2 : ℚ), -1 / 6, -1 / 6, -1 / 6; -1 / 6, -7 / 18, -1 / 18, -1 / 18;
        -1 / 6, -1 / 18, -7 / 18, -1 / 18; -1 / 6, -1 / 18, -1 / 18, -7 / 18] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [linkingMatrix_star3]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hval : ∀ n : Fin 4 → ℤ, (fun _ => 1) + 2 • star3.linkingMatrix.mulVec n =
      ![1 + 2 * (-3 * n 0 + n 1 + n 2 + n 3), 1 + 2 * (n 0 - 3 * n 1),
        1 + 2 * (n 0 - 3 * n 2), 1 + 2 * (n 0 - 3 * n 3)] := fun n => by
    funext i; fin_cases i <;>
      simp [linkingMatrix_star3, dotProduct, Fin.sum_univ_four] <;> ring
  have hexp : ∀ n : Fin 4 → ℤ,
      star3.zhatExponent ((fun _ => 1) + 2 • star3.linkingMatrix.mulVec n) =
      3 / 4 - ((n 0 + n 1 + n 2 + n 3 - 3 * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2) +
        2 * n 0 * (n 1 + n 2 + n 3) : ℤ) : ℚ) := fun n => by
    rw [hval, Graph.zhatExponent, hinv, inertia_star3.2]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, star3]
    ring
  obtain ⟨hd0, hd⟩ := degree_star3
  rw [Graph.zhatCoeff, inertia_star3.1, pow_zero, one_mul, finsum_eq_single _ 0]
  · rw [hexp, hval]
    simp [Fin.prod_univ_four, hd0, hd, vertexCoeff_one_two.1, vertexCoeff_three.1]
  · intro n hn
    rw [hexp, hval]
    split_ifs with he
    · have he' : n 0 + n 1 + n 2 + n 3 - 3 * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2) +
          2 * n 0 * (n 1 + n 2 + n 3) = 0 := by
        have := sub_eq_self.1 he
        exact_mod_cast this
      rw [Fin.prod_univ_four, hd0, hd 1 (by decide), hd 2 (by decide), hd 3 (by decide)]
      simp only [Matrix.cons_val]
      by_contra h
      have leaf : ∀ m : ℤ, vertexCoeff 1 (1 + 2 * m) ≠ 0 → m = 0 ∨ m = -1 := fun m hm => by
        by_contra h'
        exact hm (vertexCoeff_one_far _ (by omega) (by omega))
      have l1 := leaf (n 0 - 3 * n 1) fun e => h (by rw [e]; ring)
      have l2 := leaf (n 0 - 3 * n 2) fun e => h (by rw [e]; ring)
      have l3 := leaf (n 0 - 3 * n 3) fun e => h (by rw [e]; ring)
      have e2 : n 2 = n 1 := by omega
      have e3 : n 3 = n 1 := by omega
      rw [e2, e3] at he'
      rcases l1 with h1 | h1
      · have e0 : n 0 = 3 * n 1 := by omega
        rw [e0] at he'
        have h10 : n 1 = 0 := by nlinarith
        exact hn (funext fun i => by fin_cases i <;> simp [e0, e2, e3, h10])
      · have e0 : n 0 = 3 * n 1 - 1 := by omega
        rw [e0] at he'
        rcases le_or_gt (n 1) 0 with h' | h' <;> nlinarith
    · rfl

/-- The plumbing graph of `Σ(2, 3, 7)`. -/
def sigma237 : Graph 4 := ⟨SimpleGraph.fromRel fun i j => i = 0 ∧ j ≠ 0, ![-1, -2, -3, -7]⟩

theorem linkingMatrix_sigma237 :
    sigma237.linkingMatrix = !![-1, 1, 1, 1; 1, -2, 0, 0; 1, 0, -3, 0; 1, 0, 0, -7] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Graph.linkingMatrix, sigma237]

theorem degree_sigma237 : sigma237.degree = star3.degree := rfl

theorem inertia_sigma237 :
    (sigma237.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia = 0 ∧
      (sigma237.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature = -4 := by
  have hM : sigma237.linkingMatrix.map (Int.cast : ℤ → ℝ) =
      !![(-1 : ℝ), 1, 1, 1; 1, -2, 0, 0; 1, 0, -3, 0; 1, 0, 0, -7] := by
    rw [linkingMatrix_sigma237]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hH : (!![(-1 : ℝ), 1, 1, 1; 1, -2, 0, 0; 1, 0, -3, 0; 1, 0, 0, -7]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hP : IsUnit (!![(1 : ℝ), 0, 0, 0; 1 / 2, 1, 0, 0; 1 / 3, 0, 1, 0; 1 / 7, 0, 0, 1]).det := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have hc : (!![(1 : ℝ), 0, 0, 0; 1 / 2, 1, 0, 0; 1 / 3, 0, 1, 0; 1 / 7, 0, 0, 1]).transpose *
      !![(-1 : ℝ), 1, 1, 1; 1, -2, 0, 0; 1, 0, -3, 0; 1, 0, 0, -7] *
      !![(1 : ℝ), 0, 0, 0; 1 / 2, 1, 0, 0; 1 / 3, 0, 1, 0; 1 / 7, 0, 0, 1] =
        Matrix.diagonal ![(-1 / 42 : ℝ), -2, -3, -7] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  rw [hM, ← hH.posInertia_congr _ hP, ← hH.signature_congr _ hP, hc, Matrix.signature,
    Matrix.posInertia_diagonal, Matrix.negInertia_diagonal, Fintype.card_subtype,
    Fintype.card_subtype]
  have h1 : (Finset.univ.filter fun i : Fin 4 => 0 < ![(-1 / 42 : ℝ), -2, -3, -7] i) = ∅ := by
    ext i; fin_cases i <;> norm_num
  have h2 : (Finset.univ.filter fun i : Fin 4 => ![(-1 / 42 : ℝ), -2, -3, -7] i < 0) =
      Finset.univ := by
    ext i; fin_cases i <;> norm_num
  simp [h1, h2]

/-- The exponent at a label, by the square of `42 ℓ₀ + 21 ℓ₁ + 14 ℓ₂ + 6 ℓ₃`. -/
theorem zhatExponent_sigma237 (l : Fin 4 → ℤ) : sigma237.zhatExponent l =
    1 / 4 + (l 1 ^ 2 / 2 + l 2 ^ 2 / 3 + l 3 ^ 2 / 7) / 4 +
      (42 * l 0 + 21 * l 1 + 14 * l 2 + 6 * l 3) ^ 2 / 168 := by
  have hinv : ((sigma237.linkingMatrix.map (Int.cast : ℤ → ℚ)))⁻¹ =
      !![(-42 : ℚ), -21, -14, -6; -21, -11, -7, -3; -14, -7, -5, -2; -6, -3, -2, -1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [linkingMatrix_sigma237]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  rw [Graph.zhatExponent, hinv, inertia_sigma237.2]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, sigma237]
  ring

theorem vertexCoeff_one_apply (l : ℤ) (h : l = 1 ∨ l = -1) : vertexCoeff 1 l = l := by
  rcases h with rfl | rfl
  · simp [vertexCoeff_one_two.1]
  · simp [vertexCoeff_one_two.2.1]

/-- The labels of `Σ(2, 3, 7)` are the vectors with odd entries, each once. -/
theorem existsUnique_label_sigma237 (l : Fin 4 → ℤ) (hl : ∀ i, Odd (l i)) :
    ∃! n : Fin 4 → ℤ, (fun _ => 1) + 2 • sigma237.linkingMatrix.mulVec n = l := by
  have hval (n : Fin 4 → ℤ) : (fun _ => 1) + 2 • sigma237.linkingMatrix.mulVec n =
      ![1 + 2 * (-n 0 + n 1 + n 2 + n 3), 1 + 2 * (n 0 - 2 * n 1), 1 + 2 * (n 0 - 3 * n 2),
        1 + 2 * (n 0 - 7 * n 3)] := by
    funext i; fin_cases i <;>
      simp [linkingMatrix_sigma237, dotProduct, Fin.sum_univ_four] <;> ring
  choose j hj using hl
  refine ⟨![-(42 * j 0 + 21 * j 1 + 14 * j 2 + 6 * j 3), -(21 * j 0 + 11 * j 1 + 7 * j 2 + 3 * j 3),
    -(14 * j 0 + 7 * j 1 + 5 * j 2 + 2 * j 3), -(6 * j 0 + 3 * j 1 + 2 * j 2 + j 3)], ?_,
    fun n hn => ?_⟩
  · beta_reduce
    rw [hval]
    funext i; fin_cases i <;> simp [hj] <;> ring
  · replace hn : _ = l := hn
    rw [hval] at hn
    have h0 := congrFun hn 0
    have h1 := congrFun hn 1
    have h2 := congrFun hn 2
    have h3 := congrFun hn 3
    simp [hj] at h0 h1 h2 h3
    funext i; fin_cases i <;> simp <;> omega

theorem odd_label_sigma237 (n : Fin 4 → ℤ) (i : Fin 4) :
    Odd (((fun _ => 1) + 2 • sigma237.linkingMatrix.mulVec n : Fin 4 → ℤ) i) :=
  ⟨sigma237.linkingMatrix.mulVec n i, by
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, add_comm]⟩

/-- The exponent at a label with units at the leaves. -/
theorem zhatExponent_sigma237_of_leaves {l : Fin 4 → ℤ} (h : ∀ i ≠ 0, l i = 1 ∨ l i = -1) :
    sigma237.zhatExponent l =
      1 / 2 + (((42 * l 0 + 21 * l 1 + 14 * l 2 + 6 * l 3 : ℤ) : ℚ) ^ 2 - 1) / 168 := by
  have hsq (i : Fin 4) (hi : i ≠ 0) : (l i : ℚ) ^ 2 = 1 := by
    rcases h i hi with h | h <;> simp [h]
  rw [zhatExponent_sigma237, hsq 1 (by decide), hsq 2 (by decide), hsq 3 (by decide)]
  push_cast
  ring

/-- A label with a summand that is not zero has units at the leaves. -/
theorem leaves_of_prod_ne_zero {l : Fin 4 → ℤ} (h : ∏ v, vertexCoeff (sigma237.degree v) (l v) ≠ 0)
    (i : Fin 4) (hi : i ≠ 0) : l i = 1 ∨ l i = -1 := by
  have h1 := Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
  rw [degree_sigma237, degree_star3.2 i hi] at h1
  by_contra h2
  push Not at h2
  exact h1 (vertexCoeff_one_far _ h2.1 h2.2)

theorem prod_sigma237 {l : Fin 4 → ℤ} (h0 : Odd (l 0)) (h : ∀ i ≠ 0, l i = 1 ∨ l i = -1) :
    ∏ v, vertexCoeff (sigma237.degree v) (l v) = -((l 0).sign * l 1 * l 2 * l 3) / 2 := by
  rw [Fin.prod_univ_four, degree_sigma237, degree_star3.1, degree_star3.2 1 (by decide),
    degree_star3.2 2 (by decide), degree_star3.2 3 (by decide), vertexCoeff_three_of_odd h0,
    vertexCoeff_one_apply _ (h 1 (by decide)), vertexCoeff_one_apply _ (h 2 (by decide)),
    vertexCoeff_one_apply _ (h 3 (by decide))]
  ring

/-- **The series of `Σ(2, 3, 7)`**. -/
theorem zhatCoeff_sigma237 {l : Fin 4 → ℤ} (h0 : Odd (l 0)) (h : ∀ i ≠ 0, l i = 1 ∨ l i = -1) :
    sigma237.zhatCoeff (fun _ => 1) (sigma237.zhatExponent l) =
        -((l 0).sign * l 1 * l 2 * l 3) := by
  have hodd (i : Fin 4) : Odd (l i) := by
    rcases eq_or_ne i 0 with rfl | hi
    · exact h0
    · rcases h i hi with h | h <;> rw [h] <;> decide
  have hneg (i : Fin 4) (hi : i ≠ 0) : (-l) i = 1 ∨ (-l) i = -1 := by
    simpa [neg_eq_iff_eq_neg, or_comm] using h i hi
  obtain ⟨n₁, hn₁, hu₁⟩ := existsUnique_label_sigma237 l hodd
  obtain ⟨n₂, hn₂, hu₂⟩ := existsUnique_label_sigma237 (-l) fun i => (hodd i).neg
  have hne : n₁ ≠ n₂ := fun e => by
    have h1 := congrFun (hn₁.symm.trans (e ▸ hn₂)) 0
    obtain ⟨j, hj⟩ := h0
    simp at h1
    omega
  have he : sigma237.zhatExponent (-l) = sigma237.zhatExponent l := by
    rw [zhatExponent_sigma237, zhatExponent_sigma237]
    simp only [Pi.neg_apply]
    push_cast
    ring
  rw [Graph.zhatCoeff, inertia_sigma237.1, pow_zero, one_mul,
    finsum_eq_sum_of_support_subset (s := {n₁, n₂}), Finset.sum_pair hne]
  · rw [hn₁, hn₂, if_pos rfl, if_pos he, prod_sigma237 h0 h, prod_sigma237 h0.neg hneg]
    simp only [Pi.neg_apply, Int.sign_neg]
    push_cast
    ring
  · intro n hn
    obtain ⟨l', hl'⟩ : ∃ l' : Fin 4 → ℤ,
        l' = (fun _ => 1) + 2 • sigma237.linkingMatrix.mulVec n := ⟨_, rfl⟩
    rw [Function.mem_support, ← hl'] at hn
    split_ifs at hn with hexp
    · have h' := leaves_of_prod_ne_zero hn
      have hodd' : Odd (l' 0) := hl' ▸ odd_label_sigma237 n 0
      rw [zhatExponent_sigma237_of_leaves h, zhatExponent_sigma237_of_leaves h'] at hexp
      have hsq : (42 * l' 0 + 21 * l' 1 + 14 * l' 2 + 6 * l' 3) ^ 2 =
          (42 * l 0 + 21 * l 1 + 14 * l 2 + 6 * l 3) ^ 2 := by
        have : (((42 * l' 0 + 21 * l' 1 + 14 * l' 2 + 6 * l' 3 : ℤ) : ℚ)) ^ 2 =
          ((42 * l 0 + 21 * l 1 + 14 * l 2 + 6 * l 3 : ℤ) : ℚ) ^ 2 := by linarith
        exact_mod_cast this
      have key {x : Fin 4 → ℤ} (hx0 : Odd (x 0)) (hx : ∀ i ≠ 0, x i = 1 ∨ x i = -1)
          (e : 42 * l' 0 + 21 * l' 1 + 14 * l' 2 + 6 * l' 3 =
            42 * x 0 + 21 * x 1 + 14 * x 2 + 6 * x 3) : l' = x := by
        obtain ⟨j, hj⟩ := hx0
        obtain ⟨j', hj'⟩ := hodd'
        have e2 : l' 2 = x 2 := by
          have := h' 2 (by decide)
          have := hx 2 (by decide)
          omega
        have e3 : l' 3 = x 3 := by
          have := h' 3 (by decide)
          have := hx 3 (by decide)
          omega
        have e1 : l' 1 = x 1 := by
          have := h' 1 (by decide)
          have := hx 1 (by decide)
          omega
        funext i
        fin_cases i
        · change l' 0 = x 0
          omega
        · exact e1
        · exact e2
        · exact e3
      rw [Finset.coe_pair]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
      · exact Or.inl (hu₁ n (hl'.symm.trans (key h0 h e)))
      · exact Or.inr (hu₂ n (hl'.symm.trans (key h0.neg hneg (by simp only [Pi.neg_apply]; omega))))
    · exact absurd rfl hn

/-- There are no other exponents. -/
theorem zhatCoeff_sigma237_eq_zero {e : ℚ} (h : ∀ l : Fin 4 → ℤ, Odd (l 0) →
    (∀ i ≠ 0, l i = 1 ∨ l i = -1) → sigma237.zhatExponent l ≠ e) :
    sigma237.zhatCoeff (fun _ => 1) e = 0 := by
  rw [Graph.zhatCoeff, finsum_eq_zero_of_forall_eq_zero, mul_zero]
  intro n
  split_ifs with he
  · by_contra hn
    exact h _ (odd_label_sigma237 n 0) (leaves_of_prod_ne_zero hn) he
  · rfl

/-- The coefficients of the unknot's series `x^{1/2} - x^{-1/2}`. -/
noncomputable def unknotSeries : ℤ → HahnSeries ℚ ℚ :=
  antisymmetrization fun m => if m = 1 then HahnSeries.single 0 2 else 0

theorem unknotSeries_apply (k : ℤ) :
    unknotSeries k = if k = 1 then HahnSeries.single 0 1 else
      if k = -1 then -HahnSeries.single 0 1 else 0 := by
  have hs : (1 / 2 : ℚ) • HahnSeries.single (0 : ℚ) (2 : ℚ) = HahnSeries.single 0 1 := by
    ext e
    by_cases he : e = 0 <;> simp [he]
  by_cases h1 : k = 1
  · subst h1
    simp [unknotSeries, antisymmetrization, ← hs]
  by_cases h2 : k = -1
  · subst h2
    simp [unknotSeries, antisymmetrization, ← hs]
  rw [if_neg h1, if_neg h2, unknotSeries, antisymmetrization]
  simp [h1, show -k ≠ 1 by omega]

theorem surgerySeries_unknot (u : ℚ) :
    surgerySeries 1 unknotSeries u = (if u = 1 then HahnSeries.single 0 1 else 0) -
      (if u = 0 then HahnSeries.single 0 2 else 0) +
      (if u = -1 then HahnSeries.single 0 1 else 0) := by
  have hc : ∀ w : ℚ, coeffAtExponent unknotSeries w =
      if w = 1 / 2 then HahnSeries.single 0 1 else
        if w = -1 / 2 then -HahnSeries.single 0 1 else 0 := by
    intro w
    by_cases h : (2 * w).den = 1
    · rw [coeffAtExponent, if_pos h, unknotSeries_apply]
      have hn : ((2 * w).num : ℚ) = 2 * w := Rat.den_eq_one_iff _ |>.1 h
      have e1 : (2 * w).num = 1 ↔ w = 1 / 2 := by
        constructor
        · intro e; rw [e] at hn; push_cast at hn; linarith
        · intro e; rw [e]; norm_num
      have e2 : (2 * w).num = -1 ↔ w = -1 / 2 := by
        constructor
        · intro e; rw [e] at hn; push_cast at hn; linarith
        · intro e; rw [e]; norm_num
      simp only [e1, e2]
    · rw [coeffAtExponent, if_neg h, if_neg, if_neg] <;> rintro rfl <;> norm_num at h
  rw [surgerySeries, hc, hc]
  by_cases h1 : u = 1
  · subst h1; norm_num
  by_cases h0 : u = 0
  · subst h0; norm_num
    exact (map_ofNat HahnSeries.C 2).symm
  by_cases h2 : u = -1
  · subst h2; norm_num
  rw [if_neg h1, if_neg h0, if_neg h2]
  have a1 : ¬ u - 1 / (2 * ((1 : ℕ) : ℚ)) = 1 / 2 := fun h => h1 (by push_cast at h; linarith)
  have a2 : ¬ u - 1 / (2 * ((1 : ℕ) : ℚ)) = -1 / 2 := fun h => h0 (by push_cast at h; linarith)
  have a3 : ¬ u + 1 / (2 * ((1 : ℕ) : ℚ)) = 1 / 2 := fun h => h0 (by push_cast at h; linarith)
  have a4 : ¬ u + 1 / (2 * ((1 : ℕ) : ℚ)) = -1 / 2 := fun h => h2 (by push_cast at h; linarith)
  rw [if_neg a1, if_neg a2, if_neg a3, if_neg a4]
  simp

open Classical in
theorem laplaceCoeff_unknot (p : ℤ) (b e : ℚ) :
    laplaceCoeff p 1 b (surgerySeries 1 unknotSeries) e =
      (if ∃ i : ℤ, (1 : ℚ) - b = p * i then (HahnSeries.single 0 1).coeff (e + 1 / p) else 0) +
      (if ∃ i : ℤ, (0 : ℚ) - b = p * i then -(HahnSeries.single 0 2).coeff e else 0) +
      (if ∃ i : ℤ, (-1 : ℚ) - b = p * i then (HahnSeries.single 0 1).coeff (e + 1 / p) else 0) := by
  rw [laplaceCoeff, finsum_eq_sum_of_support_subset _ (s := {1, 0, -1}) fun u hu => by
    by_contra hu'
    simp at hu'
    simp [surgerySeries_unknot, hu'.1, hu'.2.1, hu'.2.2] at hu]
  rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]
  norm_num [surgerySeries_unknot, add_assoc]

/-- The surgery formula for the unknot with coefficient `-1`: the transform is `-2 + 2 q`, the
series of the vertex `-1` times `q^{1/2}`. -/
theorem laplaceCoeff_unknot_neg_one :
    laplaceCoeff (-1) 1 0 (surgerySeries 1 unknotSeries) 0 = -2 ∧
    laplaceCoeff (-1) 1 0 (surgerySeries 1 unknotSeries) 1 = 2 := by
  constructor <;>
    rw [laplaceCoeff_unknot, if_pos ⟨-1, by norm_num⟩, if_pos ⟨0, by norm_num⟩,
      if_pos ⟨1, by norm_num⟩] <;> norm_num [HahnSeries.coeff_single]

/-- With coefficient `-3` the residue `1` keeps only `x`, giving `q^{1/3}`, as the vertex `-3`. -/
theorem laplaceCoeff_unknot_neg_three :
    laplaceCoeff (-3) 1 1 (surgerySeries 1 unknotSeries) (1 / 3) = 1 ∧
    laplaceCoeff (-3) 1 1 (surgerySeries 1 unknotSeries) 0 = 0 := by
  have h0 : ¬ ∃ i : ℤ, (0 : ℚ) - 1 = ((-3 : ℤ) : ℚ) * i := by
    rintro ⟨i, hi⟩; norm_num at hi
    have : (3 * i : ℤ) = 1 := by exact_mod_cast (by linarith : (3 : ℚ) * i = 1)
    omega
  have h2 : ¬ ∃ i : ℤ, (-1 : ℚ) - 1 = ((-3 : ℤ) : ℚ) * i := by
    rintro ⟨i, hi⟩; norm_num at hi
    have : (3 * i : ℤ) = 2 := by exact_mod_cast (by linarith : (3 : ℚ) * i = 2)
    omega
  constructor <;> rw [laplaceCoeff_unknot, if_pos ⟨0, by norm_num⟩, if_neg h0, if_neg h2] <;>
    norm_num [HahnSeries.coeff_single]

/-- A monomial `x^u q^v` of the residue goes to `q^{v - r u²/p}`. -/
theorem laplaceCoeff_monomial :
    laplaceCoeff (-5) 3 (1 / 2) (fun u => if u = 1 / 6 then HahnSeries.single 2 7 else 0)
      (2 + 1 / 60) = 7 := by
  classical
  rw [laplaceCoeff, finsum_eq_single _ (1 / 6) fun u hu => by rw [if_neg hu]; simp]
  rw [if_pos ⟨0, by norm_num⟩]
  norm_num [HahnSeries.coeff_single]

/-- For `r = 2` the residue is `r u - b ∈ p ℤ`, not `r p ℤ`: `x^{-5/2}` has `2 u = -5` and is
kept, giving `q^{5/2}`. -/
theorem laplaceCoeff_monomial_two :
    laplaceCoeff (-5) 2 0 (fun u => if u = -5 / 2 then HahnSeries.single 0 7 else 0) (5 / 2) =
      7 := by
  classical
  rw [laplaceCoeff, finsum_eq_single _ (-5 / 2) fun u hu => by rw [if_neg hu]; simp]
  rw [if_pos ⟨1, by norm_num⟩]
  norm_num [HahnSeries.coeff_single]

/-- The series of the surgery coefficient `2`: `x^{1/4} - x^{-1/4}` times a series. -/
theorem surgerySeries_two (φ : ℤ → HahnSeries ℚ ℚ) :
    surgerySeries 2 φ (3 / 4) = φ 1 - φ 2 ∧ surgerySeries 2 φ (1 / 4) = φ 0 - φ 1 := by
  constructor <;> norm_num [surgerySeries, coeffAtExponent]

/-- A finite series has every transform. -/
theorem isLaplaceDefined_unknot (p : ℤ) (b : ℚ) :
    IsLaplaceDefined p 1 b (surgerySeries 1 unknotSeries) := fun N => by
  refine Set.Finite.subset (Finset.finite_toSet
    ({((1 : ℚ), (0 : ℚ)), (0, 0), (-1, 0)} : Finset (ℚ × ℚ))) ?_
  rintro ⟨u, v⟩ ⟨-, h, -⟩
  rw [surgerySeries_unknot] at h
  by_cases hv : v = 0
  · subst hv
    by_contra h'
    simp at h'
    simp [h'.1, h'.2.1, h'.2.2] at h
  · exfalso
    apply h
    split_ifs <;> simp [HahnSeries.coeff_single, hv]

/-- With a negative coefficient `∑ x^u` over the integers has its transform `∑ q^{u²}`. -/
theorem isLaplaceDefined_theta :
    IsLaplaceDefined (-1) 1 0 (fun u : ℚ => if u.den = 1 then HahnSeries.single 0 1 else 0) := by
  intro N
  obtain ⟨M, hM⟩ := exists_nat_gt N
  refine ((Set.finite_Icc (-(M : ℤ)) M).image fun i : ℤ => ((i : ℚ), (0 : ℚ))).subset ?_
  rintro ⟨u, v⟩ ⟨-, h, hN⟩
  simp only at h
  by_cases hu : u.den = 1
  · rw [if_pos hu] at h
    have hv : v = 0 := by
      by_contra hv
      exact h (HahnSeries.coeff_single_of_ne hv)
    subst hv
    have hn : (u.num : ℚ) = u := Rat.den_eq_one_iff _ |>.1 hu
    refine ⟨u.num, ?_, by simp [hn]⟩
    push_cast at hN
    have h2 : ((u.num ^ 2 : ℤ) : ℚ) < ((M : ℤ) : ℚ) := by
      push_cast
      rw [hn]
      linarith
    have h2' : u.num ^ 2 < (M : ℤ) := by exact_mod_cast h2
    constructor <;> nlinarith [Int.le_self_sq u.num, Int.le_self_sq (-u.num)]
  · rw [if_neg hu] at h
    exact absurd rfl h

/-- With a positive coefficient `∑ x^u` over the integers has no transform: the exponents
`-u²/p` have no lower bound. -/
theorem not_isLaplaceDefined :
    ¬ IsLaplaceDefined 1 1 0 (fun u : ℚ => if u.den = 1 then HahnSeries.single 0 1 else 0) := by
  intro h
  refine (Set.infinite_range_of_injective (f := fun n : ℕ => (((n : ℚ) + 1), (0 : ℚ)))
    fun a b hab => by simpa using hab) ((h 1).subset ?_)
  rintro _ ⟨n, rfl⟩
  refine ⟨⟨n + 1, by push_cast; ring⟩, ?_, ?_⟩
  · have : ((n : ℚ) + 1).den = 1 := by
      rw [show (n : ℚ) + 1 = ((n + 1 : ℕ) : ℚ) by push_cast; ring]; exact Rat.den_natCast _
    simp [this]
  · push_cast
    nlinarith [sq_nonneg ((n : ℚ) + 1)]

/-- The residue is that of `r u`: no integer `u` has `2 u - 1` even, so the transform `(2, 2, 1)`
of `∑ x^u` over the integers is empty and defined. -/
theorem isLaplaceDefined_residue :
    IsLaplaceDefined 2 2 1 (fun u : ℚ => if u.den = 1 then HahnSeries.single 0 1 else 0) := by
  intro N
  refine Set.finite_empty.subset ?_
  rintro ⟨u, v⟩ ⟨⟨i, hi⟩, h, -⟩
  simp only at h hi
  by_cases hu : u.den = 1
  · rw [← Rat.coe_int_num_of_den_eq_one hu] at hi
    have : ((2 * u.num - 1 : ℤ) : ℚ) = ((2 * i : ℤ) : ℚ) := by push_cast; push_cast at hi; linarith
    have := Int.cast_injective this
    omega
  · rw [if_neg hu] at h
    exact absurd rfl h

/-- The exponent is `v - r u² / p`: with `r = 2` the series `∑ q^{3u²/2} x^u` has no transform at
`p = 1`, as `3u²/2 - 2u²` has no lower bound. -/
theorem not_isLaplaceDefined_two :
    ¬ IsLaplaceDefined 1 2 0
      (fun u : ℚ => if u.den = 1 then HahnSeries.single (3 / 2 * u ^ 2) 1 else 0) := by
  intro h
  refine (Set.infinite_range_of_injective
    (f := fun n : ℕ => (((n : ℚ) + 1), (3 / 2 * ((n : ℚ) + 1) ^ 2)))
    fun a b hab => by simpa using congrArg Prod.fst hab) ((h 0).subset ?_)
  rintro _ ⟨n, rfl⟩
  refine ⟨⟨2 * (n + 1), by push_cast; ring⟩, ?_, ?_⟩
  · have : ((n : ℚ) + 1).den = 1 := by
      rw [show (n : ℚ) + 1 = ((n + 1 : ℕ) : ℚ) by push_cast; ring]; exact Rat.den_natCast _
    simp [this]
  · push_cast
    nlinarith [sq_nonneg (n : ℚ), (Nat.cast_nonneg n : (0 : ℚ) ≤ n)]

/-- A lowest exponent is not enough: with `p = r = 1` the series `∑ q^{u²} x^u` over the integers
sends every term to `q^0`, so the exponents are bounded below but there is no transform. -/
theorem not_isLaplaceDefined_bounded :
    ¬ IsLaplaceDefined 1 1 0
      (fun u : ℚ => if u.den = 1 then HahnSeries.single (u ^ 2) 1 else 0) := by
  intro h
  refine (Set.infinite_range_of_injective (f := fun n : ℕ => ((n : ℚ), (n : ℚ) ^ 2))
    fun a b hab => by simpa using congrArg Prod.fst hab) ((h 1).subset ?_)
  rintro _ ⟨n, rfl⟩
  exact ⟨⟨n, by push_cast; ring⟩, by simp, by push_cast; simp⟩

/-- The factor before `u²` is `r`, not `r²`: with `r = 2` and `p = 1` the series
`∑ q^{3u²} x^u` over the integers has its transform, as `3u² - 2u² = u²` is bounded below and
takes each value twice at most. -/
theorem isLaplaceDefined_three_sq :
    IsLaplaceDefined 1 2 0
      (fun u : ℚ => if u.den = 1 then HahnSeries.single (3 * u ^ 2) 1 else 0) := by
  intro N
  obtain ⟨M, hM⟩ := exists_nat_gt N
  refine ((Set.finite_Icc (-(M : ℤ)) M).image
    fun i : ℤ => ((i : ℚ), 3 * (i : ℚ) ^ 2)).subset ?_
  rintro ⟨u, v⟩ ⟨-, h, hN⟩
  simp only at h
  by_cases hu : u.den = 1
  · rw [if_pos hu] at h
    have hv : v = 3 * u ^ 2 := by
      by_contra hv
      exact h (HahnSeries.coeff_single_of_ne hv)
    subst hv
    have hn : (u.num : ℚ) = u := Rat.den_eq_one_iff _ |>.1 hu
    refine ⟨u.num, ?_, by simp [hn]⟩
    push_cast at hN
    have h2 : ((u.num ^ 2 : ℤ) : ℚ) < ((M : ℤ) : ℚ) := by
      push_cast
      rw [hn]
      linarith
    have h2' : u.num ^ 2 < (M : ℤ) := by exact_mod_cast h2
    constructor <;> nlinarith [Int.le_self_sq u.num, Int.le_self_sq (-u.num)]
  · rw [if_neg hu] at h
    exact absurd rfl h

/-- With `r = 2` and `p = 1` the half-integral powers are in the residue of `b = 0`, so `∑ x^u` over
them has no transform. -/
theorem not_isLaplaceDefined_half :
    ¬ IsLaplaceDefined 1 2 0
      (fun u : ℚ => if u.den = 2 then HahnSeries.single 0 1 else 0) := by
  intro h
  refine (Set.infinite_range_of_injective (f := fun n : ℕ => ((n : ℚ) + 1 / 2, (0 : ℚ)))
    fun a b hab => by simpa using hab) ((h 0).subset ?_)
  rintro _ ⟨n, rfl⟩
  refine ⟨⟨2 * n + 1, by push_cast; ring⟩, ?_, ?_⟩
  · have : ((n : ℚ) + 2⁻¹).den = 2 := by
      rw [show (n : ℚ) + 2⁻¹ = ((2 * n + 1 : ℤ) : ℚ) / ((2 : ℤ) : ℚ) by push_cast; ring]
      exact_mod_cast Rat.den_div_eq_of_coprime (a := 2 * (n : ℤ) + 1) (b := 2) (by norm_num)
        (by
          rw [Nat.coprime_iff_gcd_eq_one]
          have : ((2 * (n : ℤ) + 1).natAbs) = 2 * n + 1 := by omega
          simp [this, Nat.gcd_comm])
    simp [one_div, this]
  · push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]

/-- **The residue is that of `b`, on both sides of zero**: with `p = 3` the series `x⁻² + x⁻⁵ + ⋯`
has no transform for `b = 1`, as its exponents `-u²/3` have no lower bound, and the empty one for
`b = -1`. -/
theorem not_isLaplaceDefined_mod_three :
    ¬ IsLaplaceDefined 3 1 1
        (fun u : ℚ => if u.den = 1 ∧ u < 0 ∧ u.num % 3 = 1 then HahnSeries.single 0 1 else 0) ∧
      IsLaplaceDefined 3 1 (-1)
        (fun u : ℚ => if u.den = 1 ∧ u < 0 ∧ u.num % 3 = 1 then HahnSeries.single 0 1 else 0) := by
  constructor
  · intro h
    refine (Set.infinite_range_of_injective (f := fun n : ℕ => (((-(3 * n + 2) : ℤ) : ℚ), (0 : ℚ)))
      fun a b hab => by simpa using hab) ((h 1).subset ?_)
    rintro _ ⟨n, rfl⟩
    refine ⟨⟨-(n + 1), by push_cast; ring⟩, ?_, ?_⟩
    · have hu : (((-(3 * n + 2) : ℤ) : ℚ).den = 1 ∧ ((-(3 * n + 2) : ℤ) : ℚ) < 0 ∧
          ((-(3 * n + 2) : ℤ) : ℚ).num % 3 = 1) :=
        ⟨Rat.den_intCast _, by exact_mod_cast (by omega : -(3 * (n : ℤ) + 2) < 0), by
          rw [Rat.num_intCast]; omega⟩
      simp only [if_pos hu]
      simp
    · have := sq_nonneg ((-(3 * n + 2) : ℤ) : ℚ)
      push_cast at this ⊢
      linarith
  · intro N
    refine Set.finite_empty.subset ?_
    rintro ⟨u, v⟩ ⟨⟨i, hi⟩, h, -⟩
    simp only at h hi
    split_ifs at h with hu
    · rw [← Rat.coe_int_num_of_den_eq_one hu.1] at hi
      have : u.num + 1 = 3 * i := by
        have : ((u.num + 1 : ℤ) : ℚ) = ((3 * i : ℤ) : ℚ) := by push_cast at hi ⊢; linarith
        exact_mod_cast this
      omega
    · exact absurd rfl h

/-- The surgery formula for the unknot with coefficient `-1/2`: the half-integral translates
`± 1/4`, `± 3/4` all count and give `-2 q^{1/8} + 2 q^{9/8}`, again the 3-sphere's series up to
a power of `q`. -/
theorem laplaceCoeff_unknot_neg_half :
    laplaceCoeff (-1) 2 (1 / 2) (surgerySeries 2 unknotSeries) (1 / 8) = -2 ∧
      laplaceCoeff (-1) 2 (1 / 2) (surgerySeries 2 unknotSeries) (9 / 8) = 2 := by
  classical
  have hs : ∀ u : ℚ, surgerySeries 2 unknotSeries u ≠ 0 →
      u ∈ ({3 / 4, 1 / 4, -1 / 4, -3 / 4} : Finset ℚ) := by
    intro u hu
    have hc : ∀ w : ℚ, coeffAtExponent unknotSeries w ≠ 0 → w = 1 / 2 ∨ w = -1 / 2 := by
      intro w hw
      by_cases h : (2 * w).den = 1
      · rw [coeffAtExponent, if_pos h, unknotSeries_apply] at hw
        have hn : ((2 * w).num : ℚ) = 2 * w := Rat.den_eq_one_iff _ |>.1 h
        split_ifs at hw with a b
        · rw [a] at hn; push_cast at hn; exact Or.inl (by linarith)
        · rw [b] at hn; push_cast at hn; exact Or.inr (by linarith)
        · exact absurd rfl hw
      · exact absurd (by rw [coeffAtExponent, if_neg h]) hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hne
    simp only [not_or] at hne
    refine hu ?_
    have e1 : coeffAtExponent unknotSeries (u - 1 / (2 * (2 : ℕ))) = 0 := by
      by_contra h
      rcases hc _ h with h | h <;> push_cast at h
      · exact hne.1 (by linarith)
      · exact hne.2.2.1 (by linarith)
    have e2 : coeffAtExponent unknotSeries (u + 1 / (2 * (2 : ℕ))) = 0 := by
      by_contra h
      rcases hc _ h with h | h <;> push_cast at h
      · exact hne.2.1 (by linarith)
      · exact hne.2.2.2 (by linarith)
    rw [surgerySeries, e1, e2, sub_zero]
  have hsum : ∀ e : ℚ, laplaceCoeff (-1) 2 (1 / 2) (surgerySeries 2 unknotSeries) e =
      ∑ u ∈ ({3 / 4, 1 / 4, -1 / 4, -3 / 4} : Finset ℚ),
        (if ∃ i : ℤ, (2 : ℚ) * u - 1 / 2 = (-1 : ℤ) * i then
          (surgerySeries 2 unknotSeries u).coeff (e + 2 * u ^ 2 / (-1 : ℤ)) else 0) := fun e => by
    rw [laplaceCoeff, finsum_eq_sum_of_support_subset _
      (s := ({3 / 4, 1 / 4, -1 / 4, -3 / 4} : Finset ℚ))]
    · simp only [Nat.cast_ofNat]
    · intro u hu
      by_contra h
      have h0 := not_not.1 fun h' => h (hs u h')
      simp [h0] at hu
  have m1 : ∃ i : ℤ, (2 : ℚ) * (3 / 4) - 1 / 2 = (-1 : ℤ) * i := ⟨-1, by norm_num⟩
  have m2 : ∃ i : ℤ, (2 : ℚ) * (1 / 4) - 1 / 2 = (-1 : ℤ) * i := ⟨0, by norm_num⟩
  have m3 : ∃ i : ℤ, (2 : ℚ) * (-1 / 4) - 1 / 2 = (-1 : ℤ) * i := ⟨1, by norm_num⟩
  have m4 : ∃ i : ℤ, (2 : ℚ) * (-3 / 4) - 1 / 2 = (-1 : ℤ) * i := ⟨2, by norm_num⟩
  constructor <;>
    rw [hsum, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
      Finset.sum_insert (by norm_num), Finset.sum_singleton, if_pos m1, if_pos m2, if_pos m3,
      if_pos m4] <;>
    norm_num [surgerySeries, coeffAtExponent, unknotSeries_apply, HahnSeries.coeff_single]

/-- The series `a q^N (x^{m/2} - x^{-m/2})`, read at the powers `x^{k/2}`. -/
noncomputable def oddPair (m : ℤ) (N a : ℚ) (k : ℤ) : HahnSeries ℚ ℚ :=
  (if k = m then HahnSeries.single N a else 0) - (if k = -m then HahnSeries.single N a else 0)

theorem coeffAtExponent_oddPair (m : ℤ) (N a w : ℚ) :
    coeffAtExponent (oddPair m N a) w = (if w = m / 2 then HahnSeries.single N a else 0) -
      (if w = -(m / 2) then HahnSeries.single N a else 0) := by
  by_cases h : (2 * w).den = 1
  · have hn : ((2 * w).num : ℚ) = 2 * w := Rat.den_eq_one_iff _ |>.1 h
    have e : ∀ k : ℤ, ((2 * w).num = k) = (w = k / 2) := fun k => propext
      ⟨fun e => by rw [e] at hn; linarith, fun e => by
        have : ((2 * w).num : ℚ) = k := by linarith
        exact_mod_cast this⟩
    rw [coeffAtExponent, if_pos h, oddPair]
    simp only [e, Int.cast_neg, neg_div]
  · rw [coeffAtExponent, if_neg h, if_neg, if_neg, sub_zero] <;> rintro rfl <;> apply h
    · rw [mul_neg, mul_div_cancel₀ _ two_ne_zero, ← Int.cast_neg]
      exact Rat.den_intCast _
    · rw [mul_div_cancel₀ _ two_ne_zero]
      exact Rat.den_intCast _

/-- `x^{1/(2r)} - x^{-1/(2r)}` times `x^{m/2} - x^{-m/2}` has its four monomials at
`± m/2 ± 1/(2r)`, positive at the two outer ones and negative at the two inner ones. -/
theorem surgerySeries_oddPair (r : ℕ) (m : ℤ) (N a u : ℚ) :
    surgerySeries r (oddPair m N a) u =
      (if u = m / 2 + 1 / (2 * r) then HahnSeries.single N a else 0) -
        (if u = m / 2 - 1 / (2 * r) then HahnSeries.single N a else 0) -
        (if u = -(m / 2) + 1 / (2 * r) then HahnSeries.single N a else 0) +
        (if u = -(m / 2) - 1 / (2 * r) then HahnSeries.single N a else 0) := by
  rw [surgerySeries, coeffAtExponent_oddPair, coeffAtExponent_oddPair]
  simp only [sub_eq_iff_eq_add, ← eq_sub_iff_add_eq]
  abel

/-- The source's formula for the coefficient `-1/r`: `a q^N (x^{m/2} - x^{-m/2})` gives
`2a (q^{N + r (m/2 + 1/(2r))²} - q^{N + r (m/2 - 1/(2r))²})`. -/
theorem laplaceCoeff_surgerySeries_oddPair (r : ℕ) (hr : 0 < r) (m : ℤ) (hm : Odd m)
    (N a : ℚ) :
    laplaceCoeff (-1) r (((r : ℚ) - 1) / 2) (surgerySeries r (oddPair m N a))
        (N + r * (m / 2 + 1 / (2 * r)) ^ 2) = 2 * a ∧
      laplaceCoeff (-1) r (((r : ℚ) - 1) / 2) (surgerySeries r (oddPair m N a))
        (N + r * (m / 2 - 1 / (2 * r)) ^ 2) = -(2 * a) := by
  classical
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  obtain ⟨j, rfl⟩ := hm
  set c : ℚ := ((2 * j + 1 : ℤ) : ℚ) / 2
  set d : ℚ := 1 / (2 * (r : ℚ))
  set S : Finset ℚ := {c + d, c - d, -c + d, -c - d}
  have hP : ∀ u ∈ S, ∃ i : ℤ, (r : ℚ) * u - ((r : ℚ) - 1) / 2 = ((-1 : ℤ) : ℚ) * i := by
    intro u hu
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨-(r * j + 1), by simp only [c, d]; field_simp; push_cast; ring⟩
    · exact ⟨-(r * j), by simp only [c, d]; field_simp; push_cast; ring⟩
    · exact ⟨r * (j + 1) - 1, by simp only [c, d]; field_simp; push_cast; ring⟩
    · exact ⟨r * (j + 1), by simp only [c, d]; field_simp; push_cast; ring⟩
  have hval : ∀ e : ℚ, laplaceCoeff (-1) r (((r : ℚ) - 1) / 2)
      (surgerySeries r (oddPair (2 * j + 1) N a)) e =
        2 * (HahnSeries.single N a).coeff (e - r * (c + d) ^ 2) -
          2 * (HahnSeries.single N a).coeff (e - r * (c - d) ^ 2) := by
    intro e
    rw [laplaceCoeff, finsum_eq_sum_of_support_subset _ (s := S) fun u hu => by
      by_contra hu'
      simp [surgerySeries_oddPair, S, c, d] at hu' hu
      simp [hu'.1, hu'.2.1, hu'.2.2.1, hu'.2.2.2] at hu]
    refine (Finset.sum_congr rfl fun u hu => by
      rw [if_pos (hP u hu), surgerySeries_oddPair]).trans ?_
    have key : ∀ x ∈ S, ∑ u ∈ S, (if u = x then HahnSeries.single N a else 0).coeff
        (e + r * u ^ 2 / ((-1 : ℤ) : ℚ)) = (HahnSeries.single N a).coeff (e - r * x ^ 2) := by
      intro x hx
      rw [Finset.sum_eq_single_of_mem x hx fun u _ hux => by rw [if_neg hux]; rfl, if_pos rfl]
      congr 1
      push_cast
      ring
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    rw [key (c + d) (by simp [S]), key (c - d) (by simp [S]), key (-c + d) (by simp [S]),
      key (-c - d) (by simp [S]), show (-c + d) ^ 2 = (c - d) ^ 2 by ring,
      show (-c - d) ^ 2 = (c + d) ^ 2 by ring]
    ring
  have hne : (r : ℚ) * (c + d) ^ 2 - r * (c - d) ^ 2 = ((2 * j + 1 : ℤ) : ℚ) := by
    simp only [c, d]; field_simp; ring
  have h0 : ((2 * j + 1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  constructor <;> rw [hval]
  · have : N + r * (c + d) ^ 2 - r * (c - d) ^ 2 ≠ N := fun h => h0 (by linarith)
    simp [this]
  · have : N + r * (c - d) ^ 2 - r * (c + d) ^ 2 ≠ N := fun h => h0 (by linarith)
    simp [this]

end GukovManolescu.ZhatTests
