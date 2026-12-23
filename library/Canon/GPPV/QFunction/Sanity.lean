import Canon.GPPV.QFunction
import Canon.GukovManolescu.Zhat.Sanity
import Canon.Lemmas.GukovManolescu.PlumbingSeries
import Canon.Lemmas.Plumbing.PrincipalValue
import Canon.Lemmas.Plumbing.ZhatLattice
import Canon.Lemmas.Plumbing.ZhatSeries
import Canon.Lemmas.Plumbing.ZhatVanishing

/-!
# Tests of the q-series of a plumbing as a function

The 3-sphere as the vertex `-1` gives `-2 q^{-1/2} + 2 q^{1/2}`, that is `4i sin (πτ)`, so its
value at `τ = 1/2` is `4i`; the label `2` of the lens space of the vertex `-3` gives `q^{1/3}`.
The path `-3, -3` gives `q^{1/4}` and `-q^{1/8}`, the edge entering the exponent, and the Poincaré
sphere, as the tree `E₈`, begins with `q^{-3/2} (1 - q)`.  On every graph the function vanishes
off the vectors with the parities of the degrees and is the same at opposite labels; for a
negative definite graph it depends only on the class of the label, converges in the upper half
plane and is a power of `q` times a power series, so a step of `1` in `τ` multiplies it by one
phase.  The vertex coefficients have the binomial values, they are the principal values of the
integrals round the unit circle, the function is the theta series integrated against them, and
`2 ^ s` times its coefficients are integers.
-/

namespace Plumbing.QFunctionTests

open Complex GukovManolescu.ZhatTests Filter Topology

/-- The graph with one vertex of weight `w`. -/
def point (w : ℤ) : Graph 1 := ⟨⊥, fun _ => w⟩

theorem point_eq : @Plumbing.QFunctionTests.point = @GukovManolescu.ZhatTests.point := rfl

/-- The series of the vertex `-1` has no other exponents. -/
theorem zhatCoeff_neg_one_eq (e : ℚ) :
    (Plumbing.QFunctionTests.point (-1)).zhatCoeff (fun _ => 0) e =
      (if e = -1 / 2 then -2 else 0) + (if e = 1 / 2 then 2 else 0) := by
  rw [point_eq, zhatCoeff_point _ (by norm_num), finsum_three (fun n h0 h1 h2 => by
    rw [vertexCoeff_far _ (by omega), ite_self])]
  norm_num [vertexCoeff_zero]
  simp only [eq_comm (b := e)]
  split_ifs <;> linarith

/-- The series of the label `2` of the vertex `-3` is `q^{1/3}`. -/
theorem zhatCoeff_neg_three_eq (e : ℚ) :
    (Plumbing.QFunctionTests.point (-3)).zhatCoeff (fun _ => 2) e = if e = 1 / 3 then 1 else 0 := by
  rw [point_eq, zhatCoeff_point _ (by norm_num), finsum_three (fun n h0 h1 h2 => by
    rw [vertexCoeff_far _ (by omega), ite_self])]
  norm_num [vertexCoeff_zero]
  simp only [eq_comm (b := e)]

/-- `4i sin (πτ)` at every `τ`. -/
theorem zhatFunction_neg_one (τ : ℂ) :
    (Plumbing.QFunctionTests.point (-1)).zhatFunction (fun _ => 0) τ = 4 * I * sin (Real.pi * τ) := by
  rw [Graph.zhatFunction, tsum_eq_sum (s := ({-1 / 2, 1 / 2} : Finset ℚ)) (fun e he => by
      simp at he; simp [zhatCoeff_neg_one_eq, he.1, he.2]),
    Finset.sum_pair (by norm_num), zhatCoeff_neg_one_eq, zhatCoeff_neg_one_eq]
  norm_num
  rw [sin, show -(2 * Real.pi * I * (1 / 2) * τ : ℂ) = -(Real.pi * τ) * I by ring,
    show (2 * Real.pi * I * (1 / 2) * τ : ℂ) = Real.pi * τ * I by ring]
  linear_combination (-2 * (exp (-(Real.pi * τ) * I) - exp (Real.pi * τ * I))) * I_sq

/-- The value `4i` at `τ = 1/2`, not `2 + (-2)` as at `q = 1`. -/
theorem zhatFunction_neg_one_half :
    (Plumbing.QFunctionTests.point (-1)).zhatFunction (fun _ => 0) (1 / 2) = 4 * I := by
  rw [zhatFunction_neg_one, show (Real.pi : ℂ) * (1 / 2) = Real.pi / 2 by ring, sin_pi_div_two,
    mul_one]

/-- The monomial `exp (2πiτ/3)`. -/
theorem zhatFunction_neg_three (τ : ℂ) :
    (Plumbing.QFunctionTests.point (-3)).zhatFunction (fun _ => 2) τ = exp (2 * Real.pi * I * τ / 3) := by
  rw [Graph.zhatFunction, tsum_eq_single (1 / 3 : ℚ) (fun e he => by
    rw [zhatCoeff_neg_three_eq, if_neg he]; simp)]
  simp only [zhatCoeff_neg_three_eq, if_true]
  push_cast
  rw [one_mul]
  ring_nf

/-- The series of the path `-3, -3` at the labels `(1, 1)` and `(1, -1)` is one monomial. -/
theorem zhatCoeff_path33_eq (b : ℤ) (hb : b = 1 ∨ b = -1) (e : ℚ) :
    path33.zhatCoeff ![1, b] e =
      if path33.zhatExponent ![1, b] = e then (b : ℚ) else 0 := by
  rw [Graph.zhatCoeff, inertia_path33.1, pow_zero, one_mul, finsum_eq_single _ 0]
  · rcases hb with rfl | rfl <;>
      simp [Fin.prod_univ_two, degree_path33, vertexCoeff_one_two.1, vertexCoeff_one_two.2.1]
  · intro n hn
    have hne : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hn (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    split_ifs
    · rw [Fin.prod_univ_two, degree_path33, degree_path33]
      by_contra h
      have leaf : ∀ l : ℤ, vertexCoeff 1 l ≠ 0 → l = 1 ∨ l = -1 := fun l hl => by
        by_contra h'
        push Not at h'
        exact hl (vertexCoeff_one_far _ h'.1 h'.2)
      have h0 := leaf _ (left_ne_zero_of_mul h)
      have h1 := leaf _ (right_ne_zero_of_mul h)
      simp [linkingMatrix_path33, dotProduct, Fin.sum_univ_two] at h0 h1
      omega
    · rfl

/-- The exponent of the path `-3, -3` is `1/4` at `(1, 1)` and `1/8` at `(1, -1)`. -/
theorem zhatExponent_path33 :
    path33.zhatExponent ![1, 1] = 1 / 4 ∧ path33.zhatExponent ![1, -1] = 1 / 8 := by
  have hinv : ((path33.linkingMatrix.map (Int.cast : ℤ → ℚ)))⁻¹ =
      !![(-3 / 8 : ℚ), -1 / 8; -1 / 8, -3 / 8] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [linkingMatrix_path33]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  constructor <;> rw [Graph.zhatExponent, hinv, inertia_path33.2] <;>
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_two, path33]

/-- Two leaves joined by an edge: the function is `exp (2πiτ/4)` at the label `(1, 1)` and
`-exp (2πiτ/8)` at `(1, -1)`. -/
theorem zhatFunction_path33 (τ : ℂ) :
    path33.zhatFunction ![1, 1] τ = exp (2 * Real.pi * I * τ / 4) ∧
      path33.zhatFunction ![1, -1] τ = -exp (2 * Real.pi * I * τ / 8) := by
  have key : ∀ b : ℤ, b = 1 ∨ b = -1 → path33.zhatFunction ![1, b] τ =
      (b : ℂ) * exp (2 * Real.pi * I * (path33.zhatExponent ![1, b] : ℂ) * τ) := fun b hb => by
    rw [Graph.zhatFunction, tsum_eq_single (path33.zhatExponent ![1, b]) (fun e he => by
      rw [zhatCoeff_path33_eq b hb, if_neg (Ne.symm he)]; simp), zhatCoeff_path33_eq b hb,
      if_pos rfl]
    push_cast
    rfl
  constructor
  · rw [key 1 (Or.inl rfl), zhatExponent_path33.1]
    push_cast
    ring_nf
  · rw [key (-1) (Or.inr rfl), zhatExponent_path33.2]
    push_cast
    ring_nf

/-- The tree `E₈`, whose plumbing is bounded by the Poincaré sphere: the centre `0` with the
legs `1`, `2 - 3` and `4 - 5 - 6 - 7`, all weights `-2`. -/
def e8 : Graph 8 :=
  ⟨SimpleGraph.fromRel fun i j : Fin 8 =>
    (i.val, j.val) ∈ [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7)], fun _ => -2⟩

theorem linkingMatrix_e8 : e8.linkingMatrix =
    !![-2, 1, 1, 0, 1, 0, 0, 0; 1, -2, 0, 0, 0, 0, 0, 0; 1, 0, -2, 1, 0, 0, 0, 0;
      0, 0, 1, -2, 0, 0, 0, 0; 1, 0, 0, 0, -2, 1, 0, 0; 0, 0, 0, 0, 1, -2, 1, 0;
      0, 0, 0, 0, 0, 1, -2, 1; 0, 0, 0, 0, 0, 0, 1, -2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Graph.linkingMatrix, e8]

theorem degree_e8 (v : Fin 8) : e8.degree v = ![3, 1, 2, 1, 2, 2, 2, 1] v := by
  have h : e8.graph.neighborSet v =
      ((![{1, 2, 4}, {0}, {0, 3}, {2}, {0, 5}, {4, 6}, {5, 7}, {6}] :
        Fin 8 → Finset (Fin 8)) v : Set (Fin 8)) := by
    ext j; fin_cases v <;> fin_cases j <;> simp [e8]
  rw [Graph.degree, h, Set.ncard_coe_finset]
  fin_cases v <;> rfl

theorem isNegativeDefinite_e8 : e8.IsNegativeDefinite := by
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.IsHermitian, linkingMatrix_e8]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [linkingMatrix_e8]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
    by_contra h
    push Not at h
    have hq : 2 * (x 7 - x 6 / 2) ^ 2 + 3 / 2 * (x 6 - 2 / 3 * x 5) ^ 2 +
        4 / 3 * (x 5 - 3 / 4 * x 4) ^ 2 + 5 / 4 * (x 4 - 4 / 5 * x 0) ^ 2 +
        2 * (x 3 - x 2 / 2) ^ 2 + 3 / 2 * (x 2 - 2 / 3 * x 0) ^ 2 + 2 * (x 1 - x 0 / 2) ^ 2 +
        x 0 ^ 2 / 30 ≤ 0 := by linarith
    have h0 := sq_nonneg (x 7 - x 6 / 2)
    have h1 := sq_nonneg (x 6 - 2 / 3 * x 5)
    have h2 := sq_nonneg (x 5 - 3 / 4 * x 4)
    have h3 := sq_nonneg (x 4 - 4 / 5 * x 0)
    have h4 := sq_nonneg (x 3 - x 2 / 2)
    have h5 := sq_nonneg (x 2 - 2 / 3 * x 0)
    have h6 := sq_nonneg (x 1 - x 0 / 2)
    have h7 := sq_nonneg (x 0)
    have e0 : x 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have e1 : x 1 - x 0 / 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have e2 : x 2 - 2 / 3 * x 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have e3 : x 3 - x 2 / 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have e4 : x 4 - 4 / 5 * x 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have e5 : x 5 - 3 / 4 * x 4 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have e6 : x 6 - 2 / 3 * x 5 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have e7 : x 7 - x 6 / 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    exact hx (funext fun i => by fin_cases i <;> simp <;> linarith)

/-- The exponent of `E₈` at a vector that vanishes on the vertices of degree `2`. -/
theorem zhatExponent_e8 (l : Fin 8 → ℤ) (h2 : l 2 = 0) (h4 : l 4 = 0) (h5 : l 5 = 0)
    (h6 : l 6 = 0) : e8.zhatExponent l = -2 + ((30 * l 0 + 15 * l 1 + 10 * l 3 + 6 * l 7 : ℚ) ^ 2
      / 30 + (l 1 : ℚ) ^ 2 / 2 + 2 * (l 3 : ℚ) ^ 2 / 3 + 4 * (l 7 : ℚ) ^ 2 / 5) / 4 := by
  have hinv : ((e8.linkingMatrix.map (Int.cast : ℤ → ℚ)))⁻¹ =
      !![(-30 : ℚ), -15, -20, -10, -24, -18, -12, -6; -15, -8, -10, -5, -12, -9, -6, -3;
        -20, -10, -14, -7, -16, -12, -8, -4; -10, -5, -7, -4, -8, -6, -4, -2;
        -24, -12, -16, -8, -20, -15, -10, -5; -18, -9, -12, -6, -15, -12, -8, -4;
        -12, -6, -8, -4, -10, -8, -6, -3; -6, -3, -4, -2, -5, -4, -3, -2] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [linkingMatrix_e8]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num
  rw [Graph.zhatExponent_eq isNegativeDefinite_e8, hinv]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_eight, e8, h2, h4, h5, h6]
  ring

/-- The parity label of `E₈`. -/
def e8Label : Fin 8 → ℤ := ![1, 1, 0, 1, 0, 0, 0, 1]

theorem mulVec_e8 (n : Fin 8 → ℤ) : e8Label + 2 • e8.linkingMatrix.mulVec n =
    ![1 + 2 * (-2 * n 0 + n 1 + n 2 + n 4), 1 + 2 * (n 0 - 2 * n 1),
      2 * (n 0 - 2 * n 2 + n 3), 1 + 2 * (n 2 - 2 * n 3), 2 * (n 0 - 2 * n 4 + n 5),
      2 * (n 4 - 2 * n 5 + n 6), 2 * (n 5 - 2 * n 6 + n 7), 1 + 2 * (n 6 - 2 * n 7)] := by
  funext i; fin_cases i <;>
    simp [e8Label, linkingMatrix_e8, dotProduct, Fin.sum_univ_eight] <;> ring

/-- The vectors `n` that count for the coefficient at an exponent have odd centre entry, leaves
`±1`, zeros on the vertices of degree `2`, and fix `(30 ℓ₀ + 15 ℓ₁ + 10 ℓ₃ + 6 ℓ₇)²`. -/
theorem e8_term (n : Fin 8 → ℤ) (e : ℚ)
    (h : (if e8.zhatExponent (e8Label + 2 • e8.linkingMatrix.mulVec n) = e then
        ∏ v, vertexCoeff (e8.degree v) ((e8Label + 2 • e8.linkingMatrix.mulVec n) v) else 0) ≠
      0) :
    (n 0 - 2 * n 2 + n 3 = 0 ∧ n 0 - 2 * n 4 + n 5 = 0 ∧ n 4 - 2 * n 5 + n 6 = 0 ∧
      n 5 - 2 * n 6 + n 7 = 0) ∧
    ((n 0 - 2 * n 1 = 0 ∨ n 0 - 2 * n 1 = -1) ∧ (n 2 - 2 * n 3 = 0 ∨ n 2 - 2 * n 3 = -1) ∧
      (n 6 - 2 * n 7 = 0 ∨ n 6 - 2 * n 7 = -1)) ∧
    ((30 * (1 + 2 * (-2 * n 0 + n 1 + n 2 + n 4)) + 15 * (1 + 2 * (n 0 - 2 * n 1)) +
      10 * (1 + 2 * (n 2 - 2 * n 3)) + 6 * (1 + 2 * (n 6 - 2 * n 7)) : ℤ) : ℚ) ^ 2 =
        120 * e + 181 := by
  obtain ⟨he, hp⟩ := ite_ne_right_iff.1 h
  rw [Finset.prod_ne_zero_iff] at hp
  have mid : ∀ l : ℤ, vertexCoeff 2 l ≠ 0 → l = 0 := fun l hl => by
    by_contra h'
    exact hl (by rw [vertexCoeff_two, if_neg h'])
  have leaf : ∀ m : ℤ, vertexCoeff 1 (1 + 2 * m) ≠ 0 → m = 0 ∨ m = -1 := fun m hm => by
    by_contra h'
    exact hm (vertexCoeff_one_far _ (by omega) (by omega))
  have a : ∀ v, vertexCoeff (![3, 1, 2, 1, 2, 2, 2, 1] v)
      ((e8Label + 2 • e8.linkingMatrix.mulVec n) v) ≠ 0 := fun v =>
    degree_e8 v ▸ hp v (Finset.mem_univ v)
  rw [mulVec_e8] at a he
  have m2 := mid _ (a 2)
  have m4 := mid _ (a 4)
  have m5 := mid _ (a 5)
  have m6 := mid _ (a 6)
  have l1 := leaf _ (a 1)
  have l3 := leaf _ (a 3)
  have l7 := leaf _ (a 7)
  simp at m2 m4 m5 m6
  refine ⟨⟨m2, m4, m5, m6⟩, ⟨l1, l3, l7⟩, ?_⟩
  rw [zhatExponent_e8 _ (by simp [m2]) (by simp [m4]) (by simp [m5]) (by simp [m6])] at he
  have s1 : ∀ m : ℤ, m = 0 ∨ m = -1 → ((1 + 2 * m : ℤ) : ℚ) ^ 2 = 1 := by
    rintro m (rfl | rfl) <;> norm_num
  simp only [Matrix.cons_val] at he
  rw [s1 _ l1, s1 _ l3, s1 _ l7] at he
  push_cast at he ⊢
  linarith

/-- The Poincaré sphere: `Ẑ = q^{-3/2} (1 - q - q^3 - ⋯)`, here its first two coefficients. -/
theorem zhatCoeff_e8 :
    e8.zhatCoeff e8Label (-3 / 2) = 1 ∧ e8.zhatCoeff e8Label (-1 / 2) = -1 := by
  classical
  constructor
  · rw [Graph.zhatCoeff_eq isNegativeDefinite_e8, finsum_eq_sum_of_support_subset _
      (s := {![30, 15, 20, 10, 24, 18, 12, 6], ![31, 16, 21, 11, 25, 19, 13, 7]}) ?_]
    · have e₁ : e8Label + 2 • e8.linkingMatrix.mulVec ![30, 15, 20, 10, 24, 18, 12, 6] =
          ![-1, 1, 0, 1, 0, 0, 0, 1] := by
        rw [mulVec_e8]
        decide +kernel
      have e₂ : e8Label + 2 • e8.linkingMatrix.mulVec ![31, 16, 21, 11, 25, 19, 13, 7] =
          ![1, -1, 0, -1, 0, 0, 0, -1] := by
        rw [mulVec_e8]
        decide +kernel
      rw [Finset.sum_pair (fun h => absurd (congrFun h 0) (by decide)), e₁, e₂]
      rw [zhatExponent_e8 _ (by simp) (by simp) (by simp) (by simp),
        zhatExponent_e8 _ (by simp) (by simp) (by simp) (by simp)]
      simp only [Fin.prod_univ_eight, degree_e8, Matrix.cons_val]
      norm_num [vertexCoeff_two, vertexCoeff_one_two.1,
        vertexCoeff_one_two.2.1, vertexCoeff_three.1, vertexCoeff_three.2]
    · intro n hn
      obtain ⟨⟨m2, m4, m5, m6⟩, ⟨l1, l3, l7⟩, hN⟩ := e8_term n _ hn
      norm_num at hN
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rcases hN with hN | hN <;> norm_cast at hN
      · rcases l1 with l1 | l1 <;> rcases l3 with l3 | l3 <;> rcases l7 with l7 | l7 <;>
          first
          | (exfalso; omega)
          | (left; funext i; fin_cases i <;> simp <;> omega)
      · rcases l1 with l1 | l1 <;> rcases l3 with l3 | l3 <;> rcases l7 with l7 | l7 <;>
          first
          | (exfalso; omega)
          | (left; funext i; fin_cases i <;> simp <;> omega)
          | (right; funext i; fin_cases i <;> simp <;> omega)
  · rw [Graph.zhatCoeff_eq isNegativeDefinite_e8, finsum_eq_sum_of_support_subset _
      (s := {![25, 13, 17, 9, 20, 15, 10, 5], ![36, 18, 24, 12, 29, 22, 15, 8]}) ?_]
    · have e₁ : e8Label + 2 • e8.linkingMatrix.mulVec ![25, 13, 17, 9, 20, 15, 10, 5] =
          ![1, -1, 0, -1, 0, 0, 0, 1] := by
        rw [mulVec_e8]
        decide +kernel
      have e₂ : e8Label + 2 • e8.linkingMatrix.mulVec ![36, 18, 24, 12, 29, 22, 15, 8] =
          ![-1, 1, 0, 1, 0, 0, 0, -1] := by
        rw [mulVec_e8]
        decide +kernel
      rw [Finset.sum_pair (fun h => absurd (congrFun h 0) (by decide)), e₁, e₂]
      rw [zhatExponent_e8 _ (by simp) (by simp) (by simp) (by simp),
        zhatExponent_e8 _ (by simp) (by simp) (by simp) (by simp)]
      simp only [Fin.prod_univ_eight, degree_e8, Matrix.cons_val]
      norm_num [vertexCoeff_two, vertexCoeff_one_two.1,
        vertexCoeff_one_two.2.1, vertexCoeff_three.1, vertexCoeff_three.2]
    · intro n hn
      obtain ⟨⟨m2, m4, m5, m6⟩, ⟨l1, l3, l7⟩, hN⟩ := e8_term n _ hn
      have hN' := hN.trans (show (120 : ℚ) * (-1 / 2) + 181 = 11 ^ 2 by norm_num)
      rw [sq_eq_sq_iff_eq_or_eq_neg] at hN'
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rcases hN' with hN' | hN' <;> norm_cast at hN'
      · rcases l1 with l1 | l1 <;> rcases l3 with l3 | l3 <;> rcases l7 with l7 | l7 <;>
          first
          | (exfalso; omega)
          | (left; funext i; fin_cases i <;> simp <;> omega)
      · rcases l1 with l1 | l1 <;> rcases l3 with l3 | l3 <;> rcases l7 with l7 | l7 <;>
          first
          | (exfalso; omega)
          | (left; funext i; fin_cases i <;> simp <;> omega)
          | (right; funext i; fin_cases i <;> simp <;> omega)

/-- The series of `E₈` has no exponent below `-3/2`: the number
`30 ℓ₀ + 15 ℓ₁ + 10 ℓ₃ + 6 ℓ₇` is odd. -/
theorem le_of_zhatCoeff_e8_ne_zero (e : ℚ) (he : e8.zhatCoeff e8Label e ≠ 0) : -3 / 2 ≤ e := by
  rw [Graph.zhatCoeff_eq isNegativeDefinite_e8] at he
  obtain ⟨n, hn⟩ : ∃ n, (if e8.zhatExponent (e8Label + 2 • e8.linkingMatrix.mulVec n) = e then
      ∏ v, vertexCoeff (e8.degree v) ((e8Label + 2 • e8.linkingMatrix.mulVec n) v) else 0) ≠ 0 := by
    by_contra! h
    exact he (finsum_eq_zero_of_forall_eq_zero h)
  obtain ⟨-, ⟨l1, -, -⟩, hN⟩ := e8_term n e hn
  set N : ℤ := 30 * (1 + 2 * (-2 * n 0 + n 1 + n 2 + n 4)) + 15 * (1 + 2 * (n 0 - 2 * n 1)) +
    10 * (1 + 2 * (n 2 - 2 * n 3)) + 6 * (1 + 2 * (n 6 - 2 * n 7))
  have h0 : N ≠ 0 := by omega
  have h1 : (1 : ℚ) ≤ (N : ℚ) ^ 2 := by exact_mod_cast (by positivity : 0 < N ^ 2)
  linarith

/-- The Poincaré sphere: the function is `q^{-3/2} (1 - q + ⋯)`, with integer steps in the
exponent and no lower term, as `q^{-3/2} (2 - A(q))` with `A(q) = 1 + q + q³ + q⁷ - ⋯`. -/
theorem exists_zhatFunction_e8 :
    ∃ c : ℕ → ℚ, c 0 = 1 ∧ c 1 = -1 ∧ ∀ τ : ℂ, e8.zhatFunction e8Label τ =
      exp (2 * Real.pi * I * (-3 / 2) * τ) * ∑' n : ℕ, (c n : ℂ) * exp (2 * Real.pi * I * τ) ^ n := by
  refine ⟨fun n => e8.zhatCoeff e8Label (-3 / 2 + n), by simpa using zhatCoeff_e8.1,
    (congrArg (e8.zhatCoeff e8Label) (by norm_num)).trans zhatCoeff_e8.2, fun τ => ?_⟩
  obtain ⟨Δ, a, -, hsupp, -⟩ := Graph.exists_zhat_powerSeries isNegativeDefinite_e8 e8Label
  obtain ⟨n₀, h₀⟩ := hsupp (-3 / 2) (by simp [zhatCoeff_e8.1])
  have hinj : Function.Injective fun n : ℕ => (-3 / 2 + n : ℚ) := fun m n h => by simpa using h
  rw [Graph.zhatFunction, ← hinj.tsum_eq, ← tsum_mul_left]
  · refine tsum_congr fun n => ?_
    rw [← exp_nat_mul, mul_left_comm, ← exp_add]
    push_cast
    ring_nf
  · intro e he
    have he' : e8.zhatCoeff e8Label e ≠ 0 := fun h => he (by simp [h])
    obtain ⟨n, hn⟩ := hsupp e he'
    have hle : n₀ ≤ n := by
      have := le_of_zhatCoeff_e8_ne_zero e he'
      rw [hn, h₀, add_le_add_iff_left] at this
      exact_mod_cast this
    exact ⟨n - n₀, by simp only [Nat.cast_sub hle]; linarith⟩

/-- Off the labels, the vectors with the parities of the degrees, the function vanishes. -/
theorem zhatFunction_eq_zero_off_labels {s : ℕ} (Γ : Graph s) (a : Fin s → ℤ)
    (ha : ¬ Γ.IsSpinCLabel a) (τ : ℂ) : Γ.zhatFunction a τ = 0 :=
  Graph.zhatFunction_eq_zero_of_not_isSpinCLabel ha τ

/-- For instance at the label `1` of the vertex `-3`, whose degree is `0`. -/
theorem zhatFunction_neg_three_off_labels (τ : ℂ) :
    (Plumbing.QFunctionTests.point (-3)).zhatFunction (fun _ => 1) τ = 0 := by
  refine zhatFunction_eq_zero_off_labels _ _ (fun h => ?_) τ
  have := h 0
  simp [Graph.degree, Plumbing.QFunctionTests.point, SimpleGraph.neighborSet, Int.ModEq] at this

/-- The function depends only on the class of the label. -/
theorem zhatFunction_congr {s : ℕ} {Γ : Graph s} {a a' : Fin s → ℤ}
    (h : Γ.SameSpinCLabel a a') (τ : ℂ) : Γ.zhatFunction a' τ = Γ.zhatFunction a τ := by
  simp only [Graph.zhatFunction, Graph.zhatCoeff_congr h]

/-- The weight of a vector is that of its opposite, as the degrees have an even sum. -/
theorem prod_vertexCoeff_neg {s : ℕ} (Γ : Graph s) (l : Fin s → ℤ) :
    ∏ v, vertexCoeff (Γ.degree v) ((-l) v) = ∏ v, vertexCoeff (Γ.degree v) (l v) := by
  classical
  have hdeg : ∏ v, (-1 : ℚ) ^ Γ.degree v = 1 := by
    have hd : ∀ v, Γ.degree v = Γ.graph.degree v := fun v => by
      rw [Graph.degree, ← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card',
        Set.toFinset_card]
    simp only [Finset.prod_pow_eq_pow_sum, hd, Γ.graph.sum_degrees_eq_twice_card_edges, pow_mul,
      neg_one_sq, one_pow]
  simp only [Pi.neg_apply, Plumbing.vertexCoeff_neg, Finset.prod_mul_distrib, hdeg, one_mul]

/-- The symmetry `b ↦ -b` of the labels: opposite labels have the same function. -/
theorem zhatFunction_neg {s : ℕ} (Γ : Graph s) (a : Fin s → ℤ) (τ : ℂ) :
    Γ.zhatFunction (-a) τ = Γ.zhatFunction a τ := by
  have hprod := prod_vertexCoeff_neg Γ
  have hexp : ∀ l : Fin s → ℤ, Γ.zhatExponent (-l) = Γ.zhatExponent l := fun l => by
    simp only [Graph.zhatExponent, Pi.neg_apply, Int.cast_neg]
    rw [show (fun v => -(l v : ℚ)) = -(fun v => (l v : ℚ)) from rfl, Matrix.mulVec_neg,
      neg_dotProduct, dotProduct_neg, neg_neg]
  have hcoeff : ∀ e, Γ.zhatCoeff (-a) e = Γ.zhatCoeff a e := fun e => by
    rw [Graph.zhatCoeff, Graph.zhatCoeff]
    congr 1
    refine finsum_eq_of_bijective (fun n => -n) (Equiv.neg _).bijective fun n => ?_
    have he : -a + 2 • Γ.linkingMatrix.mulVec n = -(a + 2 • Γ.linkingMatrix.mulVec (-n)) := by
      rw [Matrix.mulVec_neg, smul_neg, neg_add, neg_neg]
    rw [he, hexp, hprod]
  simp only [Graph.zhatFunction, hcoeff]

/-- For a negative definite graph the series converges absolutely in the upper half plane, and
the function is its sum. -/
theorem hasSum_zhatCoeff_mul_exp {s : ℕ} {Γ : Graph s} (h : Γ.IsNegativeDefinite)
    (a : Fin s → ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun e : ℚ => (Γ.zhatCoeff a e : ℂ) * exp (2 * Real.pi * I * (e : ℂ) * τ))
      (Γ.zhatFunction a τ) :=
  (Graph.hasSum_zhatFunction h a hτ).2.hasSum

/-- For a negative definite graph the function is `q^Δ` times a power series in `q`, so a step of
`1` in `τ` multiplies it by `exp (2πiΔ)`. -/
theorem exists_phase_zhatFunction_add_one {s : ℕ} {Γ : Graph s} (h : Γ.IsNegativeDefinite)
    (a : Fin s → ℤ) :
    ∃ Δ : ℚ, (∀ e, Γ.zhatCoeff a e ≠ 0 → ∃ n : ℕ, e = Δ + n) ∧
      ∀ τ : ℂ, Γ.zhatFunction a (τ + 1) =
        exp (2 * Real.pi * I * (Δ : ℂ)) * Γ.zhatFunction a τ := by
  obtain ⟨Δ, c, -, hsupp, -⟩ := Graph.exists_zhat_powerSeries h a
  refine ⟨Δ, hsupp, fun τ => ?_⟩
  rw [Graph.zhatFunction, Graph.zhatFunction, ← tsum_mul_left]
  refine tsum_congr fun e => ?_
  by_cases he : Γ.zhatCoeff a e = 0
  · simp [he]
  · obtain ⟨n, rfl⟩ := hsupp e he
    push_cast
    rw [show 2 * Real.pi * I * ((Δ : ℂ) + n) * (τ + 1) = 2 * Real.pi * I * ((Δ : ℂ) + n) * τ +
      2 * Real.pi * I * (Δ : ℂ) + (n : ℂ) * (2 * Real.pi * I) by ring, exp_add, exp_add,
      exp_nat_mul_two_pi_mul_I]
    ring

/-- The coefficients of the factor of a vertex: `∓1` at `∓1` for an end of a leg, `1` at `0` for
a vertex in a chain, and half a binomial coefficient at `±(d - 2 + 2m)` for a degree `d ≥ 3`. -/
theorem vertexCoeff_values :
    (∀ l : ℤ, vertexCoeff 1 l = (if l = 1 then 1 else 0) - (if l = -1 then 1 else 0)) ∧
    (∀ l : ℤ, vertexCoeff 2 l = if l = 0 then 1 else 0) ∧
    (∀ k m : ℕ, vertexCoeff (k + 3) (-((k : ℤ) + 1 + 2 * m)) = ((k + m).choose k : ℚ) / 2 ∧
      vertexCoeff (k + 3) ((k : ℤ) + 1 + 2 * m) =
        (-1) ^ (k + 3) * ((k + m).choose k : ℚ) / 2) ∧
    ∀ (k : ℕ) (l : ℤ), (∀ m : ℕ, l ≠ (k : ℤ) + 1 + 2 * m ∧ l ≠ -((k : ℤ) + 1 + 2 * m)) →
      vertexCoeff (k + 3) l = 0 :=
  ⟨Plumbing.vertexCoeff_one, Plumbing.vertexCoeff_two, Plumbing.vertexCoeff_add_three_apply,
    fun _ _ h => Plumbing.vertexCoeff_add_three_eq_zero h⟩

/-- The function as the principal value of the theta series integrated against the vertex
factors: with `F v l` the mean over the circles of radii `1 ± ε` of
`z ^ l (z - z⁻¹) ^ (2 - deg v) dz / (2πiz)`, it is the sum over `ℓ ∈ b + 2 M ℤ^s` of
`∏ F v ℓ_v` times `q` to the exponent `-∑ (w_v + 3) / 4 - (ℓ, M⁻¹ ℓ) / 4`. -/
theorem hasSum_principalValue {s : ℕ} {Γ : Graph s} (h : Γ.IsNegativeDefinite)
    (b : Fin s → ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ F : Fin s → ℤ → ℂ,
      (∀ v l, Tendsto (fun ε : ℝ =>
        ((∮ z in C((0 : ℂ), 1 + ε),
            (z - z⁻¹) ^ (2 - (Γ.degree v : ℤ)) * z ^ l / (2 * Real.pi * I * z)) +
          ∮ z in C((0 : ℂ), 1 - ε),
            (z - z⁻¹) ^ (2 - (Γ.degree v : ℤ)) * z ^ l / (2 * Real.pi * I * z)) / 2)
        (𝓝[>] 0) (𝓝 (F v l))) ∧
      HasSum (fun x : Fin s → ℤ => (∏ v, F v ((b + 2 • Γ.linkingMatrix.mulVec x) v)) *
          exp (2 * Real.pi * I * ((-(∑ v, ((Γ.weight v : ℚ) + 3)) / 4 -
            dotProduct (fun v => ((b + 2 • Γ.linkingMatrix.mulVec x) v : ℚ))
              ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹.mulVec
                fun v => ((b + 2 • Γ.linkingMatrix.mulVec x) v : ℚ)) / 4 : ℚ) : ℂ) * τ))
        (Γ.zhatFunction b τ) := by
  refine ⟨fun v l => (vertexCoeff (Γ.degree v) (-l) : ℂ),
    fun v l => tendsto_principalValue (Γ.degree v) l, ?_⟩
  refine (Graph.hasSum_zhatFunction h b hτ).1.congr_fun fun x => ?_
  have hp := congrArg (fun r : ℚ => (r : ℂ))
    (prod_vertexCoeff_neg Γ (b + 2 • Γ.linkingMatrix.mulVec x))
  simp only [Rat.cast_prod, Pi.neg_apply] at hp
  rw [Graph.latticeTerm, hp, Graph.zhatExponent_eq h]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring_nf

/-- The series lies in `2^{-s} q^Δ ℤ[[q]]`, and its sum is the function. -/
theorem exists_zhatFunction_integral {s : ℕ} {Γ : Graph s} (h : Γ.IsNegativeDefinite)
    (b : Fin s → ℤ) :
    ∃ (Δ : ℚ) (c : ℕ → ℤ), ∀ τ : ℂ, 0 < τ.im →
      HasSum (fun n : ℕ => (c n : ℂ) / 2 ^ s * exp (2 * Real.pi * I * ((Δ : ℂ) + n) * τ))
        (Γ.zhatFunction b τ) := by
  obtain ⟨Δ, c, hc, hsupp, -⟩ := Graph.exists_zhat_powerSeries h b
  refine ⟨Δ, c, fun τ hτ => ?_⟩
  have hinj : Function.Injective fun n : ℕ => (Δ + n : ℚ) := fun m n hmn => by simpa using hmn
  refine ((hinj.hasSum_iff fun e he => ?_).2 (hasSum_zhatCoeff_mul_exp h b hτ)).congr_fun
    fun n => ?_
  · by_contra hne
    obtain ⟨n, hn⟩ := hsupp e (fun h0 => hne (by simp [h0]))
    exact he ⟨n, hn.symm⟩
  · simp only [Function.comp_apply, hc]
    push_cast
    ring

end Plumbing.QFunctionTests
