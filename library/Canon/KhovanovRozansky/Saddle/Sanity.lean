import Canon.KhovanovRozansky.Saddle
import Canon.KhovanovRozansky.Resolution.Sanity

/-!
# Tests for the homomorphism of a saddle cobordism

The factorizations `C(N₀)` and `C(N₁)⟨1⟩{1 - n}` have the matrices and degrees of the source, and
they are built from the factorizations of arcs. The polynomials `e` are computed for small `n`,
counted, shown symmetric and characterised by a divisibility identity. The saddle homomorphism
has the matrices of the source, is computed for `n = 1` and `n = 2`, reverses parity and has
degree `n - 1` as a map to `C(N₁)`, changes by a homotopy when `r` changes, is not homotopic to
zero, and changes sign under the rotation of the picture by a half turn. The matrices of the
printed formula, as we read and formalise it without the factor `1 / 2`, do not give a homomorphism in Lean.
-/

namespace KhovanovRozansky

open CategoryTheory MatrixFactorization MvPolynomial

/-! ### The two factorizations

The module of each factorization is that of the functions on `Fin 2 ⊕ Fin 2`; in a block matrix
`Matrix.fromBlocks 0 B C 0` the block `C` maps the first summand to the second and `B` maps
back. -/

/-- Value. `C(N₀)` has the even basis elements `∅`, `a₁a₂` of degrees `0` and `2 - 2 n` and the
odd basis elements `a₁`, `a₂`, both of degree `1 - n`. -/
theorem saddleSource_parity_deg (n : ℕ) :
    (saddleSource n).parity = Sum.elim (fun _ => 0) (fun _ => 1)
      ∧ (saddleSource n).deg = Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] :=
  ⟨rfl, rfl⟩

/-- Value. The differential of `C(N₀)` is given by the matrix `P₀ = (π₁₄, x₃ - x₂; π₃₂, x₄ - x₁)`
from the even part to the odd part and by `P₀' = (x₁ - x₄, x₃ - x₂; π₃₂, -π₁₄)` back, where
`π_{ij} = ∑ₖ xᵢᵏ xⱼⁿ⁻ᵏ`. -/
theorem saddleSource_d (n : ℕ) :
    let π : Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℚ := fun i j =>
      ∑ k ∈ Finset.range (n + 1), X i ^ k * X j ^ (n - k)
    (saddleSource n).d = Matrix.toLin' (Matrix.fromBlocks 0
      !![X 0 - X 3, X 2 - X 1; π 2 1, -π 0 3] !![π 0 3, X 2 - X 1; π 2 1, X 3 - X 0] 0) :=
  rfl

/-- Value. `C(N₁)⟨1⟩{1 - n}` has the even basis elements `b₁`, `b₂`, both of degree `2 - 2 n`,
in the second summand of its module, and the odd basis elements `∅`, `b₁b₂` of degrees `1 - n`
and `3 - 3 n` in the first. -/
theorem saddleTarget_parity_deg (n : ℕ) :
    (saddleTarget n).parity = Sum.elim (fun _ => 1) (fun _ => 0)
      ∧ (saddleTarget n).deg
        = Sum.elim ![1 - (n : ℤ), 3 - 3 * n] ![2 - 2 * (n : ℤ), 2 - 2 * n] := by
  refine ⟨?_, ?_⟩
  · funext g
    rcases g with g | g
    · exact zero_add 1
    · exact (show (1 : ZMod 2) + 1 = 0 by decide)
  · funext g
    rcases g with g | g <;> fin_cases g <;>
      simp [saddleTarget, saddleTargetShifted, saddleTargetArcs, GradedFactorization.gradingShift,
        GradedFactorization.ofMatrix] <;> ring

/-- Value. The differential of `C(N₁)⟨1⟩{1 - n}` is given by the matrix
`P₁ = (x₂ - x₁, x₄ - x₃; -π₃₄, π₁₂)` from the even part to the odd part and by
`P₁' = (-π₁₂, x₄ - x₃; -π₃₄, x₁ - x₂)` back, where `π_{ij} = ∑ₖ xᵢᵏ xⱼⁿ⁻ᵏ`. -/
theorem saddleTarget_d (n : ℕ) :
    let π : Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℚ := fun i j =>
      ∑ k ∈ Finset.range (n + 1), X i ^ k * X j ^ (n - k)
    (saddleTarget n).d = Matrix.toLin' (Matrix.fromBlocks 0
      !![X 1 - X 0, X 3 - X 2; -π 2 3, π 0 1] !![-π 0 1, X 3 - X 2; -π 2 3, X 0 - X 1] 0) := by
  intro π
  show -Matrix.toLin' (Matrix.fromBlocks 0
      (resolutionZeroMatrices n (X 0 : MvPolynomial (Fin 4) ℚ) (X 2) (X 3) (X 1)).2
      (resolutionZeroMatrices n (X 0 : MvPolynomial (Fin 4) ℚ) (X 2) (X 3) (X 1)).1 0) = _
  rw [← map_neg, Matrix.fromBlocks_neg, neg_zero]
  have h₁ : -(resolutionZeroMatrices n (X 0 : MvPolynomial (Fin 4) ℚ) (X 2) (X 3) (X 1)).2
      = !![X 1 - X 0, X 3 - X 2; -π 2 3, π 0 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [resolutionZeroMatrices, arcPoly, π]
  have h₂ : -(resolutionZeroMatrices n (X 0 : MvPolynomial (Fin 4) ℚ) (X 2) (X 3) (X 1)).1
      = !![-π 0 1, X 3 - X 2; -π 2 3, X 0 - X 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [resolutionZeroMatrices, arcPoly, π]
  rw [h₁, h₂]

/-- Link. The factorization `C(N₁)⟨1⟩` is the shift `⟨1⟩` of `C(N₁)`, so the target is the
factorization `C(N₁)` shifted in parity and then raised in degree by `1 - n`. -/
theorem saddleTargetShifted_eq_shift (n : ℕ) :
    saddleTargetShifted n = (saddleTargetArcs n).shift
      ∧ saddleTarget n = ((saddleTargetArcs n).shift).gradingShift (1 - n) :=
  ⟨rfl, rfl⟩

/-- Value. The factorization `C(N₁)` in the target is the factorization of the oriented
resolution with the marks `x₁`, `x₃` on its outgoing ends and `x₄`, `x₂` on its incoming ones,
with its potential rewritten. -/
theorem saddleTargetArcs_eq (n : ℕ)
    (h : crossingPotential n (0 : Fin 4) 2 3 1 = crossingPotential n 0 2 1 3) :
    saddleTargetArcs n = (resolutionZero n 0 2 3 1).ofEq h :=
  rfl

/-- Property. `C(N₀)` is the tensor product of the factorizations of its two arcs, from `x₄` to
`x₁` and from `x₂` to `x₃`. -/
theorem nonempty_saddleSource_iso_tensor (n : ℕ)
    (h : (X 0 ^ (n + 1) - X 3 ^ (n + 1) + (X 2 ^ (n + 1) - X 1 ^ (n + 1)) : MvPolynomial (Fin 4) ℚ)
      = crossingPotential n 0 2 1 3) :
    Nonempty (saddleSource n
      ≅ ((arcFactorizationB n (0 : Fin 4) 3).tensor (arcFactorizationB n 2 1)).ofEq h) :=
  nonempty_resolutionZero_iso_tensor n 0 2 1 3 h

/-! ### The polynomials `e` -/

/-- Value. For `n = 0`, outside the source, the polynomial `e` is zero. -/
theorem saddlePoly_zero (x y z : MvPolynomial (Fin 4) ℚ) : saddlePoly 0 x y z = 0 := by
  simp [saddlePoly]

/-- Value. For `n = 1` the polynomial `e` is the constant `1 / 2`. -/
theorem saddlePoly_one (x y z : MvPolynomial (Fin 4) ℚ) : saddlePoly 1 x y z = C (1 / 2) := by
  simp [saddlePoly]

/-- Value. For `n = 2` the polynomial `e` is `(x + y + z) / 2`. -/
theorem saddlePoly_two (x y z : MvPolynomial (Fin 4) ℚ) :
    saddlePoly 2 x y z = C (1 / 2) * (x + y + z) := by
  simp [saddlePoly, Finset.sum_range_succ]
  ring

/-- Value. For `n = 3` the polynomial `e` is half the sum of the six monomials of degree two. -/
theorem saddlePoly_three (x y z : MvPolynomial (Fin 4) ℚ) :
    saddlePoly 3 x y z = C (1 / 2) * (x ^ 2 + y ^ 2 + z ^ 2 + x * y + x * z + y * z) := by
  simp [saddlePoly, Finset.sum_range_succ]
  ring

/-- Value. There are `n (n + 1) / 2` monomials of degree `n - 1` in three variables, so at
`x = y = z = 1` the polynomial `e` is `n (n + 1) / 4`. -/
theorem saddlePoly_one_one_one (n : ℕ) : saddlePoly n 1 1 1 = C ((n : ℚ) * (n + 1) / 4) := by
  have h : ∀ m : ℕ, (∑ a ∈ Finset.range m, ((a : ℚ) + 1)) = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have h' : (∑ a ∈ Finset.range n, ((n - a : ℕ) : ℚ)) = n * (n + 1) / 2 := by
    rw [← h n, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    rw [show n - (n - 1 - a) = a + 1 by omega]
    push_cast
    ring
  have e : (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (n - a),
      (1 : MvPolynomial (Fin 4) ℚ) ^ a * 1 ^ b * 1 ^ (n - 1 - a - b))
        = C (∑ a ∈ Finset.range n, ((n - a : ℕ) : ℚ)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  unfold saddlePoly
  rw [e, h', ← C_mul]
  congr 1
  ring

/-- Property. The polynomial `e` is symmetric in its three arguments. -/
theorem saddlePoly_symm (n : ℕ) (x y z : MvPolynomial (Fin 4) ℚ) :
    saddlePoly n x y z = saddlePoly n y x z ∧ saddlePoly n x y z = saddlePoly n x z y :=
  ⟨congrArg (C (1 / 2) * ·) (tripleGeomSum_swap_left n x y z),
    congrArg (C (1 / 2) * ·) (tripleGeomSum_swap_right n x y z)⟩

/-- Property. The divisibility identity behind the saddle homomorphism:
`2 (x - z) e(x, y, z) = π(x, y) - π(y, z)`, where `π(x, y) = ∑ₖ xᵏ yⁿ⁻ᵏ`. -/
theorem two_mul_sub_mul_saddlePoly (n : ℕ) (x y z : MvPolynomial (Fin 4) ℚ) :
    2 * ((x - z) * saddlePoly n x y z)
      = (∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k))
        - ∑ k ∈ Finset.range (n + 1), y ^ k * z ^ (n - k) := by
  have h₁ := sub_mul_tripleGeomSum_left n x y z
  have h₂ := sub_mul_tripleGeomSum_right n x y z
  have h₃ := arcPoly_comm n x z
  have h₄ := arcPoly_comm n y z
  have h₅ : (2 : MvPolynomial (Fin 4) ℚ) * C (1 / 2) = 1 := two_mul_C_half
  show 2 * ((x - z) * (C (1 / 2) * tripleGeomSum n x y z)) = arcPoly n x y - arcPoly n y z
  linear_combination h₁ + h₂ + (x - z) * tripleGeomSum n x y z * h₅

/-- Property. The divisibility identity determines `e` at three variables, the first and the
last distinct, with its factor `1 / 2`. -/
theorem eq_saddlePoly_of_two_mul_sub_mul (n : ℕ) (i j k : Fin 4) (hik : i ≠ k)
    (p : MvPolynomial (Fin 4) ℚ)
    (hp : 2 * ((X i - X k) * p)
      = (∑ l ∈ Finset.range (n + 1), (X i : MvPolynomial (Fin 4) ℚ) ^ l * X j ^ (n - l))
        - ∑ l ∈ Finset.range (n + 1), X j ^ l * X k ^ (n - l)) :
    p = saddlePoly n (X i) (X j) (X k) := by
  have h := two_mul_sub_mul_saddlePoly n (X i) (X j) (X k)
  rw [← hp] at h
  have h2 : (2 : MvPolynomial (Fin 4) ℚ) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h0
    rw [map_ofNat, map_zero] at this
    norm_num at this
  have hX : (X i - X k : MvPolynomial (Fin 4) ℚ) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (fun l => if l = i then (1 : ℚ) else 0)) h0
    simp [hik.symm] at this
  exact (mul_left_cancel₀ hX (mul_left_cancel₀ h2 h)).symm

/-! ### The saddle homomorphism -/

/-- Value. The saddle homomorphism is given by the matrix
`η₀ = (e₁₂₃ + e₁₂₄ + (x₄ - x₃) r, 1; -e₁₃₄ - e₂₃₄ + (x₁ - x₂) r, 1)` from the even part of
`C(N₀)`, with basis `∅, a₁a₂`, to the even part of the target, with basis `b₁, b₂`, and by the
matrix `η₁ = (-1, 1; -e₁₂₃ - e₂₃₄ + (x₁ - x₄) r, -e₁₃₄ - e₁₂₄ + (x₃ - x₂) r)` from the odd part,
with basis `a₁, a₂`, to the odd part of the target, with basis `∅, b₁b₂`, where
`e_{ijk} = ½ ∑_{a + b + c = n - 1} xᵢᵃ xⱼᵇ xₖᶜ`. -/
theorem saddleMap_val (n : ℕ) (r : MvPolynomial (Fin 4) ℚ) (hr : HasDegree r (2 * (n : ℤ) - 4)) :
    let e : Fin 4 → Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℚ := fun i j k =>
      C (1 / 2) * ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (n - a),
        X i ^ a * X j ^ b * X k ^ (n - 1 - a - b)
    (saddleMap n r hr).1 = Matrix.toLin' (Matrix.fromBlocks 0
      !![-1, 1; -e 0 1 2 - e 1 2 3 + (X 0 - X 3) * r, -e 0 2 3 - e 0 1 3 + (X 2 - X 1) * r]
      !![e 0 1 2 + e 0 1 3 + (X 3 - X 2) * r, 1; -e 0 2 3 - e 1 2 3 + (X 0 - X 1) * r, 1] 0) :=
  rfl

/-- Property. For `n < 2` the only polynomial `r` allowed in the saddle homomorphism is `0`. -/
theorem eq_zero_of_hasDegree_of_lt_two {n : ℕ} (hn : n < 2) {r : MvPolynomial (Fin 4) ℚ}
    (hr : HasDegree r (2 * (n : ℤ) - 4)) : r = 0 :=
  eq_zero_of_hasDegree_of_lt_zero (by omega) hr

/-- Value. For `n = 1` the saddle homomorphism has the matrices `η₀ = (1, 1; -1, 1)` and
`η₁ = (-1, 1; -1, -1)`. -/
theorem saddleMap_one (r : MvPolynomial (Fin 4) ℚ) (hr : HasDegree r (2 * ((1 : ℕ) : ℤ) - 4)) :
    (saddleMap 1 r hr).1
      = Matrix.toLin' (Matrix.fromBlocks 0 !![-1, 1; -1, -1] !![1, 1; -1, 1] 0) := by
  have h0 : r = 0 := eq_zero_of_hasDegree_of_lt_two (by norm_num) hr
  subst h0
  have h : (C 2⁻¹ : MvPolynomial (Fin 4) ℚ) + C 2⁻¹ = 1 := by
    rw [← C_add]
    norm_num
  show Matrix.toLin' (Matrix.fromBlocks 0 (saddleMatrices 1 0).2 (saddleMatrices 1 0).1 0) = _
  congr 2
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [saddleMatrices, saddlePoly_one]
    · linear_combination (-1 : MvPolynomial (Fin 4) ℚ) * h
    · linear_combination (-1 : MvPolynomial (Fin 4) ℚ) * h
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [saddleMatrices, saddlePoly_one]
    · linear_combination h
    · linear_combination (-1 : MvPolynomial (Fin 4) ℚ) * h

/-- Value. For `n = 2` and a constant `r = c` the saddle homomorphism has the matrices
`η₀ = (x₁ + x₂ + (x₃ + x₄) / 2 + c (x₄ - x₃), 1; -(x₁ + x₂) / 2 - x₃ - x₄ + c (x₁ - x₂), 1)` and
`η₁ = (-1, 1; -(x₁ + x₄) / 2 - x₂ - x₃ + c (x₁ - x₄), -x₁ - x₄ - (x₂ + x₃) / 2 + c (x₃ - x₂))`. -/
theorem saddleMap_two (c : ℚ) (hr : HasDegree (C c : MvPolynomial (Fin 4) ℚ) (2 * ((2 : ℕ) : ℤ) - 4)) :
    (saddleMap 2 (C c) hr).1 = Matrix.toLin' (Matrix.fromBlocks 0
      !![-1, 1;
        -(C (1 / 2) * (X 0 + X 3)) - X 1 - X 2 + C c * (X 0 - X 3),
        -X 0 - X 3 - C (1 / 2) * (X 1 + X 2) + C c * (X 2 - X 1)]
      !![X 0 + X 1 + C (1 / 2) * (X 2 + X 3) + C c * (X 3 - X 2), 1;
        -(C (1 / 2) * (X 0 + X 1)) - X 2 - X 3 + C c * (X 0 - X 1), 1] 0) := by
  have h : (C 2⁻¹ : MvPolynomial (Fin 4) ℚ) + C 2⁻¹ = 1 := by
    rw [← C_add]
    norm_num
  show Matrix.toLin' (Matrix.fromBlocks 0 (saddleMatrices 2 (C c)).2 (saddleMatrices 2 (C c)).1 0)
    = _
  congr 2
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [saddleMatrices, saddlePoly_two]
    · linear_combination (-X 1 - X 2 : MvPolynomial (Fin 4) ℚ) * h
    · linear_combination (-X 0 - X 3 : MvPolynomial (Fin 4) ℚ) * h
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [saddleMatrices, saddlePoly_two]
    · linear_combination (X 0 + X 1 : MvPolynomial (Fin 4) ℚ) * h
    · linear_combination (-X 2 - X 3 : MvPolynomial (Fin 4) ℚ) * h

/-- Value. For `n = 0`, outside the source, the saddle homomorphism has the matrices
`η₀ = (0, 1; 0, 1)` and `η₁ = (-1, 1; 0, 0)`. -/
theorem saddleMap_zero (r : MvPolynomial (Fin 4) ℚ) (hr : HasDegree r (2 * ((0 : ℕ) : ℤ) - 4)) :
    (saddleMap 0 r hr).1
      = Matrix.toLin' (Matrix.fromBlocks 0 !![-1, 1; 0, 0] !![0, 1; 0, 1] 0) := by
  have h0 : r = 0 := eq_zero_of_hasDegree_of_lt_two (by norm_num) hr
  subst h0
  show Matrix.toLin' (Matrix.fromBlocks 0 (saddleMatrices 0 0).2 (saddleMatrices 0 0).1 0) = _
  congr 2
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [saddleMatrices, saddlePoly_zero]
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [saddleMatrices, saddlePoly_zero]

/-- Property. As a map from `C(N₀)` to `C(N₁)`, without the shifts, the saddle homomorphism
reverses parity and has degree `n - 1`. -/
theorem saddleMap_isGradedMap (n : ℕ) (r : MvPolynomial (Fin 4) ℚ)
    (hr : HasDegree r (2 * (n : ℤ) - 4)) :
    IsGradedMap (saddleSource n).basis (saddleSource n).parity (saddleSource n).deg
      (saddleTargetArcs n).basis (saddleTargetArcs n).parity (saddleTargetArcs n).deg
      (saddleMap n r hr).1 1 (n - 1) := by
  intro g h
  obtain ⟨h₁, h₂⟩ := (saddleMap n r hr).2.1 g h
  refine ⟨fun hne => h₁ fun e => hne ?_, h₂.congr ?_⟩
  · have e' : (saddleTargetArcs n).parity h + 1 = (saddleSource n).parity g + 0 := e
    have e'' := congrArg (· + (1 : ZMod 2)) e'
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [add_assoc, h2, add_zero] at e''
    exact e''
  · show (saddleSource n).deg g + 0 - ((saddleTargetArcs n).deg h + (1 - n))
      = (saddleSource n).deg g + (n - 1) - (saddleTargetArcs n).deg h
    ring

/-- A difference of the linear maps of two matrices is `h d + d' h`, with `d'` the negative of
the linear map of a matrix, as soon as this holds for the matrices. -/
theorem toLin'_sub_eq_homotopy {R : Type} [CommRing R] {G H : Type} [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] (F F' K : Matrix H G R) (D : Matrix G G R) (D' : Matrix H H R)
    (e : F - F' = K * D - D' * K) :
    Matrix.toLin' F - Matrix.toLin' F'
      = Matrix.toLin' K ∘ₗ Matrix.toLin' D + (-Matrix.toLin' D') ∘ₗ Matrix.toLin' K := by
  rw [LinearMap.neg_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_sub, ← map_neg,
    ← map_add, e, sub_eq_add_neg]

/-- Property. Up to homotopy the saddle homomorphism does not depend on the polynomial `r`. -/
theorem homotopic_saddleMap (n : ℕ) (r r' : MvPolynomial (Fin 4) ℚ)
    (hr : HasDegree r (2 * (n : ℤ) - 4)) (hr' : HasDegree r' (2 * (n : ℤ) - 4)) :
    GradedFactorization.Homotopic (saddleMap n r hr) (saddleMap n r' hr') := by
  refine ⟨Matrix.toLin' (Matrix.fromBlocks !![0, 0; r - r', 0] 0 0 0), ?_, ?_⟩
  · show IsGradedMap (Pi.basisFun (MvPolynomial (Fin 4) ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n])
      (Pi.basisFun (MvPolynomial (Fin 4) ℚ) (Fin 2 ⊕ Fin 2))
      (fun g => Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g + 1)
      (fun g => Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g + (1 - n)) _ 1 (-(n + 1))
    rw [isGradedMap_matrix_iff]
    rintro (g | g) (h | h)
    · refine ⟨fun hne => absurd (show (0 : ZMod 2) + 1 = 0 + 1 from rfl) hne, ?_⟩
      fin_cases g <;> fin_cases h
      · exact HasDegree.zero _
      · exact (hr.sub hr').congr (by simp; ring)
      · exact HasDegree.zero _
      · exact HasDegree.zero _
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
  · refine toLin'_sub_eq_homotopy _ _ _ _ _ ?_
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [saddleMatrices, resolutionZeroMatrices] <;> ring

/-- The linear map of a matrix whose entries have no constant term takes every vector to a
vector whose coordinates have no constant term. -/
theorem constantCoeff_toLin'_apply {G H : Type} [Fintype G] [DecidableEq G]
    (D : Matrix H G (MvPolynomial (Fin 4) ℚ)) (hD : ∀ i j, constantCoeff (D i j) = 0)
    (v : G → MvPolynomial (Fin 4) ℚ) (i : H) : constantCoeff (Matrix.toLin' D v i) = 0 := by
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_mul, hD, zero_mul]

/-- A linear map takes a vector whose coordinates have no constant term to a vector whose
coordinates have no constant term. -/
theorem constantCoeff_apply_eq_zero {G H : Type} [Fintype G] [DecidableEq G]
    (f : (G → MvPolynomial (Fin 4) ℚ) →ₗ[MvPolynomial (Fin 4) ℚ] (H → MvPolynomial (Fin 4) ℚ))
    (v : G → MvPolynomial (Fin 4) ℚ) (hv : ∀ j, constantCoeff (v j) = 0) (i : H) :
    constantCoeff (f v i) = 0 := by
  rw [LinearMap.pi_apply_eq_sum_univ f v, Finset.sum_apply, map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [Pi.smul_apply, smul_eq_mul, map_mul, hv, zero_mul]

/-- For `n ≥ 1` the entries of the matrices of the factorization of two arcs have no constant
term. -/
theorem constantCoeff_resolutionZeroMatrices (n : ℕ) (hn : 1 ≤ n) (i₁ i₂ i₃ i₄ : Fin 4)
    (i j : Fin 2 ⊕ Fin 2) :
    constantCoeff ((Matrix.fromBlocks 0
      (resolutionZeroMatrices n (X i₁ : MvPolynomial (Fin 4) ℚ) (X i₂) (X i₃) (X i₄)).2
      (resolutionZeroMatrices n (X i₁ : MvPolynomial (Fin 4) ℚ) (X i₂) (X i₃) (X i₄)).1 0 :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial (Fin 4) ℚ)) i j) = 0 := by
  have hπ : ∀ a b : Fin 4, constantCoeff (arcPoly n (X a : MvPolynomial (Fin 4) ℚ) (X b)) = 0 :=
    fun a b => constantCoeff_arcPoly n hn a b
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [resolutionZeroMatrices, hπ]

/-- If the linear map of a matrix `F` is `h d + d' h`, where `d` and `d'` are given, up to sign,
by matrices whose entries have no constant term, then the entries of `F` have no constant
term. -/
theorem constantCoeff_eq_zero_of_eq_homotopy {G H : Type} [Fintype G] [DecidableEq G] [Fintype H]
    [DecidableEq H] (F : Matrix H G (MvPolynomial (Fin 4) ℚ))
    (D : Matrix G G (MvPolynomial (Fin 4) ℚ)) (D' : Matrix H H (MvPolynomial (Fin 4) ℚ))
    (hD : ∀ i j, constantCoeff (D i j) = 0) (hD' : ∀ i j, constantCoeff (D' i j) = 0)
    (h : (G → MvPolynomial (Fin 4) ℚ) →ₗ[MvPolynomial (Fin 4) ℚ] (H → MvPolynomial (Fin 4) ℚ))
    (e : Matrix.toLin' F - 0 = h ∘ₗ Matrix.toLin' D + (-Matrix.toLin' D') ∘ₗ h) (i : H) (j : G) :
    constantCoeff (F i j) = 0 := by
  have e₁ := congrArg constantCoeff (congrFun (LinearMap.congr_fun e (Pi.single j 1)) i)
  rw [sub_zero, LinearMap.add_apply, Pi.add_apply, map_add, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.neg_apply, Pi.neg_apply, map_neg,
    constantCoeff_toLin'_apply _ hD', constantCoeff_apply_eq_zero h _
      (fun j => constantCoeff_toLin'_apply _ hD _ j), neg_zero, add_zero, Matrix.toLin'_apply,
    Matrix.mulVec_single_one] at e₁
  exact e₁

/-- Property. For `n ≥ 1` the saddle homomorphism is not homotopic to zero: the matrix of a map
`h d + d h` has entries without constant term, and `η₀` has the entry `1`. -/
theorem not_homotopic_saddleMap_zero (n : ℕ) (hn : 1 ≤ n) (r : MvPolynomial (Fin 4) ℚ)
    (hr : HasDegree r (2 * (n : ℤ) - 4)) :
    ¬ GradedFactorization.Homotopic (saddleMap n r hr) 0 := by
  rintro ⟨h, -, e⟩
  have key := constantCoeff_eq_zero_of_eq_homotopy _ _ _
    (constantCoeff_resolutionZeroMatrices n hn 0 2 1 3)
    (constantCoeff_resolutionZeroMatrices n hn 0 2 3 1) h e (Sum.inr 0) (Sum.inl 1)
  simp [saddleMatrices] at key

/-- Property. The rotation of the picture by a half turn, which transposes `x₁` with `x₃`, `x₂`
with `x₄`, `a₁` with `a₂` and `b₁` with `b₂`, where `a₂a₁ = -a₁a₂` and `b₂b₁ = -b₁b₂`, turns the
saddle homomorphism into its negative. -/
theorem saddleMap_rotate (n : ℕ) (r : MvPolynomial (Fin 4) ℚ)
    (hr : HasDegree r (2 * (n : ℤ) - 4)) :
    let σ : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 4) ℚ := rename ![2, 3, 0, 1]
    let U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial (Fin 4) ℚ) :=
      Matrix.fromBlocks !![1, 0; 0, -1] 0 0 !![0, 1; 1, 0]
    let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial (Fin 4) ℚ) :=
      LinearMap.toMatrix' (saddleMap n r hr).1
    (saddleMap n (rename ![2, 3, 0, 1] r) (hr.rename _)).1
      = Matrix.toLin' (-(U * M.map σ * U)) := by
  intro σ U M
  have hσ : ∀ x y z, σ (saddlePoly n x y z) = saddlePoly n (σ x) (σ y) (σ z) := by
    intro x y z
    simp [saddlePoly, σ, map_sum]
  have h₀ : σ (X 0) = X 2 := by simp [σ]
  have h₁ : σ (X 1) = X 3 := by simp [σ]
  have h₂ : σ (X 2) = X 0 := by simp [σ]
  have h₃ : σ (X 3) = X 1 := by simp [σ]
  have h₁₂₃ : σ (saddlePoly n (X 0) (X 1) (X 2)) = saddlePoly n (X 0) (X 2) (X 3) := by
    rw [hσ, h₀, h₁, h₂, (saddlePoly_symm n _ _ _).2, (saddlePoly_symm n _ _ _).1]
  have h₁₂₄ : σ (saddlePoly n (X 0) (X 1) (X 3)) = saddlePoly n (X 1) (X 2) (X 3) := by
    rw [hσ, h₀, h₁, h₃, (saddlePoly_symm n _ _ _).2, (saddlePoly_symm n _ _ _).1]
  have h₁₃₄ : σ (saddlePoly n (X 0) (X 2) (X 3)) = saddlePoly n (X 0) (X 1) (X 2) := by
    rw [hσ, h₀, h₂, h₃, (saddlePoly_symm n _ _ _).1, (saddlePoly_symm n _ _ _).2]
  have h₂₃₄ : σ (saddlePoly n (X 1) (X 2) (X 3)) = saddlePoly n (X 0) (X 1) (X 3) := by
    rw [hσ, h₁, h₂, h₃, (saddlePoly_symm n _ _ _).1, (saddlePoly_symm n _ _ _).2]
  have hM : M = Matrix.fromBlocks 0 (saddleMatrices n r).2 (saddleMatrices n r).1 0 :=
    LinearMap.toMatrix'_toLin' _
  show Matrix.toLin' (Matrix.fromBlocks 0 (saddleMatrices n (σ r)).2 (saddleMatrices n (σ r)).1 0)
    = _
  congr 1
  rw [hM]
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [U, saddleMatrices, Matrix.mul_apply, Fintype.sum_sum_type, h₀, h₁, h₂, h₃, h₁₂₃,
      h₁₂₄, h₁₃₄, h₂₃₄] <;> ring

/-- If the linear map of a matrix `A` intertwines the linear map of `D` with the negative of
that of `D'`, then `A D = -(D' A)`. -/
theorem mul_eq_neg_mul_of_toLin'_comp {R : Type} [CommRing R] {G H : Type} [Fintype G]
    [DecidableEq G] [Fintype H] [DecidableEq H] (A : Matrix H G R) (D : Matrix G G R)
    (D' : Matrix H H R)
    (h : Matrix.toLin' A ∘ₗ Matrix.toLin' D = (-Matrix.toLin' D') ∘ₗ Matrix.toLin' A) :
    A * D = -(D' * A) := by
  rw [LinearMap.neg_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_neg] at h
  exact Matrix.toLin'.injective h

/-- Non-example. The matrices of the printed formula, as we read and formalise it, with `e_{ijk}` the sum of the
monomials and not its half, do not commute in Lean with the differentials: for `n = 1`, where they are `(2, 1; -2, 1)`
and `(-1, 1; -2, -2)`, no homomorphism from `C(N₀)` to `C(N₁)⟨1⟩{1 - n}` is given by them. -/
theorem not_exists_hom_printed_matrices :
    ¬ ∃ f : saddleSource 1 ⟶ saddleTarget 1,
      f.1 = Matrix.toLin' (Matrix.fromBlocks 0 !![-1, 1; -2, -2] !![2, 1; -2, 1] 0) := by
  rintro ⟨f, hf⟩
  have h := f.2.2
  rw [hf] at h
  have key := congrFun (congrFun (mul_eq_neg_mul_of_toLin'_comp _ _ _ h) (Sum.inl 0)) (Sum.inl 0)
  simp [Matrix.mul_apply, Fintype.sum_sum_type, resolutionZeroMatrices, arcPoly,
    Finset.sum_range_succ] at key
  have key' := congrArg (MvPolynomial.eval ![(1 : ℚ), 0, 0, 0]) key
  simp at key'

end KhovanovRozansky
