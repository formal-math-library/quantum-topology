import Canon.KhovanovRozansky.Upsilon
import Canon.Lemmas.KhovanovRozansky.NullHomotopy
import Canon.Lemmas.MatrixFactorization.Computations
import Canon.MatrixFactorization.Tensor.Sanity
import Canon.Algebra.Homology.MatrixFactorization.Basic.Widening.Agreement
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Tests for the Koszul factorization `Υ`

The polynomial `h` is computed for small exponents and characterised by its values at the
elementary symmetric polynomials. The polynomials `αᵢ` and `vᵢ` are written out, the `vᵢ` are
characterised by their defining equations and computed for `n = 1, 2, 3`, and both families are
invariant under the exchange of `x₁` with `x₃` and of `x₄` with `x₆`. For `Υ` the parities and
degrees of the eight basis elements and the differential on each of them are given; the
multiplications by the `αᵢ` and the `vᵢ` are homotopic to zero, so `Υ` is contractible for
`n = 1` and `n = 2`, while for `n ≥ 3` its cohomology has dimension `8`. The last section compares
`Υ` with the earlier matrix model `KhovanovRozansky.upsilonFactorization`.
-/

namespace KhovanovRozansky

open CategoryTheory MatrixFactorization MvPolynomial TensorProduct

/-! ### The polynomial `h` -/

/-- Property. At the elementary symmetric polynomials of three elements `x`, `y`, `z` of a
commutative ring, the polynomial `h` of exponent `k` is the power sum `xᵏ + yᵏ + zᵏ`. -/
theorem upsilon.powerSum_at_esymm {A : Type*} [CommRing A] (k : ℕ) (x y z : A) :
    upsilon.powerSum k (x + y + z) (x * y + x * z + y * z) (x * y * z) = x ^ k + y ^ k + z ^ k :=
  upsilon.powerSum_esymm k x y z

/-- Value. The polynomial `h` of the exponents `1`, `2`, `3`, `4`:
`s₁`, `s₁² - 2 s₂`, `s₁³ - 3 s₁ s₂ + 3 s₃` and `s₁⁴ - 4 s₁² s₂ + 2 s₂² + 4 s₁ s₃`. -/
theorem upsilon.powerSum_small {A : Type*} [CommRing A] (s₁ s₂ s₃ : A) :
    upsilon.powerSum 1 s₁ s₂ s₃ = s₁ ∧ upsilon.powerSum 2 s₁ s₂ s₃ = s₁ ^ 2 - 2 * s₂
      ∧ upsilon.powerSum 3 s₁ s₂ s₃ = s₁ ^ 3 - 3 * s₁ * s₂ + 3 * s₃
      ∧ upsilon.powerSum 4 s₁ s₂ s₃ = s₁ ^ 4 - 4 * s₁ ^ 2 * s₂ + 2 * s₂ ^ 2 + 4 * s₁ * s₃ := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [upsilon.powerSum]
    ring
  · simp only [upsilon.powerSum]
    ring

/-- Property. The three elementary symmetric polynomials of the variables `x₁, x₂, x₃` are
Mathlib's `MvPolynomial.esymm` of the degrees `1`, `2`, `3`. -/
theorem upsilon.esymm_eq (i : Fin 3) :
    upsilon.esymm (X 0 : MvPolynomial (Fin 3) ℚ) (X 1) (X 2) i
      = MvPolynomial.esymm (Fin 3) ℚ ((i : ℕ) + 1) := by
  fin_cases i
  · show _ = MvPolynomial.esymm (Fin 3) ℚ 1
    rw [MvPolynomial.esymm_one, Fin.sum_univ_three]
    rfl
  · show _ = MvPolynomial.esymm (Fin 3) ℚ 2
    have e : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))
        = {{0, 1}, {0, 2}, {1, 2}} := by decide
    rw [MvPolynomial.esymm, e, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_singleton]
    simp [upsilon.esymm, add_assoc]
  · show _ = MvPolynomial.esymm (Fin 3) ℚ 3
    have e : Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)) = {{0, 1, 2}} := by decide
    rw [MvPolynomial.esymm, e, Finset.sum_singleton, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp [upsilon.esymm, mul_assoc]

/-- Property. The polynomial `h` is the only polynomial in three variables whose value at the
elementary symmetric polynomials of `x₁, x₂, x₃` is the power sum: a polynomial `p` with
`p(x₁ + x₂ + x₃, x₁ x₂ + x₁ x₃ + x₂ x₃, x₁ x₂ x₃) = x₁ᵏ + x₂ᵏ + x₃ᵏ` is `h`. -/
theorem upsilon.powerSum_unique (k : ℕ) (p : MvPolynomial (Fin 3) ℚ)
    (hp : aeval (upsilon.esymm (X 0 : MvPolynomial (Fin 3) ℚ) (X 1) (X 2)) p
      = X 0 ^ k + X 1 ^ k + X 2 ^ k) :
    p = upsilon.powerSum k (X 0) (X 1) (X 2) := by
  have key : ∀ q : MvPolynomial (Fin 3) ℚ,
      ((esymmAlgHom (Fin 3) ℚ 3 q : symmetricSubalgebra (Fin 3) ℚ) : MvPolynomial (Fin 3) ℚ)
        = aeval (upsilon.esymm (X 0 : MvPolynomial (Fin 3) ℚ) (X 1) (X 2)) q := by
    intro q
    rw [esymmAlgHom_apply]
    congr 2
    funext i
    exact (upsilon.esymm_eq i).symm
  apply esymmAlgHom_fin_injective ℚ (le_refl 3)
  apply Subtype.ext
  rw [key, key, hp]
  have h := upsilon.map_powerSum
    (aeval (upsilon.esymm (X 0 : MvPolynomial (Fin 3) ℚ) (X 1) (X 2))
      : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ).toRingHom k (X 0) (X 1) (X 2)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h
  rw [h]
  exact (upsilon.powerSum_esymm k _ _ _).symm

/-! ### The polynomials `αᵢ` and `vᵢ` -/

/-- Value. The polynomials `α₁ = x₁ + x₂ + x₃ - x₄ - x₅ - x₆`,
`α₂ = x₁ x₂ + x₁ x₃ + x₂ x₃ - x₄ x₅ - x₄ x₆ - x₅ x₆` and `α₃ = x₁ x₂ x₃ - x₄ x₅ x₆`. -/
theorem upsilon.alpha_eq :
    upsilon.alpha 0 = X 0 + X 1 + X 2 - X 3 - X 4 - X 5
      ∧ upsilon.alpha 1 = X 0 * X 1 + X 0 * X 2 + X 1 * X 2 - X 3 * X 4 - X 3 * X 5 - X 4 * X 5
      ∧ upsilon.alpha 2 = X 0 * X 1 * X 2 - X 3 * X 4 * X 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [upsilon.alpha, upsilon.esymm] <;> ring

/-- Property. The quotients `v₁, v₂, v₃` commute with ring homomorphisms. -/
theorem upsilon.map_quot {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (k : ℕ)
    (a b : Fin 3 → A) (i : Fin 3) :
    φ (upsilon.quot k a b i) = upsilon.quot k (fun j => φ (a j)) (fun j => φ (b j)) i := by
  have hX := upsilon.map_powerSum (Polynomial.mapRingHom φ) k Polynomial.X
    (Polynomial.C (a 1)) (Polynomial.C (a 2))
  have hY := upsilon.map_powerSum (Polynomial.mapRingHom φ) k (Polynomial.C (b 0)) Polynomial.X
    (Polynomial.C (a 2))
  have hZ := upsilon.map_powerSum (Polynomial.mapRingHom φ) k (Polynomial.C (b 0))
    (Polynomial.C (b 1)) Polynomial.X
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_C] at hX hY hZ
  fin_cases i
  · show φ (Polynomial.evalSubFactor _ _ _).val = (Polynomial.evalSubFactor _ _ _).val
    rw [map_evalSubFactor, hX]
  · show φ (Polynomial.evalSubFactor _ _ _).val = (Polynomial.evalSubFactor _ _ _).val
    rw [map_evalSubFactor, hY]
  · show φ (Polynomial.evalSubFactor _ _ _).val = (Polynomial.evalSubFactor _ _ _).val
    rw [map_evalSubFactor, hZ]

/-- Property. The defining equations of `v₁`, `v₂`, `v₃`, for the elementary symmetric
polynomials `s₁, s₂, s₃` of `x₁, x₂, x₃` and `s₄, s₅, s₆` of `x₄, x₅, x₆` and the polynomial `h`
of exponent `n + 1`: `v₁ (s₁ - s₄) = h(s₁, s₂, s₃) - h(s₄, s₂, s₃)`,
`v₂ (s₂ - s₅) = h(s₄, s₂, s₃) - h(s₄, s₅, s₃)` and
`v₃ (s₃ - s₆) = h(s₄, s₅, s₃) - h(s₄, s₅, s₆)`. -/
theorem upsilon.v_mul_sub (n : ℕ) (s : Fin 6 → MvPolynomial (Fin 6) ℚ)
    (hs : s = ![X 0 + X 1 + X 2, X 0 * X 1 + X 0 * X 2 + X 1 * X 2, X 0 * X 1 * X 2,
      X 3 + X 4 + X 5, X 3 * X 4 + X 3 * X 5 + X 4 * X 5, X 3 * X 4 * X 5]) :
    upsilon.v n 0 * (s 0 - s 3)
        = upsilon.powerSum (n + 1) (s 0) (s 1) (s 2) - upsilon.powerSum (n + 1) (s 3) (s 1) (s 2)
      ∧ upsilon.v n 1 * (s 1 - s 4)
        = upsilon.powerSum (n + 1) (s 3) (s 1) (s 2) - upsilon.powerSum (n + 1) (s 3) (s 4) (s 2)
      ∧ upsilon.v n 2 * (s 2 - s 5)
        = upsilon.powerSum (n + 1) (s 3) (s 4) (s 2)
          - upsilon.powerSum (n + 1) (s 3) (s 4) (s 5) := by
  have h0 : upsilon.v n 0 * _ = _ := upsilon.quot_zero_mul (n + 1) _ _
  have h1 : upsilon.v n 1 * _ = _ := upsilon.quot_one_mul (n + 1) _ _
  have h2 : upsilon.v n 2 * _ = _ := upsilon.quot_two_mul (n + 1) _ _
  subst hs
  simp only [upsilon.esymm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h0 h1 h2 ⊢
  exact ⟨h0, h1, h2⟩

/-- Property. The polynomials `vᵢ` are determined by their defining equations: a polynomial `u`
with `u αᵢ = vᵢ αᵢ` is `vᵢ`. -/
theorem upsilon.v_unique (n : ℕ) (i : Fin 3) (u : MvPolynomial (Fin 6) ℚ)
    (hu : u * upsilon.alpha i = upsilon.v n i * upsilon.alpha i) : u = upsilon.v n i :=
  mul_right_cancel₀ (upsilon.alpha_ne_zero i) hu

/-- Property. The telescoping decomposition of the potential: `v₁ α₁ + v₂ α₂ + v₃ α₃` is
`x₁ⁿ⁺¹ + x₂ⁿ⁺¹ + x₃ⁿ⁺¹ - x₄ⁿ⁺¹ - x₅ⁿ⁺¹ - x₆ⁿ⁺¹`. -/
theorem upsilon.sum_v_mul_alpha (n : ℕ) :
    ∑ i, upsilon.v n i * upsilon.alpha i
      = X 0 ^ (n + 1) + X 1 ^ (n + 1) + X 2 ^ (n + 1) - X 3 ^ (n + 1) - X 4 ^ (n + 1)
        - X 5 ^ (n + 1) := by
  rw [Fin.sum_univ_three]
  exact upsilon.v_mul_alpha_sum n

/-- Value. For `n = 1`, where `h = s₁² - 2 s₂`: `v₁ = s₁ + s₄`, `v₂ = -2` and `v₃ = 0`. -/
theorem upsilon.v_one :
    upsilon.v 1 0 = X 0 + X 1 + X 2 + X 3 + X 4 + X 5 ∧ upsilon.v 1 1 = -2
      ∧ upsilon.v 1 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (upsilon.v_unique 1 0 _ ?_).symm
    rw [show upsilon.v 1 0 * upsilon.alpha 0 = _ from upsilon.quot_zero_mul 2 _ _]
    simp [upsilon.alpha, upsilon.esymm, upsilon.powerSum]
    ring
  · refine (upsilon.v_unique 1 1 _ ?_).symm
    rw [show upsilon.v 1 1 * upsilon.alpha 1 = _ from upsilon.quot_one_mul 2 _ _]
    simp [upsilon.alpha, upsilon.esymm, upsilon.powerSum]
    ring
  · refine (upsilon.v_unique 1 2 _ ?_).symm
    rw [show upsilon.v 1 2 * upsilon.alpha 2 = _ from upsilon.quot_two_mul 2 _ _]
    simp [upsilon.powerSum]

/-- Value. For `n = 2`, where `h = s₁³ - 3 s₁ s₂ + 3 s₃`: `v₁ = s₁² + s₁ s₄ + s₄² - 3 s₂`,
`v₂ = -3 s₄` and `v₃ = 3`, for the elementary symmetric polynomials `s₁, s₂, s₃` of `x₁, x₂, x₃`
and `s₄, s₅, s₆` of `x₄, x₅, x₆`. -/
theorem upsilon.v_two (s : Fin 6 → MvPolynomial (Fin 6) ℚ)
    (hs : s = ![X 0 + X 1 + X 2, X 0 * X 1 + X 0 * X 2 + X 1 * X 2, X 0 * X 1 * X 2,
      X 3 + X 4 + X 5, X 3 * X 4 + X 3 * X 5 + X 4 * X 5, X 3 * X 4 * X 5]) :
    upsilon.v 2 0 = s 0 ^ 2 + s 0 * s 3 + s 3 ^ 2 - 3 * s 1 ∧ upsilon.v 2 1 = -3 * s 3
      ∧ upsilon.v 2 2 = 3 := by
  subst hs
  refine ⟨?_, ?_, ?_⟩
  · refine (upsilon.v_unique 2 0 _ ?_).symm
    rw [show upsilon.v 2 0 * upsilon.alpha 0 = _ from upsilon.quot_zero_mul 3 _ _]
    simp [upsilon.alpha, upsilon.esymm, upsilon.powerSum]
    ring
  · refine (upsilon.v_unique 2 1 _ ?_).symm
    rw [show upsilon.v 2 1 * upsilon.alpha 1 = _ from upsilon.quot_one_mul 3 _ _]
    simp [upsilon.alpha, upsilon.esymm, upsilon.powerSum]
    ring
  · refine (upsilon.v_unique 2 2 _ ?_).symm
    rw [show upsilon.v 2 2 * upsilon.alpha 2 = _ from upsilon.quot_two_mul 3 _ _]
    simp [upsilon.alpha, upsilon.esymm, upsilon.powerSum]
    ring

/-- Value. For `n = 3`, where `h = s₁⁴ - 4 s₁² s₂ + 2 s₂² + 4 s₁ s₃`:
`v₁ = s₁³ + s₁² s₄ + s₁ s₄² + s₄³ - 4 (s₁ + s₄) s₂ + 4 s₃`, `v₂ = -4 s₄² + 2 (s₂ + s₅)` and
`v₃ = 4 s₄`, for the elementary symmetric polynomials `s₁, s₂, s₃` of `x₁, x₂, x₃` and
`s₄, s₅, s₆` of `x₄, x₅, x₆`. -/
theorem upsilon.v_three (s : Fin 6 → MvPolynomial (Fin 6) ℚ)
    (hs : s = ![X 0 + X 1 + X 2, X 0 * X 1 + X 0 * X 2 + X 1 * X 2, X 0 * X 1 * X 2,
      X 3 + X 4 + X 5, X 3 * X 4 + X 3 * X 5 + X 4 * X 5, X 3 * X 4 * X 5]) :
    upsilon.v 3 0
        = s 0 ^ 3 + s 0 ^ 2 * s 3 + s 0 * s 3 ^ 2 + s 3 ^ 3 - 4 * (s 0 + s 3) * s 1 + 4 * s 2
      ∧ upsilon.v 3 1 = -4 * s 3 ^ 2 + 2 * (s 1 + s 4) ∧ upsilon.v 3 2 = 4 * s 3 := by
  subst hs
  refine ⟨?_, ?_, ?_⟩
  · refine (upsilon.v_unique 3 0 _ ?_).symm
    rw [show upsilon.v 3 0 * upsilon.alpha 0 = _ from upsilon.quot_zero_mul 4 _ _]
    simp [upsilon.alpha, upsilon.esymm, upsilon.powerSum]
    ring
  · refine (upsilon.v_unique 3 1 _ ?_).symm
    rw [show upsilon.v 3 1 * upsilon.alpha 1 = _ from upsilon.quot_one_mul 4 _ _]
    simp [upsilon.alpha, upsilon.esymm, upsilon.powerSum]
    ring
  · refine (upsilon.v_unique 3 2 _ ?_).symm
    rw [show upsilon.v 3 2 * upsilon.alpha 2 = _ from upsilon.quot_two_mul 4 _ _]
    simp [upsilon.alpha, upsilon.esymm, upsilon.powerSum]
    ring

/-- Non-example. The order of the telescoping matters: for `n = 2` the polynomial `v₂` is not
the quotient `-3 s₁` of `h(s₁, s₂, s₆) - h(s₁, s₅, s₆)` by `α₂`, which the telescoping sum in
the opposite order would use. -/
theorem upsilon.v_two_one_ne :
    upsilon.v 2 1 * upsilon.alpha 1
      ≠ upsilon.powerSum 3 (X 0 + X 1 + X 2 : MvPolynomial (Fin 6) ℚ)
          (X 0 * X 1 + X 0 * X 2 + X 1 * X 2) (X 3 * X 4 * X 5)
        - upsilon.powerSum 3 (X 0 + X 1 + X 2) (X 3 * X 4 + X 3 * X 5 + X 4 * X 5)
          (X 3 * X 4 * X 5) := by
  intro h
  rw [(upsilon.v_two _ rfl).2.1, upsilon.alpha_eq.2.1] at h
  have h' := congrArg (MvPolynomial.eval ![1, 1, 0, 0, 0, 0]) h
  simp [upsilon.powerSum] at h'
  norm_num at h'

/-- Property. The polynomials `αᵢ` and `vᵢ` do not change when `x₁` is exchanged with `x₃` and
`x₄` with `x₆`. -/
theorem upsilon.rename_swap (n : ℕ) (i : Fin 3) :
    rename ![2, 1, 0, 5, 4, 3] (upsilon.alpha i) = upsilon.alpha i
      ∧ rename ![2, 1, 0, 5, 4, 3] (upsilon.v n i) = upsilon.v n i := by
  have ha : ∀ j : Fin 3, rename (![2, 1, 0, 5, 4, 3] : Fin 6 → Fin 6)
      (upsilon.esymm (X 0 : MvPolynomial (Fin 6) ℚ) (X 1) (X 2) j)
        = upsilon.esymm (X 0) (X 1) (X 2) j := by
    intro j
    fin_cases j <;> simp [upsilon.esymm] <;> ring
  have hb : ∀ j : Fin 3, rename (![2, 1, 0, 5, 4, 3] : Fin 6 → Fin 6)
      (upsilon.esymm (X 3 : MvPolynomial (Fin 6) ℚ) (X 4) (X 5) j)
        = upsilon.esymm (X 3) (X 4) (X 5) j := by
    intro j
    fin_cases j <;> simp [upsilon.esymm] <;> ring
  refine ⟨?_, ?_⟩
  · rw [upsilon.alpha, map_sub, ha, hb]
  · have h := upsilon.map_quot
      (rename (![2, 1, 0, 5, 4, 3] : Fin 6 → Fin 6)
        : MvPolynomial (Fin 6) ℚ →ₐ[ℚ] MvPolynomial (Fin 6) ℚ).toRingHom (n + 1)
      (upsilon.esymm (X 0) (X 1) (X 2)) (upsilon.esymm (X 3) (X 4) (X 5)) i
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ha, hb] at h
    exact h

/-! ### The factorization `Υ`

A basis element of `Υ` is a triple `((a, b), c)` of elements of `Fin 2`, one for each of the
factors `K₁`, `K₂`, `K₃`: `0` for the outer copies of `R'` and `1` for the middle copy. -/

/-- Value. The basis element `((a, b), c)` of `Υ` has the parity `a + b + c` and the degree
`a (1 - n) + b (3 - n) + c (5 - n) - 3`: the middle copies of `R'` in `K₁`, `K₂`, `K₃` are
`R'{1 - n}`, `R'{3 - n}`, `R'{5 - n}`, and all degrees are lowered by `3`. -/
theorem upsilon_parity_deg (n : ℕ) (a b c : Fin 2) :
    (upsilon n).parity (((a, b), c) : (Fin 2 × Fin 2) × Fin 2)
        = ((a : ℕ) : ZMod 2) + ((b : ℕ) : ZMod 2) + ((c : ℕ) : ZMod 2)
      ∧ (upsilon n).deg (((a, b), c) : (Fin 2 × Fin 2) × Fin 2)
        = ((a : ℕ) : ℤ) * (1 - n) + ((b : ℕ) : ℤ) * (3 - n) + ((c : ℕ) : ℤ) * (5 - n) - 3 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [upsilon, upsilon.factor, koszul, MatrixFactorization.GradedFactorization.tensor,
      MatrixFactorization.GradedFactorization.gradingShift,
      MatrixFactorization.GradedFactorization.ofEq] <;> ring

/-- Value. `Υ` has eight basis elements, four of each parity. -/
theorem upsilon_card (n : ℕ) :
    Nat.card (upsilon n).Gen = 8 ∧ Nat.card {g // (upsilon n).parity g = 0} = 4
      ∧ Nat.card {g // (upsilon n).parity g = 1} = 4 := by
  have hp : ∀ g : (Fin 2 × Fin 2) × Fin 2, (upsilon n).parity g
      = ((g.1.1 : ℕ) : ZMod 2) + ((g.1.2 : ℕ) : ZMod 2) + ((g.2 : ℕ) : ZMod 2) :=
    fun g => (upsilon_parity_deg n g.1.1 g.1.2 g.2).1
  refine ⟨?_, ?_, ?_⟩
  · show Nat.card ((Fin 2 × Fin 2) × Fin 2) = 8
    simp
  · show Nat.card {g : (Fin 2 × Fin 2) × Fin 2 // (upsilon n).parity g = 0} = 4
    simp only [hp]
    rw [Nat.card_eq_fintype_card]
    decide
  · show Nat.card {g : (Fin 2 × Fin 2) × Fin 2 // (upsilon n).parity g = 1} = 4
    simp only [hp]
    rw [Nat.card_eq_fintype_card]
    decide

/-- Property. The differential of a tensor product `(M ⊗ N) ⊗ P` on a pure tensor of basis
elements, when each of the three differentials takes its basis element to a multiple of a basis
element: the term of `N` carries the sign of the parity of the basis element of `M`, and the term
of `P` that of the parities of the basis elements of `M` and `N`. -/
theorem tensor_tensor_d_basis {ι : Type} {m : ℕ} {w₁ w₂ w₃ : MvPolynomial ι ℚ}
    (M : GradedFactorization ι m w₁) (N : GradedFactorization ι m w₂)
    (P : GradedFactorization ι m w₃) (g g' : M.Gen) (h h' : N.Gen) (k k' : P.Gen)
    (x y z : MvPolynomial ι ℚ) (hM : M.d (M.basis g) = x • M.basis g')
    (hN : N.d (N.basis h) = y • N.basis h') (hP : P.d (P.basis k) = z • P.basis k') :
    ((M.tensor N).tensor P).d
        (((M.tensor N).tensor P).basis (((g, h), k) : (M.tensor N).Gen × P.Gen))
      = x • ((M.tensor N).tensor P).basis (((g', h), k) : (M.tensor N).Gen × P.Gen)
        + paritySign (M.parity g)
          • (y • ((M.tensor N).tensor P).basis (((g, h'), k) : (M.tensor N).Gen × P.Gen))
        + paritySign (M.parity g + N.parity h)
          • (z • ((M.tensor N).tensor P).basis (((g, h), k') : (M.tensor N).Gen × P.Gen)) := by
  have aux : ∀ (a a' : M.carrier) (b b' : N.carrier) (c c' : P.carrier) (s s' : ℤ),
      ((x • a') ⊗ₜ[MvPolynomial ι ℚ] b + s • (a ⊗ₜ[MvPolynomial ι ℚ] (y • b')))
            ⊗ₜ[MvPolynomial ι ℚ] c
          + s' • ((a ⊗ₜ[MvPolynomial ι ℚ] b) ⊗ₜ[MvPolynomial ι ℚ] (z • c'))
        = x • ((a' ⊗ₜ[MvPolynomial ι ℚ] b) ⊗ₜ[MvPolynomial ι ℚ] c)
          + s • (y • ((a ⊗ₜ[MvPolynomial ι ℚ] b') ⊗ₜ[MvPolynomial ι ℚ] c))
          + s' • (z • ((a ⊗ₜ[MvPolynomial ι ℚ] b) ⊗ₜ[MvPolynomial ι ℚ] c')) := by
    intro a a' b b' c c' s s'
    simp only [← Int.cast_smul_eq_zsmul (MvPolynomial ι ℚ), TensorProduct.add_tmul,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
  have h1 := GradedFactorization.tensor_d_basis (M.tensor N) P (g, h) k
  have h2 := GradedFactorization.tensor_d_basis M N g h
  have b1 := GradedFactorization.tensor_basis (M.tensor N) P (g', h) k
  have b2 := GradedFactorization.tensor_basis (M.tensor N) P (g, h') k
  have b3 := GradedFactorization.tensor_basis (M.tensor N) P (g, h) k'
  have c1 := GradedFactorization.tensor_basis M N g' h
  have c2 := GradedFactorization.tensor_basis M N g h'
  have c3 := GradedFactorization.tensor_basis M N g h
  refine h1.trans ?_
  rw [b1, b2, b3, h2, c1, c2, c3, hM, hN, hP]
  exact aux (M.basis g) (M.basis g') (N.basis h) (N.basis h') (P.basis k) (P.basis k')
    (paritySign (M.parity g)) (paritySign (M.parity g + N.parity h))

/-- Value. The differential of the factor `Kᵢ` takes the basis element of an outer copy of `R'`
to `vᵢ` times that of the middle copy, and the basis element of the middle copy to `αᵢ` times
that of an outer copy: the first map is the multiplication by `vᵢ`, the second that by `αᵢ`. -/
theorem upsilon.factor_d_basis (n : ℕ) (i : Fin 3) (a : Fin 2) :
    (upsilon.factor n i).d ((upsilon.factor n i).basis a)
      = (if a = 0 then upsilon.v n i else upsilon.alpha i)
        • (upsilon.factor n i).basis (1 - a) := by
  fin_cases a
  · exact koszul_d_basis_zero n _ _ _ _ _
  · exact koszul_d_basis_one n _ _ _ _ _

/-- Value. The middle copy of `R'` in the factor `Kᵢ` is `R'{2 i - 1 - n}`: its basis element has
the degree `1 - n`, `3 - n`, `5 - n` for `i = 1, 2, 3`, and is odd; the basis element of the
outer copies is even of degree `0`. -/
theorem upsilon.factor_parity_deg (n : ℕ) (i : Fin 3) :
    (upsilon.factor n i).parity (0 : Fin 2) = 0 ∧ (upsilon.factor n i).deg (0 : Fin 2) = 0
      ∧ (upsilon.factor n i).parity (1 : Fin 2) = 1
      ∧ (upsilon.factor n i).deg (1 : Fin 2) = 2 * ((i : ℕ) + 1) - 1 - n := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  show (if (1 : Fin 2) = 0 then (0 : ℤ) else n + 1 - (2 * (n : ℤ) - 2 * (i : ℤ))) = _
  rw [if_neg (by decide)]
  ring

/-- Example. The factorization `{x, y}` over `ℚ[x, y]` with `w = x y`,
`ℚ[x, y] --x--> ℚ[x, y] --y--> ℚ[x, y]`: its differential takes the basis element of the outer
copies to `x` times that of the middle copy, and the basis element of the middle copy to `y`
times that of the outer copies. Each factor `Kᵢ = {vᵢ, αᵢ}` of `Υ` is its image when `vᵢ` and
`αᵢ` are put for `x` and `y`: the substitution takes the coordinates of the differential of
`{x, y}` on a basis element to those of the differential of `Kᵢ`. -/
theorem upsilon.factor_eq_aeval_koszul_X (n : ℕ) (i : Fin 3) :
    (koszul 1 (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) 2 (HasDegree.X 0) (HasDegree.X 1)).d
          ((koszul 1 (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) 2 (HasDegree.X 0) (HasDegree.X 1)).basis
            (0 : Fin 2))
        = (X 0 : MvPolynomial (Fin 2) ℚ)
          • (koszul 1 (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) 2 (HasDegree.X 0) (HasDegree.X 1)).basis
            (1 : Fin 2)
      ∧ (koszul 1 (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) 2 (HasDegree.X 0) (HasDegree.X 1)).d
          ((koszul 1 (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) 2 (HasDegree.X 0) (HasDegree.X 1)).basis
            (1 : Fin 2))
        = (X 1 : MvPolynomial (Fin 2) ℚ)
          • (koszul 1 (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) 2 (HasDegree.X 0) (HasDegree.X 1)).basis
            (0 : Fin 2)
      ∧ ∀ a b : Fin 2,
        (upsilon.factor n i).basis.repr ((upsilon.factor n i).d ((upsilon.factor n i).basis a)) b
          = aeval ![upsilon.v n i, upsilon.alpha i]
            ((koszul 1 (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) 2 (HasDegree.X 0)
                (HasDegree.X 1)).basis.repr
              ((koszul 1 (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) 2 (HasDegree.X 0) (HasDegree.X 1)).d
                ((koszul 1 (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) 2 (HasDegree.X 0)
                  (HasDegree.X 1)).basis a)) b) := by
  refine ⟨koszul_d_basis_zero 1 _ _ _ _ _, koszul_d_basis_one 1 _ _ _ _ _, ?_⟩
  intro a b
  have h1 : (upsilon.factor n i).basis.repr
      ((upsilon.factor n i).d ((upsilon.factor n i).basis a)) b
        = !![0, upsilon.alpha i; upsilon.v n i, 0] b a := by
    show (Matrix.toLin' !![0, upsilon.alpha i; upsilon.v n i, 0]
      (Pi.basisFun (MvPolynomial (Fin 6) ℚ) (Fin 2) a)) b = _
    fin_cases a <;> fin_cases b <;> simp [Matrix.mulVec]
  have h2 : (koszul 1 (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) 2 (HasDegree.X 0)
        (HasDegree.X 1)).basis.repr
      ((koszul 1 (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) 2 (HasDegree.X 0) (HasDegree.X 1)).d
        ((koszul 1 (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) 2 (HasDegree.X 0)
          (HasDegree.X 1)).basis a)) b
        = !![0, (X 1 : MvPolynomial (Fin 2) ℚ); X 0, 0] b a := by
    show (Matrix.toLin' !![0, (X 1 : MvPolynomial (Fin 2) ℚ); X 0, 0]
      (Pi.basisFun (MvPolynomial (Fin 2) ℚ) (Fin 2) a)) b = _
    fin_cases a <;> fin_cases b <;> simp [Matrix.mulVec]
  rw [h1, h2]
  fin_cases a <;> fin_cases b <;> simp

/-- Value. The differential of `Υ` on the basis element `((a, b), c)`: the factor `Kᵢ` contributes
`vᵢ` times the basis element with the `i`-th entry changed from `0` to `1`, or `αᵢ` times the one
with the `i`-th entry changed from `1` to `0`, with the sign `(-1)ᵃ` for `K₂` and `(-1)ᵃ⁺ᵇ` for
`K₃`. -/
theorem upsilon_d_basis (n : ℕ) (a b c : Fin 2) :
    (upsilon n).d ((upsilon n).basis (((a, b), c) : (Fin 2 × Fin 2) × Fin 2))
      = (if a = 0 then upsilon.v n 0 else upsilon.alpha 0)
          • (upsilon n).basis (((1 - a, b), c) : (Fin 2 × Fin 2) × Fin 2)
        + (-1 : ℤ) ^ (a : ℕ)
          • ((if b = 0 then upsilon.v n 1 else upsilon.alpha 1)
            • (upsilon n).basis (((a, 1 - b), c) : (Fin 2 × Fin 2) × Fin 2))
        + (-1 : ℤ) ^ ((a : ℕ) + b)
          • ((if c = 0 then upsilon.v n 2 else upsilon.alpha 2)
            • (upsilon n).basis (((a, b), 1 - c) : (Fin 2 × Fin 2) × Fin 2)) := by
  have hs : ∀ p : Fin 2, paritySign (if p = 0 then 0 else 1) = (-1) ^ (p : ℕ) := by
    intro p
    fin_cases p <;> simp [paritySign]
  have hs' : ∀ p q : Fin 2, paritySign ((if p = 0 then 0 else 1) + (if q = 0 then 0 else 1))
      = (-1) ^ ((p : ℕ) + q) := by
    intro p q
    have e : (1 : ZMod 2) + 1 = 0 := by decide
    fin_cases p <;> fin_cases q <;> simp [paritySign, e]
  have key := tensor_tensor_d_basis (upsilon.factor n 0) (upsilon.factor n 1) (upsilon.factor n 2)
    a (1 - a) b (1 - b) c (1 - c) _ _ _ (upsilon.factor_d_basis n 0 a)
    (upsilon.factor_d_basis n 1 b) (upsilon.factor_d_basis n 2 c)
  rw [← hs a, ← hs' a b]
  exact key

/-- Example. The differential of `Υ` on the basis elements `((0, 0), 0)` and `((1, 1), 1)`:
the first goes to `v₁ e₁₀₀ + v₂ e₀₁₀ + v₃ e₀₀₁` and the second to
`α₁ e₀₁₁ - α₂ e₁₀₁ + α₃ e₁₁₀`. -/
theorem upsilon_d_basis_extreme (n : ℕ) :
    (upsilon n).d ((upsilon n).basis (((0, 0), 0) : (Fin 2 × Fin 2) × Fin 2))
        = upsilon.v n 0 • (upsilon n).basis (((1, 0), 0) : (Fin 2 × Fin 2) × Fin 2)
          + upsilon.v n 1 • (upsilon n).basis (((0, 1), 0) : (Fin 2 × Fin 2) × Fin 2)
          + upsilon.v n 2 • (upsilon n).basis (((0, 0), 1) : (Fin 2 × Fin 2) × Fin 2)
      ∧ (upsilon n).d ((upsilon n).basis (((1, 1), 1) : (Fin 2 × Fin 2) × Fin 2))
        = upsilon.alpha 0 • (upsilon n).basis (((0, 1), 1) : (Fin 2 × Fin 2) × Fin 2)
          - upsilon.alpha 1 • (upsilon n).basis (((1, 0), 1) : (Fin 2 × Fin 2) × Fin 2)
          + upsilon.alpha 2 • (upsilon n).basis (((1, 1), 0) : (Fin 2 × Fin 2) × Fin 2) := by
  refine ⟨?_, ?_⟩
  · rw [upsilon_d_basis n 0 0 0]
    simp
  · rw [upsilon_d_basis n 1 1 1]
    simp [sub_eq_add_neg]

/-! ### Homotopies and cohomology -/

/-- Property. On `Υ` the multiplications by the polynomials `αᵢ` and `vᵢ` are homotopic to
zero. -/
theorem upsilon_isNullHomotopic (n : ℕ) (i : Fin 3) :
    (upsilon n).IsNullHomotopic (upsilon.alpha i)
      ∧ (upsilon n).IsNullHomotopic (upsilon.v n i) := by
  have hK : ∀ j : Fin 3, (upsilon.factor n j).IsNullHomotopic (upsilon.alpha j)
      ∧ (upsilon.factor n j).IsNullHomotopic (upsilon.v n j) := fun j =>
    ⟨isNullHomotopic_koszul_right n _ _ _ _ _, isNullHomotopic_koszul_left n _ _ _ _ _⟩
  have lift : ∀ r, (((upsilon.factor n 0).tensor (upsilon.factor n 1)).tensor
      (upsilon.factor n 2)).IsNullHomotopic r → (upsilon n).IsNullHomotopic r :=
    fun r h => (h.gradingShift (-3)).ofEq _
  fin_cases i
  · exact ⟨lift _ (((hK 0).1.tensor_left _).tensor_left _),
      lift _ (((hK 0).2.tensor_left _).tensor_left _)⟩
  · exact ⟨lift _ ((GradedFactorization.IsNullHomotopic.tensor_right _ (hK 1).1).tensor_left _),
      lift _ ((GradedFactorization.IsNullHomotopic.tensor_right _ (hK 1).2).tensor_left _)⟩
  · exact ⟨lift _ (GradedFactorization.IsNullHomotopic.tensor_right _ (hK 2).1),
      lift _ (GradedFactorization.IsNullHomotopic.tensor_right _ (hK 2).2)⟩

/-- Example. For `n = 1`, where `v₂ = -2`, and for `n = 2`, where `v₃ = 3`, the identity of `Υ`
is homotopic to zero: in these two cases `Υ` is contractible. -/
theorem upsilon_isNullHomotopic_one :
    (upsilon 1).IsNullHomotopic 1 ∧ (upsilon 2).IsNullHomotopic 1 := by
  refine ⟨?_, ?_⟩
  · have h := ((upsilon_isNullHomotopic 1 1).2).mul_left (C (-1 / 2))
    rw [upsilon.v_one.2.1] at h
    have e : (C (-1 / 2) * -2 : MvPolynomial (Fin 6) ℚ) = C ((-1 / 2) * (-2)) := by
      rw [C_mul, map_neg C 2, map_ofNat]
    rw [e] at h
    norm_num at h
    exact h
  · have h := ((upsilon_isNullHomotopic 2 2).2).mul_left (C (1 / 3))
    rw [(upsilon.v_two _ rfl).2.2] at h
    have e : (C (1 / 3) * 3 : MvPolynomial (Fin 6) ℚ) = C ((1 / 3) * 3) := by
      rw [C_mul, map_ofNat]
    rw [e] at h
    norm_num at h
    exact h

/-- Property. For `n ≥ 3` no matrix entry of the differential of `Υ` has a constant term. -/
theorem upsilon_constantCoeff_d (n : ℕ) (hn : 3 ≤ n) (g h : (Fin 2 × Fin 2) × Fin 2) :
    constantCoeff ((upsilon n).basis.repr ((upsilon n).d ((upsilon n).basis g)) h) = 0 := by
  have hdeg : ∀ {p : MvPolynomial (Fin 6) ℚ} {k : ℤ}, HasDegree p k → k ≠ 0 →
      constantCoeff p = 0 := by
    intro p k hp hk
    by_contra h0
    have h' := hp (d := 0) (by simpa [constantCoeff_eq] using h0)
    simp at h'
    exact hk h'.symm
  have hv : ∀ i : Fin 3, constantCoeff (upsilon.v n i) = 0 := fun i =>
    hdeg (upsilon.hasDegree_v n i) (by
      have := i.2
      omega)
  have ha : ∀ i : Fin 3, constantCoeff (upsilon.alpha i) = 0 := by
    intro i
    fin_cases i <;> simp [upsilon.alpha, upsilon.esymm]
  have hc : ∀ (i : Fin 3) (a : Fin 2),
      constantCoeff (if a = 0 then upsilon.v n i else upsilon.alpha i) = 0 := by
    intro i a
    split_ifs
    · exact hv i
    · exact ha i
  have aux : ∀ {ι : Type} {m : ℕ} {w : MvPolynomial ι ℚ} (M : GradedFactorization ι m w)
      (x y z : MvPolynomial ι ℚ) (s s' : ℤ) (g₁ g₂ g₃ h : M.Gen), constantCoeff x = 0 →
      constantCoeff y = 0 → constantCoeff z = 0 →
      constantCoeff (M.basis.repr
        (x • M.basis g₁ + s • (y • M.basis g₂) + s' • (z • M.basis g₃)) h) = 0 := by
    intro ι m w M x y z s s' g₁ g₂ g₃ h hx hy hz
    simp only [map_add, map_smul, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      map_mul, hx, hy, hz, zero_mul, smul_zero, add_zero]
  obtain ⟨⟨a, b⟩, c⟩ := g
  rw [upsilon_d_basis n a b c]
  exact aux (upsilon n) _ _ _ _ _ _ _ _ h (hc 0 a) (hc 1 b) (hc 2 c)

/-- Value. For `n ≥ 3` the cohomology of `Υ` in parity `ε` and degree `j` has for dimension the
number of basis elements of that parity and degree. -/
theorem upsilon_finrank_cohomology (n : ℕ) (hn : 3 ≤ n) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((upsilon n).cohomology ε j)
      = Nat.card {g : (Fin 2 × Fin 2) × Fin 2 //
          (upsilon n).parity g = ε ∧ (upsilon n).deg g = j} := by
  have : Finite (upsilon n).Gen := inferInstanceAs (Finite ((Fin 2 × Fin 2) × Fin 2))
  exact GradedFactorization.finrank_cohomology_of_dBar_eq_zero (upsilon n)
    (GradedFactorization.dBar_eq_zero (upsilon n) (upsilon_constantCoeff_d n hn)) ε j

/-- Example. For `n = 3` the cohomology of `Υ` has dimension `8`: in each parity it has the
dimensions `1`, `2`, `1` in the degrees `-5`, `-3`, `-1`. -/
theorem upsilon_three_finrank_cohomology (ε : ZMod 2) :
    Module.finrank ℚ ((upsilon 3).cohomology ε (-5)) = 1
      ∧ Module.finrank ℚ ((upsilon 3).cohomology ε (-3)) = 2
      ∧ Module.finrank ℚ ((upsilon 3).cohomology ε (-1)) = 1 := by
  have hp : ∀ g : (Fin 2 × Fin 2) × Fin 2, (upsilon 3).parity g
      = ((g.1.1 : ℕ) : ZMod 2) + ((g.1.2 : ℕ) : ZMod 2) + ((g.2 : ℕ) : ZMod 2) :=
    fun g => (upsilon_parity_deg 3 g.1.1 g.1.2 g.2).1
  have hd : ∀ g : (Fin 2 × Fin 2) × Fin 2, (upsilon 3).deg g
      = ((g.1.1 : ℕ) : ℤ) * (1 - (3 : ℕ)) + ((g.1.2 : ℕ) : ℤ) * (3 - (3 : ℕ))
        + ((g.2 : ℕ) : ℤ) * (5 - (3 : ℕ)) - 3 :=
    fun g => (upsilon_parity_deg 3 g.1.1 g.1.2 g.2).2
  simp only [upsilon_finrank_cohomology 3 (le_refl 3), hp, hd, Nat.card_eq_fintype_card]
  fin_cases ε <;> decide

/-- Non-example. For `n ≥ 3` the identity of `Υ` is not homotopic to zero. -/
theorem upsilon_not_isNullHomotopic_one (n : ℕ) (hn : 3 ≤ n) :
    ¬ (upsilon n).IsNullHomotopic 1 := by
  have aux : ∀ {ι : Type} {m : ℕ} {w : MvPolynomial ι ℚ} (M : GradedFactorization ι m w)
      (g₀ : M.Gen), (∀ g h, constantCoeff (M.basis.repr (M.d (M.basis g)) h) = 0) →
      ¬ M.IsNullHomotopic 1 := by
    rintro ι m w M g₀ h0 ⟨H, hH⟩
    have e1 : M.d (H (M.basis g₀))
        = (M.basis.repr (H (M.basis g₀))).sum fun k r => r • M.d (M.basis k) := by
      conv_lhs => rw [← M.basis.linearCombination_repr (H (M.basis g₀))]
      rw [Finsupp.linearCombination_apply, map_finsuppSum]
      simp only [map_smul]
    have e2 : H (M.d (M.basis g₀))
        = (M.basis.repr (M.d (M.basis g₀))).sum fun k r => r • H (M.basis k) := by
      conv_lhs => rw [← M.basis.linearCombination_repr (M.d (M.basis g₀))]
      rw [Finsupp.linearCombination_apply, map_finsuppSum]
      simp only [map_smul]
    have h1 : constantCoeff (M.basis.repr (M.d (H (M.basis g₀)) + H (M.d (M.basis g₀))) g₀)
        = 0 := by
      rw [e1, e2, map_add, Finsupp.add_apply, map_add]
      simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
        smul_eq_mul, map_mul, h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [hH, one_smul, Module.Basis.repr_self, Finsupp.single_eq_same, map_one] at h1
    exact one_ne_zero h1
  exact aux (upsilon n) (((0, 0), 0) : (Fin 2 × Fin 2) × Fin 2) (upsilon_constantCoeff_d n hn)

/-! ### The earlier matrix model

The older part of the library has a model of `Υ` as a square matrix,
`KhovanovRozansky.upsilonFactorization`, built from `KhovanovRozansky.esymmDifference` and
`KhovanovRozansky.powerSumQuotient`. The two agree. -/

/-- Property. The elementary symmetric polynomials of a block of three of the six variables, in
the earlier model. -/
theorem upsilon.blockEsymm_eq (f : Fin 3 → Fin 6) (j : Fin 3) :
    blockEsymm ℚ f j = upsilon.esymm (X (f 0)) (X (f 1)) (X (f 2)) j := by
  rw [blockEsymm, ← upsilon.esymm_eq j]
  fin_cases j <;> simp [upsilon.esymm]

/-- Property. The earlier model's elementary symmetric polynomials of `x₁, x₂, x₃`. -/
theorem upsilon.blockEsymm_castAdd :
    blockEsymm ℚ (Fin.castAdd 3) = upsilon.esymm (X 0) (X 1) (X 2) := by
  funext j
  rw [upsilon.blockEsymm_eq]
  rfl

/-- Property. The earlier model's elementary symmetric polynomials of `x₄, x₅, x₆`. -/
theorem upsilon.blockEsymm_natAdd :
    blockEsymm ℚ (Fin.natAdd 3) = upsilon.esymm (X 3) (X 4) (X 5) := by
  funext j
  rw [upsilon.blockEsymm_eq]
  rfl

/-- Link. The polynomial `h` of exponent `n + 1`, in the variables `X 0`, `X 1`, `X 2`, is the
polynomial `MvPolynomial.powerSumInElementary` of the earlier model, defined through the
fundamental theorem of symmetric polynomials. -/
theorem upsilon.powerSumInElementary_eq (n : ℕ) :
    powerSumInElementary ℚ 3 n = upsilon.powerSum (n + 1) (X 0) (X 1) (X 2) := by
  refine upsilon.powerSum_unique (n + 1) _ ?_
  have e := aeval_esymm_powerSumInElementary_eq_psum ℚ 3 n
  rw [psum, Fin.sum_univ_three] at e
  rw [← e]
  congr 2
  funext j
  exact upsilon.esymm_eq j

/-- Link. The polynomials `αᵢ` are those of the earlier model. -/
theorem upsilon.alpha_eq_esymmDifference (i : Fin 3) : upsilon.alpha i = esymmDifference ℚ i := by
  rw [esymmDifference, upsilon.blockEsymm_castAdd, upsilon.blockEsymm_natAdd, upsilon.alpha]

/-- Link. The polynomials `vᵢ` are those of the earlier model. -/
theorem upsilon.v_eq_powerSumQuotient (n : ℕ) (i : Fin 3) :
    upsilon.v n i = powerSumQuotient ℚ n i := by
  have hev : ∀ c : Fin 3 → MvPolynomial (Fin 6) ℚ,
      aeval c (powerSumInElementary ℚ 3 n) = upsilon.powerSum (n + 1) (c 0) (c 1) (c 2) := by
    intro c
    rw [upsilon.powerSumInElementary_eq]
    have h := upsilon.map_powerSum
      (aeval c : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 6) ℚ).toRingHom (n + 1)
      (X 0) (X 1) (X 2)
    simpa using h
  have hpt : ∀ (j : Fin 4) (l : Fin 3), printedPoint ℚ j l
      = (if (l : ℕ) < j then upsilon.esymm (X 3) (X 4) (X 5) l
        else upsilon.esymm (X 0) (X 1) (X 2) l) := by
    intro j l
    rw [← telescopingPoint_blockEsymm, upsilon.blockEsymm_castAdd, upsilon.blockEsymm_natAdd]
    rfl
  have q0 : upsilon.v n 0 * upsilon.alpha 0 = _ := upsilon.quot_zero_mul (n + 1) _ _
  have q1 : upsilon.v n 1 * upsilon.alpha 1 = _ := upsilon.quot_one_mul (n + 1) _ _
  have q2 : upsilon.v n 2 * upsilon.alpha 2 = _ := upsilon.quot_two_mul (n + 1) _ _
  have h0 : powerSumQuotient ℚ n 0 * upsilon.alpha 0 = upsilon.v n 0 * upsilon.alpha 0 := by
    rw [upsilon.alpha_eq_esymmDifference, powerSumQuotient_mul_esymmDifference_eq, hev, hev,
      ← upsilon.alpha_eq_esymmDifference, q0]
    simp only [hpt]
    simp
  have h1 : powerSumQuotient ℚ n 1 * upsilon.alpha 1 = upsilon.v n 1 * upsilon.alpha 1 := by
    rw [upsilon.alpha_eq_esymmDifference, powerSumQuotient_mul_esymmDifference_eq, hev, hev,
      ← upsilon.alpha_eq_esymmDifference, q1]
    simp only [hpt]
    simp
  have h2 : powerSumQuotient ℚ n 2 * upsilon.alpha 2 = upsilon.v n 2 * upsilon.alpha 2 := by
    rw [upsilon.alpha_eq_esymmDifference, powerSumQuotient_mul_esymmDifference_eq, hev, hev,
      ← upsilon.alpha_eq_esymmDifference, q2]
    simp only [hpt]
    simp
  refine (upsilon.v_unique n i _ ?_).symm
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Link. The earlier matrix model `KhovanovRozansky.upsilonFactorization` of `Υ`, a square
matrix indexed by the basis elements `((((), a), b), c)`, has the parities, the degrees and the
matrix of the differential of `Υ`: its entry in the row of `((a', b'), c')` and the column of
`((a, b), c)` is the coefficient of the first basis element in the differential of the second. -/
theorem upsilon_eq_upsilonFactorization (n : ℕ) (a b c a' b' c' : Fin 2) :
    (upsilonFactorization ℚ n).parity (((((), a), b), c) : ((Unit × Fin 2) × Fin 2) × Fin 2)
        = (upsilon n).parity (((a, b), c) : (Fin 2 × Fin 2) × Fin 2)
      ∧ (upsilonFactorization ℚ n).deg (((((), a), b), c) : ((Unit × Fin 2) × Fin 2) × Fin 2)
        = (upsilon n).deg (((a, b), c) : (Fin 2 × Fin 2) × Fin 2)
      ∧ (upsilonFactorization ℚ n).d (((((), a'), b'), c') : ((Unit × Fin 2) × Fin 2) × Fin 2)
          (((((), a), b), c) : ((Unit × Fin 2) × Fin 2) × Fin 2)
        = (upsilon n).basis.repr
          ((upsilon n).d ((upsilon n).basis (((a, b), c) : (Fin 2 × Fin 2) × Fin 2)))
          (((a', b'), c') : (Fin 2 × Fin 2) × Fin 2) := by
  have e2 : (1 : ZMod 2) + 1 = 0 := by decide
  have aux : ∀ {ι : Type} {m : ℕ} {w : MvPolynomial ι ℚ} (M : GradedFactorization ι m w)
      [DecidableEq M.Gen] (x y z : MvPolynomial ι ℚ) (s s' : ℤ) (g₁ g₂ g₃ h : M.Gen),
      M.basis.repr (x • M.basis g₁ + s • (y • M.basis g₂) + s' • (z • M.basis g₃)) h
        = (if g₁ = h then x else 0) + s • (if g₂ = h then y else 0)
          + s' • (if g₃ = h then z else 0) := by
    intro ι m w M _ x y z s s' g₁ g₂ g₃ h
    simp only [map_add, map_smul, map_zsmul, Module.Basis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have old : (upsilonFactorization ℚ n).d
        (((((), a'), b'), c') : ((Unit × Fin 2) × Fin 2) × Fin 2)
        (((((), a), b), c) : ((Unit × Fin 2) × Fin 2) × Fin 2)
      = (if (((1 - a, b), c) : (Fin 2 × Fin 2) × Fin 2) = ((a', b'), c') then
          (if a = 0 then powerSumQuotient ℚ n 0 else esymmDifference ℚ 0) else 0)
        + (-1 : ℤ) ^ (a : ℕ) • (if (((a, 1 - b), c) : (Fin 2 × Fin 2) × Fin 2) = ((a', b'), c')
          then (if b = 0 then powerSumQuotient ℚ n 1 else esymmDifference ℚ 1) else 0)
        + (-1 : ℤ) ^ ((a : ℕ) + b) • (if (((a, b), 1 - c) : (Fin 2 × Fin 2) × Fin 2)
          = ((a', b'), c') then (if c = 0 then powerSumQuotient ℚ n 2 else esymmDifference ℚ 2)
          else 0) := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases a' <;> fin_cases b' <;>
      fin_cases c' <;>
      simp [upsilonFactorization, FreeFactorization.koszul, FreeFactorization.tensor,
        FreeFactorization.rankOne, FreeFactorization.regrade, FreeFactorization.congrPotential,
        FreeFactorization.sign, Fin.init, e2]
  refine ⟨?_, ?_, ?_⟩
  · rw [(upsilon_parity_deg n a b c).1]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [upsilonFactorization, FreeFactorization.koszul, FreeFactorization.tensor,
        FreeFactorization.rankOne, FreeFactorization.regrade, FreeFactorization.congrPotential]
  · rw [(upsilon_parity_deg n a b c).2]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [upsilonFactorization, FreeFactorization.koszul, FreeFactorization.tensor,
        FreeFactorization.rankOne, FreeFactorization.regrade, FreeFactorization.congrPotential,
        Fin.init] <;> ring
  · rw [old, upsilon_d_basis n a b c]
    have : DecidableEq (upsilon n).Gen := inferInstanceAs (DecidableEq ((Fin 2 × Fin 2) × Fin 2))
    refine Eq.trans ?_ (aux (upsilon n) _ _ _ _ _ _ _ _ _).symm
    simp only [upsilon.v_eq_powerSumQuotient, upsilon.alpha_eq_esymmDifference]
    congr

end KhovanovRozansky
