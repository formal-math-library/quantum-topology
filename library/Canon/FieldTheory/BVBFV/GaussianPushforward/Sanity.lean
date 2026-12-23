/-
Tests for the Gaussian fibre integral.
-/
import Canon.FieldTheory.BVBFV.GaussianPushforward
import Canon.FieldTheory.BVBFV.BVPushforward.Witnesses.LineFunction
import Canon.FieldTheory.BVBFV.OddSymplectic.Sanity
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.BVPushforward
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Pushforward
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Existence
import Canon.Lemmas.FieldTheory.BVBFV.PhaseGluing
import Canon.Lemmas.FurtherNotions.BVBFV.FibreStokes
import Canon.Lemmas.Inertia.Diagonal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Tests for the Gaussian fibre integral

* In one even coordinate the normalisation is the limit of the damped integrals
  `∫ exp ((i a / 2ħ - ε) x²)`; the signature gives the phase, the pair of odd coordinates gives
  `i/ħ` times the absolute value of the Pfaffian.
* For `∑ Λ i j · x i · y j` it is `(2πħ) ^ (½ dim even) (i/ħ) ^ (½ dim odd)` over `Ber Λ`, the
  quotient of the phases of a glued manifold and of its pieces; for one even pair this is `2πħ`.
* Wick's rule gives the second and fourth moments, the odd two-point value and, by a series, the
  average of `e ^ x`; the second moment is the limit of the damped integrals.
* In the pair of lines the line of degree zero is Lagrangian, the whole and the zero subspace
  are not.
* The orthogonal of a graded subspace is Mathlib's, degree by degree.
* The Lagrangians are the maximal isotropic subspaces, in an odd symplectic space those of half the
  dimension; conormal spaces are Lagrangian in the shifted cotangent space.
* The image of a map preserving the forms and its orthogonal are the two factors of the source's
  product; over a Lagrangian of the second the fibre integral of a half-density exists, is unique
  and is a half-density, and it commutes with the Laplacians.  It is `IsBVPushforward`.
* The fibre integral of `exp (i/ħ (a x²/2 + c x y))` over the line is the Gaussian factor times
  `exp (-i c² y² / 2aħ)`, twice that is not.
* The fibre integral of `exp (i a x² / 2ħ) ψ(x)` is the sum of the moments of the power series `ψ`
  and exists just when this converges.  That of `exp (i/ħ (a x²/2 + β x))`, with the critical point
  `-β / a`, is the Gaussian factor times `exp (-i β² / 2aħ)`.
* A quadratic form that is degenerate, not even or not graded symmetric gives no fibre integral, and
  there is none on a plane in degree zero, for values that are not formal functions, or to a base of
  infinite dimension.
-/

namespace BVBFV.GaussianPushforwardSanity

noncomputable section

open Module Filter
open scoped Topology
open OddSymplecticSanity (pair form standard point)

/-! ### The normalisation -/

/-- The signature of the hyperbolic plane is zero. -/
theorem signature_hyperbolic : Matrix.signature !![(0 : ℝ), 1; 1, 0] = 0 := by
  have h : Matrix.charpoly !![(0 : ℝ), 1; 1, 0] =
      (Multiset.map (fun x => Polynomial.X - Polynomial.C x) {1, -1}).prod := by
    rw [Matrix.charpoly_fin_two]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two]
    ring
  rw [Matrix.signature, Matrix.posInertia, Matrix.negInertia, h,
    Polynomial.roots_multiset_prod_X_sub_C]
  simp [Multiset.filter_singleton]

/-- One even coordinate. -/
theorem gaussianNormalisation_one (a ħ : ℝ) :
    gaussianNormalisation ![0] !![a] ħ = ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
      Complex.exp (Complex.I * Real.pi / 4 * ((SignType.sign a : SignType) : ℤ)) *
      ((Real.sqrt |a|)⁻¹ : ℝ) := by
  have h0 : ∀ r : Fin 1, Even ((![0] : Fin 1 → ℤ) r) := fun r => by fin_cases r; simp
  let : Unique {r : Fin 1 // Even ((![0] : Fin 1 → ℤ) r)} :=
    { default := ⟨0, h0 0⟩, uniq := fun r => Subtype.ext (Subsingleton.elim _ _) }
  have : IsEmpty {r : Fin 1 // Odd ((![0] : Fin 1 → ℤ) r)} :=
    ⟨fun r => Int.not_odd_iff_even.2 (h0 r.1) r.2⟩
  have hd : (!![a]).submatrix (fun r : {r : Fin 1 // Even ((![0] : Fin 1 → ℤ) r)} => r.1)
      (fun r => r.1) = Matrix.diagonal fun _ => a := by
    ext i j
    rw [Subsingleton.elim i j]
    fin_cases j
    simp
  rw [gaussianNormalisation, hd, Matrix.signature_diagonal]
  simp

/-- **The one-dimensional value is the oscillatory integral**, the limit of the damped ones. -/
theorem tendsto_gaussianNormalisation {a ħ : ℝ} (ha : 0 < a) (hħ : 0 < ħ) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ, Complex.exp ((Complex.I * a / (2 * ħ) - ε) * (x : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 (gaussianNormalisation ![0] !![a] ħ)) := by
  set z : ℝ → ℂ := fun ε => ε - Complex.I * a / (2 * ħ) with hz
  have hint : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (Real.pi / z ε : ℂ) ^ ((1 : ℂ) / 2) =
        ∫ x : ℝ, Complex.exp ((Complex.I * a / (2 * ħ) - ε) * (x : ℂ) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← integral_gaussian_complex (b := z ε) (by simpa [hz, Complex.div_re] using hε)]
    simp [hz]
  have hc : (Real.pi / z 0 : ℂ) = ((2 * Real.pi * ħ / a : ℝ) : ℂ) * Complex.I := by
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
    simp only [hz]
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  have hpos : 0 < 2 * Real.pi * ħ / a := by positivity
  have hv : (Real.pi / z 0 : ℂ) ^ ((1 : ℂ) / 2) = gaussianNormalisation ![0] !![a] ħ := by
    have h2 : (2 * Real.pi * ħ / a : ℝ) = (2 * Real.pi * ħ) * a⁻¹ := div_eq_mul_inv _ _
    have hr : ((2 * Real.pi * ħ / a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hs : ((a⁻¹ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = ((Real.sqrt a)⁻¹ : ℝ) := by
      rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_inv]
    rw [hc, gaussianNormalisation_one, sign_pos ha, abs_of_pos ha,
      Complex.cpow_def_of_ne_zero (mul_ne_zero hr Complex.I_ne_zero),
      Complex.log_ofReal_mul hpos Complex.I_ne_zero, Complex.ofReal_log hpos.le, add_mul,
      Complex.exp_add, ← Complex.cpow_def_of_ne_zero hr, Complex.log_I, h2, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), hs]
    rw [mul_assoc, mul_comm (((Real.sqrt a)⁻¹ : ℝ) : ℂ), ← mul_assoc]
    congr 3
    simp
    ring
  rw [← hv]
  refine Tendsto.congr' hint ?_
  refine Tendsto.mono_left (ContinuousAt.tendsto ?_) nhdsWithin_le_nhds
  refine (continuousAt_cpow_const ?_).comp (f := fun ε => (Real.pi / z ε : ℂ)) ?_
  · rw [hc]
    exact Or.inr (by simpa using hpos.ne')
  · refine continuousAt_const.div (by fun_prop) ?_
    simp only [hz]
    simp [ha.ne', hħ.ne']

/-- A negative coefficient turns the phase round. -/
theorem gaussianNormalisation_neg :
    gaussianNormalisation ![0] !![-4] 1 =
      ((2 * Real.pi : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * Complex.exp (-(Complex.I * Real.pi / 4)) / 2 := by
  rw [gaussianNormalisation_one, sign_neg (show (-4 : ℝ) < 0 by norm_num),
    show |(-4 : ℝ)| = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [div_eq_mul_inv]

/-- For `x₀ x₁` on the plane the phase is one. -/
theorem gaussianNormalisation_plane (ħ : ℝ) :
    gaussianNormalisation ![0, 0] !![0, 1; 1, 0] ħ = (2 * Real.pi * ħ : ℝ) := by
  have h0 : ∀ r : Fin 2, Even ((![0, 0] : Fin 2 → ℤ) r) := fun r => by fin_cases r <;> simp
  have : IsEmpty {r : Fin 2 // Odd ((![0, 0] : Fin 2 → ℤ) r)} :=
    ⟨fun r => Int.not_odd_iff_even.2 (h0 r.1) r.2⟩
  set σ : {r : Fin 2 // Even ((![0, 0] : Fin 2 → ℤ) r)} ≃ Fin 2 := Equiv.subtypeUnivEquiv h0
  rw [gaussianNormalisation, show (fun r : {r : Fin 2 // Even ((![0, 0] : Fin 2 → ℤ) r)} => r.1) =
    σ from rfl, signature_submatrix_equiv, signature_hyperbolic, Matrix.det_submatrix_equiv_self,
    Fintype.card_congr σ]
  simp [Matrix.det_fin_two]

/-- A pair of odd coordinates with weight `a θ₀ θ₁`. -/
theorem gaussianNormalisation_odd (a ħ : ℝ) :
    gaussianNormalisation ![1, -1] !![0, a; -a, 0] ħ = Complex.I / ħ * (|a| : ℝ) := by
  have h1 : ∀ r : Fin 2, Odd ((![1, -1] : Fin 2 → ℤ) r) := fun r => by fin_cases r <;> decide
  have : IsEmpty {r : Fin 2 // Even ((![1, -1] : Fin 2 → ℤ) r)} :=
    ⟨fun r => Int.not_even_iff_odd.2 (h1 r.1) r.2⟩
  set σ : {r : Fin 2 // Odd ((![1, -1] : Fin 2 → ℤ) r)} ≃ Fin 2 := Equiv.subtypeUnivEquiv h1
  rw [gaussianNormalisation, show (fun r : {r : Fin 2 // Odd ((![1, -1] : Fin 2 → ℤ) r)} => r.1) =
    σ from rfl, Matrix.det_submatrix_equiv_self, Fintype.card_congr σ]
  simp [Matrix.det_fin_two, Matrix.signature, Matrix.posInertia, Matrix.negInertia,
    Real.sqrt_mul_self_eq_abs]

/-- **The normalisation is the Gaussian integral**: over the even coordinates the limit of the
damped integrals, over the odd ones the Berezin integral. -/
theorem gaussianNormalisation_eq_gaussianIntegral {m : ℕ} {deg : Fin m → ℤ}
    {q : Matrix (Fin m) (Fin m) ℝ} {ħ : ℝ} (hħ : 0 < ħ)
    (heven : ∀ r s, q r s ≠ 0 → Even (deg r + deg s))
    (hsymm : ∀ r s, q r s = koszulSign ℝ (deg r) (deg s) * q s r) (hq : q.det ≠ 0) :
    gaussianNormalisation deg q ħ = gaussianIntegral deg q ħ :=
  (gaussianIntegral_eq_of_det_ne_zero hħ heven hsymm hq).symm

/-- The Gaussian integral of a nondegenerate form is not zero. -/
theorem gaussianNormalisation_ne_zero {m : ℕ} {deg : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}
    {ħ : ℝ} (hħ : ħ ≠ 0) (heven : ∀ r s, q r s ≠ 0 → Even (deg r + deg s)) (hq : q.det ≠ 0) :
    gaussianNormalisation deg q ħ ≠ 0 := by
  have h0 : (q.submatrix (fun r : {r // Even (deg r)} => r.1) fun r => r.1).det ≠ 0 := by
    rw [Matrix.twoBlockTriangular_det q (fun r => Even (deg r)) fun i hi j hj => by_contra fun h =>
      hi ((Int.even_add.1 (heven i j h)).2 hj)] at hq
    exact left_ne_zero_of_mul hq
  have h1 : (q.submatrix (fun r : {r // Odd (deg r)} => r.1) fun r => r.1).det ≠ 0 := by
    rw [Matrix.twoBlockTriangular_det q (fun r => Odd (deg r)) fun i hi j hj => by_contra fun h =>
      hi ((Int.even_add'.1 (heven i j h)).2 hj)] at hq
    exact left_ne_zero_of_mul hq
  have h2 : ((2 * Real.pi * ħ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_ne_zero (by positivity) hħ)
  rw [gaussianNormalisation]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) ?_) ?_) ?_
  · exact Complex.cpow_ne_zero_iff.2 (Or.inl h2)
  · exact Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_ne_zero'.2 (abs_pos.2 h0)))
  · exact pow_ne_zero _ (div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ))
  · exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (abs_pos.2 h1))

/-! ### The source's exponent -/

section Crossed

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of a matrix with two zero diagonal blocks, up to sign. -/
theorem abs_det_crossed (B C : Matrix ι ι ℝ) : |(fromBlocks 0 B C 0).det| = |B.det| * |C.det| := by
  have h1 : fromBlocks 0 B C 0 * fromBlocks 0 (1 : Matrix ι ι ℝ) 1 0 = fromBlocks B 0 0 C := by
    simp [fromBlocks_multiply]
  have h2 : (fromBlocks 0 (1 : Matrix ι ι ℝ) 1 0).det *
      (fromBlocks 0 (1 : Matrix ι ι ℝ) 1 0).det = 1 := by
    rw [← det_mul, fromBlocks_multiply]
    simp
  have h3 := congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ => |M.det|) h1
  simp only [det_mul, det_fromBlocks_zero₂₁, abs_mul] at h3
  have h4 : |(fromBlocks 0 (1 : Matrix ι ι ℝ) 1 0).det| = 1 := by
    have := congrArg abs h2
    rw [abs_mul, abs_one] at this
    nlinarith [abs_nonneg (fromBlocks 0 (1 : Matrix ι ι ℝ) 1 0).det]
  rw [h4, mul_one] at h3
  exact h3

/-- A symmetric matrix with two zero diagonal blocks has signature zero. -/
theorem signature_crossed (B : Matrix ι ι ℝ) : (fromBlocks 0 B Bᵀ 0).signature = 0 := by
  have hs : (fromBlocks 0 B Bᵀ 0).IsSymm := by
    simp [Matrix.IsSymm, fromBlocks_transpose]
  have h := signature_congr hs (P := fromBlocks (1 : Matrix ι ι ℝ) 0 0 (-1)) (by
    rw [det_fromBlocks_zero₂₁, det_one, one_mul, det_neg, det_one, mul_one]
    exact pow_ne_zero _ (by norm_num))
  have h2 : (fromBlocks (1 : Matrix ι ι ℝ) 0 0 (-1))ᵀ * fromBlocks 0 B Bᵀ 0 *
      fromBlocks (1 : Matrix ι ι ℝ) 0 0 (-1) = -fromBlocks 0 B Bᵀ 0 := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]
  rw [h2, Matrix.signature_neg] at h
  omega

variable {n : ℕ} (deg : Fin n → ℤ) (Λ : Matrix (Fin n) (Fin n) ℝ)

/-- The degrees of the coordinates `x₁, …, xₙ, y₁, …, yₙ`, with `yᵢ` opposite to `xᵢ`. -/
def crossedDegree : Fin (n + n) → ℤ := Sum.elim deg (fun i => -deg i) ∘ finSumFinEquiv.symm

/-- The graded symmetric matrix of the exponent `∑ Λ i j xᵢ yⱼ`. -/
def crossedMatrix : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  (fromBlocks 0 Λ (of fun j i => koszulSign ℝ (deg i) (deg j) * Λ i j) 0).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- The coordinates of one parity: those among the `x` and those among the `y`. -/
def crossedParity (p : ℤ → Prop) (hp : ∀ d, p (-d) ↔ p d) :
    {i // p (deg i)} ⊕ {i // p (deg i)} ≃ {r // p (crossedDegree deg r)} :=
  ((Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun i => (hp (deg i)).symm)).trans
    (Equiv.subtypeSum (p := fun s => p (Sum.elim deg (fun i => -deg i) s))).symm).trans
    (finSumFinEquiv.subtypeEquiv fun s => by simp [crossedDegree])

/-- The position of a coordinate of one parity. -/
theorem crossedParity_val (p : ℤ → Prop) (hp : ∀ d, p (-d) ↔ p d)
    (s : {i // p (deg i)} ⊕ {i // p (deg i)}) :
    finSumFinEquiv.symm (crossedParity deg p hp s).1 = s.map (fun i => i.1) fun i => i.1 := by
  rcases s with i | i <;> exact finSumFinEquiv.symm_apply_apply _

/-- The block of one parity is again crossed. -/
theorem crossedMatrix_submatrix (p : ℤ → Prop) (hp : ∀ d, p (-d) ↔ p d) {c : ℝ}
    (hc : ∀ i j, p i → p j → koszulSign ℝ i j = c) :
    ((crossedMatrix deg Λ).submatrix (fun r : {r // p (crossedDegree deg r)} => r.1)
        (fun r => r.1)).submatrix (crossedParity deg p hp) (crossedParity deg p hp) =
      fromBlocks 0 (Λ.submatrix (fun i : {i // p (deg i)} => i.1) fun i => i.1)
        (c • (Λ.submatrix (fun i : {i // p (deg i)} => i.1) fun i => i.1)ᵀ) 0 := by
  ext (i | i) (j | j) <;> simp only [crossedMatrix, submatrix_apply, crossedParity_val] <;>
    simp [hc _ _ j.2 i.2]

/-- **The source's value for `∑ Λ i j xᵢ yⱼ`**: `Ξ` over the Berezinian of `Λ`, with
`Ξ = (2πħ) ^ (½ dim even) (i/ħ) ^ (½ dim odd)`. -/
theorem gaussianNormalisation_crossed (ħ : ℝ) :
    gaussianNormalisation (crossedDegree deg) (crossedMatrix deg Λ) ħ =
      ((2 * Real.pi * ħ : ℝ) : ℂ) ^ Fintype.card {i // Even (deg i)} *
        (Complex.I / ħ) ^ Fintype.card {i // Odd (deg i)} *
        (|(Λ.submatrix (fun i : {i // Odd (deg i)} => i.1) fun i => i.1).det| /
          |(Λ.submatrix (fun i : {i // Even (deg i)} => i.1) fun i => i.1).det| : ℝ) := by
  have he := crossedMatrix_submatrix deg Λ Even (fun d => even_neg) (c := 1) fun i j hi _ => by
    rw [koszulSign, Int.negOnePow_even _ (hi.mul_right _)]
    simp
  have ho := crossedMatrix_submatrix deg Λ Odd (fun d => odd_neg) (c := -1) fun i j hi hj => by
    rw [koszulSign, Int.negOnePow_odd _ (hi.mul hj)]
    simp
  rw [one_smul] at he
  have hse := signature_submatrix_equiv ((crossedMatrix deg Λ).submatrix
    (fun r : {r // Even (crossedDegree deg r)} => r.1) (fun r => r.1))
    (crossedParity deg Even fun d => even_neg)
  rw [he, signature_crossed] at hse
  have hde := det_submatrix_equiv_self (crossedParity deg Even fun d => even_neg)
    ((crossedMatrix deg Λ).submatrix
    (fun r : {r // Even (crossedDegree deg r)} => r.1) (fun r => r.1))
  rw [he] at hde
  have hdo := det_submatrix_equiv_self (crossedParity deg Odd fun d => odd_neg)
    ((crossedMatrix deg Λ).submatrix
    (fun r : {r // Odd (crossedDegree deg r)} => r.1) (fun r => r.1))
  rw [ho] at hdo
  rw [gaussianNormalisation, ← hse, ← hde, ← hdo, abs_det_crossed, abs_det_crossed, det_transpose,
    det_smul, det_transpose, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Real.sqrt_mul_self (abs_nonneg _), Real.sqrt_mul_self (abs_nonneg _),
    ← Fintype.card_congr (crossedParity deg Even fun d => even_neg),
    ← Fintype.card_congr (crossedParity deg Odd fun d => odd_neg), Fintype.card_sum,
    Fintype.card_sum]
  have h2 : ((Fintype.card {i // Even (deg i)} + Fintype.card {i // Even (deg i)} : ℕ) : ℂ) / 2 =
      (Fintype.card {i // Even (deg i)} : ℕ) := by
    push_cast
    ring
  rw [h2, Complex.cpow_natCast, ← two_mul, Nat.mul_div_cancel_left _ two_pos]
  simp only [Int.cast_zero, mul_zero, Complex.exp_zero, mul_one, div_eq_mul_inv]
  push_cast
  ring

/-- **The source's equation `Ξ = ξ_M / (ξ_M₁ ξ_M₂)`** for the seam of two pieces with Betti numbers
`k₁` and `k₂`, glued to a manifold with Betti numbers `k`.  The coordinates `xᵢ` belong to the `r j`
classes of degree `j` that the seam pairs, and are even where `j` is odd. -/
theorem gaussianNormalisation_seam {d : ℕ} {k₁ k₂ k r : ℕ → ℕ}
    (hk : ∀ j ≤ d, k₁ j + k₂ j = k j + r j + if j = 0 then 0 else r (j - 1)) (hr : r d = 0)
    (he : Fintype.card {i // Even (deg i)} = ∑ j ∈ (Finset.range d).filter Odd, r j)
    (ho : Fintype.card {i // Odd (deg i)} = ∑ j ∈ (Finset.range d).filter Even, r j) {ħ : ℝ}
    (hħ : 0 < ħ) :
    gaussianNormalisation (crossedDegree deg) (crossedMatrix deg 1) ħ =
      phase d ħ k / (phase d ħ k₁ * phase d ħ k₂) := by
  have hp : ∀ β, phase d ħ β ≠ 0 := fun β => by
    simp [phase, Complex.cpow_eq_zero_iff, Real.pi_ne_zero, hħ.ne']
  rw [eq_div_iff (mul_ne_zero (hp _) (hp _)), ← phase_mul_phase hk hr hħ,
    gaussianNormalisation_crossed, he, ho, submatrix_one _ Subtype.val_injective,
    submatrix_one _ Subtype.val_injective, det_one, det_one]
  simp
  ring

/-- **For one pair of even coordinates** the quotient `ξ_M / (ξ_M₁ ξ_M₂)` is `2πħ`; so it is not the
`2πi` that is printed beside it.  The pieces have one class each, of degree 1 and of degree 2. -/
theorem phase_seam_even {ħ : ℝ} (hħ : 0 < ħ) :
    phase 2 ħ 0 / (phase 2 ħ (Pi.single 1 1) * phase 2 ħ (Pi.single 2 1)) = 2 * Real.pi * ħ ∧
      phase 2 ħ 0 / (phase 2 ħ (Pi.single 1 1) * phase 2 ħ (Pi.single 2 1)) ≠
        2 * Real.pi * Complex.I := by
  have h : phase 2 ħ 0 / (phase 2 ħ (Pi.single 1 1) * phase 2 ħ (Pi.single 2 1)) =
      2 * Real.pi * ħ := by
    rw [← gaussianNormalisation_seam (fun _ : Fin 1 => 0) (r := Pi.single 1 1)
      (fun j hj => by interval_cases j <;> simp) (by simp) (by simp) (by simp) hħ,
      gaussianNormalisation_crossed,
      Matrix.submatrix_one _ Subtype.val_injective, Matrix.submatrix_one _ Subtype.val_injective]
    simp
  refine ⟨h, fun h' => ?_⟩
  simpa [Real.pi_ne_zero] using congrArg Complex.im (h.symm.trans h')

end Crossed

/-! ### Wick's rule -/

/-- No parameters. -/
@[reducible] def noParameters : GradedSpace.{0} := lineSpace (Empty.elim : Empty → ℤ)

/-- A monomial in one coordinate with Taylor coefficient one: the product of the entries on
lists of length `k`. -/
def power (k : ℕ) (l : List (noParameters.prod (lineSpace ![0])).Point) : ℂ :=
  if l.length = k then
    (l.map fun x => match x with
      | ⟨Sum.inr _, t⟩ => ((show ℝ from t) : ℂ)
      | ⟨Sum.inl i, _⟩ => (show Empty from i).elim).prod
  else 0

/-- A contraction of an iterated one, written out. -/
theorem iterate_contraction_power (a : ℝ) (n k : ℕ)
    (l : List (noParameters.prod (lineSpace ![0])).Point) :
    (contraction ![0] !![a] noParameters)^[k] (power n) l =
      (a⁻¹ : ℂ) ^ k * power n (List.replicate (2 * k) ⟨Sum.inr (0 : Fin 1), (1 : ℝ)⟩ ++ l) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [contraction, Fintype.sum_unique, ih, Matrix.inv_subsingleton]
    rw [pow_succ', show 2 * (k + 1) = 2 * k + 2 by ring, List.replicate_add, List.append_assoc]
    simp [mul_assoc]

/-- The average of `t² / 2` is `i ħ / 2a`. -/
theorem gaussianExpectation_square (a ħ : ℝ) :
    gaussianExpectation ![0] !![a] ħ noParameters (power 2) [] = Complex.I * ħ / (2 * a) := by
  unfold gaussianExpectation wickTerm
  rw [tsum_eq_single 1]
  · rw [List.map_nil, iterate_contraction_power, List.append_nil]
    simp [power, div_eq_mul_inv]
    ring
  · intro k hk
    rw [List.map_nil, iterate_contraction_power, List.append_nil, power,
      if_neg (by rw [List.length_replicate]; omega)]
    simp

/-- The average of `t⁴ / 24` is `(i ħ / a)² / 8`. -/
theorem gaussianExpectation_fourth (a ħ : ℝ) :
    gaussianExpectation ![0] !![a] ħ noParameters (power 4) [] = (Complex.I * ħ / a) ^ 2 / 8 := by
  unfold gaussianExpectation wickTerm
  rw [tsum_eq_single 2]
  · simp [iterate_contraction_power, power, div_eq_mul_inv]
    ring
  · intro k hk
    rw [List.map_nil, iterate_contraction_power, List.append_nil, power,
      if_neg (by rw [List.length_replicate]; omega)]
    simp

/-- **An endless series**: the average of `e ^ t`, all of whose Taylor coefficients are one, is
`exp (i ħ / 2a)`. -/
theorem gaussianExpectation_exp (a ħ : ℝ) :
    gaussianExpectation ![0] !![a] ħ noParameters (fun _ => 1) [] =
      Complex.exp (Complex.I * ħ / (2 * a)) := by
  have h : ∀ k l, (contraction ![0] !![a] noParameters)^[k] (fun _ => (1 : ℂ)) l =
      (a⁻¹ : ℂ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro l
      rw [Function.iterate_succ_apply']
      simp [contraction, ih, Matrix.inv_subsingleton, pow_succ']
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun k => ?_
  rw [wickTerm, h, div_mul_eq_mul_div, ← mul_pow, ← div_eq_mul_inv, div_div]

/-- The moments of `1 / (1 - t)` diverge. -/
theorem not_summable_moments {c : ℂ} (hc : c ≠ 0) :
    ¬ Summable fun k : ℕ => c ^ k * ((2 * k).factorial / k.factorial) := fun hs => by
  have h1 := hs.tendsto_atTop_zero.norm.eventually_lt_const (show ‖(0 : ℂ)‖ < 1 by simp)
  have h2 := (FloorSemiring.tendsto_pow_div_factorial_atTop ‖c‖⁻¹).eventually_lt_const one_pos
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  have hfac : (k.factorial : ℝ) ≤ (2 * k).factorial / k.factorial := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.factorial_mul_factorial_dvd_factorial_add k k).trans
      (by rw [two_mul]) |> Nat.le_of_dvd (Nat.factorial_pos _)
  have hc0 : 0 < ‖c‖ ^ k := pow_pos (norm_pos_iff.2 hc) k
  rw [norm_mul, norm_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast] at hk1
  rw [inv_pow, div_lt_one (by positivity), inv_lt_comm₀ hc0 (by positivity)] at hk2
  have h3 : 1 < ‖c‖ ^ k * k.factorial := by
    rw [← inv_lt_iff_one_lt_mul₀ (by positivity)]
    exact hk2
  linarith [mul_le_mul_of_nonneg_left hfac hc0.le]

/-- Where the series diverges, as for `1 / (1 - t)`, the value is zero. -/
theorem gaussianExpectation_divergent {a ħ : ℝ} (ha : a ≠ 0) (hħ : ħ ≠ 0) :
    gaussianExpectation ![0] !![a] ħ noParameters (fun l => (l.length.factorial : ℂ)) [] = 0 := by
  have h : ∀ k l, (contraction ![0] !![a] noParameters)^[k] (fun l => (l.length.factorial : ℂ)) l =
      (a⁻¹ : ℂ) ^ k * ((2 * k + l.length).factorial : ℂ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro l
      rw [Function.iterate_succ_apply']
      simp only [contraction, Fintype.sum_unique, ih, Matrix.inv_subsingleton, pow_succ']
      rw [show 2 * (k + 1) + l.length = 2 * k + (l.length + 1 + 1) by ring]
      simp [mul_assoc]
  refine tsum_eq_zero_of_not_summable fun hs => not_summable_moments
    (c := Complex.I * ħ / 2 * (a : ℂ)⁻¹) (by simp [ha, hħ]) (hs.congr fun k => ?_)
  rw [wickTerm, List.map_nil, h, List.length_nil, add_zero, mul_pow]
  ring

/-- **Where it converges the average is the expectation value**, a power series in `ħ`. -/
theorem hasSum_expectationValue {m : ℕ} {deg : Fin m → ℤ} {q : GL (Fin m) ℝ} {ħ : ℝ}
    {W : GradedSpace.{0}} {g : List (W.prod (lineSpace deg)).Point → ℂ} {l : List W.Point}
    (hs : Summable (wickTerm deg q ħ W g l)) :
    HasSum (fun k => (ħ : ℂ) ^ k * (expectationValue deg q W g l).coeff k)
      (gaussianExpectation deg q ħ W g l) :=
  hasSum_gaussianExpectation hs

/-- For a singular exponent nothing is contracted, and the value is that at the origin of the
lines. -/
theorem gaussianExpectation_singular {m : ℕ} (deg : Fin m → ℤ) {q : Matrix (Fin m) (Fin m) ℝ}
    (hq : q.det = 0) (ħ : ℝ) (W : GradedSpace.{0})
    (g : List (W.prod (lineSpace deg)).Point → ℂ) (l : List W.Point) :
    gaussianExpectation deg q ħ W g l = g (l.map fun x => ⟨Sum.inl x.1, x.2⟩) := by
  have h0 : contraction deg q W = 0 := by
    funext g l
    simp [contraction, Matrix.nonsing_inv_apply_not_isUnit q (by rw [hq]; exact not_isUnit_zero)]
  unfold gaussianExpectation wickTerm
  rw [tsum_eq_single 0 fun k hk => ?_]
  · simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [h0, Function.iterate_succ_apply', Pi.zero_apply, Pi.zero_apply, mul_zero]

/-- The second moment of a Gaussian. -/
theorem integral_sq_mul_gaussian {b : ℂ} (hb : 0 < b.re) :
    ∫ x : ℝ, (x : ℂ) ^ 2 * Complex.exp (-b * (x : ℂ) ^ 2) =
      1 / (2 * b) * ∫ x : ℝ, Complex.exp (-b * (x : ℂ) ^ 2) := by
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have h0 := integrable_cexp_neg_mul_sq hb
  have h1 := integrable_mul_cexp_neg_mul_sq hb
  have h2 : MeasureTheory.Integrable fun x : ℝ => (x : ℂ) ^ 2 * Complex.exp (-b * (x : ℂ) ^ 2) := by
    refine (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).congr' ?_ ?_
    · exact (by fun_prop : Continuous fun x : ℝ =>
        (x : ℂ) ^ 2 * Complex.exp (-b * (x : ℂ) ^ 2)).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      have : (-b * (x : ℂ) ^ 2).re = -b.re * x ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.neg_re]
      rw [norm_mul, norm_mul, Complex.norm_exp, this, Real.norm_of_nonneg (Real.exp_nonneg _),
        norm_pow, Complex.norm_real, Real.rpow_two, norm_pow]
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.exp (-b * (x : ℂ) ^ 2))
      (Complex.exp (-b * (x : ℂ) ^ 2) - 2 * b * ((x : ℂ) ^ 2 * Complex.exp (-b * (x : ℂ) ^ 2)))
        x := by
    intro x
    have h3 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    refine (h3.mul (((h3.pow 2).const_mul (-b)).cexp)).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    ring
  have hz := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hd
    (h0.sub (h2.const_mul _)) h1
  rw [MeasureTheory.integral_sub h0 (h2.const_mul _), MeasureTheory.integral_const_mul] at hz
  rw [one_div, eq_comm, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero two_ne_zero hb0)]
  linear_combination hz

/-- **Wick's rule is the integral**: the normalisation times the average of `x² / 2` is the limit of
the damped integrals of `x² / 2` against the weight. -/
theorem tendsto_gaussianExpectation_square {a ħ : ℝ} (ha : 0 < a) (hħ : 0 < ħ) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ, (x : ℂ) ^ 2 / 2 *
        Complex.exp ((Complex.I * a / (2 * ħ) - ε) * (x : ℂ) ^ 2)) (𝓝[>] 0)
      (𝓝 (gaussianNormalisation ![0] !![a] ħ *
        gaussianExpectation ![0] !![a] ħ noParameters (power 2) [])) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  set z : ℝ → ℂ := fun ε => ε - Complex.I * a / (2 * ħ) with hz
  have hz0 : z 0 ≠ 0 := by simp [hz, ha', hħ']
  have hc : Tendsto (fun ε => 1 / (4 * z ε)) (𝓝[>] 0)
      (𝓝 (gaussianExpectation ![0] !![a] ħ noParameters (power 2) [])) := by
    have h0 : gaussianExpectation ![0] !![a] ħ noParameters (power 2) [] = 1 / (4 * z 0) := by
      rw [gaussianExpectation_square, eq_div_iff (mul_ne_zero (by norm_num) hz0)]
      simp only [hz, Complex.ofReal_zero, zero_sub]
      field_simp
      rw [Complex.I_sq]
      norm_num
    rw [h0]
    refine Tendsto.mono_left (ContinuousAt.tendsto (f := fun ε => 1 / (4 * z ε)) ?_)
      nhdsWithin_le_nhds
    exact continuousAt_const.div (by fun_prop) (mul_ne_zero (by norm_num) hz0)
  refine ((tendsto_gaussianNormalisation ha hħ).mul hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hre : 0 < (z ε).re := by simpa [hz, Complex.div_re] using hε
  have hneg : Complex.I * a / (2 * ħ) - ε = -z ε := by simp [hz]
  rw [hneg]
  simp_rw [div_mul_eq_mul_div]
  rw [MeasureTheory.integral_div, integral_sq_mul_gaussian hre]
  field_simp
  norm_num

/-- The product of the two odd coordinates. -/
def oddProduct : List (noParameters.prod (lineSpace ![1, -1])).Point → ℂ
  | [⟨Sum.inr r, x⟩, ⟨Sum.inr s, y⟩] =>
      (((show ℝ from x) * (show ℝ from y) : ℝ) : ℂ) *
        if (show Fin 2 from r) = 0 ∧ (show Fin 2 from s) = 1 then 1
        else if (show Fin 2 from r) = 1 ∧ (show Fin 2 from s) = 0 then -1 else 0
  | _ => 0

/-- The two-point value of odd coordinates: the Berezin average of `θ₀ θ₁` is `-i ħ / a`. -/
theorem gaussianExpectation_odd (a ħ : ℝ) :
    gaussianExpectation ![1, -1] !![0, a; -a, 0] ħ noParameters oddProduct [] =
      -(Complex.I * ħ / a) := by
  unfold gaussianExpectation wickTerm
  rw [tsum_eq_single 1]
  · simp [contraction, oddProduct, Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two,
      Ring.inverse_eq_inv', Fin.sum_univ_two]
    field_simp
    ring
  · rintro (_ | _ | k) hk
    · simp [oddProduct]
    · simp at hk
    · have hlong : ∀ (j : ℕ) (l : List (noParameters.prod (lineSpace ![1, -1])).Point),
          (j ≠ 0 ∨ 2 < l.length) → 2 ≤ l.length →
          (contraction ![1, -1] !![0, a; -a, 0] noParameters)^[j] oddProduct l = 0 := by
        intro j
        induction j with
        | zero =>
          rintro (_ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩) h h2
          all_goals simp at h h2
          simp [oddProduct]
        | succ j ih =>
          intro l _ h2
          rw [Function.iterate_succ_apply']
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => ?_
          rw [ih _ (Or.inr (by simp; omega)) (by simp), mul_zero]
      rw [List.map_nil, Function.iterate_succ_apply']
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => ?_)
      rw [hlong _ _ (Or.inl (Nat.succ_ne_zero k)) (by simp), mul_zero]

/-- A function of the parameters alone is its own average. -/
theorem gaussianExpectation_parameters (a ħ : ℝ) (W : GradedSpace.{0}) (F : List W.Point → ℂ)
    (g : List (W.prod (lineSpace ![0])).Point → ℂ)
    (hg : ∀ (x : (lineSpace ![0]).Point) l, g (⟨Sum.inr x.1, x.2⟩ :: l) = 0)
    (hF : ∀ l, g (l.map fun x => ⟨Sum.inl x.1, x.2⟩) = F l) :
    gaussianExpectation ![0] !![a] ħ W g = F := by
  funext l
  unfold gaussianExpectation wickTerm
  rw [tsum_eq_single 0]
  · simp [hF]
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hz : contraction ![0] !![a] W g = 0 := funext fun l => Finset.sum_eq_zero fun r _ =>
      Finset.sum_eq_zero fun t _ => mul_eq_zero_of_right _ (hg ⟨r, (1 : ℝ)⟩ _)
    have hzero : ∀ i, (contraction ![0] !![a] W)^[i] 0 = 0 := fun i =>
      Function.iterate_fixed (funext fun l => by simp [contraction]) i
    rw [Function.iterate_succ_apply, hz, hzero, Pi.zero_apply, mul_zero]

/-! ### Orthogonals and Lagrangians -/

/-- The line of degree zero. -/
def zeroLine (g : ℤ) : Submodule ℝ (pair g) := if g = 0 then ⊤ else ⊥

/-- The zero space. -/
abbrev Zero (_ : ℤ) : Type := PUnit

/-- The inclusion of the zero space. -/
def zeroMap (g : ℤ) : Zero g →ₗ[ℝ] pair g := 0

/-- The orthogonal of nothing is everything. -/
theorem orthogonal_bot : orthogonal form (fun _ => ⊥) = fun _ => ⊤ := by
  funext g
  simp [orthogonal]

/-- The orthogonal of everything is nothing. -/
theorem orthogonal_top (g : ℤ) : orthogonal form (fun _ => ⊤) g = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx =>
    OddSymplecticSanity.isOddSymplectic_pair.2.2.2.2 g x fun h w => ?_
  exact mem_orthogonal_iff.1 hx h w trivial

/-- The line of degree zero is its own orthogonal. -/
theorem orthogonal_zeroLine : orthogonal form zeroLine = zeroLine := by
  funext g
  ext x
  rw [mem_orthogonal_iff]
  constructor
  · intro hx
    by_cases hg : g = 0
    · simp [zeroLine, hg]
    · rw [zeroLine, if_neg hg, Submodule.mem_bot]
      refine OddSymplecticSanity.isOddSymplectic_pair.2.2.2.2 g x fun h w => ?_
      by_cases hh : h = 0
      · exact hx h w (by simp [zeroLine, hh])
      · by_cases hgh : g + h = -1
        · have : IsEmpty (Fin (OddSymplecticSanity.dim g)) := by
            rw [OddSymplecticSanity.dim, if_neg (by omega)]; infer_instance
          rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
        · simp [form, hgh]
  · intro hx h w hw
    by_cases hh : h = 0
    · by_cases hg : g = 0
      · simp [form, hg, hh]
      · rw [zeroLine, if_neg hg, Submodule.mem_bot] at hx
        simp [hx]
    · rw [zeroLine, if_neg hh, Submodule.mem_bot] at hw
      simp [hw]

/-- The line of degree zero is Lagrangian. -/
theorem isLagrangianIn_zeroLine : IsLagrangianIn form zeroLine fun _ => ⊤ :=
  fun g => ⟨le_top, by rw [orthogonal_zeroLine, inf_top_eq]⟩

/-- The line of degree zero is not zero. -/
theorem one_notMem_bot : (fun _ => 1 : pair 0) ∉ (⊥ : Submodule ℝ (pair 0)) := fun h =>
  one_ne_zero (congrFun ((Submodule.mem_bot ℝ).1 h) ⟨0, Nat.one_pos⟩)

/-- The whole space is not isotropic. -/
theorem not_isLagrangianIn_top : ¬ IsLagrangianIn form (fun _ => ⊤) fun _ => ⊤ := by
  intro h
  have h0 := (h 0).2
  rw [orthogonal_top, bot_inf_eq] at h0
  exact one_notMem_bot (h0 ▸ Submodule.mem_top)

/-- The zero subspace is isotropic, but too small. -/
theorem not_isLagrangianIn_bot : ¬ IsLagrangianIn form (fun _ => ⊥) fun _ => ⊤ := by
  intro h
  have h0 := (h 0).2
  rw [congrFun orthogonal_bot 0, top_inf_eq] at h0
  simp only at h0
  exact one_notMem_bot (h0 ▸ Submodule.mem_top)

/-- The zero space is Lagrangian in itself. -/
theorem isLagrangianIn_bot_bot : IsLagrangianIn form (fun _ => ⊥) fun _ => ⊥ :=
  fun _ => ⟨le_rfl, inf_bot_eq _⟩

/-- A Lagrangian lies in the space. -/
theorem not_isLagrangianIn_of_not_le : ¬ IsLagrangianIn form zeroLine fun _ => ⊥ := by
  intro h
  exact one_notMem_bot ((h 0).1 (by simp [zeroLine]))

/-! ### Lagrangians as maximal isotropic and half-dimensional subspaces -/

section Lagrangian

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {L W : ∀ g, Submodule ℝ (V g)}

/-- A Lagrangian is isotropic. -/
theorem isotropic (hL : IsLagrangianIn b L W) {g h : ℤ} {v : V g} (hv : v ∈ L g) {w : V h}
    (hw : w ∈ L h) : b g h v w = 0 :=
  mem_orthogonal_iff.1 ((hL g).2.symm.le hv).1 h w hw

/-- **A Lagrangian is a maximal isotropic subspace**, for every symmetric form of degree `-1`. -/
theorem isLagrangianIn_iff_maximal (hdeg : ∀ g h, g + h ≠ -1 → b g h = 0)
    (hsymm : ∀ g h v w, b g h v w = b h g w v) :
    IsLagrangianIn b L W ↔ (∀ g, L g ≤ W g) ∧
      (∀ g h, ∀ v ∈ L g, ∀ w ∈ L h, b g h v w = 0) ∧
      ∀ M : ∀ g, Submodule ℝ (V g), (∀ g, L g ≤ M g ∧ M g ≤ W g) →
        (∀ g h, ∀ v ∈ M g, ∀ w ∈ M h, b g h v w = 0) → M = L := by
  refine ⟨fun hL => ⟨fun g => (hL g).1, fun g h v hv w hw => isotropic hL hv hw,
    fun M hM hiso => funext fun g => le_antisymm (fun v hv => ?_) (hM g).1⟩,
    fun ⟨hLW, hiso, hmax⟩ g => ⟨hLW g, le_antisymm (fun x hx => ?_) fun x hx => ?_⟩⟩
  · exact (hL g).2.le ⟨mem_orthogonal_iff.2 fun h w hw => hiso g h v hv w ((hM h).1 hw),
      (hM g).2 hv⟩
  · have hxL := mem_orthogonal_iff.1 hx.1
    have key : ∀ k, ∀ v ∈ Function.update L g (L g ⊔ Submodule.span ℝ {x}) k,
        v ∈ L k ∨ k = g := fun k v hv => by
      by_cases hk : k = g
      · exact Or.inr hk
      · rw [Function.update_of_ne hk] at hv
        exact Or.inl hv
    have hpair : ∀ v ∈ L g ⊔ Submodule.span ℝ {x}, ∀ l, ∀ w ∈ L l, b g l v w = 0 := by
      intro v hv l w hw
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hiso g l y hy w hw,
        hxL l w hw, smul_zero, add_zero]
    have hM := hmax (Function.update L g (L g ⊔ Submodule.span ℝ {x})) (fun k => ?_) ?_
    · have := congrFun hM g
      rw [Function.update_self] at this
      exact this.le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
    · by_cases hk : k = g
      · subst hk
        rw [Function.update_self]
        exact ⟨le_sup_left, sup_le (hLW k) ((Submodule.span_singleton_le_iff_mem _ _).2 hx.2)⟩
      · rw [Function.update_of_ne hk]
        exact ⟨le_rfl, hLW k⟩
    · intro k l v hv w hw
      rcases key k v hv with hv' | rfl
      · rcases key l w hw with hw' | rfl
        · exact hiso k l v hv' w hw'
        · rw [Function.update_self] at hw
          rw [hsymm]
          exact hpair w hw k v hv'
      · rcases key l w hw with hw' | rfl
        · rw [Function.update_self] at hv
          exact hpair v hv l w hw'
        · rw [hdeg l l (by omega)]
          rfl
  · exact ⟨mem_orthogonal_iff.2 fun h w hw => hiso g h x hx w hw, hLW g hx⟩

open DirectSum in
/-- The orthogonal of a graded subspace is the part in each degree of Mathlib's orthogonal of its
sum, for the form on the sum of all degrees. -/
theorem exists_orthogonal_eq_comap (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) :
    ∃ B : LinearMap.BilinForm ℝ (⨁ g, V g),
      (∀ g h v w, B (lof ℝ ℤ V h w) (lof ℝ ℤ V g v) = b g h v w) ∧ ∀ W g,
        orthogonal b W g = (B.orthogonal (⨆ h, (W h).map (lof ℝ ℤ V h))).comap (lof ℝ ℤ V g) := by
  let B : LinearMap.BilinForm ℝ (⨁ g, V g) :=
    toModule ℝ ℤ _ fun h => (toModule ℝ ℤ _ fun g => b g h).flip
  have hB : ∀ g h v w, B (lof ℝ ℤ V h w) (lof ℝ ℤ V g v) = b g h v w := fun g h v w => by
    simp [B, toModule_lof]
  refine ⟨B, hB, fun W g => Submodule.ext fun v => Iff.trans ?_ (iSup_le_iff.trans <|
    forall_congr' fun h => Submodule.map_le_iff_le_comap (q := (B.flip (lof ℝ ℤ V g v)).ker)).symm⟩
  simp [orthogonal, SetLike.le_def, hB]

/-- The dimension of an orthogonal. -/
theorem finrank_orthogonal (hb : IsOddSymplectic b) (L : ∀ g, Submodule ℝ (V g)) (g : ℤ) :
    finrank ℝ (orthogonal b L g) + finrank ℝ (L (-1 - g)) = finrank ℝ (V g) := by
  have := hb.1 g
  have := hb.1 (-1 - g)
  set T : V g →ₗ[ℝ] Dual ℝ (L (-1 - g)) :=
    (LinearMap.lcomp ℝ ℝ (L (-1 - g)).subtype).comp (b g (-1 - g)) with hT
  have hsurj : LinearMap.range T = ⊤ := LinearMap.range_eq_top.2 fun φ => by
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
    obtain ⟨w, hw⟩ := hb.exists_pairing_eq (g := -1 - g) (h := g) (by ring) ψ
    refine ⟨w, LinearMap.ext fun v => ?_⟩
    show b g (-1 - g) w v = φ v
    rw [hb.2.2.2.1, hw, ← hψ]
    rfl
  have hker : LinearMap.ker T = orthogonal b L g := by
    ext x
    rw [mem_orthogonal_iff]
    refine ⟨fun hx h w hw => ?_, fun hx => LinearMap.ext fun v => hx _ v.1 v.2⟩
    by_cases hgh : g + h = -1
    · obtain rfl : h = -1 - g := by omega
      exact LinearMap.congr_fun hx ⟨w, hw⟩
    · rw [hb.2.2.1 g h hgh]
      rfl
  have := T.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, Subspace.dual_finrank_eq, hker] at this
  omega

/-- **In an odd symplectic space the Lagrangians are the isotropic subspaces of half the
dimension.** -/
theorem isLagrangianIn_top_iff_finrank (hb : IsOddSymplectic b) :
    (IsLagrangianIn b L fun _ => ⊤) ↔ (∀ g h, ∀ v ∈ L g, ∀ w ∈ L h, b g h v w = 0) ∧
      ∀ g, finrank ℝ (L g) + finrank ℝ (L (-1 - g)) = finrank ℝ (V g) := by
  have := hb.1
  constructor
  · intro hL
    refine ⟨fun g h v hv w hw => isotropic hL hv hw, fun g => ?_⟩
    have h := finrank_orthogonal hb L g
    rwa [← inf_top_eq (orthogonal b L g), (hL g).2] at h
  · rintro ⟨hiso, hdim⟩ g
    refine ⟨le_top, ?_⟩
    rw [inf_top_eq]
    refine (Submodule.eq_of_le_of_finrank_eq (fun x hx =>
      mem_orthogonal_iff.2 fun h w hw => hiso g h x hx w hw) ?_).symm
    have := finrank_orthogonal hb L g
    have := hdim g
    omega

end Lagrangian

/-! ### The shifted cotangent space -/

section Cotangent

variable (U : ℤ → Type) [∀ g, AddCommGroup (U g)] [∀ g, Module ℝ (U g)]

/-- The shifted cotangent space of `U`: the coordinate conjugate to one of degree `g` has degree
`-1 - g`. -/
abbrev Cotangent (g : ℤ) : Type := U g × Dual ℝ (U (-1 - g))

/-- The canonical form of the shifted cotangent space. -/
def cotangentForm (g h : ℤ) : Cotangent U g →ₗ[ℝ] Cotangent U h →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => v.2 (componentMap (V := U) (-1 - g) h w.1) +
      w.2 (componentMap (V := U) (-1 - h) g v.1))
    (fun v v' w => by simp only [Prod.snd_add, Prod.fst_add, LinearMap.add_apply, map_add]; ring)
    (fun c v w => by
      simp only [Prod.smul_snd, Prod.smul_fst, LinearMap.smul_apply, map_smul, smul_eq_mul]; ring)
    (fun v w w' => by simp only [Prod.snd_add, Prod.fst_add, LinearMap.add_apply, map_add]; ring)
    (fun c v w => by
      simp only [Prod.smul_snd, Prod.smul_fst, LinearMap.smul_apply, map_smul, smul_eq_mul]; ring)

/-- The conormal space of a graded subspace `C` of `U`. -/
def conormal (C : ∀ g, Submodule ℝ (U g)) (g : ℤ) : Submodule ℝ (Cotangent U g) :=
  (C g).prod (C (-1 - g)).dualAnnihilator

variable {U}

theorem componentMap_of_ne {k h : ℤ} (hh : h ≠ k) : componentMap (V := U) k h = 0 := dif_neg hh

/-- The canonical form has degree `-1`. -/
theorem cotangentForm_eq_zero {g h : ℤ} (hgh : g + h ≠ -1) : cotangentForm U g h = 0 := by
  refine LinearMap.ext₂ fun v w => ?_
  show v.2 _ + w.2 _ = 0
  rw [componentMap_of_ne (by omega), componentMap_of_ne (by omega)]
  simp

/-- A vector is read in its own degree without loss. -/
theorem componentMap_mem_iff {C : ∀ g, Submodule ℝ (U g)} {k h : ℤ} (hh : h = k) {u : U h} :
    componentMap (V := U) k h u ∈ C k ↔ u ∈ C h := by
  subst hh
  rw [componentMap_self, LinearMap.id_apply]

/-- **Conormal spaces are Lagrangian** in the shifted cotangent space: the zero section is that of
everything, the fibre over zero that of nothing. -/
theorem isLagrangianIn_conormal (C : ∀ g, Submodule ℝ (U g)) :
    IsLagrangianIn (cotangentForm U) (conormal U C) fun _ => ⊤ := by
  refine fun g => ⟨le_top, ?_⟩
  rw [inf_top_eq]
  ext ⟨u, φ⟩
  rw [mem_orthogonal_iff, conormal, Submodule.mem_prod, Submodule.mem_dualAnnihilator]
  constructor
  · intro h
    refine ⟨?_, fun w hw => ?_⟩
    · have hu : ∀ ψ ∈ (C (-1 - (-1 - g))).dualAnnihilator,
          ψ (componentMap (V := U) (-1 - (-1 - g)) g u) = 0 := fun ψ hψ => by
        have := h (-1 - g) (0, ψ) ⟨Submodule.zero_mem _, hψ⟩
        simpa [cotangentForm] using this
      rw [← Submodule.mem_dualCoannihilator, Subspace.dualAnnihilator_dualCoannihilator_eq] at hu
      exact (componentMap_mem_iff (by omega)).1 hu
    · have := h (-1 - g) (w, 0) ⟨hw, Submodule.zero_mem _⟩
      simpa [cotangentForm] using this
  · rintro ⟨hu, hφ⟩ h ⟨w, ψ⟩ ⟨hw, hψ⟩
    rw [SetLike.mem_coe, Submodule.mem_dualAnnihilator] at hψ
    by_cases hgh : g + h = -1
    · show φ _ + ψ _ = 0
      rw [hφ _ ((componentMap_mem_iff (by omega)).2 hw),
        hψ _ ((componentMap_mem_iff (by omega)).2 hu), add_zero]
    · rw [cotangentForm_eq_zero hgh]
      rfl

/-- The shifted cotangent space of a finite-dimensional graded space is odd symplectic. -/
theorem isOddSymplectic_cotangentForm (hU : ∀ g, FiniteDimensional ℝ (U g))
    (hfin : {g | Nontrivial (U g)}.Finite) : IsOddSymplectic (cotangentForm U) := by
  refine ⟨fun g => inferInstance, ?_, fun g h => cotangentForm_eq_zero, fun g h v w =>
    add_comm _ _, fun g v hv => ?_⟩
  · refine (hfin.union (hfin.image fun g => -1 - g)).subset fun g hg => ?_
    by_contra hne
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, not_or, not_exists, not_and,
      not_nontrivial_iff_subsingleton] at hne
    have h1 := hne.1
    have h2 : Subsingleton (U (-1 - g)) := by
      by_contra h
      exact hne.2 _ (not_subsingleton_iff_nontrivial.1 h) (by ring)
    exact not_subsingleton_iff_nontrivial.2 hg inferInstance
  · have h1 := (isLagrangianIn_conormal (fun _ => ⊤ : ∀ g, Submodule ℝ (U g)) g).2
    have h2 := (isLagrangianIn_conormal (fun _ => ⊥ : ∀ g, Submodule ℝ (U g)) g).2
    have hv' : ∀ L, v ∈ orthogonal (cotangentForm U) L g := fun L =>
      mem_orthogonal_iff.2 fun h w _ => hv h w
    have h3 := h1.le ⟨hv' _, trivial⟩
    have h4 := h2.le ⟨hv' _, trivial⟩
    refine Prod.ext ((Submodule.mem_bot ℝ).1 h4.1) ?_
    have := h3.2
    rwa [SetLike.mem_coe, Submodule.dualAnnihilator_top, Submodule.mem_bot] at this

end Cotangent

/-! ### A fibre integral -/

section Fibre

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
  {b Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)} {ħ : ℝ}
  (hb : IsOddSymplectic b) (hb₀ : IsOddSymplectic b₀)
  (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)

include hb hb₀ hΦ in
/-- **The source's product of odd symplectic spaces**: the image of a map preserving the forms and
its orthogonal, with the sum of the two forms. -/
theorem fibre_product (g : ℤ) :
    IsCompl (LinearMap.range (Φ g)) (orthogonal b (fun k => LinearMap.range (Φ k)) g) ∧
      ∀ h, ∀ x, ∀ v ∈ orthogonal b (fun k => LinearMap.range (Φ k)) g, ∀ y,
        ∀ w ∈ orthogonal b (fun k => LinearMap.range (Φ k)) h,
          b g h (Φ g x + v) (Φ h y + w) = b₀ g h x y + b g h v w := by
  refine ⟨hb.isCompl_orthogonal_range hb₀ hΦ (fun g v => ?_) g, fun h x v hv y w hw => ?_⟩
  · rw [mem_orthogonal_iff]
    exact ⟨fun h k y => h k _ ⟨y, rfl⟩, fun h k w ⟨y, hy⟩ => hy ▸ h k y⟩
  · have h1 := mem_orthogonal_iff.1 hv h _ ⟨y, rfl⟩
    have h2 := mem_orthogonal_iff.1 hw g _ ⟨x, rfl⟩
    rw [hb.2.2.2.1] at h2
    simp only [map_add, LinearMap.add_apply, hΦ, h1, h2]
    ring

/-- The vectors `e` of a fibre integral over a Lagrangian of the orthogonal of the image are
orthogonal to the image and to each other. -/
theorem fibre_frame (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k))) {m : ℕ}
    {e : Fin m → Σ g, V g} (he : ∀ r, (e r).2 ∈ L (e r).1) (r s : Fin m) :
    (∀ k x, b (e r).1 k (e r).2 (Φ k x) = 0) ∧ b (e r).1 (e s).1 (e r).2 (e s).2 = 0 :=
  ⟨fun k x => mem_orthogonal_iff.1 ((hL _).1 (he r)) k _ ⟨x, rfl⟩,
    mem_orthogonal_iff.1 ((hL _).2.symm.le (he r)).1 _ _ (he s)⟩

/-- On `L` the quadratic function `S` is `i/ħ` times the form `Q`, graded symmetric and
nondegenerate there. -/
def IsWeight (L : ∀ g, Submodule ℝ (V g)) (Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (ħ : ℝ)
    (S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ) : Prop :=
  (S ∈ formalFunctionals _ ℂ ∧ HasDegree 0 S ∧ ∀ l, l.length ≠ 2 → S l = 0) ∧
    (∀ g h, ∀ x ∈ L g, ∀ y ∈ L h,
      S [leftPoint B x, leftPoint B y] = Complex.I / ħ * (Q g h x y : ℂ)) ∧
    (∀ g h x y, Q g h x y ≠ 0 → Even (g + h)) ∧
    (∀ g h x y, Q g h x y = koszulSign ℝ g h * Q h g y x) ∧
    ∀ g, ∀ x ∈ L g, (∀ h, ∀ w ∈ L h, Q g h x w = 0) → x = 0

include hb hb₀ hΦ in
/-- **The fibre integral of a half-density `T exp S`** over a Lagrangian on which `S` is
nondegenerate exists, is unique and is a half-density. -/
theorem existsUnique_isPushforward
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k))) (hħ : ħ ≠ 0)
    {S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ} (hS : IsWeight L Q ħ S)
    {T : GradedBasis V → ℂ} (hT : IsHalfDensity T) :
    ∃ Ψ₀, IsHalfDensity Ψ₀ ∧ ∀ Ψ,
      IsPushforward b Φ L (fun g h x y => Q g h x y) ħ (fun v => T v • exp S) Ψ ↔ Ψ = Ψ₀ := by
  obtain ⟨⟨hmem, hdeg, h2⟩, hQS, heven, hsymm, hnd⟩ := hS
  have hQ : IsEvenForm fun g h x y => Q g h x y :=
    ⟨Q, fun _ _ _ _ => rfl, fun g h x y => ⟨hsymm g h x y, heven g h x y⟩⟩
  have hΨ : IsHalfDensity fun v => T v • exp S := fun v w =>
    (congrArg (· • exp S) (hT v w)).trans (smul_assoc _ _ _)
  obtain ⟨Ψ₀, h⟩ := exists_isPushforward_exp (Q := fun g h x y => Q g h x y) hb hb₀ hΦ hL hħ hmem
    hdeg h2 hQS hnd hQ hΨ T fun _ => rfl
  exact ⟨Ψ₀, h.isHalfDensity, fun Ψ => ⟨h.unique, fun h' => h' ▸ h⟩⟩

include hb hb₀ hΦ in
/-- **The fibre integral is a chain map**: for a polynomial `P` the integral of the Laplacian of
`T exp S P` is the Laplacian of the integral of `T exp S P`. -/
theorem exists_isPushforward_laplacian
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k))) (hħ : ħ ≠ 0)
    {S P : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ} (hS : IsWeight L Q ħ S)
    (hP : P ∈ formalFunctionals _ ℂ) {n : ℕ} (hn : ∀ l, n < l.length → P l = 0)
    {T : GradedBasis V → ℂ} (hT : IsHalfDensity T) :
    ∃ Ψ₀, ∀ Ψ,
      (IsPushforward b Φ L (fun g h x y => Q g h x y) ħ (fun v => T v • mul (exp S) P) Ψ ↔
        Ψ = Ψ₀) ∧
      (IsPushforward b Φ L (fun g h x y => Q g h x y) ħ
        (fun v => laplacian b (T v • mul (exp S) P)) Ψ ↔ Ψ = fun u => laplacian b₀ (Ψ₀ u)) := by
  obtain ⟨⟨hmem, hdeg, h2⟩, hQS, heven, hsymm, hnd⟩ := hS
  have hQ : IsEvenForm fun g h x y => Q g h x y :=
    ⟨Q, fun _ _ _ _ => rfl, fun g h x y => ⟨hsymm g h x y, heven g h x y⟩⟩
  obtain ⟨Ψ₀, h⟩ := FurtherNotions.FibreStokes.exists_isPushforward_exp_mul
    (Q := fun g h x y => Q g h x y) (T := T) hb hb₀ hΦ hL hħ hmem hdeg h2 hQS hP hn hQ hT hnd
  have h' := FurtherNotions.FibreStokes.isPushforward_laplacian hb hb₀ hΦ hL hħ hmem hdeg h2 hQS hP hn h
  simp only [laplacian_smul hb] at h' ⊢
  exact ⟨Ψ₀, fun Ψ => ⟨⟨h.unique, fun e => e ▸ h⟩, h'.unique, fun e => e ▸ h'⟩⟩

end Fibre

section Frames

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)}
  {Q : ∀ g h, V g → V h → ℝ} {ħ : ℝ}
  {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
  {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ}

/-- **One frame is enough**: for a positive number `ħ` the fibre integral computed in one frame for
each basis is the fibre BV integral `IsBVPushforward` computed in all of them, the sum of the
stationary phase series. -/
theorem isPushforward_iff_isBVPushforward (hħ : 0 < ħ) :
    IsPushforward b Φ L Q ħ Ψ Ψ₀ ↔ IsBVPushforward b Φ L Q (√ħ : ℂ) Ψ Ψ₀ := by
  refine ⟨fun h => h.isBVPushforward hħ, fun ⟨hs₀, hb, hb₀, hL, hQ, hΨ, hmem, hframe, h⟩ =>
    ⟨hb, hb₀, hL, hQ, hΨ, hmem, fun u => ?_⟩⟩
  have hs : (√ħ : ℂ) ^ 2 = ħ := by rw [← Complex.ofReal_pow, Real.sq_sqrt hħ.le]
  obtain ⟨Q', hQ', hQ⟩ := hQ
  obtain ⟨m, e, f, v, hf⟩ := hframe u
  obtain ⟨q, hq, g, hg, hgeq, hsum⟩ := h u m e f v hf
  have hq' : (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) = (q : Matrix (Fin m) (Fin m) ℝ) :=
    funext fun r => funext fun s => (hq r s).symm
  have hpar (r s : Fin m) (hrs : q r s ≠ 0) : Even ((e r).1 + (e s).1) :=
    (hQ _ _ _ _).2 (by rwa [← hQ', ← hq])
  have hsymm (r s : Fin m) : q r s = koszulSign ℝ (e r).1 (e s).1 * q s r := by
    rw [hq, hq, hQ', hQ', (hQ _ _ _ _).1]
  set σ : ℤ := ∑ r, ((e r).1.negOnePow : ℤ)
  have hterm (l : List ((GradedSpace.ofDegrees V₀).prod B).Point) (k : ℕ) :
      gaussianIntegral (fun r => (e r).1) q 1 • ((√ħ : ℂ) ^ (2 * k + σ) *
        (expectationValue _ q _ g l).coeff k) = gaussianNormalisation (fun r => (e r).1) q ħ *
          ((Complex.I * ħ / 2) ^ k / (k.factorial : ℂ) * (contraction (fun r => (e r).1) q _)^[k] g
            (l.map fun x => ⟨Sum.inl x.1, x.2⟩)) := by
    rw [gaussianIntegral_eq_of_det_ne_zero one_pos hpar hsymm q.det_ne_zero,
      gaussianNormalisation_eq_mul_zpow hħ
        (even_card_odd_of_det_ne_zero hpar hsymm q.det_ne_zero), zpow_add₀ hs₀, _root_.zpow_mul,
      zpow_ofNat, hs, zpow_natCast, smul_eq_mul, coeff_expectationValue, mul_div_right_comm,
      mul_pow]
    ring
  simp only [hterm] at hsum
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  refine ⟨m, e, f, v, g, h1, h2, h3, h4, h5, ?_, hg, ?_, fun l => ?_, funext fun l => ?_⟩
  · rw [hq']
    exact q.det_ne_zero
  · rw [hq']
    refine (comap_fibreMap e (hmem v)).symm.trans (hgeq.trans (congrArg (mul · g)
      ((exponential_eq_exp _).trans (congrArg exp (funext fun k => ?_)))))
    rw [hs, smul_eq_mul]
    unfold lineQuadratic
    split
    · exact mul_right_comm _ _ _
    · exact zero_mul _
  · rw [hq']
    exact (summable_mul_left_iff (gaussianNormalisation_ne_zero (deg := fun r => (e r).1) hħ.ne'
      hpar q.det_ne_zero)).1 (hsum l).summable
  · rw [hq']
    exact (hsum l).tsum_eq.symm.trans tsum_mul_left

end Frames

/-! ### A line -/

/-- The parameter `y`. -/
@[reducible] def parameter : GradedSpace.{0} := lineSpace fun _ : Unit => (0 : ℤ)

/-- The coordinates `(x, y)` of a point: that of degree zero and the parameter. -/
def coordinates : ((GradedSpace.ofDegrees pair).prod parameter).Point → ℝ × ℝ
  | ⟨Sum.inl g, v⟩ => (if g.down = 0 then ∑ i, (show pair g.down from v) i else 0, 0)
  | ⟨Sum.inr _, y⟩ => (0, (show ℝ from y))

/-- The exponent `i/ħ (a x² / 2 + c x y)`. -/
def exponent (a c ħ : ℝ) : List ((GradedSpace.ofDegrees pair).prod parameter).Point → ℂ
  | [p, q] => Complex.I / ħ * ((a * (coordinates p).1 * (coordinates q).1 +
      c * ((coordinates p).1 * (coordinates q).2 + (coordinates p).2 * (coordinates q).1) : ℝ) : ℂ)
  | _ => 0

/-- The half-density `√(dx dξ) exp (i/ħ (a x² / 2 + c x y))`. -/
def density (a c ħ : ℝ) (v : GradedBasis pair) :
    List ((GradedSpace.ofDegrees pair).prod parameter).Point → ℂ :=
  ((|berezinian standard v| ^ (1 / 2 : ℝ) : ℝ) : ℂ) • exp (exponent a c ħ)

/-- The coefficient of the quadratic form on the line. -/
def weight (a : ℝ) (g h : ℤ) : pair g →ₗ[ℝ] pair h →ₗ[ℝ] ℝ :=
  if g = 0 ∧ h = 0 then
    a • LinearMap.mk₂ ℝ (fun v w => (∑ i, v i) * ∑ j, w j)
      (fun v v' w => by simp [Finset.sum_add_distrib, add_mul])
      (fun c v w => by simp [← Finset.mul_sum, mul_assoc])
      (fun v w w' => by simp [Finset.sum_add_distrib, mul_add])
      (fun c v w => by simp [← Finset.mul_sum, mul_left_comm])
  else 0

/-- The value of the parameter. -/
def parameterValue : ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℝ
  | ⟨Sum.inl _, _⟩ => 0
  | ⟨Sum.inr _, y⟩ => (show ℝ from y)

/-- The exponent `-i c² y² / 2aħ` left on the parameter. -/
def effective (a c ħ : ℝ) : List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ
  | [p, q] => -(Complex.I / ħ) * ((c ^ 2 / a * (parameterValue p * parameterValue q) : ℝ) : ℂ)
  | _ => 0

/-- The Gaussian factor times the exponential of the effective exponent. -/
def integrated (a c ħ : ℝ) (_ : GradedBasis Zero) :
    List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ :=
  gaussianNormalisation ![0] !![a] ħ • exp (effective a c ħ)

/-- The coordinates add. -/
theorem coordinates_add (i : ((GradedSpace.ofDegrees pair).prod parameter).Index)
    (v w : ((GradedSpace.ofDegrees pair).prod parameter).space i) :
    coordinates ⟨i, v + w⟩ = coordinates ⟨i, v⟩ + coordinates ⟨i, w⟩ := by
  match i with
  | Sum.inl ⟨g⟩ =>
      by_cases hg : g = 0
      · simp [coordinates, hg]
        exact Finset.sum_add_distrib
      · simp [coordinates, hg]
  | Sum.inr _ => exact Prod.ext (add_zero (0 : ℝ)).symm rfl

/-- The coordinates are homogeneous. -/
theorem coordinates_smul (i : ((GradedSpace.ofDegrees pair).prod parameter).Index) (r : ℝ)
    (v : ((GradedSpace.ofDegrees pair).prod parameter).space i) :
    coordinates ⟨i, r • v⟩ = r • coordinates ⟨i, v⟩ := by
  match i with
  | Sum.inl ⟨g⟩ =>
      by_cases hg : g = 0
      · simp [coordinates, hg]
        exact (Finset.mul_sum _ _ _).symm
      · simp [coordinates, hg]
  | Sum.inr _ => exact Prod.ext (mul_zero r).symm rfl

/-- A point with a coordinate has degree zero. -/
theorem degree_eq_zero (p : ((GradedSpace.ofDegrees pair).prod parameter).Point)
    (h : coordinates p ≠ 0) : ((GradedSpace.ofDegrees pair).prod parameter).degree p.1 = 0 := by
  obtain ⟨⟨g⟩ | i, v⟩ := p
  · by_contra hg
    exact h (Prod.ext (if_neg hg) rfl)
  · rfl

/-- The exponent is a formal function. -/
theorem exponent_mem (a c ħ : ℝ) : exponent a c ħ ∈
    formalFunctionals ((GradedSpace.ofDegrees pair).prod parameter) ℂ := by
  refine ⟨fun pre post i v w => ?_, fun pre post i r v => ?_, fun pre post x y => ?_⟩
  · rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨q, _ | ⟨q', post⟩⟩ <;>
      simp [exponent, coordinates_add] <;> ring
  · rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨q, _ | ⟨q', post⟩⟩ <;>
      simp [exponent, coordinates_smul] <;> ring
  · rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨q, post⟩ <;>
      simp [exponent]
    by_cases h : coordinates x = 0
    · simp [h]
    · rw [degree_eq_zero x h, koszulSign_zero_left, one_mul]
      ring

/-- The exponent is even. -/
theorem twist_exponent (a c ħ : ℝ) (b : ℤ) : twist b (exponent a c ħ) = exponent a c ħ := by
  funext l
  rcases l with _ | ⟨p, _ | ⟨q, _ | ⟨z, l⟩⟩⟩
  · simp [twist, exponent]
  · simp [twist, exponent]
  · by_cases hp : coordinates p = 0
    · simp [twist, exponent, hp]
    by_cases hq : coordinates q = 0
    · simp [twist, exponent, hq]
    simp [twist, GradedSpace.listDegree, degree_eq_zero p hp, degree_eq_zero q hq]
  · simp [twist, exponent]

/-- The exponent is quadratic. -/
theorem exponent_of_length_ne (a c ħ : ℝ)
    (l : List ((GradedSpace.ofDegrees pair).prod parameter).Point) (hl : l.length ≠ 2) :
    exponent a c ħ l = 0 := by
  match l with
  | [] | [_] | _ :: _ :: _ :: _ => rfl
  | [_, _] => simp at hl

/-- The unit vector of a degree. -/
def unit (g : ℤ) : Σ g, pair g := ⟨g, fun _ => 1⟩

/-- The standard vectors are the unit vectors. -/
theorem standard_apply (k : ℤ) (i : Fin (finrank ℝ (pair k))) : standard k i = fun _ => 1 := by
  funext j
  have : Subsingleton (Fin (OddSymplecticSanity.dim k)) :=
    Fin.subsingleton_iff_le_one.2 (by unfold OddSymplecticSanity.dim; split_ifs <;> omega)
  simp [standard, Subsingleton.elim (Fin.cast (finrank_fin_fun ℝ) i) j]

/-- The image of a parameter in the pair and the parameter. -/
theorem fibreInclusion_apply_parameter (p : ((GradedSpace.ofDegrees Zero).prod parameter).Point) :
    ∃ p', coordinates p' = (0, parameterValue p) ∧
      (fibreInclusion (B := parameter) zeroMap ![unit 0]).apply
        (parameterPoint (fun r => ((![unit 0] : Fin 1 → Σ g, pair g) r).1) _ p) = [p'] := by
  obtain ⟨⟨g⟩ | i, v⟩ := p
  · exact ⟨⟨Sum.inl g, zeroMap g.down v⟩, Prod.ext
      (by simp [coordinates, zeroMap]; exact fun _ => Finset.sum_eq_zero fun _ _ => rfl) rfl, rfl⟩
  · exact ⟨⟨Sum.inr i, v⟩, rfl, rfl⟩

/-- The Berezinian of a basis to itself is one. -/
theorem berezinian_standard : berezinian standard standard = 1 := by
  rw [OddSymplecticSanity.berezinian_eq, Basis.det_self, Basis.det_self]
  norm_num

/-- The pair restricts to an odd symplectic form on the zero space. -/
theorem isOddSymplectic_zero :
    IsOddSymplectic fun g h => (form g h).compl₁₂ (zeroMap g) (zeroMap h) :=
  ⟨fun _ => inferInstance, Set.finite_empty.subset fun _ h => not_nontrivial PUnit h,
    fun g h _ => LinearMap.ext₂ fun v w => by simp [zeroMap], fun g h v w => by simp [zeroMap],
    fun g v _ => Subsingleton.elim _ _⟩

/-- The line of degree zero is Lagrangian in the orthogonal of the zero space. -/
theorem isLagrangianIn_orthogonal_zeroMap :
    IsLagrangianIn form zeroLine (orthogonal form fun k => LinearMap.range (zeroMap k)) := by
  rw [show (fun g => LinearMap.range (zeroMap g)) = fun _ => ⊥ from
    funext fun g => LinearMap.range_zero, orthogonal_bot]
  exact isLagrangianIn_zeroLine

/-- The quadratic form is even and symmetric. -/
theorem isEvenForm_weight (a : ℝ) : IsEvenForm fun g h x y => weight a g h x y := by
  refine ⟨weight a, fun _ _ _ _ => rfl, fun g h x y => ⟨?_, fun hne => ?_⟩⟩
  · by_cases hgh : g = 0 ∧ h = 0
    · obtain ⟨rfl, rfl⟩ := hgh
      simp [weight, mul_comm]
    · simp [weight, hgh, mt And.symm hgh]
  · by_cases hgh : g = 0 ∧ h = 0
    · simp [hgh.1, hgh.2]
    · simp [weight, hgh] at hne

/-- **The frame of the unit vectors.** -/
theorem isAdapted_unit (u : GradedBasis Zero) :
    IsAdapted form zeroMap zeroLine u ![unit 0] ![unit (-1)] standard := by
  refine ⟨fun r => ?_, fun k => ?_, fun r => ?_, fun r s => ?_, fun k x => ⟨?_, ?_⟩⟩
  · fin_cases r
    exact trivial
  · by_cases hk : k = 0
    · subst hk
      refine le_antisymm le_top fun x _ => ?_
      have hx : x = x ⟨0, Nat.one_pos⟩ • (fun _ => 1 : pair 0) := by
        funext i
        rw [Subsingleton.elim (α := Fin 1) i ⟨0, Nat.one_pos⟩]
        simp
      rw [hx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · rw [zeroLine, if_neg hk, Submodule.span_eq_bot]
      rintro x ⟨r, hr⟩
      fin_cases r
      exact absurd (congrArg Sigma.fst hr).symm hk
  · rw [show (fun k => LinearMap.range (zeroMap k)) = fun _ => ⊥ from
      funext fun k => LinearMap.range_zero, orthogonal_bot]
    trivial
  · fin_cases r; fin_cases s
    show form 0 (-1) (fun _ => 1) (fun _ => 1) = 1
    simp [form]
  · rintro ⟨i, rfl⟩
    rw [standard_apply]
    by_cases hk : k = 0
    · subst hk
      exact Or.inr (Or.inl ⟨0, rfl⟩)
    · by_cases hk' : k = -1
      · subst hk'
        exact Or.inr (Or.inr ⟨0, rfl⟩)
      · exact (Fin.cast ((finrank_fin_fun ℝ).trans (if_neg (not_or.2 ⟨hk, hk'⟩))) i).elim0
  · rintro (⟨i, -⟩ | ⟨r, hr⟩ | ⟨r, hr⟩)
    · exact (Fin.cast Module.finrank_zero_of_subsingleton i).elim0
    · fin_cases r
      obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 hr
      obtain rfl := eq_of_heq hx
      exact ⟨⟨0, by rw [finrank_fin_fun]; exact Nat.one_pos⟩, standard_apply _ _⟩
    · fin_cases r
      obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 hr
      obtain rfl := eq_of_heq hx
      exact ⟨⟨0, by rw [finrank_fin_fun]; exact Nat.one_pos⟩, standard_apply _ _⟩

/-- The weight on the unit vector. -/
theorem weight_unit (a : ℝ) : (fun r s => weight a ((![unit 0] : Fin 1 → Σ g, pair g) r).1
    ((![unit 0] : Fin 1 → Σ g, pair g) s).1 ((![unit 0] : Fin 1 → Σ g, pair g) r).2
    ((![unit 0] : Fin 1 → Σ g, pair g) s).2 : Matrix (Fin 1) (Fin 1) ℝ) = !![a] := by
  ext r s
  fin_cases r; fin_cases s
  show weight a 0 0 (fun _ => 1) (fun _ => 1) = a
  simp [weight]

/-- The degree of the unit vector. -/
theorem degree_unit : (fun r => ((![unit 0] : Fin 1 → Σ g, pair g) r).1) = ![0] :=
  funext fun r => by fin_cases r; rfl

/-- **The fibre integral over the line**, from the cofactor of the weight in the frame of the unit
vectors. -/
theorem isPushforward_iff_cofactor {a ħ : ℝ} (ha : a ≠ 0)
    {Ψ : GradedBasis pair → List ((GradedSpace.ofDegrees pair).prod parameter).Point → ℂ}
    (hΨ : IsHalfDensity Ψ) (hmem : ∀ v, Ψ v ∈ formalFunctions _ ℂ)
    {g : List (((GradedSpace.ofDegrees Zero).prod parameter).prod
      (lineSpace fun r => ((![unit 0] : Fin 1 → Σ g, pair g) r).1)).Point → ℂ}
    (hg : g ∈ formalFunctions _ ℂ)
    (hgeq : comap (fibreInclusion zeroMap ![unit 0]) (Ψ standard) =
      mul (exp (lineQuadratic _ !![a] (Complex.I / ħ) _)) g)
    {Ψ₀ : GradedBasis Zero → List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ} :
    IsPushforward form zeroMap zeroLine (fun g h x y => weight a g h x y) ħ Ψ Ψ₀ ↔
      (∀ l, Summable (wickTerm _ !![a] ħ _ g l)) ∧
      Ψ₀ = fun _ => gaussianNormalisation ![0] !![a] ħ • gaussianExpectation _ !![a] ħ _ g := by
  have hw := weight_unit a
  have hN : gaussianNormalisation (fun r => ((![unit 0] : Fin 1 → Σ g, pair g) r).1) !![a] ħ =
      gaussianNormalisation ![0] !![a] ħ := congrArg (gaussianNormalisation · _ _) degree_unit
  have key : ∀ hs : (∀ l, Summable (wickTerm _ !![a] ħ _ g l)),
      IsPushforward form zeroMap zeroLine (fun g h x y => weight a g h x y) ħ Ψ
        fun _ => gaussianNormalisation ![0] !![a] ħ • gaussianExpectation _ !![a] ħ _ g := by
    refine fun hs => ⟨OddSymplecticSanity.isOddSymplectic_pair, isOddSymplectic_zero,
      isLagrangianIn_orthogonal_zeroMap, isEvenForm_weight a, hΨ, hmem, fun u => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := isAdapted_unit u
    refine ⟨1, _, _, _, g, h1, h2, h3, h4, h5, ?_⟩
    rw [hw, hN]
    exact ⟨by simpa, hg, hgeq, hs, rfl⟩
  refine ⟨fun h => ?_, fun ⟨hs, hΨ₀⟩ => hΨ₀ ▸ key hs⟩
  obtain ⟨-, g', -, hg', hs⟩ := h.exists_cofactor (isAdapted_unit fun _ => Module.finBasis ℝ _)
    (q' := !![a]) fun r s => (congrFun (congrFun hw r) s).symm
  obtain rfl : g' = g := eq_of_exp_mul_eq
    (fun c => twist_lineQuadratic (fun r s _ => by fin_cases r; fin_cases s; decide) _ c)
    (hg'.symm.trans hgeq)
  exact ⟨hs, (key hs).unique h⟩

/-- **Completing the square is the fibre integral.** -/
theorem isPushforward_density {a c ħ : ℝ} (ha : a ≠ 0) (hħ : ħ ≠ 0) :
    IsPushforward form zeroMap zeroLine (fun g h x y => weight a g h x y) ħ (density a c ħ)
      (integrated a c ħ) := by
  set e : Fin 1 → Σ g, pair g := ![unit 0] with he
  set q : Matrix (Fin 1) (Fin 1) ℝ := !![a] with hqa
  obtain ⟨g, hgmem, hg, hfin, hE⟩ := exists_cofactor_exp (B := parameter) (q := q) zeroMap e ħ
    (exponent_mem a c ħ) (twist_exponent a c ħ) (exponent_of_length_ne a c ħ) (fun r s => by
      fin_cases r; fin_cases s
      show exponent a c ħ [leftPoint parameter (g := 0) (fun _ => 1),
        leftPoint parameter (g := 0) (fun _ => 1)] = Complex.I / ħ * (a : ℂ)
      simp [exponent, leftPoint, coordinates]) (by simpa [hqa])
    (fun r s _ => by fin_cases r; fin_cases s; simp [he, unit])
    (fun r s => by fin_cases r; fin_cases s; simp [he, unit]) 1
  refine (isPushforward_iff_cofactor (Ψ := density a c ħ) ha
    (isHalfDensity_extend OddSymplecticSanity.isOddSymplectic_pair.2.1 _ _)
    (fun v => Submodule.smul_mem _ _ (exp_mem (exponent_mem a c ħ))) hgmem
    ((congrArg (comap _) (by simp [density, berezinian_standard])).trans hg)).2
    ⟨hfin, funext fun u => ?_⟩
  rw [integrated, hE, one_smul]
  refine congrArg (fun t => gaussianNormalisation ![0] q ħ • exp t) (funext fun l => ?_)
  set f := comap (fibreInclusion zeroMap e) (exponent a c ħ) -
    lineQuadratic (fun r => (e r).1) q (Complex.I / ħ) _ with hf
  set pp :=
    parameterPoint (fun r => (e r).1) ((GradedSpace.ofDegrees Zero).prod parameter) with hpp
  set line := linePoint (fun r => (e r).1) ((GradedSpace.ofDegrees Zero).prod parameter)
    0 with hline
  have hlen : ∀ l, l.length ≠ 2 → f l = 0 := fun l hl => by
    rw [hf, Pi.sub_apply, comap_of_length_ne _ (exponent_of_length_ne a c ħ) l hl,
      lineQuadratic_of_length_ne _ l hl, sub_zero]
  have hcross : ∀ p, f [line, pp p] = Complex.I / ħ * ((c * parameterValue p : ℝ) : ℂ) := by
    intro p
    obtain ⟨p', hp', hap⟩ := fibreInclusion_apply_parameter p
    rw [hf, Pi.sub_apply, hline, comap_cons, fibreInclusion_apply_linePoint]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, comap_cons]
    rw [show (fibreInclusion (B := parameter) zeroMap e).apply (pp p) = [p'] from hap]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, comap_nil]
    show exponent a c ħ [leftPoint parameter (e 0).2, p'] - 0 = _
    have h0 : coordinates (leftPoint parameter (e 0).2) = (1, 0) := by
      show coordinates (leftPoint parameter (g := 0) (fun _ => (1 : ℝ))) = _
      simp [coordinates, leftPoint]
    simp [exponent, h0, hp']
  show effective a c ħ l = (f + (Complex.I * ħ / 2) • sourceSquare q f) (l.map pp)
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  erw [sourceSquare_map]
  rcases l with _ | ⟨p, _ | ⟨p₂, _ | ⟨p₃, l⟩⟩⟩
  · simp [effective, mul, splits, twist, hlen]
  · simp [effective, mul, splits, twist, hlen]
  · obtain ⟨x, hx, hax⟩ := fibreInclusion_apply_parameter p
    obtain ⟨y, hy, hay⟩ := fibreInclusion_apply_parameter p₂
    have hpar : f [pp p, pp p₂] = 0 := by
      rw [hf, Pi.sub_apply, comap_cons,
        show (fibreInclusion (B := parameter) zeroMap e).apply (pp p) = [x] from hax]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, comap_cons]
      rw [show (fibreInclusion (B := parameter) zeroMap e).apply (pp p₂) = [y] from hay]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, comap_nil]
      show exponent a c ħ [x, y] - 0 = 0
      simp [exponent, hx, hy]
    have hc :
        ∀ t, f [linePoint (fun r => (e r).1) ((GradedSpace.ofDegrees Zero).prod parameter) t,
          pp p] = Complex.I / ħ * ((c * parameterValue p : ℝ) : ℂ) ∧
        f [linePoint (fun r => (e r).1) ((GradedSpace.ofDegrees Zero).prod parameter) t, pp p₂] =
          Complex.I / ħ * ((c * parameterValue p₂ : ℝ) : ℂ) := fun t => by
      obtain rfl : t = 0 := Subsingleton.elim t 0
      exact ⟨hcross p, hcross p₂⟩
    have hd : (e 0).1 = 0 := rfl
    simp only [hpp] at hc hpar
    simp [effective, mul, splits, hlen, hc, hd, hqa, Matrix.inv_subsingleton,
      GradedSpace.listDegree, twist_zero]
    rw [hpp, hpar, zero_add]
    have hk : koszulSign ℂ (((GradedSpace.ofDegrees Zero).prod parameter).degree p.1)
        (((GradedSpace.ofDegrees Zero).prod parameter).degree p₂.1) * (parameterValue p : ℂ) =
          parameterValue p := by
      obtain ⟨g' | i, v⟩ := p
      · exact (mul_zero _).trans (Complex.ofReal_zero).symm
      · exact (congrArg (· * _) (koszulSign_zero_left _)).trans (one_mul _)
    have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    generalize koszulSign ℂ (((GradedSpace.ofDegrees Zero).prod parameter).degree p.1)
      (((GradedSpace.ofDegrees Zero).prod parameter).degree p₂.1) = K at hk ⊢
    field_simp
    linear_combination (-(Complex.I ^ 2 * (c : ℂ) ^ 2 * parameterValue p₂)) * hk +
      (-2 * (c : ℂ) ^ 2 * parameterValue p * parameterValue p₂) * Complex.I_sq
  · have hm : ∀ F G : List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ,
        (∀ k, k.length ≠ 1 → F k = 0) →
        (∀ k, k.length ≠ 1 → G k = 0) → mul F G (p :: p₂ :: p₃ :: l) = 0 := fun F G hF hG =>
      List.sum_eq_zero fun z hz => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hz
        have := (length_and_degree_of_mem_splits hs).1
        by_cases h1 : s.1.length = 1
        · rw [hG s.2.1 (by simp at this; omega), mul_zero, mul_zero]
        · rw [hF s.1 h1, zero_mul, mul_zero]
    rw [show effective a c ħ (p :: p₂ :: p₃ :: l) = 0 from rfl, hlen _ (by simp),
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => ?_, mul_zero, add_zero]
    exact mul_eq_zero_of_right _ (hm _ _
      (fun k hk => mul_eq_zero_of_right _ (hlen _ (by simpa using hk)))
      fun k hk => hlen _ (by simpa using hk))

/-- Twice that is not the fibre integral. -/
theorem not_isPushforward_double {a c ħ : ℝ} (ha : a ≠ 0) (hħ : ħ ≠ 0) :
    ¬ IsPushforward form zeroMap zeroLine (fun g h x y => weight a g h x y) ħ (density a c ħ)
      (fun u => (2 : ℂ) • integrated a c ħ u) := by
  intro h
  have h1 := congrFun (congrFun ((isPushforward_density ha hħ).unique h) fun _ =>
    Module.finBasis ℝ _) []
  simp only [integrated, Pi.smul_apply, smul_eq_mul, exp_nil, mul_one] at h1
  have hN : gaussianNormalisation ![0] !![a] ħ ≠ 0 := by
    rw [gaussianNormalisation_one]
    simp [ha, hħ, Real.pi_ne_zero]
  exact hN (by linear_combination h1)

/-! ### Functions of the even coordinate -/

/-- The coordinate of a point of the line. -/
def lineHeight {W : GradedSpace.{0}} {deg : Fin 1 → ℤ} : (W.prod (lineSpace deg)).Point → ℝ
  | ⟨Sum.inl _, _⟩ => 0
  | ⟨Sum.inr _, t⟩ => (show ℝ from t)

/-- The even coordinate of a point of the pair. -/
def height (p : ((GradedSpace.ofDegrees pair).prod parameter).Point) : ℝ := (coordinates p).1

/-- A point with a height is even. -/
theorem degree_of_height_ne (p : ((GradedSpace.ofDegrees pair).prod parameter).Point)
    (hp : height p ≠ 0) : ((GradedSpace.ofDegrees pair).prod parameter).degree p.1 = 0 :=
  degree_eq_zero p fun h => hp (congrArg Prod.fst h)

/-- A point with a coordinate on an even line is even. -/
theorem degree_of_lineHeight_ne {W : GradedSpace.{0}} {deg : Fin 1 → ℤ} (hd : deg 0 = 0)
    (p : (W.prod (lineSpace deg)).Point) (hp : lineHeight p ≠ 0) :
    (W.prod (lineSpace deg)).degree p.1 = 0 := by
  obtain ⟨i | r, t⟩ := p
  · exact absurd rfl hp
  · exact (congrArg deg (Subsingleton.elim (α := Fin 1) r 0)).trans hd

/-- **The restriction to the line** of a function of the even coordinate. -/
theorem comap_height (φ : PowerSeries ℂ) :
    comap (fibreInclusion (B := parameter) zeroMap ![unit 0]) (ofCoordinate height φ) =
      ofCoordinate lineHeight φ := by
  have hunit : ∀ t : ℝ, (coordinates ⟨Sum.inl ⟨0⟩, t • (fun _ => 1 : pair 0)⟩).1 = t := fun t => by
    simp [coordinates]
  have h : ∀ x, ∃ p, (fibreInclusion (B := parameter) zeroMap ![unit 0]).apply x = [p] ∧
      height p = lineHeight x := by
    rintro ⟨(⟨g⟩ | i) | r, x⟩
    · refine ⟨_, rfl, ?_⟩
      simp [height, coordinates, zeroMap, lineHeight]
      exact fun _ => Finset.sum_eq_zero fun _ _ => rfl
    · exact ⟨_, rfl, rfl⟩
    · obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨_, rfl, hunit x⟩
  funext l
  induction l generalizing φ with
  | nil => exact comap_nil _ _
  | cons x l ih =>
    obtain ⟨p, hp, hx⟩ := h x
    have h1 := congrFun (insertion_ofCoordinate lineHeight φ x) l
    rw [comap_cons, hp, List.map_singleton, List.sum_singleton, insertion_ofCoordinate, hx,
      comap_smul, Pi.smul_apply, ih]
    exact h1.symm

/-- The Gaussian weight on the line. -/
theorem lineQuadratic_eq {W : GradedSpace.{0}} {deg : Fin 1 → ℤ} (a : ℝ) (c : ℂ) :
    lineQuadratic deg !![a] c W = ofCoordinate lineHeight (PowerSeries.monomial 2 (c * a / 2)) := by
  have h : ∀ x y : ℝ, c * ((x * y * a : ℝ) : ℂ) = (x * y) • ((2 : ℕ).factorial * (c * a / 2)) :=
    fun x y => by
      rw [Complex.real_smul]
      push_cast
      norm_num
      ring
  funext l
  by_cases hl : l.length = 2
  · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
    rw [ofCoordinate, hl, PowerSeries.coeff_monomial_same, List.map_cons, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil, mul_one, ← h]
    match x, y with
    | ⟨Sum.inl _, _⟩, _ => simp [lineQuadratic, lineHeight]
    | ⟨Sum.inr _, x⟩, ⟨Sum.inl _, _⟩ =>
      exact (fun x : ℝ => by simp : ∀ x : ℝ, 0 = c * ((x * 0 * a : ℝ) : ℂ)) x
    | ⟨Sum.inr r, _⟩, ⟨Sum.inr t, _⟩ =>
      obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
  · rw [lineQuadratic_of_length_ne _ l hl, ofCoordinate, PowerSeries.coeff_monomial, if_neg hl,
      mul_zero, smul_zero]

/-- The contractions of a function on the line. -/
theorem iterate_contraction_line {W : GradedSpace.{0}} {deg : Fin 1 → ℤ} (a : ℝ)
    (ψ : PowerSeries ℂ) (k : ℕ) (l : List W.Point) :
    (contraction deg !![a] W)^[k] (ofCoordinate lineHeight ψ) (l.map fun x => ⟨Sum.inl x.1, x.2⟩) =
      if l = [] then (a⁻¹ : ℂ) ^ k * ((2 * k).factorial * PowerSeries.coeff (2 * k) ψ) else 0 := by
  have h : ∀ l, (contraction deg !![a] W)^[k] (ofCoordinate lineHeight ψ) l = (a⁻¹ : ℂ) ^ k *
      ofCoordinate lineHeight ψ
        (List.replicate (2 * k) ⟨Sum.inr (0 : Fin 1), (1 : ℝ)⟩ ++ l) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro l
      rw [Function.iterate_succ_apply']
      simp only [contraction, Fintype.sum_unique, ih, Matrix.inv_subsingleton]
      rw [pow_succ', show 2 * (k + 1) = 2 * k + 2 by ring, List.replicate_add, List.append_assoc]
      simp [mul_assoc]
  rw [h]
  obtain _ | ⟨x, l⟩ := l
  · simp [ofCoordinate, lineHeight]
  · simp [ofCoordinate, lineHeight]

/-- The half-density `√(dx dξ) exp (i a x² / 2ħ) ψ(x)`. -/
def lineDensity (a ħ : ℝ) (ψ : PowerSeries ℂ) (v : GradedBasis pair) :
    List ((GradedSpace.ofDegrees pair).prod parameter).Point → ℂ :=
  ((|berezinian standard v| ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
    mul (exp (ofCoordinate height (PowerSeries.monomial 2 (Complex.I / ħ * a / 2))))
      (ofCoordinate height ψ)

/-- **The fibre integral of `√(dx dξ) exp (i a x² / 2ħ) ψ(x)`** for a power series `ψ` is the sum of
its moments, and exists just when this converges. -/
theorem isPushforward_lineDensity_iff {a ħ : ℝ} (ha : a ≠ 0) (ψ : PowerSeries ℂ)
    {Ψ₀ : GradedBasis Zero → List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ} :
    IsPushforward form zeroMap zeroLine (fun g h x y => weight a g h x y) ħ (lineDensity a ħ ψ) Ψ₀ ↔
      (Summable fun k : ℕ => (Complex.I * ħ / (2 * a)) ^ k * ((2 * k).factorial / k.factorial) *
        PowerSeries.coeff (2 * k) ψ) ∧
      Ψ₀ = fun _ => (gaussianNormalisation ![0] !![a] ħ * ∑' k : ℕ,
        (Complex.I * ħ / (2 * a)) ^ k * ((2 * k).factorial / k.factorial) *
          PowerSeries.coeff (2 * k) ψ) • one := by
  have hadd : ∀ i v w, height ⟨i, v + w⟩ = height ⟨i, v⟩ + height ⟨i, w⟩ := fun i v w =>
    congrArg Prod.fst (coordinates_add i v w)
  have hsmul : ∀ i (c : ℝ) v, height ⟨i, c • v⟩ = c * height ⟨i, v⟩ := fun i c v =>
    congrArg Prod.fst (coordinates_smul i c v)
  have hmem : ∀ φ : PowerSeries ℂ, ofCoordinate height φ ∈ formalFunctions _ ℂ :=
    ofCoordinate_mem degree_of_height_ne hadd hsmul
  have hdeg : ((![unit 0] : Fin 1 → Σ g, pair g) 0).1 = 0 := rfl
  have hterm : wickTerm (fun r => ((![unit 0] : Fin 1 → Σ g, pair g) r).1) !![a] ħ
        ((GradedSpace.ofDegrees Zero).prod parameter) (ofCoordinate lineHeight ψ) =
      fun l k => if l = [] then (Complex.I * ħ / (2 * a)) ^ k *
        ((2 * k).factorial / k.factorial) * PowerSeries.coeff (2 * k) ψ else 0 := by
    funext l k
    rw [wickTerm, iterate_contraction_line]
    split_ifs
    · rw [← div_div, div_eq_mul_inv _ (a : ℂ), mul_pow]
      ring
    · rw [mul_zero]
  refine (isPushforward_iff_cofactor (Ψ := lineDensity a ħ ψ) (g := ofCoordinate lineHeight ψ) ha
    (isHalfDensity_extend OddSymplecticSanity.isOddSymplectic_pair.2.1 _ _)
    (fun v => Submodule.smul_mem _ _ (mul_mem (exp_mem (hmem _)) (hmem ψ)))
    (ofCoordinate_mem (degree_of_lineHeight_ne hdeg) ?_ ?_ ψ) ?_).trans ?_
  · rintro (i | r) v w
    · exact (add_zero (0 : ℝ)).symm
    · rfl
  · rintro (i | r) c v
    · exact (mul_zero c).symm
    · rfl
  · rw [lineDensity, berezinian_standard, abs_one, Real.one_rpow, Complex.ofReal_one, one_smul,
      comap_mul, comap_exp _ (twist_ofCoordinate degree_of_height_ne _), comap_height, comap_height,
      lineQuadratic_eq]
  · simp only [hterm]
    refine and_congr ⟨fun h => by simpa using h [], fun h l => ?_⟩ ?_
    · split_ifs
      · exact h
      · exact summable_zero
    · refine eq_comm.trans (Eq.congr_left (funext fun u => funext fun l => ?_)) |>.trans eq_comm
      rw [Pi.smul_apply, gaussianExpectation]
      simp only [hterm]
      obtain _ | ⟨x, l⟩ := l
      · simp [one]
      · simp [one]

/-- The exponent `i/ħ (a x² / 2 + β x)`, with the critical point `-β / a`. -/
def shiftedExponent (a β ħ : ℝ) : List ((GradedSpace.ofDegrees pair).prod parameter).Point → ℂ
  | [p] => Complex.I / ħ * (β * height p : ℝ)
  | [p, q] => Complex.I / ħ * (a * (height p * height q) : ℝ)
  | _ => 0

/-- **A shifted Gaussian**: the fibre integral of `exp (i/ħ (a x² / 2 + β x))` is the Gaussian
factor times `exp (i/ħ S)` for the critical value `S = -β² / 2a`. -/
theorem isPushforward_shifted {a ħ : ℝ} (ha : a ≠ 0) (hħ : ħ ≠ 0) (β : ℝ) :
    IsPushforward form zeroMap zeroLine (fun g h x y => weight a g h x y) ħ
      (fun v => ((|berezinian standard v| ^ (1 / 2 : ℝ) : ℝ) : ℂ) • exp (shiftedExponent a β ħ))
      fun _ => (gaussianNormalisation ![0] !![a] ħ *
        Complex.exp (Complex.I / ħ * (-(β ^ 2 / (2 * a)) : ℝ))) • one := by
  set c : ℂ := Complex.I / ħ * β with hc
  set E : PowerSeries ℂ := PowerSeries.mk fun n => c ^ n / n.factorial with hE
  have hS : exp (shiftedExponent a β ħ) =
      mul (exp (ofCoordinate height (PowerSeries.monomial 2 (Complex.I / ħ * a / 2))))
        (ofCoordinate height E) := by
    have h1 : exp (ofCoordinate height (PowerSeries.monomial 1 c)) = ofCoordinate height E := by
      refine exp_ofCoordinate degree_of_height_ne (by simp [hE]) (PowerSeries.ext fun n => ?_)
      have h2 : PowerSeries.derivative ℂ (PowerSeries.monomial 1 c) = PowerSeries.C c := by
        ext n
        obtain _ | n := n <;> simp [PowerSeries.coeff_derivative, PowerSeries.coeff_monomial,
          PowerSeries.coeff_C]
      rw [h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative, hE, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, Nat.factorial_succ, pow_succ']
      have := Nat.cast_add_one_ne_zero (R := ℂ) n
      push_cast
      field_simp
    rw [← h1, ← exp_add (twist_ofCoordinate degree_of_height_ne _)
      (twist_ofCoordinate degree_of_height_ne _)]
    refine congrArg exp (funext fun l => ?_)
    match l with
    | [] => simp [shiftedExponent, ofCoordinate, PowerSeries.coeff_monomial]
    | [p] => simp [shiftedExponent, ofCoordinate, PowerSeries.coeff_monomial, hc]; ring
    | [p, q] => simp [shiftedExponent, ofCoordinate, PowerSeries.coeff_monomial]; ring
    | _ :: _ :: _ :: l => simp [shiftedExponent, ofCoordinate, PowerSeries.coeff_monomial]
  have hsum : HasSum (fun k : ℕ => (Complex.I * ħ / (2 * a)) ^ k *
      ((2 * k).factorial / k.factorial) * PowerSeries.coeff (2 * k) E)
      (Complex.exp (Complex.I / ħ * (-(β ^ 2 / (2 * a)) : ℝ))) := by
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
    have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
    have h1 : Complex.I / ħ * (-(β ^ 2 / (2 * a)) : ℝ) = Complex.I * ħ / (2 * a) * c ^ 2 := by
      rw [hc]
      push_cast
      field_simp
      linear_combination (-(β : ℂ) ^ 2) * Complex.I_sq
    rw [h1, Complex.exp_eq_exp_ℂ]
    refine (NormedSpace.expSeries_div_hasSum_exp _).congr_fun fun k => ?_
    rw [hE, PowerSeries.coeff_mk, mul_pow _ (c ^ 2), ← pow_mul]
    have := Nat.cast_ne_zero (R := ℂ).2 (2 * k).factorial_ne_zero
    field_simp
  simp only [hS]
  exact (isPushforward_lineDensity_iff ha E).2 ⟨hsum.summable, by rw [hsum.tsum_eq]⟩

/-- **There is no fibre integral where the series of Wick's rule diverges**, as for
`exp (i a x² / 2ħ) / (1 - x)`. -/
theorem not_isPushforward_divergent {a ħ : ℝ} (ha : a ≠ 0) (hħ : ħ ≠ 0)
    (Ψ₀ : GradedBasis Zero → List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ) :
    ¬ IsPushforward form zeroMap zeroLine (fun g h x y => weight a g h x y) ħ
      (lineDensity a ħ (PowerSeries.mk 1)) Ψ₀ := fun h => by
  refine not_summable_moments (c := Complex.I * ħ / (2 * a)) (by simp [ha, hħ]) ?_
  simpa using ((isPushforward_lineDensity_iff ha _).1 h).1

/-! ### The conditions -/

/-- The integrand has to be a half-density: the same exponential at every basis has no fibre
integral. -/
theorem not_isPushforward_constant (a c ħ : ℝ)
    (Ψ₀ : GradedBasis Zero → List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ) :
    ¬ IsPushforward form zeroMap zeroLine (fun g h x y => weight a g h x y) ħ
      (fun _ => exp (exponent a c ħ)) Ψ₀ := fun h =>
  OddSymplecticSanity.not_isHalfDensity_one fun v w => by
    have h1 := congrFun (h.2.2.2.2.1 v w) []
    simp only [Pi.smul_apply, exp_nil, Complex.real_smul, mul_one] at h1
    exact_mod_cast h1.trans (mul_one _).symm

open Classical in
/-- The function that is one on every single vector of degree `-1` other than zero, and zero on all
other lists. -/
def oddIndicator (l : List ((GradedSpace.ofDegrees pair).prod parameter).Point) : ℂ :=
  if ∃ y : pair (-1), y ≠ 0 ∧ l = [leftPoint parameter (g := -1) y] then 1 else 0

/-- **The values have to be formal functions**: with a function added that is not linear in the odd
coordinate and vanishes on the line, the half-density has no fibre integral over the line. -/
theorem not_isPushforward_not_formal (a c ħ : ℝ)
    (Ψ₀ : GradedBasis Zero → List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ) :
    ¬ IsPushforward form zeroMap zeroLine (fun g h x y => weight a g h x y) ħ
      (fun v => |berezinian standard v| ^ (1 / 2 : ℝ) • (exp (exponent a c ħ) + oddIndicator))
      Ψ₀ := fun h => by
  have h1 := h.2.2.2.2.2.1 standard
  simp only [berezinian_standard, abs_one, Real.one_rpow, one_smul] at h1
  have h2 := (Submodule.add_mem_iff_right _ (exp_mem (exponent_mem a c ħ))).1 h1
  have h3 := h2.2.1 [] [] (Sum.inl ⟨-1⟩) 2 (fun _ => 1 : pair (-1))
  have hne : (fun _ => 1 : pair (-1)) ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, Nat.one_pos⟩)
  have h4 : ∀ y : pair (-1), y ≠ 0 → oddIndicator [leftPoint parameter (g := -1) y] = 1 :=
    fun y hy => if_pos ⟨y, hy, rfl⟩
  have h5 := (h4 _ (smul_ne_zero two_ne_zero hne)).symm.trans (h3.trans
    (congrArg ((2 : ℝ) • ·) (h4 _ hne)))
  norm_num at h5

/-- **The base has to be odd symplectic too**: to a space of infinite dimension there is no fibre
integral, although it has no graded basis at which a value could be asked for. -/
theorem not_isPushforward_infinite (ħ : ℝ)
    (Ψ : GradedBasis Zero → List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ)
    (Ψ₀ : GradedBasis (fun _ => ℕ →₀ ℝ) →
      List ((GradedSpace.ofDegrees fun _ => ℕ →₀ ℝ).prod parameter).Point → ℂ) :
    ¬ IsPushforward (fun _ _ => 0) (fun _ => 0) (fun _ => ⊥) (fun _ _ _ _ => 0) ħ Ψ Ψ₀ := fun h =>
  have := h.2.1.1 0
  not_finite_iff_infinite.2 inferInstance (Module.Finite.finite_basis (R := ℝ)
    (Finsupp.basisSingleOne (R := ℝ) (ι := ℕ)))

/-- The quadratic form has to be even: with the odd pairing added there is no fibre integral. -/
theorem not_isPushforward_odd (a c ħ : ℝ)
    (Ψ₀ : GradedBasis Zero → List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ) :
    ¬ IsPushforward form zeroMap zeroLine (fun g h x y => weight a g h x y + form g h x y) ħ
      (density a c ħ) Ψ₀ := fun h => by
  obtain ⟨q, hq, hq'⟩ := h.2.2.2.1
  have h1 := (hq' 0 (-1) (fun _ => 1) fun _ => 1).2 (by rw [← hq]; simp [weight, form])
  exact absurd h1 (by decide)

/-- The quadratic form has to be graded symmetric: with a square of the odd coordinate added, which
is no function, there is no fibre integral. -/
theorem not_isPushforward_unsymmetric (a c ħ : ℝ)
    (Ψ₀ : GradedBasis Zero → List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ) :
    ¬ IsPushforward form zeroMap zeroLine
      (fun g h x y => weight a g h x y + if g = -1 ∧ h = -1 then (∑ i, x i) * ∑ j, y j else 0) ħ
      (density a c ħ) Ψ₀ := fun h => by
  obtain ⟨q, hq, hq'⟩ := h.2.2.2.1
  have h1 := (hq' (-1) (-1) (fun _ => 1) fun _ => 1).1
  norm_num [← hq, weight, koszulSign] at h1

/-- A plane in degree zero. -/
@[reducible] def plane (g : ℤ) : Type := Fin (if g = 0 then 2 else 0) → ℝ

/-- **The form has to be odd**: it pairs degree zero with degree `-1`, so on a plane in degree zero
there is no fibre integral for any form. -/
theorem not_isPushforward_plane (b : ∀ g h, plane g →ₗ[ℝ] plane h →ₗ[ℝ] ℝ)
    (L : ∀ g, Submodule ℝ (plane g)) (Q : ∀ g h, plane g → plane h → ℝ) (ħ : ℝ)
    (Ψ : GradedBasis plane → List ((GradedSpace.ofDegrees plane).prod parameter).Point → ℂ)
    (Ψ₀ : GradedBasis Zero → List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ) :
    ¬ IsPushforward b (fun _ => 0) L Q ħ Ψ Ψ₀ := by
  intro h
  refine one_ne_zero (congrFun (h.1.2.2.2.2 0 (fun _ => 1) fun k w => ?_) (0 : Fin 2))
  by_cases hk : k = 0
  · subst hk
    rw [h.1.2.2.1 0 0 (by norm_num)]
    rfl
  · have : IsEmpty (Fin (if k = 0 then 2 else 0)) := by rw [if_neg hk]; infer_instance
    rw [Subsingleton.elim w 0, map_zero]

/-- **The integral is over a Lagrangian**: on an odd symplectic space that is not zero there is no
fibre integral over the whole space. -/
theorem not_isPushforward_whole {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
    (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (hV : ∃ g, Nontrivial (V g))
    (Q : ∀ g h, V g → V h → ℝ) (ħ : ℝ)
    (Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod parameter).Point → ℂ)
    (Ψ₀ : GradedBasis Zero → List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ) :
    ¬ IsPushforward b (fun _ => 0) (fun _ => ⊤) Q ħ Ψ Ψ₀ := by
  intro h
  obtain ⟨g, hg⟩ := hV
  obtain ⟨v, hv⟩ := exists_ne (0 : V g)
  have hL := (h.2.2.1 g).2.ge (Submodule.mem_top (x := v))
  exact hv (h.1.2.2.2.2 g v fun k w => mem_orthogonal_iff.1 hL.1 k w trivial)

/-- Without lines a list of points is read through `Φ = id`. -/
theorem comap_fibreInclusion_id (e : Fin 0 → Σ g, pair g)
    (F : List ((GradedSpace.ofDegrees pair).prod parameter).Point → ℂ)
    (l : List ((GradedSpace.ofDegrees pair).prod parameter).Point) :
    comap (fibreInclusion (B := parameter) (fun _ => LinearMap.id) e) F
      (l.map fun x => ⟨Sum.inl x.1, x.2⟩) = F l := by
  induction l generalizing F with
  | nil => rw [List.map_nil, comap_nil]
  | cons x l ih =>
    obtain ⟨⟨g⟩ | i, v⟩ := x <;>
    · rw [List.map_cons, comap_cons]
      simp only [GradedMap.apply, fibreInclusion, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      exact ih _

/-- **The fibre integral over nothing is the identity.** -/
theorem isPushforward_id {Q : ∀ g h, pair g → pair h → ℝ} (hQ : IsEvenForm Q) (ħ : ℝ)
    {Ψ : GradedBasis pair → List ((GradedSpace.ofDegrees pair).prod parameter).Point → ℂ}
    (hdens : IsHalfDensity Ψ) (hΨ : ∀ v, Ψ v ∈ formalFunctionals _ ℂ) :
    IsPushforward form (fun _ => LinearMap.id) (fun _ => ⊥) Q ħ Ψ Ψ := by
  have hL : IsLagrangianIn form (fun _ => ⊥)
      (orthogonal form fun k => LinearMap.range (LinearMap.id (R := ℝ) (M := pair k))) := by
    simp only [LinearMap.range_id, funext orthogonal_top]
    exact isLagrangianIn_bot_bot
  refine ⟨OddSymplecticSanity.isOddSymplectic_pair, OddSymplecticSanity.isOddSymplectic_pair, hL,
    hQ, hdens, hΨ, fun u => ?_⟩
  set e : Fin 0 → Σ g, pair g := Fin.elim0 with he
  have hterm : ∀ (q : Matrix (Fin 0) (Fin 0) ℝ) (W : GradedSpace.{0}) g (l : List W.Point) (k : ℕ),
      k ≠ 0 → wickTerm (fun r => (e r).1) q ħ W g l k = 0 := fun q W g l k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [wickTerm, Function.iterate_succ_apply']
    simp [contraction]
  refine ⟨0, e, e, u, comap (fibreInclusion (fun _ => LinearMap.id) e) (Ψ u), fun r => r.elim0,
    fun k => ?_, fun r => r.elim0, fun r => r.elim0, fun k x => ?_, ?_, comap_mem _ (hΨ u), ?_,
    fun l => ?_, ?_⟩
  · rw [Submodule.span_eq_bot]
    rintro x ⟨r, -⟩
    exact r.elim0
  · exact ⟨fun ⟨i, hi⟩ => Or.inl ⟨i, hi.symm⟩, fun h => h.elim (fun ⟨i, hi⟩ => ⟨i, hi.symm⟩)
      fun h => h.elim (fun ⟨r, _⟩ => r.elim0) fun ⟨r, _⟩ => r.elim0⟩
  · exact Matrix.det_isEmpty.trans_ne one_ne_zero
  · have h0 : lineQuadratic (fun r => (e r).1) (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2)
        (Complex.I / ħ) ((GradedSpace.ofDegrees pair).prod parameter) = 0 := by
      funext l
      match l with
      | [] | [_] | _ :: _ :: _ :: _ => exact lineQuadratic_of_length_ne _ _ (by simp)
      | [⟨Sum.inr r, _⟩, _] => exact r.elim0
      | [⟨Sum.inl _, _⟩, ⟨_, _⟩] => rfl
    erw [h0]
    rw [show exp (0 : List (((GradedSpace.ofDegrees pair).prod parameter).prod
      (lineSpace fun r => (e r).1)).Point → ℂ) = one from (eq_exp
        (fun b => by funext l; simp [twist]) (E := one) (by simp [one]) fun x l => by
          rw [show insertion x (0 : List _ → ℂ) = 0 from rfl, zero_mul']; simp [one]).symm,
      one_mul']
  · exact summable_of_ne_finset_zero (s := {0}) fun k hk =>
      hterm _ _ _ l k (Finset.notMem_singleton.1 hk)
  · funext l
    refine Eq.trans ?_ (congrArg (_ * ·) (tsum_eq_single 0 (hterm _ _ _ l)).symm)
    simp [wickTerm, gaussianNormalisation, Matrix.signature, Matrix.posInertia, Matrix.negInertia,
      comap_fibreInclusion_id]

/-- A degenerate exponent has no fibre integral. -/
theorem not_isPushforward_degenerate
    (Ψ : GradedBasis pair → List ((GradedSpace.ofDegrees pair).prod parameter).Point → ℂ)
    (Ψ₀ : GradedBasis Zero → List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ)
    (ħ : ℝ) : ¬ IsPushforward form zeroMap zeroLine (fun _ _ _ _ => 0) ħ Ψ Ψ₀ := by
  intro h
  obtain ⟨m, e, f, v, g, -, hspan, -, -, -, hdet, -⟩ := h.2.2.2.2.2.2 fun _ => Module.finBasis ℝ _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 := hspan 0
    rw [show {x : pair 0 | ∃ r, e r = ⟨0, x⟩} = ∅ from Set.eq_empty_of_forall_notMem
      fun x ⟨r, _⟩ => r.elim0, Submodule.span_empty] at h0
    exact one_notMem_bot (h0 ▸ Submodule.mem_top)
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact hdet Matrix.det_zero

end

end BVBFV.GaussianPushforwardSanity
