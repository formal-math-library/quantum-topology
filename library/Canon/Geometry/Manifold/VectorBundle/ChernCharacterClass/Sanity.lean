/-
Tests for the Chern character and the Todd class of a complex vector bundle with a connection.
-/
import Canon.Geometry.Manifold.VectorBundle.ChernCharacterClass
import Canon.Lemmas.Manifold.VectorBundle.ChernWeilForm
import Canon.Lemmas.Manifold.ChernWeil.DirectSum
import Canon.Lemmas.Manifold.ChernWeil.TorusClass
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Tests for `IsChernCharacter` and `IsToddClass`

* both cut off series are invariant polynomials, so every connection with a curvature tensor has
  their forms; on a diagonal matrix they are the sum of `exp wᵢ`, the product of
  `wᵢ / (1 - exp (-wᵢ))`, with `wᵢ = iλᵢ/2π`: `1 + w + w²/2` and `1 + w/2 + w²/12` in rank one;
* the trivial connection has Chern character the rank and Todd class one; zero is neither;
* for the line bundle over the plane with curvature `-2πi dx ∧ dy`, so `Ω = dx ∧ dy`, the Chern
  character is given by `1` and `dx ∧ dy`, the Todd class by `1` and `½ dx ∧ dy`;
* both classes exist for every bundle with a connection, and all connections have the same;
* for a line bundle with `iR/2π = w` they are `exp [w]` and `[w] / (1 - exp (-[w]))`;
* the Chern character of a direct sum is the sum, the Todd form of a direct sum is the product;
* over the torus of dimension four there are line bundles whose Chern character and Todd class are
  not zero in the degrees two and four.
-/

noncomputable section

open Bundle Bundle.Trivial
open scoped Manifold ContDiff TensorProduct IsMulCommutative

set_option maxSynthPendingDepth 3

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(X Y)^(k+1) = X (Y X)^k Y`. -/
theorem mul_pow_succ_eq (X Y : Matrix ι ι ℂ) (k : ℕ) :
    (X * Y) ^ (k + 1) = X * (Y * X) ^ k * Y := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ (Y * X) k]; simp only [Matrix.mul_assoc]

theorem eval_mvPolynomialX_pow (X : Matrix ι ι ℂ) (k : ℕ) :
    (MvPolynomial.eval fun ij : ι × ι => X ij.1 ij.2).mapMatrix (mvPolynomialX ι ι ℂ ^ k) =
      X ^ k := by
  rw [map_pow, mvPolynomialX_mapMatrix_eval]

theorem eval_chernCharacterPolynomial (X : Matrix ι ι ℂ) (d : ℕ) :
    MvPolynomial.eval (fun ij : ι × ι => X ij.1 ij.2) (chernCharacterPolynomial ι d) =
      ∑ k ∈ Finset.range (d + 1),
        (Complex.I / (2 * Real.pi)) ^ k / k.factorial * (X ^ k).trace := by
  rw [chernCharacterPolynomial, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.smul_eval, AddMonoidHom.map_trace]
  congr 2
  exact eval_mvPolynomialX_pow X k

theorem eval_toddPolynomial (X : Matrix ι ι ℂ) (d : ℕ) :
    MvPolynomial.eval (fun ij : ι × ι => X ij.1 ij.2) (toddPolynomial ι d) =
      (∑ k ∈ Finset.range (d + 1),
        ((bernoulli' k : ℂ) * (Complex.I / (2 * Real.pi)) ^ k / k.factorial) • X ^ k).det := by
  rw [toddPolynomial, RingHom.map_det, map_sum]
  refine congrArg det (Finset.sum_congr rfl fun k _ => ?_)
  rw [← eval_mvPolynomialX_pow X k]
  ext i j
  simp [MvPolynomial.smul_eval]

/-- The cut off Chern character is an invariant polynomial. -/
theorem isInvariantPolynomial_chernCharacterPolynomial (d : ℕ) :
    IsInvariantPolynomial (chernCharacterPolynomial ι d) := fun X Y => by
  rw [eval_chernCharacterPolynomial, eval_chernCharacterPolynomial]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases k with
  | zero => simp
  | succ k =>
    rw [mul_pow_succ_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

/-- The cut off Todd series is an invariant polynomial. -/
theorem isInvariantPolynomial_toddPolynomial (d : ℕ) :
    IsInvariantPolynomial (toddPolynomial ι d) := fun X Y => by
  rw [eval_toddPolynomial, eval_toddPolynomial]
  let c : ℕ → ℂ := fun k => (bernoulli' k : ℂ) * (Complex.I / (2 * Real.pi)) ^ k / k.factorial
  have h : ∀ A B : Matrix ι ι ℂ, ∑ k ∈ Finset.range (d + 1), c k • (A * B) ^ k =
      1 + A * ((∑ k ∈ Finset.range d, c (k + 1) • (B * A) ^ k) * B) := by
    intro A B
    rw [Finset.sum_range_succ', Finset.sum_mul, Finset.mul_sum, add_comm]
    congr 1
    · simp [c]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow_succ_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  calc (∑ k ∈ Finset.range (d + 1), c k • (X * Y) ^ k).det
      = (1 + (∑ k ∈ Finset.range d, c (k + 1) • (Y * X) ^ k) * Y * X).det := by
        rw [h X Y, det_one_add_mul_comm]
    _ = (∑ k ∈ Finset.range (d + 1), c k • (Y * X) ^ k).det := by
        congr 1
        rw [Finset.sum_range_succ', Finset.sum_mul, Finset.sum_mul, add_comm (1 : Matrix ι ι ℂ)]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.smul_mul, Matrix.smul_mul, pow_succ, Matrix.mul_assoc]
        · simp [c]

/-- **Splitting.**  On a diagonal matrix `exp` is taken entry by entry and summed. -/
theorem eval_chernCharacterPolynomial_diagonal (l : ι → ℂ) (d : ℕ) :
    MvPolynomial.eval (fun ij : ι × ι => diagonal l ij.1 ij.2) (chernCharacterPolynomial ι d) =
      ∑ i, ∑ k ∈ Finset.range (d + 1), (Complex.I * l i / (2 * Real.pi)) ^ k / k.factorial := by
  rw [eval_chernCharacterPolynomial, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [diagonal_pow, trace_diagonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [div_pow, mul_pow]
  ring

/-- In rank one the series begins `1 + w + w²/2`, with `w = iz/2π`. -/
theorem eval_chernCharacterPolynomial_rank_one (w : ℂ) :
    MvPolynomial.eval (fun _ : Unit × Unit => -(2 * Real.pi) * Complex.I * w)
      (chernCharacterPolynomial Unit 2) = 1 + w + w ^ 2 / 2 := by
  have h := eval_chernCharacterPolynomial_diagonal
    (fun _ : Unit => -(2 * Real.pi) * Complex.I * w) 2
  have h1 : (fun ij : Unit × Unit => diagonal (fun _ : Unit => -(2 * Real.pi) * Complex.I * w)
      ij.1 ij.2) = fun _ => -(2 * Real.pi) * Complex.I * w := funext fun ij => by simp
  rw [h1] at h
  have hw : Complex.I * (-(2 * Real.pi) * Complex.I * w) / (2 * Real.pi) = w := by
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    linear_combination (-1 : ℂ) * w * Complex.I_sq
  rw [h, Fintype.sum_unique, hw]
  simp [Finset.sum_range_succ]

/-- **Splitting.**  On a diagonal matrix the Todd series is taken entry by entry and multiplied. -/
theorem eval_toddPolynomial_diagonal (l : ι → ℂ) (d : ℕ) :
    MvPolynomial.eval (fun ij : ι × ι => diagonal l ij.1 ij.2) (toddPolynomial ι d) =
      ∏ i, ∑ k ∈ Finset.range (d + 1),
        (bernoulli' k : ℂ) * (Complex.I * l i / (2 * Real.pi)) ^ k / k.factorial := by
  rw [eval_toddPolynomial]
  simp only [diagonal_pow, ← diagonal_smul]
  rw [show (∑ k ∈ Finset.range (d + 1), diagonal
      (((bernoulli' k : ℂ) * (Complex.I / (2 * Real.pi)) ^ k / k.factorial) • l ^ k)) =
      diagonal (∑ k ∈ Finset.range (d + 1),
        ((bernoulli' k : ℂ) * (Complex.I / (2 * Real.pi)) ^ k / k.factorial) • l ^ k) from
    (map_sum (diagonalAddMonoidHom ι ℂ) _ _).symm, det_diagonal]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [div_pow, mul_pow]
  ring

/-- In rank one the series begins `1 + w/2 + w²/12`, with `w = iz/2π`. -/
theorem eval_toddPolynomial_rank_one (w : ℂ) :
    MvPolynomial.eval (fun _ : Unit × Unit => -(2 * Real.pi) * Complex.I * w)
      (toddPolynomial Unit 2) = 1 + w / 2 + w ^ 2 / 12 := by
  have h := eval_toddPolynomial_diagonal (fun _ : Unit => -(2 * Real.pi) * Complex.I * w) 2
  have h1 : (fun ij : Unit × Unit => diagonal (fun _ : Unit => -(2 * Real.pi) * Complex.I * w)
      ij.1 ij.2) = fun _ => -(2 * Real.pi) * Complex.I * w := funext fun ij => by simp
  rw [h1] at h
  have hw : Complex.I * (-(2 * Real.pi) * Complex.I * w) / (2 * Real.pi) = w := by
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    linear_combination (-1 : ℂ) * w * Complex.I_sq
  rw [h, Fintype.prod_unique, hw]
  simp [Finset.sum_range_succ, bernoulli'_one, bernoulli'_two]
  ring

theorem constantCoeff_chernCharacterPolynomial (d : ℕ) :
    MvPolynomial.constantCoeff (chernCharacterPolynomial ι d) = Fintype.card ι := by
  have h := eval_chernCharacterPolynomial (0 : Matrix ι ι ℂ) d
  rw [Finset.sum_range_succ'] at h
  simpa [MvPolynomial.eval_zero'] using h

theorem constantCoeff_toddPolynomial (d : ℕ) :
    MvPolynomial.constantCoeff (toddPolynomial ι d) = 1 := by
  have h := eval_toddPolynomial (0 : Matrix ι ι ℂ) d
  rw [Finset.sum_range_succ'] at h
  simpa [MvPolynomial.eval_zero'] using h

/-- The powers of a matrix with one entry. -/
theorem pow_unit_apply {A : Type*} [CommRing A] (X : Matrix Unit Unit A) (k : ℕ) :
    (X ^ k) () () = X () () ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_apply_eq]
  | succ k ih => rw [pow_succ, pow_succ, ← ih, mul_apply, Fintype.sum_unique]

/-- In rank one the Chern character series is the exponential series. -/
theorem chernCharacterPolynomial_unit (d : ℕ) :
    chernCharacterPolynomial Unit d = ∑ k ∈ Finset.range (d + 1),
      ((((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (Complex.I / (2 * Real.pi)) ^ k) •
        MvPolynomial.X ((), ()) ^ k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.trace, Fintype.sum_unique, diag_apply]
  erw [pow_unit_apply]
  rw [mvPolynomialX_apply, div_eq_inv_mul]
  push_cast
  rfl

/-- In rank one the Todd series is the series of `x / (1 - e⁻ˣ)`. -/
theorem toddPolynomial_unit (d : ℕ) :
    toddPolynomial Unit d = ∑ k ∈ Finset.range (d + 1),
      (((bernoulli' k / k.factorial : ℝ) : ℂ) * (Complex.I / (2 * Real.pi)) ^ k) •
        MvPolynomial.X ((), ()) ^ k := by
  rw [toddPolynomial, det_unique, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply]
  erw [pow_unit_apply]
  rw [mvPolynomialX_apply, mul_div_right_comm]
  push_cast
  rfl

end Matrix

namespace ExteriorAlgebra

variable {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- A product of `q` one-forms takes on `q` vectors the determinant of the values. -/
theorem formValue_ιMulti {q : ℕ} (v : Fin q → T) (φ : Fin q → T →ₗ[ℝ] ℂ) :
    formValue v (ιMulti ℂ q φ) = Matrix.det (Matrix.of fun i j => φ j (v i)) := by
  rw [formValue, liftAlternating_apply_ιMulti, Function.update_self, ← Matrix.det_transpose]
  rfl

/-- Another number of vectors gives zero. -/
theorem formValue_ιMulti_of_ne {q r : ℕ} (h : r ≠ q) (v : Fin q → T) (φ : Fin r → T →ₗ[ℝ] ℂ) :
    formValue v (ιMulti ℂ r φ) = 0 := by
  rw [formValue, liftAlternating_apply_ιMulti, Function.update_of_ne h]
  rfl

end ExteriorAlgebra

namespace ComplexVectorBundle.Connection

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {cov : ComplexVectorBundle.Connection I F V}
  {c c' : (q : ℕ) → ℂ ⊗[ℝ] Manifold.deRhamCohomology I M q}

omit [DecidableEq ι] in
theorem IsComplexChernWeilClass.unique {P : MvPolynomial (ι × ι) ℂ}
    (h : cov.IsComplexChernWeilClass P c) (h' : cov.IsComplexChernWeilClass P c') : c = c' := by
  obtain ⟨θ, hθ, α, β, hab, hc⟩ := h
  obtain ⟨θ', hθ', α', β', hab', hc'⟩ := h'
  obtain rfl := hθ.unique hθ'
  funext q
  have hr : ∀ x v, (α q).1.1 x v = (α' q).1.1 x v ∧ (β q).1.1 x v = (β' q).1.1 x v := by
    intro x v
    have h1 := (hab q x v).symm.trans (hab' q x v)
    exact ⟨by simpa using congrArg Complex.re h1, by simpa using congrArg Complex.im h1⟩
  have ha : α q = α' q := Subtype.ext (Subtype.ext (funext fun x =>
    ContinuousAlternatingMap.ext fun v => (hr x v).1))
  have hb : β q = β' q := Subtype.ext (Subtype.ext (funext fun x =>
    ContinuousAlternatingMap.ext fun v => (hr x v).2))
  rw [hc q, hc' q, ha, hb]

/-- A connection has at most one Chern character. -/
theorem IsChernCharacter.unique (h : cov.IsChernCharacter ι c) (h' : cov.IsChernCharacter ι c') :
    c = c' :=
  IsComplexChernWeilClass.unique h h'

/-- A connection has at most one Todd class. -/
theorem IsToddClass.unique (h : cov.IsToddClass ι c) (h' : cov.IsToddClass ι c') : c = c' :=
  IsComplexChernWeilClass.unique h h'

end General

section Examples

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A form with constant values on a normed space, as a closed form. -/
def constantClosedForm {q : ℕ} (a : E [⋀^Fin q]→L[ℝ] ℝ) :
    LinearMap.ker (Manifold.extDerivLinear 𝓘(ℝ, E) E q) :=
  ⟨⟨fun _ => a, (Manifold.isSmoothForm_self_iff _).2 contDiff_const⟩, by
    refine LinearMap.mem_ker.2 ?_
    change Manifold.extDeriv 𝓘(ℝ, E) (M := E) (fun _ : E => a) = 0
    rw [Manifold.extDeriv_self]
    funext x
    ext v
    simp [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rfl⟩

/-- The constant `a` as a closed form of degree zero. -/
def constantForm (a : ℝ) : (q : ℕ) → LinearMap.ker (Manifold.extDerivLinear 𝓘(ℝ, E) E q)
  | 0 => constantClosedForm (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) a)
  | _ + 1 => constantClosedForm 0

/-- The class of a constant in degree zero. -/
def constantClass (a : ℝ) (q : ℕ) : ℂ ⊗[ℝ] Manifold.deRhamCohomology 𝓘(ℝ, E) E q :=
  (1 : ℂ) ⊗ₜ[ℝ] (Submodule.Quotient.mk (constantForm a q) :
      Manifold.deRhamCohomology 𝓘(ℝ, E) E q) +
    Complex.I ⊗ₜ[ℝ] (Submodule.Quotient.mk (constantForm 0 q) :
      Manifold.deRhamCohomology 𝓘(ℝ, E) E q)

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem isComplexChernWeilClass_trivial (s : Module.Basis ι ℂ F) {P : MvPolynomial (ι × ι) ℂ}
    (hP : Matrix.IsInvariantPolynomial P) (a : ℝ) (ha : MvPolynomial.constantCoeff P = a) :
    (productConnection (fun _ : E => (0 : E →L[ℝ] F →L[ℝ] F)) (fun _ _ _ _ => by simp)
      contDiff_const).IsComplexChernWeilClass P (constantClass a) := by
  refine ⟨fun x => algebraMap ℂ _ (a : ℂ),
    (isChernWeilForm_productConnection_zero_iff s P _).2 ⟨hP, fun x => by rw [ha]⟩,
    constantForm a, constantForm 0, fun q x v => ?_, fun q => rfl⟩
  rw [ExteriorAlgebra.formValue, ExteriorAlgebra.liftAlternating_algebraMap]
  match q with
  | 0 =>
    rw [Function.update_self]
    change (a : ℂ) * Matrix.det (n := Fin 0) (R := ℂ) _ = (a : ℂ) + Complex.I * ((0 : ℝ) : ℂ)
    erw [Matrix.det_isEmpty]
    simp
  | q + 1 =>
    rw [Function.update_of_ne (by omega)]
    change (a : ℂ) * 0 = ((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)
    simp

/-- **The trivial connection** has for Chern character the rank, in degree zero. -/
theorem isChernCharacter_trivial (s : Module.Basis ι ℂ F) :
    (productConnection (fun _ : E => (0 : E →L[ℝ] F →L[ℝ] F)) (fun _ _ _ _ => by simp)
      contDiff_const).IsChernCharacter ι (constantClass (Fintype.card ι)) :=
  isComplexChernWeilClass_trivial s (Matrix.isInvariantPolynomial_chernCharacterPolynomial _) _
    (by rw [Matrix.constantCoeff_chernCharacterPolynomial]; norm_num)

/-- **The trivial connection** has Todd class one. -/
theorem isToddClass_trivial (s : Module.Basis ι ℂ F) :
    (productConnection (fun _ : E => (0 : E →L[ℝ] F →L[ℝ] F)) (fun _ _ _ _ => by simp)
      contDiff_const).IsToddClass ι (constantClass 1) :=
  isComplexChernWeilClass_trivial s (Matrix.isInvariantPolynomial_toddPolynomial _) _
    (by rw [Matrix.constantCoeff_toddPolynomial]; norm_num)

omit [FiniteDimensional ℝ E] in
theorem constantClass_ne_zero {a : ℝ} (ha : a ≠ 0) :
    (constantClass a : (q : ℕ) → ℂ ⊗[ℝ] Manifold.deRhamCohomology 𝓘(ℝ, E) E q) 0 ≠ 0 := by
  intro h
  let ev : LinearMap.ker (Manifold.extDerivLinear 𝓘(ℝ, E) E 0) →ₗ[ℝ] ℝ :=
    { toFun := fun η => η.1.1 0 ![]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : ((Manifold.exactForms 𝓘(ℝ, E) E 0).comap
      ((Manifold.smoothForms 𝓘(ℝ, E) E 0).subtype ∘ₗ
        (LinearMap.ker (Manifold.extDerivLinear 𝓘(ℝ, E) E 0)).subtype)) ≤ LinearMap.ker ev := by
    intro η hη
    have h0 : η.1.1 = 0 := (Submodule.mem_bot ℝ).1 (Submodule.mem_comap.1 hη)
    change η.1.1 0 ![] = 0
    rw [h0]
    rfl
  let g : Manifold.deRhamCohomology 𝓘(ℝ, E) E 0 →ₗ[ℝ] ℝ := Submodule.liftQ _ ev hev
  have h3 : g.lTensor ℂ (constantClass a 0) =
      (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] (0 : ℝ) := by
    unfold constantClass
    erw [map_add]
    rfl
  rw [h, map_zero] at h3
  have h1 := congrArg (fun z => (TensorProduct.rid ℝ ℂ z).re) h3
  simp at h1
  exact ha h1.symm

/-- **Zero is not a Chern character** of the trivial line bundle, nor a Todd class. -/
theorem not_isChernCharacter_zero :
    ¬ (productConnection (fun _ : E => (0 : E →L[ℝ] ℂ →L[ℝ] ℂ)) (fun _ _ _ _ => by simp)
      contDiff_const).IsChernCharacter Unit 0 ∧
    ¬ (productConnection (fun _ : E => (0 : E →L[ℝ] ℂ →L[ℝ] ℂ)) (fun _ _ _ _ => by simp)
      contDiff_const).IsToddClass Unit 0 := by
  constructor <;> intro h
  · have h1 := congrFun
      (IsChernCharacter.unique (isChernCharacter_trivial (Module.Basis.singleton Unit ℂ)) h) 0
    exact constantClass_ne_zero (by simp) h1
  · have h1 := congrFun
      (IsToddClass.unique (isToddClass_trivial (Module.Basis.singleton Unit ℂ)) h) 0
    exact constantClass_ne_zero one_ne_zero h1

end Examples

section Plane

/-- The connection on the trivial line bundle over the plane with curvature `-2πi dx ∧ dy`. -/
def degreeOneConnection :=
  planeConnection 0 0 ((-(2 * Real.pi) * Complex.I : ℂ) • ContinuousLinearMap.id ℂ ℂ)

theorem formValue_planeArea (v : Fin 2 → ℝ × ℝ) :
    ExteriorAlgebra.formValue v (planeArea : ExteriorAlgebra ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ)) =
      (((v 0).1 * (v 1).2 - (v 0).2 * (v 1).1 : ℝ) : ℂ) := by
  have h : (planeArea : ExteriorAlgebra ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ)) =
      ExteriorAlgebra.ιMulti ℂ 2 ![planeDx, planeDy] := by
    simp [planeArea, ExteriorAlgebra.ιMulti_apply]
    rfl
  rw [h, ExteriorAlgebra.formValue_ιMulti, Matrix.det_fin_two]
  simp [planeDx, planeDy]

theorem formValue_planeArea_of_ne {q : ℕ} (hq : q ≠ 2) (v : Fin q → ℝ × ℝ) :
    ExteriorAlgebra.formValue v (planeArea : ExteriorAlgebra ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ)) = 0 := by
  have h : (planeArea : ExteriorAlgebra ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ)) =
      ExteriorAlgebra.ιMulti ℂ 2 ![planeDx, planeDy] := by
    simp [planeArea, ExteriorAlgebra.ιMulti_apply]
    rfl
  rw [h, ExteriorAlgebra.formValue_ιMulti_of_ne (Ne.symm hq)]

/-- `b dx ∧ dy` as a closed form of degree two, and the constant `a` in degree zero. -/
def planeForms (a b : ℝ) : (q : ℕ) → LinearMap.ker (Manifold.extDerivLinear 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) q)
  | 0 => constantClosedForm (ContinuousAlternatingMap.constOfIsEmpty ℝ (ℝ × ℝ) (Fin 0) a)
  | 2 => constantClosedForm (b • wedgeSMul (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (1 : ℝ))
  | _ => constantClosedForm 0

/-- The classes of `a + b dx ∧ dy`. -/
def planeClass (a b : ℝ) (q : ℕ) :
    ℂ ⊗[ℝ] Manifold.deRhamCohomology 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) q :=
  (1 : ℂ) ⊗ₜ[ℝ] (Submodule.Quotient.mk (planeForms a b q) :
      Manifold.deRhamCohomology 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) q) +
    Complex.I ⊗ₜ[ℝ] (Submodule.Quotient.mk (planeForms 0 0 q) :
      Manifold.deRhamCohomology 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) q)

theorem isComplexChernWeilClass_degreeOne {P : MvPolynomial (Unit × Unit) ℂ} {a b : ℝ}
    (h : MvPolynomial.aeval (fun _ : Unit × Unit =>
        (-(2 * Real.pi) * Complex.I : ℂ) • planeArea) P =
      algebraMap ℂ _ (a : ℂ) + (b : ℂ) • planeArea) :
    degreeOneConnection.IsComplexChernWeilClass P (planeClass a b) := by
  refine ⟨fun _ => algebraMap ℂ (ExteriorAlgebra ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ)) (a : ℂ) +
      (b : ℂ) • (planeArea : ExteriorAlgebra ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ)),
    (isChernWeilForm_planeConnection_iff _ P _).2 fun p => by rw [h]; rfl,
    planeForms a b, planeForms 0 0, fun q x v => ?_, fun q => rfl⟩
  erw [map_add, map_smul]
  erw [ExteriorAlgebra.liftAlternating_algebraMap]
  match q with
  | 0 =>
    erw [formValue_planeArea_of_ne (by norm_num)]
    rw [Function.update_self]
    change (a : ℂ) * Matrix.det (n := Fin 0) _ + (b : ℂ) * 0 =
      (a : ℂ) + Complex.I * ((0 : ℝ) : ℂ)
    erw [Matrix.det_isEmpty]
    simp
  | 2 =>
    erw [formValue_planeArea, Function.update_of_ne (by norm_num)]
    have hv : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    change (a : ℂ) * 0 + (b : ℂ) * _ = ((b * wedgeSMul (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (1 : ℝ) v : ℝ) : ℂ) +
        Complex.I * ((0 * wedgeSMul (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (1 : ℝ) v : ℝ) : ℂ)
    conv_rhs => rw [hv]
    erw [wedgeSMul_apply]
    simp
    left
    ring
  | 1 | q + 3 =>
    erw [formValue_planeArea_of_ne (by omega)]
    rw [Function.update_of_ne (by omega)]
    change (a : ℂ) * 0 + (b : ℂ) * 0 = ((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)
    simp

/-- **Normalisation.**  The line bundle with `iR/2π = dx ∧ dy` has Chern character
`1 + dx ∧ dy`. -/
theorem isChernCharacter_degreeOne :
    degreeOneConnection.IsChernCharacter Unit (planeClass 1 1) := by
  refine isComplexChernWeilClass_degreeOne ?_
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I / (2 * Real.pi) * (2 * Real.pi * Complex.I) = (-1 : ℂ) := by
    field_simp
    linear_combination Complex.I_sq
  rw [show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, Matrix.chernCharacterPolynomial]
  simp [Finset.sum_range_succ, Matrix.trace, Matrix.mul_apply, pow_two, planeArea_mul_self,
    Algebra.algebraMap_eq_smul_one, smul_smul, hI]

/-- **Normalisation.**  The same bundle has Todd class `1 + ½ dx ∧ dy`. -/
theorem isToddClass_degreeOne :
    degreeOneConnection.IsToddClass Unit (planeClass 1 (1 / 2)) := by
  refine isComplexChernWeilClass_degreeOne ?_
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (2 : ℂ)⁻¹ * (Complex.I / (2 * Real.pi)) * (2 * Real.pi * Complex.I) = -(2 : ℂ)⁻¹ := by
    field_simp
    linear_combination Complex.I_sq
  rw [show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, Matrix.toddPolynomial, Matrix.det_unique]
  simp [Finset.sum_range_succ, Matrix.mul_apply, pow_two, planeArea_mul_self,
    Algebra.algebraMap_eq_smul_one, smul_smul, bernoulli'_one, hI]

end Plane

section Independence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Chern character is an invariant of the bundle**: it exists, and all connections have the
same. -/
theorem existsUnique_isChernCharacter (cov₀ : ComplexVectorBundle.Connection I F V)
    (s : ∀ x, Module.Basis ι ℂ (V x)) :
    ∃! c, ∀ cov : ComplexVectorBundle.Connection I F V, cov.IsChernCharacter ι c := by
  obtain ⟨c, hc⟩ := exists_isComplexChernWeilClass cov₀
    (Matrix.isInvariantPolynomial_chernCharacterPolynomial _) s
  exact ⟨c, hc.congr_connection, fun c' hc' => (hc' cov₀).unique hc⟩

/-- **The Todd class is an invariant of the bundle**: it exists, and all connections have the
same. -/
theorem existsUnique_isToddClass (cov₀ : ComplexVectorBundle.Connection I F V)
    (s : ∀ x, Module.Basis ι ℂ (V x)) :
    ∃! c, ∀ cov : ComplexVectorBundle.Connection I F V, cov.IsToddClass ι c := by
  obtain ⟨c, hc⟩ := exists_isComplexChernWeilClass cov₀
    (Matrix.isInvariantPolynomial_toddPolynomial _) s
  exact ⟨c, hc.congr_connection, fun c' hc' => (hc' cov₀).unique hc⟩

end Independence

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace ℂ F₁]
  [IsScalarTower ℝ ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace ℂ F₂]
  [IsScalarTower ℝ ℂ F₂] [FiniteDimensional ℂ F₁] [FiniteDimensional ℂ F₂]
  {V₁ V₂ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, Module ℂ (V₁ x)] [∀ x, Module ℂ (V₂ x)]
  [∀ x, IsScalarTower ℝ ℂ (V₁ x)] [∀ x, IsScalarTower ℝ ℂ (V₂ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [∀ x, ContinuousSMul ℝ (V₂ x)] [∀ x, ContinuousSMul ℂ (V₁ x)]
  [∀ x, ContinuousSMul ℂ (V₂ x)] [FiberBundle F₁ V₁] [FiberBundle F₂ V₂] [VectorBundle ℝ F₁ V₁]
  [VectorBundle ℝ F₂ V₂] [VectorBundle ℂ F₁ V₁] [VectorBundle ℂ F₂ V₂]
  [ContMDiffVectorBundle ∞ F₁ V₁ I] [ContMDiffVectorBundle ∞ F₂ V₂ I]
  {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {cov₁ : ComplexVectorBundle.Connection I F₁ V₁} {cov₂ : ComplexVectorBundle.Connection I F₂ V₂}

/-- **The Chern character is additive**: `ch (V₁ ⊕ V₂) = ch V₁ + ch V₂`. -/
theorem isChernCharacter_directSum {c₁ c₂ : (q : ℕ) → ℂ ⊗[ℝ] Manifold.deRhamCohomology I M q}
    (h₁ : cov₁.IsChernCharacter ι₁ c₁) (h₂ : cov₂.IsChernCharacter ι₂ c₂) :
    (cov₁.directSum cov₂).IsChernCharacter (ι₁ ⊕ ι₂) (c₁ + c₂) :=
  h₁.directSum Matrix.isInvariantPolynomial_chernCharacterPolynomial h₂

/-- **The Todd class is multiplicative**: on `V₁ ⊕ V₂` its form is the product of the two forms. -/
theorem isChernWeilForm_directSum_todd
    {θ₁ θ₂ : (x : M) → ExteriorAlgebra ℂ (TangentSpace I x →ₗ[ℝ] ℂ)} {d : ℕ}
    (h₁ : cov₁.IsChernWeilForm (Matrix.toddPolynomial ι₁ d) θ₁)
    (h₂ : cov₂.IsChernWeilForm (Matrix.toddPolynomial ι₂ d) θ₂) :
    (cov₁.directSum cov₂).IsChernWeilForm (Matrix.toddPolynomial (ι₁ ⊕ ι₂) d)
      fun x => θ₁ x * θ₂ x :=
  isChernWeilForm_directSum_toddPolynomial (Matrix.isInvariantPolynomial_toddPolynomial d) h₁ h₂

end Sum

section Line

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {L : Manifold.HermitianLineConnection I M} {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {c : (q : ℕ) → ℂ ⊗[ℝ] Manifold.deRhamCohomology I M q}

/-- **The Chern character of a line bundle** is `exp [w]`, with `w = iR/2π` for the curvature `R`:
in degree `2k` it is `[w]^k / k!`. -/
theorem IsChernCharacter.eq_exp (hw : L.HasCurvature w)
    (hc : L.connection.IsChernCharacter Unit c) :
    (∀ k, c (2 * k) = (1 : ℂ) ⊗ₜ[ℝ] (Submodule.Quotient.mk ((k.factorial : ℝ)⁻¹ • hw.power k) :
      Manifold.deRhamCohomology I M (2 * k))) ∧ ∀ k, c (2 * k + 1) = 0 :=
  Manifold.HermitianLineConnection.class_eq hw (Matrix.chernCharacterPolynomial_unit _) hc

/-- **The Todd class of a line bundle** is `[w] / (1 - exp (-[w]))`, with `w = iR/2π` for the
curvature `R`: in degree `2k` it is `B'ₖ [w]^k / k!`. -/
theorem IsToddClass.eq_div (hw : L.HasCurvature w) (hc : L.connection.IsToddClass Unit c) :
    (∀ k, c (2 * k) = (1 : ℂ) ⊗ₜ[ℝ] (Submodule.Quotient.mk
      ((bernoulli' k / k.factorial : ℝ) • hw.power k) :
        Manifold.deRhamCohomology I M (2 * k))) ∧ ∀ k, c (2 * k + 1) = 0 :=
  Manifold.HermitianLineConnection.class_eq hw (Matrix.toddPolynomial_unit _) hc

end Line


section Torus

open Manifold Manifold.FlatTorus

variable {a b : ℤ}

/-- A real multiple of a non-zero class is not zero in the complex cohomology. -/
theorem one_tmul_mk_smul_ne_zero {q : ℕ} {r : ℝ} (hr : r ≠ 0)
    {η : LinearMap.ker (extDerivLinear (𝓡 4) (FlatTorus 4) q)}
    (hη : (Submodule.Quotient.mk η : deRhamCohomology (𝓡 4) (FlatTorus 4) q) ≠ 0) :
    (1 : ℂ) ⊗ₜ[ℝ] (Submodule.Quotient.mk (r • η) : deRhamCohomology (𝓡 4) (FlatTorus 4) q) ≠ 0 :=
  fun h => smul_ne_zero hr hη (Module.FaithfullyFlat.tensorProduct_mk_injective (A := ℝ) (B := ℂ)
    (deRhamCohomology (𝓡 4) (FlatTorus 4) q) (h.trans (TensorProduct.tmul_zero _ 1).symm))

/-- **A line bundle with non-zero classes.**  Let `a b ≠ 0`.  On the torus of dimension four the
line bundles with `iR/2π = a dx₀ ∧ dx₁ + b dx₂ ∧ dx₃` have a Chern character and a Todd class that
do not vanish in the degrees two and four, and there is such a bundle. -/
theorem exists_isChernCharacter_and_isToddClass_torus (hab : a * b ≠ 0) :
    (∃ L : HermitianLineConnection (𝓡 4) (FlatTorus 4), L.HasCurvature (lineCurvature a b)) ∧
      ∀ L : HermitianLineConnection (𝓡 4) (FlatTorus 4), L.HasCurvature (lineCurvature a b) →
        (∃ c, L.connection.IsChernCharacter Unit c ∧ c 2 ≠ 0 ∧ c 4 ≠ 0) ∧
          ∃ c, L.connection.IsToddClass Unit c ∧ c 2 ≠ 0 ∧ c 4 ≠ 0 := by
  refine ⟨⟨_, hasCurvature_lineBundle a b⟩, fun L hL => ?_⟩
  let s : ∀ x, Module.Basis Unit ℂ (L.core.Fiber x) := fun _ => Module.Basis.singleton Unit ℂ
  have h1 := mk_power_one_ne_zero hL hab
  have h2 := mk_power_two_ne_zero hL hab
  obtain ⟨c, hc, -⟩ := existsUnique_isChernCharacter L.connection s
  obtain ⟨t, ht, -⟩ := existsUnique_isToddClass L.connection s
  have hc' := ((hc L.connection).eq_exp hL).1
  have ht' := ((ht L.connection).eq_div hL).1
  refine ⟨⟨c, hc _, ?_, ?_⟩, t, ht _, ?_, ?_⟩
  · exact (hc' 1).trans_ne (one_tmul_mk_smul_ne_zero (by norm_num) h1)
  · exact (hc' 2).trans_ne (one_tmul_mk_smul_ne_zero (by norm_num) h2)
  · exact (ht' 1).trans_ne (one_tmul_mk_smul_ne_zero (by norm_num) h1)
  · exact (ht' 2).trans_ne (one_tmul_mk_smul_ne_zero (by norm_num) h2)

end Torus

end ComplexVectorBundle.Connection

end
