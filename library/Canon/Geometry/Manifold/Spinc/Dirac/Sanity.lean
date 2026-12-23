/-
Tests for the spin-c Dirac operator in the model of the Pauli matrices.
-/
import Canon.Geometry.Manifold.Spinc.Dirac
import Canon.Manifold.FrameCalculus.Sanity
import Canon.Geometry.Manifold.Spinc.Frame.Sanity
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.Manifold.HalfTurnFrame
import Canon.SeibergWitten.Dirac
import Canon.SeibergWitten.Spinor.Sanity

/-!
# Tests for the spin-c Dirac operator in the model of the Pauli matrices

The matrices:

* `(v·σ)² = |v|²`, `v·σ` is Hermitian and additive in `v`, and `v·σ = σ_j` for the `j`-th basis
  vector;
* for a unit vector `u x` the matrix `P = (1 + u·σ) / 2` is a Hermitian idempotent of trace
  one on whose image `u·σ` is the identity: the orthogonal projection onto a line;
  for the third frame field it is the projection onto the first coordinate line, for its
  opposite the projection onto the second, and for the second frame field `Pᵀ ≠ P`;
  for the zero vector it is not a projection.

The operator, on every three-manifold with a frame:

* its matrices `-i σ_j` are the values of the Clifford multiplication `SpincFrame.cliffordMul`
  on an orthonormal basis;
* where `P` is idempotent, the connection and the operator map fields which lie in
  `S = ℂ² ⊗ L_u` to such fields;
* the connection of a constant field consists of the connection forms alone;
* the operator is additive, and it satisfies the Leibniz rule
  `D_A (f Ψ) = f D_A Ψ + c(df) Ψ` on sections of `S`: a first-order operator whose symbol is
  Clifford multiplication;
* a change of the one-form `b` by `β` adds `(β·σ) Ψ`, that is `i c(β) Ψ`;
* it is gauge covariant: `D_{A'} (γ Ψ) = γ D_A Ψ` for `i b' γ + dγ = i b γ`;
* where the brackets of the frame vanish, `D_A Ψ₀ = (b·σ) Ψ₀` for a constant field `Ψ₀`.

Values:

* on the flat three-torus the characters give eigenvectors:
  `D_A (γ_k Ψ₀) = γ_k ((2 π k + b)·σ) Ψ₀`, and for a one-form with constant components `β` the
  square of the operator multiplies `γ_k Ψ₀` by `|2 π k + β|²`; constant fields are harmonic
  for `b = 0`, while for `b = dx⁰` the operator is `σ₁` on them and only zero is harmonic;
* on the frame `∂₀, exp (x₀) ∂₁, ∂₂`, whose metric is not flat, a constant section is not
  harmonic: `D_A Ψ₀ = (i / 2) σ₁ Ψ₀`, from the spin connection;
* on the half-turn manifold, a closed flat manifold whose twisted frame turns about its first
  field, the constant sections are eigenvectors: `D_A Ψ₀ = -π Ψ₀`.

The quaternion model: for the spin-c structure of the third field of a frame, the connection
and the operator correspond to `SeibergWitten.spinorDeriv` and `SeibergWitten.dirac` on spinors
with values in the quaternions, for the gauge field `A₀ + 2 i b`.
-/

namespace SpincFrame

open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Quaternion
open Set Manifold

section Matrices

/-- The matrix `v·σ` of the `j`-th basis vector is the Pauli matrix `σ_j`. -/
theorem pauliVector_single (j : Fin 3) : pauliVector (Pi.single j 1) = pauli j := by
  fin_cases j <;> simp [pauliVector]

/-- **The Clifford relation**: `(v·σ)² = |v|²`. -/
theorem pauliVector_mul_self (v : Fin 3 → ℝ) :
    pauliVector v * pauliVector v = ((∑ j, v j ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauliVector, pauli, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq]

/-- The matrix `v·σ` is Hermitian. -/
theorem pauliVector_conjTranspose (v : Fin 3 → ℝ) : (pauliVector v)ᴴ = pauliVector v := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauliVector, pauli, Fin.sum_univ_three, Matrix.conjTranspose_apply]

/-- The matrix `v·σ` is additive in `v`. -/
theorem pauliVector_add (v w : Fin 3 → ℝ) :
    pauliVector (fun j => v j + w j) = pauliVector v + pauliVector w := by
  simp [pauliVector, add_smul, Finset.sum_add_distrib]

end Matrices

section Projection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {x : M}

/-- **`P` is idempotent** where `u` has unit length. -/
theorem lineProjection_mul_self (h : ∑ j, he.coeff j x (u x) ^ 2 = 1) :
    lineProjection he u x * lineProjection he u x = lineProjection he u x := by
  have hV := pauliVector_mul_self fun j => he.coeff j x (u x)
  rw [h, Complex.ofReal_one, one_smul] at hV
  have h2 : (1 + pauliVector fun j => he.coeff j x (u x)) *
      (1 + pauliVector fun j => he.coeff j x (u x)) =
      (2 : ℂ) • (1 + pauliVector fun j => he.coeff j x (u x)) := by
    simp only [add_mul, mul_add, one_mul, mul_one, hV, two_smul]
    abel
  rw [lineProjection, smul_mul_smul_comm, h2, smul_smul]
  norm_num

/-- **`P` is Hermitian.** -/
theorem lineProjection_conjTranspose :
    (lineProjection he u x)ᴴ = lineProjection he u x := by
  rw [lineProjection, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, pauliVector_conjTranspose]
  simp

/-- **`P` has trace one**: its image is a line. -/
theorem trace_lineProjection : (lineProjection he u x).trace = 1 := by
  simp [lineProjection, pauliVector, pauli, Fin.sum_univ_three, Matrix.trace, Fin.sum_univ_two]
  ring

/-- **The line `L_u`**: where `u` has unit length, `u·σ` is the identity on the image of `P`. -/
theorem pauliVector_mul_lineProjection (h : ∑ j, he.coeff j x (u x) ^ 2 = 1) :
    pauliVector (fun j => he.coeff j x (u x)) * lineProjection he u x =
      lineProjection he u x := by
  have hV := pauliVector_mul_self fun j => he.coeff j x (u x)
  rw [h, Complex.ofReal_one, one_smul] at hV
  rw [lineProjection, mul_smul_comm, mul_add, mul_one, hV, add_comm]

/-- **A value.**  For the third field of the frame, `P` is the projection onto the first
coordinate line of `ℂ²`. -/
theorem lineProjection_frame_two : lineProjection he (e 2) x = !![1, 0; 0, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [lineProjection, pauliVector, pauli, he.coeff_self (mem_univ x)]
  norm_num

/-- **A value.**  For the opposite of the third field of the frame, `P` is the projection onto
the second coordinate line: the line depends on the direction of `u`. -/
theorem lineProjection_neg_frame_two :
    lineProjection he (fun y => -e 2 y) x = !![0, 0; 0, 1] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [lineProjection, pauliVector, pauli, he.coeff_self (mem_univ x)]
  norm_num

/-- **A value.**  For the second field of the frame, `P` is not symmetric, so the transpose in
the condition `Ψ Pᵀ = Ψ` matters. -/
theorem lineProjection_frame_one :
    lineProjection he (e 1) x = (1 / 2 : ℂ) • !![1, -Complex.I; Complex.I, 1] ∧
      (lineProjection he (e 1) x)ᵀ ≠ lineProjection he (e 1) x := by
  have h : lineProjection he (e 1) x = (1 / 2 : ℂ) • !![1, -Complex.I; Complex.I, 1] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [lineProjection, pauliVector, pauli, he.coeff_self (mem_univ x)]
  refine ⟨h, fun h' => ?_⟩
  rw [h] at h'
  have h01 := congrFun (congrFun h' 0) 1
  simp at h01
  have h2 := congrArg Complex.im h01
  simp at h2
  norm_num at h2

/-- **Not a projection.**  For the zero vector, which is not of unit length, `P` is half the
identity and is not idempotent. -/
theorem lineProjection_zero_mul_self_ne :
    lineProjection he 0 x * lineProjection he 0 x ≠ lineProjection he 0 x := by
  have h : lineProjection he 0 x = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [lineProjection, pauliVector]
  rw [h]
  intro h'
  have h00 := congrFun (congrFun h' 0) 0
  simp at h00

end Projection

section Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
  {Ψ : M → Matrix (Fin 2) (Fin 2) ℂ} {x : M}

/-- **Clifford multiplication.**  The matrices `-i σ_j` of the operator are the values of the
Clifford multiplication `SpincFrame.cliffordMul` on an orthonormal basis: for every such basis
`B` of a Euclidean three-space, `D_A Ψ = ∑ c(B j) ∇^A_{e j} Ψ`. -/
theorem diracOperator_eq_sum_cliffordMul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (B : OrthonormalBasis (Fin 3) ℝ V) :
    diracOperator he u b Ψ x =
      ∑ j, cliffordMul B (B j) * frameCovariantDerivative he u b Ψ j x := by
  simp only [Checks.cliffordMul_basis]
  rfl

/-- **The connection preserves `S`.**  Where `P` is idempotent, the covariant derivative of a
field which lies in `S = ℂ² ⊗ L_u` at `x` lies in `S` at `x`. -/
theorem frameCovariantDerivative_mul_transpose_lineProjection
    (hP : lineProjection he u x * lineProjection he u x = lineProjection he u x)
    (hΨ : Ψ x * (lineProjection he u x)ᵀ = Ψ x) (j : Fin 3) :
    frameCovariantDerivative he u b Ψ j x * (lineProjection he u x)ᵀ =
      frameCovariantDerivative he u b Ψ j x := by
  have hT : (lineProjection he u x)ᵀ * (lineProjection he u x)ᵀ = (lineProjection he u x)ᵀ := by
    rw [← Matrix.transpose_mul, hP]
  unfold frameCovariantDerivative
  rw [add_mul, Matrix.mul_assoc, hT, Matrix.smul_mul, hΨ]

/-- **The operator maps sections of `S` to sections of `S`.**  Where `P` is idempotent, as it is
for a unit vector field, and `Ψ` lies in `S = ℂ² ⊗ L_u`, so does `D_A Ψ`. -/
theorem diracOperator_mul_transpose_lineProjection
    (hP : lineProjection he u x * lineProjection he u x = lineProjection he u x)
    (hΨ : Ψ x * (lineProjection he u x)ᵀ = Ψ x) :
    diracOperator he u b Ψ x * (lineProjection he u x)ᵀ = diracOperator he u b Ψ x := by
  unfold diracOperator
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_assoc, frameCovariantDerivative_mul_transpose_lineProjection hP hΨ]

/-- **Dependence on the one-form.**  If the one-forms `b'` and `b` differ at `x` by `β`, then
`D_{A'} Ψ = D_A Ψ + (β·σ) Ψ`, which is `i c(β) Ψ`: the operator is coupled to the connection
`P ∘ d + i b` of `L_u` through Clifford multiplication by `i b`. -/
theorem diracOperator_eq_add_pauliVector_mul {b' : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {β : Fin 3 → ℝ} (hb : ∀ j, b' x (e j x) = b x (e j x) + β j) :
    diracOperator he u b' Ψ x = diracOperator he u b Ψ x + pauliVector β * Ψ x := by
  unfold diracOperator frameCovariantDerivative pauliVector
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hb j, Matrix.mul_add, Matrix.mul_add, add_assoc]
  congr 1
  rw [Complex.ofReal_add, mul_add, add_smul, Matrix.mul_add]
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
  congr 1
  rw [mul_comm Complex.I, mul_assoc, mul_neg, Complex.I_mul_I]
  ring

/-- **The connection of a constant field** is given by the connection forms: its derivative
term vanishes, and what is left is the spin connection and the one-form. -/
theorem frameCovariantDerivative_const (Ψ₀ : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 3) :
    frameCovariantDerivative he u b (fun _ => Ψ₀) j x =
      ((1 / 2 : ℂ) • ∑ k, ∑ l with k < l, (frameLeviCivitaCoeff he j k l x : ℂ) •
        ((-Complex.I • pauli k) * (-Complex.I • pauli l) * Ψ₀)) * (lineProjection he u x)ᵀ +
        (Complex.I * (b x (e j x) : ℂ)) • Ψ₀ := by
  unfold frameCovariantDerivative
  rw [frameDeriv_const, zero_add]

/-- **The Leibniz rule for the connection**: `∇^A_{e j} (f Ψ) = f ∇^A_{e j} Ψ + (e j f) Ψ Pᵀ`
for a complex function `f`. -/
theorem frameCovariantDerivative_smul {f : M → ℂ} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hΨ : MDifferentiableAt (M' := Fin 2 → Fin 2 → ℂ) I 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) Ψ x) (j : Fin 3) :
    frameCovariantDerivative he u b (fun y => f y • Ψ y) j x =
      f x • frameCovariantDerivative he u b Ψ j x +
        frameDeriv e j f x • (Ψ x * (lineProjection he u x)ᵀ) := by
  have hd : frameDeriv e j (fun y => f y • Ψ y) x =
      f x • frameDeriv e j Ψ x + frameDeriv e j f x • Ψ x :=
    frameDeriv_bilin e j (ContinuousLinearMap.lsmul ℝ ℂ (E := Matrix (Fin 2) (Fin 2) ℂ)) hf hΨ
  have hL : (∑ k : Fin 3, ∑ l with k < l, (frameLeviCivitaCoeff he j k l x : ℂ) •
      ((-Complex.I • pauli k) * (-Complex.I • pauli l) * (f x • Ψ x))) =
      f x • ∑ k : Fin 3, ∑ l with k < l, (frameLeviCivitaCoeff he j k l x : ℂ) •
        ((-Complex.I • pauli k) * (-Complex.I • pauli l) * Ψ x) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_smul, smul_comm]
  unfold frameCovariantDerivative
  rw [hd, hL]
  simp only [add_mul, Matrix.smul_mul, smul_add, smul_smul]
  rw [mul_comm (f x) (1 / 2), mul_comm (f x) (Complex.I * _)]
  abel

/-- **A first-order operator whose symbol is Clifford multiplication.**  For a complex function
`f` and a field `Ψ` which lies in `S` at `x`, both differentiable at `x`,
`D_A (f Ψ) = f D_A Ψ + c(df) Ψ`, where `c(df) = ∑ (e j f) c(e j)` and `c(e j) = -i σ_j`. -/
theorem diracOperator_smul {f : M → ℂ} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hΨ : MDifferentiableAt (M' := Fin 2 → Fin 2 → ℂ) I 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) Ψ x)
    (hS : Ψ x * (lineProjection he u x)ᵀ = Ψ x) :
    diracOperator he u b (fun y => f y • Ψ y) x =
      f x • diracOperator he u b Ψ x +
        ∑ j, frameDeriv e j f x • ((-Complex.I • pauli j) * Ψ x) := by
  unfold diracOperator
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [frameCovariantDerivative_smul hf hΨ, hS, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]

/-- **Additivity**: `D_A (Ψ + Φ) = D_A Ψ + D_A Φ` for fields differentiable at `x`. -/
theorem diracOperator_add {Φ : M → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : MDifferentiableAt (M' := Fin 2 → Fin 2 → ℂ) I 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) Ψ x)
    (hΦ : MDifferentiableAt (M' := Fin 2 → Fin 2 → ℂ) I 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) Φ x) :
    diracOperator he u b (fun y => Ψ y + Φ y) x =
      diracOperator he u b Ψ x + diracOperator he u b Φ x := by
  have hd : ∀ j, frameDeriv e j (fun y => Ψ y + Φ y) x =
      frameDeriv e j Ψ x + frameDeriv e j Φ x := fun j => frameDeriv_add e j hΨ hΦ
  unfold diracOperator frameCovariantDerivative
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hd j, ← Matrix.mul_add]
  congr 1
  simp only [Matrix.mul_add, smul_add, Finset.sum_add_distrib, add_mul]
  abel

/-- **Gauge covariance.**  Let `γ` be a complex function and `b'` a one-form with
`i b' (e j) γ + e j γ = i b (e j) γ` at `x` for the three fields of the frame; for
`γ = exp (i θ)` this says `b' = b - dθ`.  Then `D_{A'} (γ Ψ) = γ D_A Ψ` at `x`, for every field
`Ψ` which lies in `S` at `x`. -/
theorem diracOperator_gauge {γ : M → ℂ} {b' : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hγ : MDifferentiableAt I 𝓘(ℝ, ℂ) γ x)
    (hΨ : MDifferentiableAt (M' := Fin 2 → Fin 2 → ℂ) I 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) Ψ x)
    (hS : Ψ x * (lineProjection he u x)ᵀ = Ψ x)
    (hb : ∀ j, Complex.I * (b' x (e j x) : ℂ) * γ x + frameDeriv e j γ x =
      Complex.I * (b x (e j x) : ℂ) * γ x) :
    diracOperator he u b' (fun y => γ y • Ψ y) x = γ x • diracOperator he u b Ψ x := by
  unfold diracOperator
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [frameCovariantDerivative_smul hγ hΨ, hS, ← Matrix.mul_smul]
  congr 1
  unfold frameCovariantDerivative
  rw [smul_add, smul_add, add_assoc, smul_smul, smul_smul, ← add_smul]
  congr 2
  linear_combination hb j

/-- **On a frame with vanishing brackets** the operator of a constant field is Clifford
multiplication by the one-form: `D_A Ψ₀ = (b·σ) Ψ₀`, with `b·σ = ∑ b (e j) σ_j`. -/
theorem diracOperator_const_of_structureFunction_eq_zero
    (h0 : ∀ i j k, structureFunction he i j k x = 0) (Ψ₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    diracOperator he u b (fun _ => Ψ₀) x = pauliVector (fun j => b x (e j x)) * Ψ₀ := by
  unfold diracOperator pauliVector
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [frameCovariantDerivative_const]
  simp only [frameLeviCivitaCoeff, h0, sub_self, zero_div, Complex.ofReal_zero, zero_smul,
    Finset.sum_const_zero, smul_zero, Matrix.zero_mul, zero_add, add_zero]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
  congr 1
  rw [mul_comm Complex.I, mul_assoc, mul_neg, Complex.I_mul_I]
  ring

end Operator

section Torus

open Manifold.FlatTorus

variable {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
  {b : (q : FlatTorus 3) → TangentSpace (𝓡 3) q →L[ℝ] ℝ}

/-- **Characters of the flat torus give eigenvectors.**  On the flat three-torus with its
coordinate frame let `Ψ₀` be a constant matrix with `Ψ₀ Pᵀ = Ψ₀` at `q`, and `γ_k` the character
of frequency `k`.  Then `D_A (γ_k Ψ₀) = γ_k ((2 π k + b)·σ) Ψ₀` at `q`. -/
theorem diracOperator_torusPhase_smul (k : Fin 3 → ℤ) {Ψ₀ : Matrix (Fin 2) (Fin 2) ℂ}
    {q : FlatTorus 3} (hS : Ψ₀ * (lineProjection isLocalFrameOn_torusFrame u q)ᵀ = Ψ₀) :
    diracOperator isLocalFrameOn_torusFrame u b (fun y => torusPhase k y • Ψ₀) q =
      torusPhase k q •
        (pauliVector (fun j => 2 * Real.pi * k j + b q (torusFrame j q)) * Ψ₀) := by
  have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (torusPhase k) q :=
    ((contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase k)).mdifferentiableAt (by simp)
  rw [diracOperator_smul (Ψ := fun _ => Ψ₀) hf mdifferentiableAt_const hS,
    diracOperator_const_of_structureFunction_eq_zero
      (fun i j l => structureFunction_torusFrame i j l q),
    pauliVector_add, add_mul, smul_add, add_comm]
  congr 1
  rw [pauliVector, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [frameDeriv_torusPhase, Matrix.smul_mul, Matrix.smul_mul, smul_smul, smul_smul]
  congr 1
  push_cast
  linear_combination (-2 * Real.pi * (k j : ℂ) * torusPhase k q) * Complex.I_mul_I

/-- **The square of the operator on the flat torus.**  For the spin-c structure of the third
coordinate field and a one-form with constant components `β`, the square of the operator
multiplies `γ_k Ψ₀`, for a constant section `Ψ₀` of `S`, by `|2 π k + β|²`: these are
eigenvectors of the Laplacian `D_A²`. -/
theorem diracOperator_diracOperator_torusPhase_smul (k : Fin 3 → ℤ) {β : Fin 3 → ℝ}
    (hb : ∀ q j, b q (torusFrame j q) = β j) {Ψ₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : Ψ₀ * !![1, 0; 0, 0] = Ψ₀) (q : FlatTorus 3) :
    diracOperator isLocalFrameOn_torusFrame (torusFrame 2) b
        (diracOperator isLocalFrameOn_torusFrame (torusFrame 2) b
          (fun y => torusPhase k y • Ψ₀)) q =
      ((∑ j, (2 * Real.pi * k j + β j) ^ 2 : ℝ) : ℂ) • (torusPhase k q • Ψ₀) := by
  have hP : ∀ y : FlatTorus 3,
      (lineProjection isLocalFrameOn_torusFrame (torusFrame 2) y)ᵀ = !![1, 0; 0, 0] := by
    intro y
    rw [lineProjection_frame_two]
    ext a c
    fin_cases a <;> fin_cases c <;> rfl
  have h1 : diracOperator isLocalFrameOn_torusFrame (torusFrame 2) b
      (fun y => torusPhase k y • Ψ₀) =
      fun y => torusPhase k y • (pauliVector (fun j => 2 * Real.pi * k j + β j) * Ψ₀) := by
    funext y
    rw [diracOperator_torusPhase_smul k ((hP y).symm ▸ hS)]
    simp only [hb]
  rw [h1, diracOperator_torusPhase_smul k
    (by rw [hP, Matrix.mul_assoc, hS]), ← Matrix.mul_assoc]
  simp only [hb]
  rw [pauliVector_mul_self, Matrix.smul_mul, Matrix.one_mul, smul_comm]

/-- **Constant fields are harmonic for `b = 0`** on the flat torus, for every `u`. -/
theorem diracOperator_torusFrame_zero_const (Ψ₀ : Matrix (Fin 2) (Fin 2) ℂ) (q : FlatTorus 3) :
    diracOperator isLocalFrameOn_torusFrame u 0 (fun _ => Ψ₀) q = 0 := by
  rw [diracOperator_const_of_structureFunction_eq_zero
    (fun i j l => structureFunction_torusFrame i j l q)]
  simp [pauliVector]

/-- **A value.**  On the flat torus with the one-form `b = dx⁰`, the operator of a constant
field is multiplication by the first Pauli matrix: `D_A Ψ₀ = σ₁ Ψ₀`. -/
theorem diracOperator_torusFrame_proj_const (Ψ₀ : Matrix (Fin 2) (Fin 2) ℂ) (q : FlatTorus 3) :
    diracOperator isLocalFrameOn_torusFrame u
      (fun _ => (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
      (fun _ => Ψ₀) q = pauli 0 * Ψ₀ := by
  have hb : (fun j => (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (torusFrame j q)) = Pi.single 0 1 := by
    funext j
    show (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 = _
    rw [PiLp.single_apply, Pi.single_apply]
    simp [eq_comm]
  refine (diracOperator_const_of_structureFunction_eq_zero
    (fun i j l => structureFunction_torusFrame i j l q) Ψ₀).trans ?_
  exact (congrArg (fun v => pauliVector v * Ψ₀) hb).trans (by rw [pauliVector_single])

/-- **Constant fields are not harmonic for `b = dx⁰`**: on the flat torus with this one-form
the only constant field in the kernel of the operator is zero. -/
theorem diracOperator_torusFrame_proj_const_eq_zero_iff (Ψ₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (q : FlatTorus 3) :
    diracOperator isLocalFrameOn_torusFrame u
      (fun _ => (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
      (fun _ => Ψ₀) q = 0 ↔ Ψ₀ = 0 := by
  rw [diracOperator_torusFrame_proj_const]
  constructor
  · intro h
    have h2 := congrArg (fun X => pauli 0 * X) h
    simpa [← Matrix.mul_assoc, Checks.pauli_mul_self] using h2
  · rintro rfl
    exact Matrix.mul_zero _

end Torus

section ExpFrame

/-- **The spin connection.**  On `ℝ³` with the frame `∂₀, exp (x₀) ∂₁, ∂₂`, whose metric is not
flat, take `b = 0` and a constant matrix `Ψ₀` with `Ψ₀ Pᵀ = Ψ₀` at `x`.  Then
`D_A Ψ₀ = (i / 2) σ₁ Ψ₀` at `x`: the constant field is not parallel, and the only contribution
is `c(e₂) (1/2) ω₁₂(e₂) c(e₁) c(e₂) Ψ₀` with `ω₁₂(e₂) = g (∇_{e₂} e₁, e₂) = -1`, in the
numbering `e₁, e₂, e₃` of the frame. -/
theorem diracOperator_expFrame_const {u : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x}
    {Ψ₀ : Matrix (Fin 2) (Fin 2) ℂ} {x : Fin 3 → ℝ}
    (hS : Ψ₀ * (lineProjection isLocalFrameOn_expFrame u x)ᵀ = Ψ₀) :
    diracOperator isLocalFrameOn_expFrame u 0 (fun _ => Ψ₀) x =
      (Complex.I / 2) • (pauli 0 * Ψ₀) := by
  have h102 : frameLeviCivitaCoeff isLocalFrameOn_expFrame 1 0 2 x = 0 := by
    simp [frameLeviCivitaCoeff, structureFunction_expFrame]
  have h112 : frameLeviCivitaCoeff isLocalFrameOn_expFrame 1 1 2 x = 0 := by
    simp [frameLeviCivitaCoeff, structureFunction_expFrame]
  have hc : pauli 1 * (pauli 0 * (pauli 1 * Ψ₀)) = -(pauli 0 * Ψ₀) := by
    have h : pauli 1 * pauli 0 * pauli 1 = -pauli 0 := by
      ext a c
      fin_cases a <;> fin_cases c <;>
        simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.neg_mul]
  have h0 : ∀ j : Fin 3, j ≠ 1 → (∑ k : Fin 3, ∑ l with k < l,
      (frameLeviCivitaCoeff isLocalFrameOn_expFrame j k l x : ℂ) •
        ((-Complex.I • pauli k) * (-Complex.I • pauli l) * Ψ₀)) = 0 := by
    intro j hj
    simp [frameLeviCivitaCoeff_expFrame_of_ne_one _ _ _ hj]
  have h1 : (∑ k : Fin 3, ∑ l with k < l,
      (frameLeviCivitaCoeff isLocalFrameOn_expFrame 1 k l x : ℂ) •
        ((-Complex.I • pauli k) * (-Complex.I • pauli l) * Ψ₀)) =
      -((-Complex.I • pauli 0) * (-Complex.I • pauli 1) * Ψ₀) := by
    simp [Fin.sum_univ_three, Finset.sum_filter, h102, h112,
      frameLeviCivitaCoeff_expFrame_one_zero_one]
  unfold diracOperator
  simp only [frameCovariantDerivative_const]
  rw [Fin.sum_univ_three, h0 0 (by decide), h0 2 (by decide), h1]
  simp only [Pi.zero_apply, zero_apply, Complex.ofReal_zero, mul_zero,
    zero_smul, add_zero, smul_zero, Matrix.zero_mul, zero_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_smul, smul_smul, Matrix.mul_assoc, hS, hc]
  rw [Complex.I_mul_I]
  simp only [neg_neg]
  rw [← neg_smul]
  congr 1
  ring

/-- **A section which is not harmonic.**  For the spin-c structure of the third field of this
frame, where `P` is the projection onto the first coordinate line, the constant section with
the single entry `1` has `D_A Ψ₀ = (i / 2) σ₁ Ψ₀`, which is not zero. -/
theorem diracOperator_expFrame_const_ne_zero (x : Fin 3 → ℝ) :
    diracOperator isLocalFrameOn_expFrame (expFrame 2) 0 (fun _ => !![1, 0; 0, 0]) x =
        !![0, 0; Complex.I / 2, 0] ∧
      diracOperator isLocalFrameOn_expFrame (expFrame 2) 0 (fun _ => !![1, 0; 0, 0]) x ≠ 0 := by
  have hS : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
      (lineProjection isLocalFrameOn_expFrame (expFrame 2) x)ᵀ = !![1, 0; 0, 0] := by
    rw [lineProjection_frame_two]
    ext a c
    fin_cases a <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h : diracOperator isLocalFrameOn_expFrame (expFrame 2) 0 (fun _ => !![1, 0; 0, 0]) x =
      !![0, 0; Complex.I / 2, 0] := by
    rw [diracOperator_expFrame_const hS]
    ext a c
    fin_cases a <;> fin_cases c <;> simp [pauli]
  refine ⟨h, ?_⟩
  rw [h]
  intro h'
  have h10 := congrFun (congrFun h' 1) 0
  simp at h10

end ExpFrame

section HalfTurn

open Manifold.HalfTurn

/-- **A closed manifold with a rotating frame.**  On the half-turn manifold with its twisted
frame, orthonormal for the flat metric, take `b = 0` and a constant matrix `Ψ₀` with
`Ψ₀ Pᵀ = Ψ₀` at `Q`.  Then `D_A Ψ₀ = -π Ψ₀` at `Q`: the frame turns about its first field, the
only connection form is `ω₂₃(e₁) = g (∇_{e₁} e₂, e₃) = 2 π`, in the numbering `e₁, e₂, e₃` of
the frame, and `c(e₁) (1/2) ω₂₃(e₁) c(e₂) c(e₃) = π c(e₁) c(e₂) c(e₃) = -π`. -/
theorem diracOperator_halfTurn_const {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    {Ψ₀ : Matrix (Fin 2) (Fin 2) ℂ} {Q : HalfTurn}
    (hS : Ψ₀ * (lineProjection isLocalFrameOn_frame u Q)ᵀ = Ψ₀) :
    diracOperator isLocalFrameOn_frame u 0 (fun _ => Ψ₀) Q = -(Real.pi : ℂ) • Ψ₀ := by
  have hΓ : ∀ i j k : Fin 3, frameLeviCivitaCoeff isLocalFrameOn_frame i j k Q =
      if i = 0 ∧ j = 1 ∧ k = 2 then 2 * Real.pi
      else if i = 0 ∧ j = 2 ∧ k = 1 then -(2 * Real.pi) else 0 := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [frameLeviCivitaCoeff, structureFunction_frame, structureConst, twistDeriv]
  have hc : pauli 0 * (pauli 1 * (pauli 2 * Ψ₀)) = Complex.I • Ψ₀ := by
    have h : pauli 0 * pauli 1 * pauli 2 = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a c
      fin_cases a <;> fin_cases c <;>
        simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul]
  unfold diracOperator
  simp only [frameCovariantDerivative_const]
  simp (decide := true) only [Fin.sum_univ_three, Finset.sum_filter, hΓ, ↓reduceIte]
  simp only [Pi.zero_apply, zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, zero_smul,
    add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.mul_assoc, hS, hc]
  rw [smul_zero, add_zero, add_zero]
  congr 1
  push_cast
  linear_combination (-(Real.pi : ℂ) * (Complex.I ^ 2 - 1)) * Complex.I_mul_I

end HalfTurn

section Quaternions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}

/-- A spinor of the quaternion model as a section of `S = ℂ² ⊗ L_u` for the third field of the
frame, where `L_u` is the first coordinate line: the quaternion `q` gives the matrix whose first
column is `(q.re - i q.imK, q.imJ - i q.imI)` and whose second column vanishes.  This is the
first column of the matrix `q.re - i (q.imI σ₁ + q.imJ σ₂ + q.imK σ₃)`. -/
def quaternionSpinor : ℍ[ℝ] →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := !![(q.re : ℂ) - Complex.I * q.imK, 0; (q.imJ : ℂ) - Complex.I * q.imI, 0]
  map_add' p q := by
    ext a c
    fin_cases a <;> fin_cases c <;> simp <;> ring
  map_smul' r q := by
    ext a c
    fin_cases a <;> fin_cases c <;> simp <;> ring

/-- The matrix of a quaternion spinor lies in `ℂ² ⊗ L_u` for the first coordinate line. -/
theorem quaternionSpinor_mul (q : ℍ[ℝ]) :
    quaternionSpinor q * !![1, 0; 0, 0] = quaternionSpinor q := by
  ext a c
  fin_cases a <;> fin_cases c <;> simp [quaternionSpinor, Matrix.mul_apply, Fin.sum_univ_two]

/-- Clifford multiplication in the two models: left multiplication by the imaginary quaternion
of `v` is multiplication by `-i v·σ`. -/
theorem quaternionSpinor_clifford (v : Fin 3 → ℝ) (q : ℍ[ℝ]) :
    quaternionSpinor (SeibergWitten.clifford v q) =
      (-Complex.I • pauliVector v) * quaternionSpinor q := by
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [quaternionSpinor, SeibergWitten.clifford, SeibergWitten.re_imQ, SeibergWitten.imI_imQ,
      SeibergWitten.imJ_imQ, SeibergWitten.imK_imQ, pauliVector, pauli,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, Complex.ext_iff] <;>
    (try constructor) <;> ring

/-- The complex structure in the two models: right multiplication by the third imaginary unit,
which is multiplication by `-i` for the complex structure of the third field, is
multiplication of the matrix by `-i`. -/
theorem quaternionSpinor_mul_imQ (q : ℍ[ℝ]) :
    quaternionSpinor (q * SeibergWitten.imQ (Pi.single 2 1)) = -Complex.I • quaternionSpinor q := by
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [quaternionSpinor, SeibergWitten.re_imQ, SeibergWitten.imI_imQ,
      SeibergWitten.imJ_imQ, SeibergWitten.imK_imQ, Complex.ext_iff]

omit [IsManifold I ∞ M] in
/-- The derivative along a frame field commutes with linear maps from the quaternions. -/
theorem frameDeriv_linearMap_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : ℍ[ℝ] →ₗ[ℝ] W) {ψ : M → ℍ[ℝ]} (hψ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) ψ x) (j : Fin 3) :
    frameDeriv e j (fun y => L (ψ y)) x = L (frameDeriv e j ψ x) :=
  frameDeriv_clm_comp e j (LinearMap.toContinuousLinearMap L) hψ

/-- **The connections of the two models agree.**  For the spin-c structure of the third field
of the frame, the covariant derivative of the matrix field of a quaternion spinor `ψ`, for the
connection `P ∘ d + i b` of `L_u`, is the matrix of the covariant derivative
`SeibergWitten.spinorDeriv` of `ψ` for the gauge field `A₀ + 2 i b` of the determinant line:
the tensor square doubles the one-form. -/
theorem frameCovariantDerivative_quaternionSpinor {ψ : M → ℍ[ℝ]}
    (hψ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) ψ x) (j : Fin 3) :
    frameCovariantDerivative he (e 2) b (fun y => quaternionSpinor (ψ y)) j x =
      quaternionSpinor (SeibergWitten.spinorDeriv he (e 2) x (fun i => 2 * b x (e i x)) (ψ x)
        (fun i => frameDeriv e i ψ x) j) := by
  have hP : (lineProjection he (e 2) x)ᵀ = !![1, 0; 0, 0] := by
    rw [lineProjection_frame_two]
    ext a c
    fin_cases a <;> fin_cases c <;> rfl
  have hdir : ∀ y, SeibergWitten.direction he (e 2) y = Pi.single 2 1 := by
    intro y
    funext i
    fin_cases i <;> simp [SeibergWitten.direction, he.coeff_self (mem_univ y)]
  have hn : (fun y => SeibergWitten.imQ (SeibergWitten.direction he (e 2) y)) =
      fun _ => SeibergWitten.imQ (Pi.single 2 1) := funext fun y => by rw [hdir]
  have hspin : SeibergWitten.spinCoeff he j x = SeibergWitten.imQ
      ![frameLeviCivitaCoeff he j 1 2 x, frameLeviCivitaCoeff he j 2 0 x,
        frameLeviCivitaCoeff he j 0 1 x] := rfl
  have h20 : frameLeviCivitaCoeff he j 2 0 x = -frameLeviCivitaCoeff he j 0 2 x := by
    linarith [frameLeviCivitaCoeff_add_swap he j 0 2 x]
  have h01 : (-Complex.I • pauli 0) * (-Complex.I • pauli 1) = -Complex.I • pauli 2 := by
    ext a c
    fin_cases a <;> fin_cases c <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have h02 : (-Complex.I • pauli 0) * (-Complex.I • pauli 2) = Complex.I • pauli 1 := by
    ext a c
    fin_cases a <;> fin_cases c <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have h12 : (-Complex.I • pauli 1) * (-Complex.I • pauli 2) = -Complex.I • pauli 0 := by
    ext a c
    fin_cases a <;> fin_cases c <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  unfold frameCovariantDerivative SeibergWitten.spinorDeriv
  rw [frameDeriv_linearMap_comp quaternionSpinor hψ, hP, hn, frameDeriv_const, hdir, hspin]
  simp only [mul_zero, zero_mul, smul_zero, sub_zero, map_sub, map_add, map_smul]
  rw [← SeibergWitten.clifford, quaternionSpinor_clifford, quaternionSpinor_mul_imQ, h20]
  simp (decide := true) only [Fin.sum_univ_three, Finset.sum_filter, pauliVector, ↓reduceIte,
    add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [h01, h02, h12]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, quaternionSpinor_mul,
    Complex.ofReal_neg]
  module

/-- **The two models of the Dirac operator agree.**  For the spin-c structure of the third field
of the frame, the operator applied to the matrix field of a quaternion spinor `ψ` is the matrix
of the Dirac operator `SeibergWitten.dirac` of `ψ` for the gauge field `A₀ + 2 i b`. -/
theorem diracOperator_quaternionSpinor {ψ : M → ℍ[ℝ]}
    (hψ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) ψ x) :
    diracOperator he (e 2) b (fun y => quaternionSpinor (ψ y)) x =
      quaternionSpinor (SeibergWitten.dirac he (e 2) x (fun i => 2 * b x (e i x)) (ψ x)
        (fun i => frameDeriv e i ψ x)) := by
  unfold diracOperator SeibergWitten.dirac
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [quaternionSpinor_clifford, pauliVector_single, frameCovariantDerivative_quaternionSpinor hψ]

end Quaternions

end SpincFrame
