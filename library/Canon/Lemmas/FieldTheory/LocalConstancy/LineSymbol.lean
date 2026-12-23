/-
Elliptic complexes on the line: the leading symbol of the Laplacian.
-/
import Canon.Lemmas.FieldTheory.BV.Euclidean.PartialForm
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.ChartComplex
import Canon.Lemmas.FurtherTheory.BV.PlaneDeRham
import Canon.Lemmas.FurtherTheory.BVFields.Elliptic
import Canon.Lemmas.FurtherTheory.BVFields.MulVec
import Canon.Lemmas.FloerAnalysis.CR.MatrixSmooth

/-!
# The symbol of an elliptic complex on the line

On the line a differential operator has one leading coefficient, its iterated commutator with the
coordinate. For an elliptic complex this is a matrix `S` of square zero with exact kernels, and a
matrix `T` with `S T + T S = 1` on the fields. Put back as an operator, `T` makes the
anticommutator with the differential an operator with leading coefficient one.

## Main results

* `BVTheory.symbolInverse_spec`: the matrix `T`.
* `BVTheory.hasLineSymbol_lineLaplacian`: the leading coefficient of the anticommutator.
-/

open scoped Manifold ContDiff Matrix
open FurtherTheory.BV FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

section Matrices

variable {N : ℕ} {S P D D' : Matrix (Fin N) (Fin N) ℝ}

/-- The Laplacian of the matrix `S` on the image of the projector `P`, the identity off it. -/
def symbolLaplacian (S P : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (S + Sᵀ) * (S + Sᵀ) + (1 - P)

/-- The matrix that inverts `S` between its kernels. -/
def symbolInverse (S P : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Sᵀ * (symbolLaplacian S P)⁻¹

/-- The Laplacian of a differential. -/
theorem symbolLaplacian_eq (hSS : S * S = 0) :
    symbolLaplacian S P = S * Sᵀ + Sᵀ * S + (1 - P) := by
  have hSS' : Sᵀ * Sᵀ = 0 := by rw [← Matrix.transpose_mul, hSS, Matrix.transpose_zero]
  simp [symbolLaplacian, add_mul, mul_add, hSS, hSS', add_comm]

/-- The Laplacian is invertible when `S + Sᵀ` is injective on the image of `P`. -/
theorem isUnit_det_symbolLaplacian (hP : P * P = P) (hPt : Pᵀ = P)
    (h : ∀ v, P *ᵥ v = v → (S + Sᵀ) *ᵥ v = 0 → v = 0) : IsUnit (symbolLaplacian S P).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (symbolLaplacian S P).mulVecLin).2 fun v hv => ?_
  have hv' : (S + Sᵀ) *ᵥ ((S + Sᵀ) *ᵥ v) + (1 - P) *ᵥ ((1 - P) *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
      show (1 - P) * (1 - P) = 1 - P by simp [mul_sub, sub_mul, hP]]
    exact hv
  have ht : (S + Sᵀ)ᵀ = S + Sᵀ := by simp [add_comm]
  have ht' : (1 - P)ᵀ = 1 - P := by simp [hPt]
  have hd : ∀ A : Matrix (Fin N) (Fin N) ℝ, Aᵀ = A →
      dotProduct v (A *ᵥ (A *ᵥ v)) = dotProduct (A *ᵥ v) (A *ᵥ v) := fun A hA => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA]
  have h0 := congrArg (dotProduct v) hv'
  rw [dotProduct_add, dotProduct_zero, hd _ ht, hd _ ht'] at h0
  have h1 : 0 ≤ dotProduct ((S + Sᵀ) *ᵥ v) ((S + Sᵀ) *ᵥ v) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h2 : 0 ≤ dotProduct ((1 - P) *ᵥ v) ((1 - P) *ᵥ v) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h3 : (1 - P) *ᵥ v = 0 := dotProduct_self_eq_zero.1 (by linarith)
  refine h v ?_ (dotProduct_self_eq_zero.1 (by linarith))
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h3
  exact h3.symm

/-- A matrix that commutes with an invertible one commutes with its inverse. -/
theorem inv_mul_comm_of {K : Matrix (Fin N) (Fin N) ℝ} (hK : IsUnit K.det) (h : K * D = D' * K) :
    D * K⁻¹ = K⁻¹ * D' := by
  calc D * K⁻¹ = K⁻¹ * (K * D) * K⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul K hK, Matrix.one_mul]
    _ = K⁻¹ * D' := by
        rw [h, ← Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv K hK, Matrix.mul_one]

/-- The inverse takes the image of `D'` to that of `D` when `S` does the opposite. -/
theorem symbolInverse_mul_comm (hP : P * P = P) (hPt : Pᵀ = P) (hSS : S * S = 0)
    (h : ∀ v, P *ᵥ v = v → (S + Sᵀ) *ᵥ v = 0 → v = 0) {D'' : Matrix (Fin N) (Fin N) ℝ}
    (hD : Dᵀ = D) (hD' : D'ᵀ = D') (hD'' : D''ᵀ = D'') (h1 : S * D = D' * S)
    (h2 : S * D' = D'' * S) (hPD : P * D' = D' * P) :
    symbolInverse S P * D' = D * symbolInverse S P := by
  have h1' : Sᵀ * D' = D * Sᵀ := by
    have e := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hD, hD'] at e
    exact e.symm
  have h2' : Sᵀ * D'' = D' * Sᵀ := by
    have e := congrArg Matrix.transpose h2
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hD', hD''] at e
    exact e.symm
  have hK : symbolLaplacian S P * D' = D' * symbolLaplacian S P := by
    rw [symbolLaplacian_eq hSS]
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hPD]
    rw [Matrix.mul_assoc, h1', ← Matrix.mul_assoc, h1, Matrix.mul_assoc, Matrix.mul_assoc Sᵀ, h2,
      ← Matrix.mul_assoc Sᵀ, h2', Matrix.mul_assoc D' Sᵀ]
  rw [symbolInverse, Matrix.mul_assoc,
    ← inv_mul_comm_of (isUnit_det_symbolLaplacian hP hPt h) hK, ← Matrix.mul_assoc, h1',
    Matrix.mul_assoc]

variable (hP : P * P = P) (hPt : Pᵀ = P) (hSS : S * S = 0) (hPS : P * S = S) (hSP : S * P = S)
  (h : ∀ v, P *ᵥ v = v → (S + Sᵀ) *ᵥ v = 0 → v = 0)
include hP hPt h hSS hPS hSP

/-- **The matrix inverts `S`** on the image of the projector. -/
theorem symbolInverse_spec : S * symbolInverse S P + symbolInverse S P * S = P ∧
    P * symbolInverse S P = symbolInverse S P ∧ symbolInverse S P * P = symbolInverse S P := by
  have hK := isUnit_det_symbolLaplacian hP hPt h
  have hPS' : Sᵀ * P = Sᵀ := by
    conv_lhs => rw [← hPt, ← Matrix.transpose_mul, hPS]
  have hSP' : P * Sᵀ = Sᵀ := by
    conv_lhs => rw [← hPt, ← Matrix.transpose_mul, hSP]
  have hKe := symbolLaplacian_eq (P := P) hSS
  have hKS : S * (symbolLaplacian S P)⁻¹ = (symbolLaplacian S P)⁻¹ * S :=
    inv_mul_comm_of hK (by
      simp only [hKe, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hPS, hSP, sub_self,
        add_zero]
      rw [Matrix.mul_assoc Sᵀ, hSS, ← Matrix.mul_assoc S S, hSS]
      simp [Matrix.mul_assoc])
  have hKP : P * (symbolLaplacian S P)⁻¹ = (symbolLaplacian S P)⁻¹ * P :=
    inv_mul_comm_of hK (by
      simp only [hKe, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hP, sub_self, add_zero]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hPS', hSP, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hPS, hSP'])
  have h1 : (1 - P) * (symbolLaplacian S P)⁻¹ = 1 - P := by
    have e : (1 - P) * symbolLaplacian S P = 1 - P := by
      simp only [hKe, sub_mul, one_mul, mul_add, mul_sub, mul_one, ← Matrix.mul_assoc, hPS, hSP',
        hP]
      abel
    calc (1 - P) * (symbolLaplacian S P)⁻¹
        = (1 - P) * symbolLaplacian S P * (symbolLaplacian S P)⁻¹ := by rw [e]
      _ = 1 - P := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hK, Matrix.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [symbolInverse, Matrix.mul_assoc Sᵀ, ← hKS, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← add_mul, show S * Sᵀ + Sᵀ * S = symbolLaplacian S P - (1 - P) by rw [hKe]; abel, sub_mul,
      Matrix.mul_nonsing_inv _ hK, h1, sub_sub_cancel]
  · rw [symbolInverse, ← Matrix.mul_assoc, hSP']
  · rw [symbolInverse, Matrix.mul_assoc, ← hKP, ← Matrix.mul_assoc, hPS']

end Matrices

/-! ### Derivatives on the line -/

/-- The coordinate of the line. -/
abbrev lineCoord : Rn 1 → ℝ := fun x => x 0

theorem contMDiff_lineCoord : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ lineCoord :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff

variable {E : FieldBundle 1 (Rn 1)}

/-- `A` has order at most `m`, and its `m`-fold commutator with the coordinate is `σ`. -/
def HasLineSymbol (m : ℕ) (σ : Rn 1 → (Fin E.size → ℝ) → Fin E.size → ℝ) (A : FieldOp E) : Prop :=
  IsDiffOpOfOrder (𝓡 1) m A ∧ ∀ x v, A.symbol m lineCoord x v = σ x v

namespace HasLineSymbol

variable {r s m : ℕ} {σ τ : Rn 1 → (Fin E.size → ℝ) → Fin E.size → ℝ} {A B : FieldOp E}

theorem comp (hA : HasLineSymbol r σ A) (hB : HasLineSymbol s τ B) (h : r + s = m) :
    HasLineSymbol m (fun x v => (m.choose r : ℝ) • σ x (τ x v)) fun u => A (B u) := by
  subst h
  exact ⟨hA.1.comp hB.1, fun x v => by
    rw [symbol_comp hA.1 hB.1 contMDiff_lineCoord, hB.2, hA.2]⟩

theorem add (hA : HasLineSymbol m σ A) (hB : HasLineSymbol m τ B) :
    HasLineSymbol m (fun x v => σ x v + τ x v) fun u => A u + B u := by
  refine ⟨by simpa using hA.1.add hB.1, fun x v => ?_⟩
  dsimp only
  rw [← hA.2, ← hB.2]
  exact congrFun (iteratedCommutator_add A B _ fun _ => v) x

theorem zero : HasLineSymbol m (fun _ _ => 0) (fun _ => 0 : FieldOp E) := by
  refine ⟨⟨fun _ _ => contMDiff_const, fun _ _ _ _ => (add_zero _).symm,
    fun _ _ _ => (smul_zero _).symm, fun fs _ _ u _ => ?_⟩, fun x v => ?_⟩
  · exact congrFun (iteratedCommutator_zero_op fs) u
  · exact congrFun (congrFun (iteratedCommutator_zero_op (List.replicate m lineCoord)) _) x

theorem sum {ι : Type*} (t : Finset ι) {σ : ι → Rn 1 → (Fin E.size → ℝ) → Fin E.size → ℝ}
    {A : ι → FieldOp E} (h : ∀ i ∈ t, HasLineSymbol m (σ i) (A i)) :
    HasLineSymbol m (fun x v => ∑ i ∈ t, σ i x v) fun u => ∑ i ∈ t, A i u := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero (E := E) (m := m)
  | insert i t hi ih =>
    simpa [Finset.sum_insert hi] using (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mulVec {B : Rn 1 → Matrix (Fin E.size) (Fin E.size) ℝ}
    (hB : ∀ a b, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun x => B x a b) :
    HasLineSymbol 0 (fun x v => B x *ᵥ v) (fun u x => B x *ᵥ u x : FieldOp E) :=
  ⟨isDiffOpOfOrder_mulVec hB, fun _ _ => rfl⟩

end HasLineSymbol

/-- The iterated derivative of maps on the line. -/
def lineDeriv (E : FieldBundle 1 (Rn 1)) (s : ℕ) : FieldOp E :=
  (partialDeriv (0 : Fin 1))^[s]

theorem hasLineSymbol_partialDeriv :
    HasLineSymbol 1 (fun _ v => v) (partialDeriv (0 : Fin 1) : FieldOp E) := by
  refine ⟨?_, fun x v => ?_⟩
  · have h := isDiffOpOfOrder_firstOrder (n := 1)
      (fun _ => ContinuousLinearMap.id ℝ (Fin E.size → ℝ))
      (ContinuousLinearMap.id ℝ (Fin E.size → ℝ))
    rwa [show firstOrder (fun _ => ContinuousLinearMap.id ℝ (Fin E.size → ℝ))
      (ContinuousLinearMap.id ℝ (Fin E.size → ℝ)) = partialDeriv (0 : Fin 1) from
        funext fun u => funext fun x => by simp [firstOrder]] at h
  · have e : partialDeriv (0 : Fin 1) lineCoord x = 1 := by
      have h : fderiv ℝ lineCoord x = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).fderiv
      simp [partialDeriv, h]
    show partialDeriv (0 : Fin 1) (lineCoord • fun _ => v) x -
      lineCoord x • partialDeriv (0 : Fin 1) (fun _ => v) x = v
    rw [partialDeriv_smul (contMDiff_iff_contDiff.1 contMDiff_lineCoord) contDiff_const]
    simp [e]

/-- The symbol of the iterated derivative. -/
theorem hasLineSymbol_lineDeriv (s : ℕ) :
    HasLineSymbol s (fun _ v => (s.factorial : ℝ) • v) (lineDeriv E s) := by
  induction s with
  | zero =>
    have h := HasLineSymbol.mulVec (E := E) (B := fun _ => 1) fun _ _ => contMDiff_const
    simp only [Matrix.one_mulVec] at h
    exact ⟨h.1, fun x v => (h.2 x v).trans (by simp)⟩
  | succ s ih =>
    have h := hasLineSymbol_partialDeriv.comp ih (add_comm 1 s)
    refine ⟨?_, fun x v => ?_⟩
    · rw [lineDeriv, Function.iterate_succ']
      exact h.1
    · have e := h.2 x v
      dsimp only at e
      rw [Nat.choose_one_right, smul_smul, ← Nat.cast_mul, ← Nat.factorial_succ] at e
      refine Eq.trans ?_ e
      rw [lineDeriv, Function.iterate_succ']
      rfl

/-! ### The inverse of the symbol as an operator -/

section Inverse

variable {Q : FieldOp E} {r : ℤ → ℕ} {m : ℕ}

/-- The operator on the fields of degree `q` that inverts the differential of orders `r` up to
lower order, with derivatives up to the total order `m`. -/
def lineInverse (Q : FieldOp E) (r : ℤ → ℕ) (m : ℕ) (q : ℤ) : FieldOp E :=
  fun u x => ((r (q - 1)).factorial : ℝ) •
    symbolInverse (rolledSymbol Q r lineCoord x) (E.proj x) *ᵥ
      lineDeriv E (m - r (q - 1)) (fun y => (degreeMatrix E q * E.proj y) *ᵥ u y) x

variable (hQ : IsFieldOperator 1 Q)
  (hQQ : ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0)
  (hr : ∀ p, IsDiffOpOfOrder (𝓡 1) (r p) (Q.onDegree p))
  (hinj : ∀ (x : Rn 1) v, E.proj x *ᵥ v = v →
    (rolledSymbol Q r lineCoord x + (rolledSymbol Q r lineCoord x)ᵀ) *ᵥ v = 0 → v = 0)

include hQ hQQ hr hinj

theorem symbolInverse_rolledSymbol (x : Rn 1) :
    rolledSymbol Q r lineCoord x * symbolInverse (rolledSymbol Q r lineCoord x) (E.proj x) +
        symbolInverse (rolledSymbol Q r lineCoord x) (E.proj x) * rolledSymbol Q r lineCoord x =
      E.proj x ∧
    E.proj x * symbolInverse (rolledSymbol Q r lineCoord x) (E.proj x) =
      symbolInverse (rolledSymbol Q r lineCoord x) (E.proj x) ∧
    symbolInverse (rolledSymbol Q r lineCoord x) (E.proj x) * E.proj x =
      symbolInverse (rolledSymbol Q r lineCoord x) (E.proj x) := by
  have ht := contMDiff_lineCoord
  refine symbolInverse_spec (E.proj_mul_proj x) (E.proj_transpose x)
    (rolledSymbol_mul_self hQ hQQ hr ht x) ?_ ?_ (hinj x)
  · exact Matrix.ext_iff_mulVec.2 fun v => by
      rw [← Matrix.mulVec_mulVec, proj_mulVec_rolledSymbol hQ hr ht]
  · refine Matrix.ext_iff_mulVec.2 fun w => ?_
    rw [← Matrix.mulVec_mulVec, rolledSymbol_mulVec hr ht, rolledSymbol_mulVec hr ht]
    exact Finset.sum_congr rfl fun q _ => symbol_mulVec (hr q) (fun u hu => by
      refine (congrArg Q (funext fun y => (proj_mulVec_degreePart y q (u y)).symm)).trans ?_
      exact hQ.apply_projectField _ (contMDiff_degreePart q hu)) ht x w

omit hQ hQQ in
theorem contMDiff_symbolInverse (a b : Fin E.size) : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun x =>
    symbolInverse (rolledSymbol Q r lineCoord x) (E.proj x) a b := by
  have ht := contMDiff_lineCoord
  have hS : ∀ a b, ContDiff ℝ ∞ fun x => rolledSymbol Q r lineCoord x a b := fun a b => by
    simp only [rolledSymbol, Matrix.of_apply]
    exact ContDiff.sum fun p _ => contMDiff_iff_contDiff.1 (contMDiff_pi_space.1
      ((isDiffOpOfOrder_iteratedCommutator (hr p) ht).contMDiff_apply _ contMDiff_const) a)
  have hP : ∀ a b, ContDiff ℝ ∞ fun x => E.proj x a b := fun a b =>
    contMDiff_iff_contDiff.1 (E.contMDiff_proj a b)
  have hK : ∀ a b, ContDiff ℝ ∞ fun x =>
      symbolLaplacian (rolledSymbol Q r lineCoord x) (E.proj x) a b := fun a b => by
    simp only [symbolLaplacian, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.transpose_apply]
    exact (ContDiff.sum fun c _ => ((hS _ _).add (hS _ _)).mul ((hS _ _).add (hS _ _))).add
      (contDiff_const.sub (hP _ _))
  refine contMDiff_iff_contDiff.2 ?_
  simp only [symbolInverse, Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiff.sum fun c _ => (hS _ _).mul (FloerAnalysis.CR.contDiff_matrix_inv hK (fun x =>
    (isUnit_det_symbolLaplacian (E.proj_mul_proj x) (E.proj_transpose x) (hinj x)).ne_zero) _ _)

omit hQ hQQ in
/-- The operator on one degree has the order that completes that of the differential to `m`. -/
theorem hasLineSymbol_lineInverse (q : ℤ) : HasLineSymbol (m - r (q - 1))
    (fun x v => ((r (q - 1)).factorial * (m - r (q - 1)).factorial : ℝ) •
      symbolInverse (rolledSymbol Q r lineCoord x) (E.proj x) *ᵥ
        (degreeMatrix E q * E.proj x) *ᵥ v) (lineInverse Q r m q) := by
  have h1 := HasLineSymbol.mulVec (E := E) (B := fun x => degreeMatrix E q * E.proj x)
    fun a b => by
      simp only [degreeMatrix, Matrix.diagonal_mul]
      exact contMDiff_const.mul (E.contMDiff_proj a b)
  have h2 := HasLineSymbol.mulVec (E := E) (B := fun x => ((r (q - 1)).factorial : ℝ) •
      symbolInverse (rolledSymbol Q r lineCoord x) (E.proj x)) fun a b => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact contMDiff_const.mul (contMDiff_symbolInverse hr hinj a b)
  have h := h2.comp ((hasLineSymbol_lineDeriv (E := E) (m - r (q - 1))).comp h1 (add_zero _))
    (zero_add _)
  refine ⟨?_, fun x v => ?_⟩
  · have e := h.1
    simp only [Matrix.smul_mulVec] at e
    exact e
  · have e := h.2 x v
    simp only [Matrix.smul_mulVec, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
      Matrix.mulVec_smul, smul_smul, mul_comm ((m - r (q - 1)).factorial : ℝ)] at e
    exact e

omit hQQ hinj in
theorem rolledSymbol_mul_degreeMatrix (x : Rn 1) (q : ℤ) :
    rolledSymbol Q r lineCoord x * degreeMatrix E q =
      degreeMatrix E (q + 1) * rolledSymbol Q r lineCoord x := by
  have ht := contMDiff_lineCoord
  have e : ∀ p v, degreeMatrix E p *ᵥ v = degreePart E p v := fun p v =>
    funext fun a => degreeMatrix_mulVec E p v a
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e, e, rolledSymbol_mulVec_apply hQ hr ht,
    rolledSymbol_mulVec_of_degree hr ht q x (v := degreePart E q v) (fun a ha => if_neg ha),
    symbol_degreePart]

/-- The inverse lowers the degree by one. -/
theorem symbolInverse_mul_degreeMatrix (x : Rn 1) (q : ℤ) :
    symbolInverse (rolledSymbol Q r lineCoord x) (E.proj x) * degreeMatrix E (q + 1) =
      degreeMatrix E q * symbolInverse (rolledSymbol Q r lineCoord x) (E.proj x) :=
  symbolInverse_mul_comm (E.proj_mul_proj x) (E.proj_transpose x)
    (rolledSymbol_mul_self hQ hQQ hr contMDiff_lineCoord x) (hinj x)
    (Matrix.diagonal_transpose _) (Matrix.diagonal_transpose _) (Matrix.diagonal_transpose _)
    (rolledSymbol_mul_degreeMatrix hQ hr x q) (rolledSymbol_mul_degreeMatrix hQ hr x (q + 1))
    (proj_mul_degreeMatrix E x (q + 1))

/-- The differential with its inverses on both sides, and the top derivative off the fields. -/
def lineLaplacian (Q : FieldOp E) (r : ℤ → ℕ) (m : ℕ) : FieldOp E := fun u =>
  ∑ q ∈ Finset.univ.image E.degree, (Q.onDegree (q - 1) (lineInverse Q r m q u) +
    lineInverse Q r m q (Q.onDegree (q - 1) u)) +
      fun x => (1 - E.proj x) *ᵥ lineDeriv E m (fun y => (1 - E.proj y) *ᵥ u y) x

/-- **The leading coefficient of the Laplacian is one.** -/
theorem hasLineSymbol_lineLaplacian (hm : ∀ q ∈ Finset.univ.image E.degree, r (q - 1) ≤ m) :
    HasLineSymbol m (fun _ v => (m.factorial : ℝ) • v) (lineLaplacian Q r m) := by
  have hproj : ∀ a b, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun x : Rn 1 =>
      (1 - E.proj x : Matrix (Fin E.size) (Fin E.size) ℝ) a b := fun a b =>
    contMDiff_const.sub (E.contMDiff_proj a b)
  have hoff := (HasLineSymbol.mulVec hproj).comp ((hasLineSymbol_lineDeriv (E := E) m).comp
    (HasLineSymbol.mulVec hproj) (add_zero m)) (zero_add m)
  have hd : ∀ q, HasLineSymbol (r q) (fun x v => (Q.onDegree q).symbol (r q) lineCoord x v)
      (Q.onDegree q) := fun q => ⟨hr q, fun _ _ => rfl⟩
  have h := (HasLineSymbol.sum (Finset.univ.image E.degree) fun q hq =>
    ((hd (q - 1)).comp (hasLineSymbol_lineInverse (m := m) hr hinj q)
      (Nat.add_sub_cancel' (hm q hq))).add
        ((hasLineSymbol_lineInverse (m := m) hr hinj q).comp (hd (q - 1))
          (Nat.sub_add_cancel (hm q hq)))).add hoff
  refine ⟨h.1, fun x v => (h.2 x v).trans ?_⟩
  dsimp only
  have ht := contMDiff_lineCoord
  obtain ⟨hST, hPT, hTP⟩ := symbolInverse_rolledSymbol hQ hQQ hr hinj x
  have hTD := symbolInverse_mul_degreeMatrix hQ hQQ hr hinj x
  set S := rolledSymbol Q r lineCoord x with hS
  set T := symbolInverse S (E.proj x) with hT
  have hterm : ∀ q ∈ Finset.univ.image E.degree, (m.choose (r (q - 1)) : ℝ) •
        (Q.onDegree (q - 1)).symbol (r (q - 1)) lineCoord x
          (((r (q - 1)).factorial * (m - r (q - 1)).factorial : ℝ) •
            T *ᵥ (degreeMatrix E q * E.proj x) *ᵥ v) +
      (m.choose (m - r (q - 1)) : ℝ) • ((r (q - 1)).factorial * (m - r (q - 1)).factorial : ℝ) •
          T *ᵥ (degreeMatrix E q * E.proj x) *ᵥ
            (Q.onDegree (q - 1)).symbol (r (q - 1)) lineCoord x v =
      (m.factorial : ℝ) • (S *ᵥ T *ᵥ degreeMatrix E q *ᵥ E.proj x *ᵥ v +
        T *ᵥ degreeMatrix E q *ᵥ S *ᵥ v) := fun q hq => by
    have hc : (m.choose (r (q - 1)) : ℝ) * ((r (q - 1)).factorial * (m - r (q - 1)).factorial) =
        m.factorial := by
      rw [← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (hm q hq)
    rw [symbol_smul (hr (q - 1)) ht, Nat.choose_symm (hm q hq), smul_smul, smul_smul, hc,
      ← smul_add]
    have e : ∀ p v, degreeMatrix E p *ᵥ v = degreePart E p v := fun p v =>
      funext fun a => degreeMatrix_mulVec E p v a
    congr 2
    · have hdeg : ∀ a, E.degree a ≠ q - 1 → (T *ᵥ (degreeMatrix E q * E.proj x) *ᵥ v) a = 0 :=
        fun a ha => by
          have hT' := hTD (q - 1)
          rw [sub_add_cancel] at hT'
          rw [← Matrix.mulVec_mulVec v, Matrix.mulVec_mulVec (E.proj x *ᵥ v), hT',
            ← Matrix.mulVec_mulVec, e]
          exact if_neg ha
      rw [← rolledSymbol_mulVec_of_degree hr ht (q - 1) x hdeg, ← hS, ← Matrix.mulVec_mulVec v]
    · have hσ := rolledSymbol_mulVec_apply hQ hr ht x v (q - 1)
      rw [sub_add_cancel, ← hS, ← e] at hσ
      have hd2 : degreeMatrix E q * degreeMatrix E q = degreeMatrix E q := by
        simp [degreeMatrix, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.mulVec_mulVec _ (degreeMatrix E q), (symbol_mem hQ ht (q - 1) x v).1, ← hσ,
        Matrix.mulVec_mulVec _ (degreeMatrix E q), hd2]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, Finset.sum_add_distrib]
  have hone : ∀ w : Fin E.size → ℝ, ∑ q ∈ Finset.univ.image E.degree, degreeMatrix E q *ᵥ w = w :=
    fun w => by
      funext a
      simp only [Finset.sum_apply, degreeMatrix_mulVec]
      rw [Finset.sum_eq_single (E.degree a) (fun p _ hp => if_neg fun h => hp h.symm)
        fun h => absurd (Finset.mem_image_of_mem _ (Finset.mem_univ a)) h, if_pos rfl]
  have hP2 : (1 - E.proj x) * (1 - E.proj x) = 1 - E.proj x := by
    simp [mul_sub, sub_mul, E.proj_mul_proj x]
  simp only [← Matrix.mulVec_sum, hone, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    one_smul, Matrix.mulVec_smul]
  rw [Matrix.mulVec_mulVec _ (1 - E.proj x), hP2, Matrix.mulVec_mulVec _ T, hTP,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hST, ← smul_add,
    ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]

end Inverse

end BVTheory
