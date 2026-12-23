import Canon.AlgebraicGeometry.Hamiltonian.SpecialLinear
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Bialgebra.Convolution

/-!
# Tests for the special linear groups and the trace form

The points of `SL_n` are the matrices of determinant one, multiplied as matrices, with the
identity as neutral point and the inverse matrix as inverse point; tangent vectors at the unit of `SL₂`
are the traceless matrices with the commutator as bracket, on which the trace form pairs the `(i, j)` entry with the `(j, i)` one.
-/

noncomputable section

namespace HamiltonianSpecialLinearSanity

open HopfAlgebra TrivSqZeroExt ComplexAlgebraicGroup

/-- The points of `SL_n` are the matrices of determinant one. -/
theorem bijective_points (n : ℕ) :
    Function.Bijective fun g : (specialLinear n).Point ↦
      (⟨Matrix.of fun i j ↦ g (SpecialLinearFunctions.entry ℂ n i j),
        (AlgHom.map_det g (SpecialLinearFunctions.generic ℂ n)).symm.trans
          ((congrArg g (SpecialLinearFunctions.det_generic ℂ n)).trans (map_one g))⟩ :
        {N : Matrix (Fin n) (Fin n) ℂ // N.det = 1}) := by
  refine ⟨fun f g h ↦ SpecialLinearFunctions.algHom_ext fun i j ↦ ?_, fun N ↦ ?_⟩
  · exact congrFun (congrFun (congrArg Subtype.val h) i) j
  · exact ⟨SpecialLinearFunctions.lift N.1 N.2,
      Subtype.ext (Matrix.ext fun i j ↦ SpecialLinearFunctions.lift_entry N.1 N.2 i j)⟩

/-- The group `SL₁` has only the neutral point. -/
theorem specialLinear_one_point :
    ∀ (g : (specialLinear 1).Point) (f : (specialLinear 1).functions),
      g f = Coalgebra.counit f := by
  intro g f
  refine DFunLike.congr_fun
    (SpecialLinearFunctions.algHom_ext (f := g)
      (g := Bialgebra.counitAlgHom ℂ (SpecialLinearFunctions ℂ 1)) fun i j ↦ ?_) f
  have hd : g (SpecialLinearFunctions.generic ℂ 1 0 0) = 1 :=
    ((congrArg g (Matrix.det_fin_one _).symm).trans
      (congrArg g (SpecialLinearFunctions.det_generic ℂ 1))).trans (map_one g)
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  exact hd.trans (SpecialLinearFunctions.counitAlg_entry ℂ 1 0 0).symm

/-- The convolution of two linear forms at an entry. -/
theorem conv_entry (n : ℕ) (φ ψ : SpecialLinearFunctions ℂ n →ₗ[ℂ] ℂ) (i j : Fin n) :
    (WithConv.toConv φ * WithConv.toConv ψ).ofConv (SpecialLinearFunctions.entry ℂ n i j) =
      ∑ l, φ (SpecialLinearFunctions.entry ℂ n i l) * ψ (SpecialLinearFunctions.entry ℂ n l j) := by
  rw [LinearMap.convMul_apply]
  change LinearMap.mul' ℂ ℂ (TensorProduct.map _ _
    (SpecialLinearFunctions.comulAlg ℂ n (SpecialLinearFunctions.entry ℂ n i j))) = _
  simp [SpecialLinearFunctions.comulAlg_entry, map_sum]

/-- The product of two points at an entry. -/
theorem point_conv_entry (n : ℕ) (g h : SpecialLinearFunctions ℂ n →ₐ[ℂ] ℂ) (i j : Fin n) :
    (WithConv.toConv g * WithConv.toConv h).ofConv (SpecialLinearFunctions.entry ℂ n i j) =
      ∑ l, g (SpecialLinearFunctions.entry ℂ n i l) * h (SpecialLinearFunctions.entry ℂ n l j) := by
  rw [AlgHom.convMul_apply]
  change (Algebra.TensorProduct.lift g h fun _ _ ↦ Commute.all _ _)
    (SpecialLinearFunctions.comulAlg ℂ n (SpecialLinearFunctions.entry ℂ n i j)) = _
  simp [SpecialLinearFunctions.comulAlg_entry, map_sum]

/-- The product of two points is the product of their matrices, in this order. -/
theorem points_mul (n : ℕ) :
    ∀ (g h : (specialLinear n).Point) (i j : Fin n),
      (WithConv.toConv g * WithConv.toConv h).ofConv (SpecialLinearFunctions.entry ℂ n i j) =
        ∑ l, g (SpecialLinearFunctions.entry ℂ n i l) *
          h (SpecialLinearFunctions.entry ℂ n l j) :=
  fun g h i j ↦ point_conv_entry n g h i j

/-- The neutral point is the identity matrix. -/
theorem points_one (n : ℕ) (i j : Fin n) :
    (1 : WithConv (specialLinear n).Point).ofConv (SpecialLinearFunctions.entry ℂ n i j) =
      (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
  SpecialLinearFunctions.counitAlg_entry ℂ n i j

/-- The matrix of the inverse of a point is a left inverse of the matrix of the point. -/
theorem points_inv (n : ℕ) (g : (specialLinear n).Point) :
    (Matrix.of fun i j ↦ pointInv g (SpecialLinearFunctions.entry ℂ n i j)) *
      (Matrix.of fun i j ↦ g (SpecialLinearFunctions.entry ℂ n i j)) = 1 := by
  ext i j
  have h : WithConv.toConv (pointInv g) * WithConv.toConv g = 1 := inv_mul_cancel _
  rw [← points_one n i j, ← h, points_mul]
  rfl

/-- The dual number matrix `1 + ε M`. -/
def infinitesimal (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) (DualNumber ℂ) :=
  1 + M.map fun c ↦ inr c

/-- For traceless `M` the matrix `1 + ε M` has determinant one. -/
theorem det_infinitesimal {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.trace = 0) :
    (infinitesimal M).det = 1 := by
  rw [Matrix.trace_fin_two] at hM
  rw [Matrix.det_fin_two]
  ext <;> simp [infinitesimal, add_comm, hM]

/-- The point with values in dual numbers given by a traceless matrix. -/
def dualPoint {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.trace = 0) :
    SpecialLinearFunctions ℂ 2 →ₐ[ℂ] DualNumber ℂ :=
  SpecialLinearFunctions.lift (infinitesimal M) (det_infinitesimal hM)

/-- Its constant part is the unit of the group. -/
theorem fst_dualPoint {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.trace = 0)
    (f : SpecialLinearFunctions ℂ 2) : fst (dualPoint hM f) = Coalgebra.counit f := by
  refine DFunLike.congr_fun (SpecialLinearFunctions.algHom_ext
    (f := (fstHom ℂ ℂ ℂ).comp (dualPoint hM))
    (g := Bialgebra.counitAlgHom ℂ (SpecialLinearFunctions ℂ 2)) fun i j ↦ ?_) f
  refine Eq.trans ?_ (SpecialLinearFunctions.counitAlg_entry ℂ 2 i j).symm
  simp only [AlgHom.comp_apply, dualPoint, SpecialLinearFunctions.lift_entry]
  fin_cases i <;> fin_cases j <;> simp [infinitesimal]

/-- The tangent vector at the unit given by a traceless matrix. -/
def tangent {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.trace = 0) :
    PointDerivation ℂ (specialLinear 2).functions :=
  PointDerivation.mk (H := SpecialLinearFunctions ℂ 2)
    ((TrivSqZeroExt.sndHom ℂ ℂ).restrictScalars ℂ ∘ₗ (dualPoint hM).toLinearMap) fun a b ↦ by
      change snd (dualPoint hM (a * b)) = _ * snd (dualPoint hM b) + snd (dualPoint hM a) * _
      rw [map_mul, snd_mul, fst_dualPoint, fst_dualPoint]
      simp [mul_comm]
      rfl

/-- The values of a tangent vector at the entries are the entries of its matrix. -/
theorem tangent_entry {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.trace = 0) (i j : Fin 2) :
    PointDerivation.toForm ℂ (specialLinear 2).functions (tangent hM)
      (SpecialLinearFunctions.entry ℂ 2 i j) = M i j := by
  change snd (dualPoint hM (SpecialLinearFunctions.entry ℂ 2 i j)) = M i j
  rw [dualPoint, SpecialLinearFunctions.lift_entry]
  fin_cases i <;> fin_cases j <;> simp [infinitesimal]

/-- A linear form with the Leibniz rule at the unit on the functions of `SL₂` has trace zero. -/
theorem trace_values' (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 2)) :
    PointDerivation.toForm ℂ _ ξ (SpecialLinearFunctions.entry ℂ 2 0 0) +
      PointDerivation.toForm ℂ _ ξ (SpecialLinearFunctions.entry ℂ 2 1 1) = 0 := by
  have h := congrArg (PointDerivation.toForm ℂ (SpecialLinearFunctions ℂ 2) ξ)
    (SpecialLinearFunctions.det_generic ℂ 2)
  rw [Matrix.det_fin_two, map_sub, PointDerivation.toForm_one, PointDerivation.toForm_mul,
    PointDerivation.toForm_mul] at h
  have hc : ∀ i j, Coalgebra.counit (R := ℂ) (SpecialLinearFunctions.generic ℂ 2 i j) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := SpecialLinearFunctions.counitAlg_entry ℂ 2
  rw [hc, hc, hc, hc] at h
  simp [SpecialLinearFunctions.generic] at h
  linear_combination h

/-- The matrix of values of a tangent vector of `SL₂` is traceless. -/
theorem trace_values (ξ : PointDerivation ℂ (specialLinear 2).functions) :
    PointDerivation.toForm ℂ (specialLinear 2).functions ξ (SpecialLinearFunctions.entry ℂ 2 0 0) +
      PointDerivation.toForm ℂ (specialLinear 2).functions ξ
        (SpecialLinearFunctions.entry ℂ 2 1 1) = 0 :=
  trace_values' ξ

/-- The bracket of two tangent vectors is the commutator of their matrices. -/
theorem lie_tangent_entry :
    ∀ {M N : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.trace = 0) (hN : N.trace = 0) (i j : Fin 2),
      PointDerivation.toForm ℂ (specialLinear 2).functions ⁅tangent hM, tangent hN⁆
        (SpecialLinearFunctions.entry ℂ 2 i j) = (M * N - N * M) i j := by
  intro M N hM hN i j
  have h : ∀ {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.trace = 0) (hB : B.trace = 0),
      (WithConv.toConv (PointDerivation.toForm ℂ _ (tangent hA)) *
        WithConv.toConv (PointDerivation.toForm ℂ _ (tangent hB))).ofConv
          (SpecialLinearFunctions.entry ℂ 2 i j) = (A * B) i j := fun hA hB ↦
    (conv_entry 2 _ _ i j).trans ((Finset.sum_congr rfl fun l _ ↦
      congrArg₂ (· * ·) (tangent_entry hA i l) (tangent_entry hB l j)).trans Matrix.mul_apply.symm)
  exact (PointDerivation.toForm_lie _ _ _).trans ((congrArg₂ (· - ·) (h hM hN) (h hN hM)).trans
    (Matrix.sub_apply _ _ i j).symm)

/-- The trace form reads the entries transposed. -/
theorem traceDual_single_entry :
    ∀ (n : ℕ) (i j : Fin n) (ξ : PointDerivation ℂ (specialLinear n).functions),
      traceDual (Matrix.single i j (1 : ℂ)) ξ =
        PointDerivation.toForm ℂ (specialLinear n).functions ξ
          (SpecialLinearFunctions.entry ℂ n j i) := by
  intro n i j ξ
  simp [traceDual, Matrix.trace_single_mul]

/-- On the tangent vector of a traceless matrix the trace form is the trace of the product. -/
theorem traceDual_tangent {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N.trace = 0)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : traceDual M (tangent hN) = (M * N).trace := by
  refine congrArg (fun A ↦ (M * A).trace) ?_
  ext i j
  exact tangent_entry hN i j

/-- The nilpotent matrices `e` and `f` pair to one, and `e` with itself to zero. -/
theorem traceDual_nilpotent :
    traceDual !![0, 1; 0, 0] (tangent (M := !![0, 0; 1, 0]) (by simp [Matrix.trace_fin_two])) = 1 ∧
      traceDual !![0, 1; 0, 0] (tangent (M := !![0, 1; 0, 0]) (by simp [Matrix.trace_fin_two])) =
        0 := by
  rw [traceDual_tangent, traceDual_tangent]
  simp [Matrix.trace_fin_two]

/-- Scalar matrices pair to zero with the Lie algebra. -/
theorem traceDual_scalar (c : ℂ) :
    traceDual (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  ext ξ
  have h := trace_values ξ
  simp [traceDual, Matrix.trace_fin_two]
  linear_combination c * h

/-- The trace form is faithful on traceless matrices. -/
theorem traceDual_injective {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.trace = 0)
    (h : traceDual M = 0) : M = 0 := by
  have h1 := LinearMap.congr_fun h (tangent (M := !![0, 1; 0, 0]) (by simp [Matrix.trace_fin_two]))
  have h2 := LinearMap.congr_fun h (tangent (M := !![0, 0; 1, 0]) (by simp [Matrix.trace_fin_two]))
  have h3 := LinearMap.congr_fun h (tangent (M := !![1, 0; 0, -1]) (by simp [Matrix.trace_fin_two]))
  rw [traceDual_tangent] at h1 h2 h3
  simp [Matrix.trace_fin_two, Matrix.mul_apply] at h1 h2 h3
  rw [Matrix.trace_fin_two] at hM
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, h2]
  · linear_combination (hM + h3) / 2
  · linear_combination (hM - h3) / 2

end HamiltonianSpecialLinearSanity

end
