/-
The Lie algebra of `SL₂` with its standard triple, centralisers, Killing form and rank.
-/
import Canon.AlgebraicGeometry.Hamiltonian.SpecialLinear
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearLie
import Mathlib.Algebra.Lie.Rank
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# The standard triple of `SL₂`

## Main definitions

* `SlTwo.tangentE`, `SlTwo.tangentH`, `SlTwo.tangentF`: the standard triple.

## Main results

* `SlTwo.isSl2Triple`, `SlTwo.finrank_centralizer_e`, `SlTwo.rank_eq_one`,
  `SlTwo.killingForm_apply`.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup

namespace SlTwo

/-- The Lie algebra of `SL₂`. -/
abbrev Lie : Type := (specialLinear 2).LieAlg

/-- The matrix of a tangent vector of `SL₂`. -/
def mat : Lie →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  SpecialLinearFunctions.tangentMatrix

/-- A tangent vector is determined by its matrix. -/
theorem mat_injective : Function.Injective mat :=
  SpecialLinearFunctions.tangentMatrix_injective

/-- The bracket is the commutator. -/
theorem mat_lie (ξ η : Lie) : mat ⁅ξ, η⁆ = mat ξ * mat η - mat η * mat ξ :=
  SpecialLinearFunctions.tangentMatrix_lie ξ η

/-- The last entry is minus the first. -/
theorem mat_one_one (ξ : Lie) : mat ξ 1 1 = -mat ξ 0 0 := by
  have h : (mat ξ).trace = 0 := SpecialLinearFunctions.trace_tangentMatrix ξ
  rw [Matrix.trace_fin_two] at h
  linear_combination h

/-- The matrix of a tangent vector by its three coordinates. -/
theorem mat_eta (ξ : Lie) : mat ξ = !![mat ξ 0 0, mat ξ 0 1; mat ξ 1 0, -mat ξ 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat_one_one]

/-- The tangent vector of a traceless matrix. -/
theorem exists_mat_eq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.trace = 0) : ∃ ξ, mat ξ = M :=
  SpecialLinearFunctions.exists_tangent hM

/-- The upper triangular nilpotent. -/
def tangentE : Lie := (exists_mat_eq (M := !![0, 1; 0, 0]) (by simp [Matrix.trace_fin_two])).choose

/-- The diagonal element. -/
def tangentH : Lie := (exists_mat_eq (M := !![1, 0; 0, -1]) (by simp [Matrix.trace_fin_two])).choose

/-- The lower triangular nilpotent. -/
def tangentF : Lie := (exists_mat_eq (M := !![0, 0; 1, 0]) (by simp [Matrix.trace_fin_two])).choose

/-- The matrix of `e`. -/
theorem mat_e : mat tangentE = !![0, 1; 0, 0] :=
  (exists_mat_eq (M := !![0, 1; 0, 0]) (by simp [Matrix.trace_fin_two])).choose_spec

/-- The matrix of `h`. -/
theorem mat_h : mat tangentH = !![1, 0; 0, -1] :=
  (exists_mat_eq (M := !![1, 0; 0, -1]) (by simp [Matrix.trace_fin_two])).choose_spec

/-- The matrix of `f`. -/
theorem mat_f : mat tangentF = !![0, 0; 1, 0] :=
  (exists_mat_eq (M := !![0, 0; 1, 0]) (by simp [Matrix.trace_fin_two])).choose_spec

/-- The coordinates of a combination of the triple. -/
theorem mat_combination (a b c : ℂ) :
    mat (a • tangentE + b • tangentH + c • tangentF) = !![b, a; c, -b] := by
  rw [map_add, map_add, map_smul, map_smul, map_smul, mat_e, mat_h, mat_f]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every tangent vector is a combination of the triple. -/
theorem eq_combination (ξ : Lie) :
    ξ = mat ξ 0 1 • tangentE + mat ξ 0 0 • tangentH + mat ξ 1 0 • tangentF := by
  refine mat_injective ?_
  rw [mat_combination]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat_one_one]

/-- `[e, f] = h`. -/
theorem lie_e_f : ⁅tangentE, tangentF⁆ = tangentH := by
  refine mat_injective ?_
  rw [mat_lie, mat_e, mat_f, mat_h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `[h, e] = 2 e`. -/
theorem lie_h_e : ⁅tangentH, tangentE⁆ = 2 • tangentE := by
  refine mat_injective ?_
  rw [mat_lie, map_nsmul, mat_e, mat_h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- `[h, f] = -2 f`. -/
theorem lie_h_f : ⁅tangentH, tangentF⁆ = -(2 • tangentF) := by
  refine mat_injective ?_
  rw [mat_lie, map_neg, map_nsmul, mat_f, mat_h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- The standard triple is an `𝔰𝔩₂`-triple. -/
theorem isSl2Triple : IsSl2Triple tangentH tangentE tangentF where
  h_ne_zero h := by
    have := congrFun (congrFun (congrArg mat h) 0) 0
    simp [mat_h] at this
  lie_e_f := lie_e_f
  lie_h_e_nsmul := lie_h_e
  lie_h_f_nsmul := lie_h_f

/-- The centraliser of `e` is its line. -/
theorem eq_smul_e_of_lie_eq_zero {v : Lie} (h : ⁅tangentE, v⁆ = 0) :
    v = mat v 0 1 • tangentE := by
  have h' : mat ⁅tangentE, v⁆ = 0 := by rw [h, map_zero]
  rw [mat_lie, mat_e, mat_eta v] at h'
  have h00 := congrFun (congrFun h' 0) 0
  have h01 := congrFun (congrFun h' 0) 1
  simp at h00 h01
  conv_lhs => rw [eq_combination v]
  have hb : mat v 0 0 = 0 := by linear_combination -(1 / 2 : ℂ) * h01
  simp [h00, hb]

/-- The centraliser of `f` is its line. -/
theorem eq_smul_f_of_lie_eq_zero {v : Lie} (h : ⁅tangentF, v⁆ = 0) :
    v = mat v 1 0 • tangentF := by
  have h' : mat ⁅tangentF, v⁆ = 0 := by rw [h, map_zero]
  rw [mat_lie, mat_f, mat_eta v] at h'
  have h00 := congrFun (congrFun h' 0) 0
  have h10 := congrFun (congrFun h' 1) 0
  simp at h00 h10
  conv_lhs => rw [eq_combination v]
  simp [h00, h10]

/-- The coordinates in the standard triple. -/
def coordinates : Lie ≃ₗ[ℂ] Fin 3 → ℂ where
  toFun ξ := ![mat ξ 0 1, mat ξ 0 0, mat ξ 1 0]
  map_add' ξ η := by ext i; fin_cases i <;> simp
  map_smul' c ξ := by ext i; fin_cases i <;> simp
  invFun v := v 0 • tangentE + v 1 • tangentH + v 2 • tangentF
  left_inv ξ := (eq_combination ξ).symm
  right_inv v := by
    ext i
    fin_cases i <;> simp [mat_combination]

/-- The vector with given coordinates. -/
theorem coordinates_symm_apply (v : Fin 3 → ℂ) :
    coordinates.symm v = v 0 • tangentE + v 1 • tangentH + v 2 • tangentF :=
  rfl

/-- The centraliser of `e` has dimension one. -/
theorem finrank_centralizer_e :
    Module.finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ Lie tangentE)) = 1 := by
  have hker : LinearMap.ker (LieAlgebra.ad ℂ Lie tangentE) = ℂ ∙ tangentE := by
    refine le_antisymm (fun v hv ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · exact Submodule.mem_span_singleton.2
        ⟨_, (eq_smul_e_of_lie_eq_zero (LinearMap.mem_ker.1 hv)).symm⟩
    · exact LinearMap.mem_ker.2 (lie_self _)
  rw [hker, finrank_span_singleton isSl2Triple.e_ne_zero]

/-- The rank of the Lie algebra of `SL₂` is one. -/
theorem rank_eq_one : LieAlgebra.rank ℂ Lie = 1 := by
  refine le_antisymm ?_ ?_
  · refine (LieAlgebra.rank_le_finrank_engel ℂ tangentH).trans ?_
    have hle : (LieSubalgebra.engel ℂ tangentH).toSubmodule ≤ ℂ ∙ tangentH := by
      intro v hv
      obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff ℂ tangentH v).1 hv
      have key : ∀ (m : ℕ) (w : Lie),
          mat (((LieAlgebra.ad ℂ Lie tangentH) ^ m) w) 0 1 = (2 : ℂ) ^ m * mat w 0 1 ∧
            mat (((LieAlgebra.ad ℂ Lie tangentH) ^ m) w) 1 0 = (-2 : ℂ) ^ m * mat w 1 0 := by
        intro m
        induction m with
        | zero => intro w; simp
        | succ m ih =>
          intro w
          rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, mat_lie, mat_h,
            mat_eta (((LieAlgebra.ad ℂ Lie tangentH) ^ m) w), (ih w).1, (ih w).2]
          simp [pow_succ]
          constructor <;> ring
      have h01 := (key n v).1
      have h10 := (key n v).2
      rw [hn, map_zero] at h01 h10
      simp at h01 h10
      refine Submodule.mem_span_singleton.2 ⟨mat v 0 0, ?_⟩
      conv_rhs => rw [eq_combination v]
      simp [h01, h10]
    refine (Submodule.finrank_mono hle).trans ?_
    rw [finrank_span_singleton isSl2Triple.h_ne_zero]
  · obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular ℂ Lie
    rw [← (LieAlgebra.isRegular_iff_natTrailingDegree_charpoly_eq_rank ℂ x).1 hx]
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hc : (LieAlgebra.ad ℂ Lie x).charpoly.coeff 0 ≠ 0 := by
      rw [← h0]
      exact Polynomial.coeff_natTrailingDegree_ne_zero.2
        (LieAlgebra.ad ℂ Lie x).charpoly_monic.ne_zero
    by_cases hx0 : x = 0
    · subst hx0
      rw [map_zero, LinearMap.charpoly_zero] at hc
      simp [coordinates.finrank_eq] at hc
    · have hu : IsUnit (LinearMap.det (LieAlgebra.ad ℂ Lie x)) := by
        rw [LinearMap.det_eq_sign_charpoly_coeff]
        exact isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (by norm_num)) hc)
      refine hu.ne_zero (LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun hbot ↦ hx0 ?_)
      have hmem : x ∈ LinearMap.ker (LieAlgebra.ad ℂ Lie x) := LinearMap.mem_ker.2 (lie_self x)
      rwa [hbot, Submodule.mem_bot] at hmem

/-- The Killing form is four times the trace form. -/
theorem killingForm_apply (ξ η : Lie) :
    killingForm ℂ Lie ξ η = 4 * (mat ξ * mat η).trace := by
  rw [killingForm_apply_apply,
    LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.ofEquivFun coordinates)]
  simp only [Matrix.trace_fin_three, LinearMap.toMatrix_apply, Module.Basis.coe_ofEquivFun,
    Module.Basis.ofEquivFun_repr_apply, LinearMap.comp_apply, LieAlgebra.ad_apply]
  change mat ⁅ξ, ⁅η, coordinates.symm (Function.update 0 0 1)⁆⁆ 0 1 +
    mat ⁅ξ, ⁅η, coordinates.symm (Function.update 0 1 1)⁆⁆ 0 0 +
    mat ⁅ξ, ⁅η, coordinates.symm (Function.update 0 2 1)⁆⁆ 1 0 = _
  simp only [coordinates_symm_apply, mat_lie, mat_combination]
  rw [mat_eta ξ, mat_eta η]
  simp [Matrix.trace_fin_two]
  ring

end SlTwo
