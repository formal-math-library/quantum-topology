/-
An `𝔰𝔩₂`-triple in the Lie algebra of `SL₃` whose nilpotent element is not regular.
-/
import Canon.AlgebraicGeometry.Hamiltonian.SpecialLinear
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearLie
import Mathlib.Algebra.Lie.Rank
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Analysis.Complex.Basic

/-!
# The triple of the highest root of `SL₃`

## Main results

* `SlThree.exists_isSl2Triple_not_regular`: the centraliser of the highest root vector is larger
  than the rank.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup

namespace SlThree

/-- The Lie algebra of `SL₃`. -/
abbrev Lie : Type := (specialLinear 3).LieAlg

/-- The matrix of a tangent vector of `SL₃`. -/
def mat : Lie →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  SpecialLinearFunctions.tangentMatrix (k := ℂ) (n := 3)

/-- A tangent vector is determined by its matrix. -/
theorem mat_injective : Function.Injective mat :=
  SpecialLinearFunctions.tangentMatrix_injective

/-- The bracket is the commutator. -/
theorem mat_lie (ξ η : Lie) : mat ⁅ξ, η⁆ = mat ξ * mat η - mat η * mat ξ :=
  SpecialLinearFunctions.tangentMatrix_lie ξ η

/-- The trace of a tangent vector vanishes. -/
theorem trace_mat (ξ : Lie) : mat ξ 0 0 + mat ξ 1 1 + mat ξ 2 2 = 0 :=
  (Matrix.trace_fin_three (mat ξ)).symm.trans (SpecialLinearFunctions.trace_tangentMatrix ξ)

/-- The adjoint action of a diagonal tangent vector scales the entries. -/
theorem mat_ad_pow {d : Lie} {v : Fin 3 → ℂ} (hd : mat d = Matrix.diagonal v) (m : ℕ) (w : Lie)
    (i j : Fin 3) :
    mat (((LieAlgebra.ad ℂ Lie d) ^ m) w) i j = (v i - v j) ^ m * mat w i j := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih, LieAlgebra.ad_apply, mat_lie, hd, Matrix.sub_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring

/-- The rank of the Lie algebra of `SL₃` is at most two. -/
theorem rank_le_two : LieAlgebra.rank ℂ Lie ≤ 2 := by
  obtain ⟨d, hd⟩ : ∃ d, mat d = Matrix.diagonal ![(1 : ℂ), 2, -3] :=
    SpecialLinearFunctions.exists_tangent (k := ℂ)
      (by rw [Matrix.trace_fin_three]; simp; norm_num)
  refine (LieAlgebra.rank_le_finrank_engel ℂ d).trans ?_
  let f : (LieSubalgebra.engel ℂ d).toSubmodule →ₗ[ℂ] Fin 2 → ℂ :=
    { toFun := fun w ↦ ![mat w.1 0 0, mat w.1 1 1]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  refine (LinearMap.finrank_le_finrank_of_injective (f := f) ?_).trans (by simp)
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ Subtype.ext (mat_injective ?_)
  obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff ℂ d w.1).1 w.2
  have h00 : mat w.1 0 0 = 0 := congrFun hw 0
  have h11 : mat w.1 1 1 = 0 := congrFun hw 1
  have h22 : mat w.1 2 2 = 0 := by linear_combination trace_mat w.1 - h00 - h11
  ext i j
  have key := mat_ad_pow hd n w.1 i j
  rw [hn, map_zero, Matrix.zero_apply] at key
  fin_cases i <;> fin_cases j <;>
    first
      | simpa using h00
      | simpa using h11
      | simpa using h22
      | (refine ((mul_eq_zero.1 key.symm).resolve_left (pow_ne_zero _ ?_)).trans ?_ <;>
          simp <;> norm_num)

/-- The highest root vector of `SL₃` is in an `𝔰𝔩₂`-triple and is not regular. -/
theorem exists_isSl2Triple_not_regular : ∃ e h f : Lie, IsSl2Triple h e f ∧
    mat h = Matrix.diagonal ![1, 0, -1] ∧
    Module.finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ Lie e)) ≠ LieAlgebra.rank ℂ Lie := by
  have hex : ∀ {M : Matrix (Fin 3) (Fin 3) ℂ}, M.trace = 0 → ∃ ξ : Lie, mat ξ = M :=
    fun hM ↦ SpecialLinearFunctions.exists_tangent hM
  obtain ⟨e, he⟩ := hex (M := !![0, 0, 1; 0, 0, 0; 0, 0, 0]) (by simp [Matrix.trace_fin_three])
  obtain ⟨h, hh⟩ := hex (M := !![1, 0, 0; 0, 0, 0; 0, 0, -1]) (by simp [Matrix.trace_fin_three])
  obtain ⟨f, hf⟩ := hex (M := !![0, 0, 0; 0, 0, 0; 1, 0, 0]) (by simp [Matrix.trace_fin_three])
  obtain ⟨a, ha⟩ := hex (M := !![0, 1, 0; 0, 0, 0; 0, 0, 0]) (by simp [Matrix.trace_fin_three])
  obtain ⟨b, hb⟩ := hex (M := !![0, 0, 0; 0, 0, 1; 0, 0, 0]) (by simp [Matrix.trace_fin_three])
  refine ⟨e, h, f, ⟨fun h0 ↦ ?_, mat_injective ?_, mat_injective ?_, mat_injective ?_⟩,
    hh.trans (by ext i j; fin_cases i <;> fin_cases j <;> simp), fun heq ↦ ?_⟩
  · have := congrFun (congrFun (congrArg mat h0) 0) 0
    simp [hh] at this
  · rw [mat_lie, he, hf, hh]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · rw [mat_lie, map_nsmul, hh, he]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [mat_lie, map_neg, map_nsmul, hh, hf]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hker : ∀ {v : Lie}, mat e * mat v = mat v * mat e →
      v ∈ LinearMap.ker (LieAlgebra.ad ℂ Lie e) := fun {v} hv ↦ by
    refine LinearMap.mem_ker.2 (mat_injective ?_)
    rw [LieAlgebra.ad_apply, mat_lie, hv, sub_self, map_zero]
  let g : (Fin 3 → ℂ) →ₗ[ℂ] LinearMap.ker (LieAlgebra.ad ℂ Lie e) :=
    Fintype.linearCombination ℂ
      ![⟨e, hker rfl⟩, ⟨a, hker (by rw [he, ha]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three])⟩,
        ⟨b, hker (by rw [he, hb]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three])⟩]
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
    have hc' : c 0 • e + c 1 • a + c 2 • b = 0 := by
      have := congrArg Subtype.val hc
      simpa [g, Fintype.linearCombination_apply, Fin.sum_univ_three] using this
    have h' := congrArg mat hc'
    rw [map_add, map_add, map_smul, map_smul, map_smul, he, ha, hb, map_zero] at h'
    funext i
    fin_cases i
    · simpa using congrFun (congrFun h' 0) 2
    · simpa using congrFun (congrFun h' 0) 1
    · simpa using congrFun (congrFun h' 1) 2
  have h3 := LinearMap.finrank_le_finrank_of_injective (f := g) hg
  rw [Module.finrank_fin_fun, heq] at h3
  exact absurd (h3.trans rank_le_two) (by norm_num)

end SlThree

end
