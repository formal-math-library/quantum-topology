/-
CSS codes as pairs of classical codes, their number of logical qubits and their energies.
-/
import Canon.Quantum.CSSCode
import Canon.Lemmas.Quantum.CSSCodeDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# CSS codes and pairs of classical codes

Two matrices are the check matrices of a CSS code exactly when the dual of the classical code that
the first checks lies in the code that the second checks, and all such pairs of classical codes
arise.  The number of logical qubits is the dimension of the quotient, and the ranks of the matrices
make up the rest of the qubits.  The energy of a common eigenvector of the checks is the number of
violated checks, the ground energy is zero, and the ground states encode the logical qubits.

* `Checks.CSSCode.exists_code_iff`, `Checks.CSSCode.exists_code_of_dual_le`: the classical codes.
* `Checks.CSSCode.dimension_add_rank_add_rank`, `Checks.CSSCode.dimension_eq_finrank_quotient`: the
  logical qubits.
* `Checks.CSSCode.hamiltonian_apply_of_syndrome`, `Checks.CSSCode.isLeast_energy`,
  `Checks.CSSCode.finrank_ker_hamiltonian`: the energies.
-/

open Module Quantum
open LinearMap hiding sum_apply
open scoped InnerProductSpace

namespace Checks.CSSCode

variable {n m mX mZ : ℕ}

/-- The dual of a classical code: the words that meet each of its words in an even number of
places. -/
def dual (W : Submodule (ZMod 2) (Fin n → ZMod 2)) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  BilinForm.orthogonal (dotProductBilin (ZMod 2) (ZMod 2)) W

/-- Membership in the dual code. -/
theorem mem_dual {W : Submodule (ZMod 2) (Fin n → ZMod 2)} {v : Fin n → ZMod 2} :
    v ∈ dual W ↔ ∀ w ∈ W, w ⬝ᵥ v = 0 :=
  Iff.rfl

/-- The dual of the dual is the code itself. -/
theorem dual_dual (W : Submodule (ZMod 2) (Fin n → ZMod 2)) : dual (dual W) = W :=
  BilinForm.orthogonal_orthogonal
    ⟨fun v h => dotProduct_eq_zero v h, fun v h => dotProduct_eq_zero v fun w =>
      (dotProduct_comm v w).trans (h w)⟩
    (fun v w h => (dotProduct_comm w v).trans h) W

/-- The code checked by a matrix is the dual of its row space. -/
theorem ker_eq_dual (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ker H.mulVecLin = dual (Submodule.span (ZMod 2) (Set.range H.row)) := by
  ext v
  rw [mem_ker, mem_dual, funext_iff]
  refine ⟨fun h w hw => ?_, fun h i => h _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    exact h i
  | zero => exact zero_dotProduct v
  | add u w _ _ hu hw => rw [add_dotProduct, hu, hw, add_zero]
  | smul c w _ hw => rw [smul_dotProduct, hw, smul_zero]

/-- The dual of the code checked by a matrix is its row space. -/
theorem dual_ker (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    dual (ker H.mulVecLin) = Submodule.span (ZMod 2) (Set.range H.row) := by
  rw [ker_eq_dual, dual_dual]

/-- **The classical codes.** Two matrices are the check matrices of a CSS code exactly when the dual
of the code checked by the first lies in the code checked by the second. -/
theorem exists_code_iff (HX : Matrix (Fin mX) (Fin n) (ZMod 2))
    (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)) :
    (∃ C : CSSCode n mX mZ, C.HX = HX ∧ C.HZ = HZ) ↔
      dual (ker HX.mulVecLin) ≤ ker HZ.mulVecLin := by
  rw [dual_ker, Submodule.span_le]
  constructor
  · rintro ⟨C, rfl, rfl⟩ _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_ker]
    ext j
    exact (dotProduct_comm _ _).trans (congrFun (congrFun C.orthogonal i) j)
  · intro h
    refine ⟨⟨HX, HZ, ?_⟩, rfl, rfl⟩
    ext i j
    exact (dotProduct_comm _ _).trans (congrFun (mem_ker.1 (h ⟨i, rfl⟩)) j)

/-- Every pair of classical codes, the dual of the first lying in the second, comes from a CSS code,
with independent checks. -/
theorem exists_code_of_dual_le {CX CZ : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : dual CX ≤ CZ) :
    ∃ C : CSSCode n (finrank (ZMod 2) (dual CX)) (finrank (ZMod 2) (dual CZ)),
      ker C.HX.mulVecLin = CX ∧ ker C.HZ.mulVecLin = CZ := by
  have key : ∀ W : Submodule (ZMod 2) (Fin n → ZMod 2),
      ∃ H : Matrix (Fin (finrank (ZMod 2) (dual W))) (Fin n) (ZMod 2), ker H.mulVecLin = W := by
    intro W
    let b := finBasis (ZMod 2) (dual W)
    refine ⟨Matrix.of fun i => (b i : Fin n → ZMod 2), ?_⟩
    rw [ker_eq_dual]
    have hs : Submodule.span (ZMod 2) (Set.range fun i => (b i : Fin n → ZMod 2)) = dual W := by
      rw [show (Set.range fun i => (b i : Fin n → ZMod 2)) = (dual W).subtype '' Set.range b by
        rw [← Set.range_comp]; rfl, Submodule.span_image, b.span_eq, Submodule.map_top,
        Submodule.range_subtype]
    exact (congrArg dual hs).trans (dual_dual W)
  obtain ⟨HX, hX⟩ := key CX
  obtain ⟨HZ, hZ⟩ := key CZ
  obtain ⟨C, rfl, rfl⟩ := (exists_code_iff HX HZ).2 (by rwa [hX, hZ])
  exact ⟨C, hX, hZ⟩

/-- The dimension of the code checked by a matrix. -/
theorem finrank_ker_add_rank (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    finrank (ZMod 2) (ker H.mulVecLin) + H.rank = n := by
  have h := finrank_range_add_finrank_ker (K := ZMod 2) H.mulVecLin
  rw [finrank_fin_fun, add_comm] at h
  exact h

variable (C : CSSCode n mX mZ)

/-- The dual of the first code has the rank of the first matrix as its dimension. -/
theorem finrank_dual_ker (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    finrank (ZMod 2) (dual (ker H.mulVecLin)) = H.rank := by
  rw [dual_ker, Matrix.rank_eq_finrank_span_row]

/-- **The logical qubits.** The number of qubits is the dimension of the CSS code and the ranks of
the two matrices. -/
theorem dimension_add_rank_add_rank : C.dimension + C.HX.rank + C.HZ.rank = n := by
  have h1 := Submodule.finrank_mono ((exists_code_iff C.HX C.HZ).1 ⟨C, rfl, rfl⟩)
  rw [finrank_dual_ker] at h1
  have h2 := finrank_ker_add_rank C.HZ
  rw [CSSCode.dimension]
  omega

/-- The dimension of the CSS code is that of the second classical code over the dual of the
first. -/
theorem dimension_eq_finrank_quotient :
    C.dimension = finrank (ZMod 2)
      (ker C.HZ.mulVecLin ⧸ (dual (ker C.HX.mulVecLin)).submoduleOf (ker C.HZ.mulVecLin)) := by
  have hle := (exists_code_iff C.HX C.HZ).1 ⟨C, rfl, rfl⟩
  have h1 := finrank_dual_ker C.HX
  have h2 := finrank_ker_add_rank C.HZ
  have h3 := dimension_add_rank_add_rank C
  rw [Submodule.finrank_quotient, (Submodule.submoduleOfEquivOfLe hle).finrank_eq]
  omega

/-- The term of an `X` check, written out. -/
theorem term_inl_apply (a : Fin mX) (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) :
    C.term (.inl a) ψ = (2⁻¹ : ℂ) • (ψ - pauliXString (C.HX a) ψ) :=
  rfl

/-- The term of a `Z` check, written out. -/
theorem term_inr_apply (b : Fin mZ) (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) :
    C.term (.inr b) ψ = (2⁻¹ : ℂ) • (ψ - pauliZString (C.HZ b) ψ) :=
  rfl

/-- Half the difference of a vector and plus or minus itself. -/
theorem half_smul_sub (s : ZMod 2) (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) :
    (2⁻¹ : ℂ) • (ψ - (-1 : ℂ) ^ s.val • ψ) = (if s ≠ 0 then (1 : ℂ) else 0) • ψ := by
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) s with rfl | rfl
  · simp
  · rw [if_pos one_ne_zero, show (1 : ZMod 2).val = 1 from rfl]
    module

/-- **The energies.** A common eigenvector of the checks is an eigenvector of the Hamiltonian, and
its energy is the number of violated checks. -/
theorem hamiltonian_apply_of_syndrome {ψ : EuclideanSpace ℂ (Fin n → ZMod 2)}
    {x : Fin mX → ZMod 2} {z : Fin mZ → ZMod 2}
    (hX : ∀ a, pauliXString (C.HX a) ψ = (-1 : ℂ) ^ (x a).val • ψ)
    (hZ : ∀ b, pauliZString (C.HZ b) ψ = (-1 : ℂ) ^ (z b).val • ψ) :
    C.hamiltonian ψ = (hammingNorm x + hammingNorm z : ℂ) • ψ := by
  rw [CSSCode.hamiltonian, sum_apply, Fintype.sum_sum_type]
  simp only [term_inl_apply, term_inr_apply, hX, hZ, half_smul_sub, ← Finset.sum_smul, ← add_smul]
  simp [hammingNorm, Finset.sum_ite]

/-- The energy of a vector is the sum of the squares of what the terms leave of it. -/
theorem inner_hamiltonian (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) :
    ⟪ψ, C.hamiltonian ψ⟫_ℂ = ∑ t, (‖C.term t ψ‖ : ℂ) ^ 2 := by
  have key : ∀ P : EuclideanSpace ℂ (Fin n → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2),
      P * P = 1 → star P = P →
        ⟪ψ, (2⁻¹ : ℂ) • (ψ - P ψ)⟫_ℂ = (‖(2⁻¹ : ℂ) • (ψ - P ψ)‖ : ℂ) ^ 2 := by
    intro P hP hs
    have h1 : ∀ φ χ, ⟪P φ, χ⟫_ℂ = ⟪φ, P χ⟫_ℂ := fun φ χ => by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hs]
    have h2 : P (P ψ) = ψ := DFunLike.congr_fun hP ψ
    have h3 : ∀ χ : EuclideanSpace ℂ (Fin n → ZMod 2), ⟪χ, χ⟫_ℂ = (‖χ‖ : ℂ) ^ 2 := fun χ =>
      inner_self_eq_norm_sq_to_K χ
    rw [← h3, inner_smul_left, inner_smul_right, inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, h1, h1, h2, map_inv₀, Complex.conj_ofNat]
    ring
  rw [CSSCode.hamiltonian, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rcases t with a | b
  · exact key _ (pauliXString_mul_self _) (star_pauliXString _)
  · exact key _ (pauliZString_mul_self _) (star_pauliZString _)

/-- A vector has energy zero exactly when every check fixes it. -/
theorem hamiltonian_apply_eq_zero_iff (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) :
    C.hamiltonian ψ = 0 ↔
      (∀ a, pauliXString (C.HX a) ψ = ψ) ∧ ∀ b, pauliZString (C.HZ b) ψ = ψ := by
  constructor
  · intro h
    have h0 := inner_hamiltonian C ψ
    rw [h, inner_zero_right] at h0
    have h1 : ∑ t, ‖C.term t ψ‖ ^ 2 = 0 := by exact_mod_cast h0.symm
    have h2 : ∀ t, C.term t ψ = 0 := fun t => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg ‖C.term t ψ‖).1 h1 t
        (Finset.mem_univ t)
      simpa using this
    refine ⟨fun a => ?_, fun b => ?_⟩
    · have := h2 (.inl a)
      rw [term_inl_apply, smul_eq_zero, sub_eq_zero] at this
      exact (this.resolve_left (by norm_num)).symm
    · have := h2 (.inr b)
      rw [term_inr_apply, smul_eq_zero, sub_eq_zero] at this
      exact (this.resolve_left (by norm_num)).symm
  · rintro ⟨hX, hZ⟩
    have := hamiltonian_apply_of_syndrome C (ψ := ψ) (x := 0) (z := 0) (by simpa using hX)
      (by simpa using hZ)
    simpa using this

/-- **The ground energy is zero.** -/
theorem isLeast_energy :
    IsLeast {E : ℝ | ∃ ψ : EuclideanSpace ℂ (Fin n → ZMod 2), ‖ψ‖ = 1 ∧
      ⟪ψ, C.hamiltonian ψ⟫_ℂ = E} 0 := by
  constructor
  · obtain ⟨ψ, h0, hX, hZ⟩ := exists_ne_zero_forall_string_eq_self (fun a => C.HX a)
      (fun b => C.HZ b) fun a b => congrFun (congrFun C.orthogonal a) b
    refine ⟨(‖ψ‖⁻¹ : ℂ) • ψ, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    · rw [map_smul, (hamiltonian_apply_eq_zero_iff C ψ).2 ⟨hX, hZ⟩, smul_zero, inner_zero_right]
      rfl
  · rintro E ⟨ψ, -, hE⟩
    rw [inner_hamiltonian] at hE
    have : ∑ t, ‖C.term t ψ‖ ^ 2 = E := by exact_mod_cast hE
    exact this ▸ Finset.sum_nonneg fun t _ => sq_nonneg _

/-- The ground states encode as many qubits as the dimension of the code. -/
theorem finrank_ker_hamiltonian :
    finrank ℂ (ker C.hamiltonian.toLinearMap) = 2 ^ C.dimension := by
  rw [CSSCode.dimension, Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row,
    finrank_eq_two_pow_of_mem_iff_forall_string_eq_self (fun a => C.HX a) (fun b => C.HZ b)
      (fun a b => congrFun (congrFun C.orthogonal a) b) _
      fun ψ => hamiltonian_apply_eq_zero_iff C ψ, Fintype.card_fin]
  rfl

end Checks.CSSCode
