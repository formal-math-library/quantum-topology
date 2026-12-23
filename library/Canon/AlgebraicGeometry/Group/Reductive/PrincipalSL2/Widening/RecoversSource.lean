import Mathlib.Algebra.Lie.IdealOperations
import Canon.AlgebraicGeometry.Group.Reductive.PrincipalSL2.Sanity

open ComplementaryLemmas
noncomputable section
namespace PrincipalSL2Sanity
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The element `h` of a principal triple lies in `𝔱` and in the derived algebra `[𝔤, 𝔤]`, hence in
the Lie algebra of the derived group, as the source asks: `h = ⁅x₊, x₋⁆` is a bracket.
See more: ngo-lemme-fondamental, §1.2, unnumbered.
Catalogue: nt-con-principal-sl2-triple. -/
theorem isPrincipalSl2Triple_mem_cartan_inf_derived {k 𝔤 Δ : Type*} [Field k] [LieRing 𝔤]
    [LieAlgebra k 𝔤] [Fintype Δ] {𝔱 : LieSubalgebra k 𝔤} {x : Δ → 𝔤} {h e f : 𝔤}
    (hp : IsPrincipalSl2Triple 𝔱 x h e f) :
    h ∈ 𝔱 ∧ h ∈ ⁅(⊤ : LieIdeal k 𝔤), (⊤ : LieIdeal k 𝔤)⁆ :=
  ⟨hp.mem_cartan, hp.lie_e_f ▸
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top e) (LieSubmodule.mem_top f)⟩

/-- For `GL₃` over `ℚ` with the diagonal torus and the pinning `x = (E₁₂, E₂₃)` the principal
triple exists and is unique: `h = diag(2, 0, -2)`, the sum of the positive coroots,
`x₊ = E₁₂ + E₂₃` and `x₋ = 2E₂₁ + 2E₃₂`.
See more: ngo-lemme-fondamental, §1.2, unnumbered.
Catalogue: nt-con-principal-sl2-triple. -/
theorem isPrincipalSl2Triple_gl3_iff (h e f : Gl3) :
    IsPrincipalSl2Triple (diagonalSubalgebra ℚ (Fin 3))
        ![!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0]] h e f ↔
      h = !![2, 0, 0; 0, 0, 0; 0, 0, -2] ∧ e = !![0, 1, 0; 0, 0, 1; 0, 0, 0] ∧
        f = !![0, 0, 0; 2, 0, 0; 0, 2, 0] := by
  constructor
  · intro hp
    have he : e = !![0, 1, 0; 0, 0, 1; 0, 0, 0] := by
      rw [← hp.sum_eq, Fin.sum_univ_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    subst he
    have hd : h.IsDiag := hp.mem_cartan
    have h01 : h 0 1 = 0 := hd (by decide)
    have h02 : h 0 2 = 0 := hd (by decide)
    have h10 : h 1 0 = 0 := hd (by decide)
    have h12 : h 1 2 = 0 := hd (by decide)
    have h20 : h 2 0 = 0 := hd (by decide)
    have h21 : h 2 1 = 0 := hd (by decide)
    have he_ij := fun i j => congrFun (congrFun hp.lie_h_e_nsmul i) j
    have hf_ij := fun i j => congrFun (congrFun hp.lie_h_f_nsmul i) j
    have hef_ij := fun i j => congrFun (congrFun hp.lie_e_f i) j
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.smul_apply, Matrix.neg_apply] at he_ij hf_ij hef_ij
    have a1 := he_ij 0 1
    have a2 := he_ij 1 2
    have c00 := hef_ij 0 0
    have c11 := hef_ij 1 1
    have c22 := hef_ij 2 2
    have b00 := hf_ij 0 0
    have b11 := hf_ij 1 1
    have b22 := hf_ij 2 2
    have b01 := hf_ij 0 1
    have b02 := hf_ij 0 2
    have b12 := hf_ij 1 2
    have b20 := hf_ij 2 0
    simp [h01, h02, h10, h12, h20, h21] at a1 a2 c00 c11 c22 b00 b11 b22 b01 b02 b12 b20
    have hh00 : h 0 0 = 2 := by linarith
    have hh11 : h 1 1 = 0 := by linarith
    have hh22 : h 2 2 = -2 := by linarith
    have hf10 : f 1 0 = 2 := by linarith
    have hf21 : f 2 1 = 2 := by linarith
    have hh : h = !![2, 0, 0; 0, 0, 0; 0, 0, -2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hh00, hh11, hh22, h01, h02, h10, h12, h20, h21]
    subst hh
    simp at b00 b11 b22 b01 b02 b12 b20
    refine ⟨rfl, rfl, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · convert isLiePinning_gl ℚ 2 using 1
      ext i a b
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [Matrix.single]
    · convert isPrincipalNilpotent_jordanBlock (K := ℚ) (m := 2) using 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [jordanBlock_apply]
    · rw [Fin.sum_univ_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_three]

end PrincipalSL2Sanity
end
