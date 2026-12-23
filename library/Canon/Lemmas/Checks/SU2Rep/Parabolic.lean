import Canon.SU2Rep.Irreducible
import Canon.Lemmas.SU2Rep.Invariant
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Irreducible representations in `SU(2)` and parabolic subgroups

A subgroup of a reductive group `G` is irreducible when no proper parabolic subgroup of `G`
contains it, and a parabolic subgroup is one that contains a Borel subgroup.  The Borel subgroups
of `SL(2, ℂ)` are the conjugates of the group of upper triangular matrices.  A representation in
`SU(2)` is irreducible in the sense of `SU2Rep.IsIrreducible` exactly when its image in
`SL(2, ℂ)` is irreducible in this sense.

## Main statements

* `Checks.Parabolic.eq_top_of_upperTriangular_le`: the group of upper triangular matrices is a
  maximal subgroup of `SL(2, K)`.
* `Checks.Parabolic.isIrreducible_iff_forall_parabolic`: the two notions of irreducibility agree.
-/

open Matrix MatrixGroups SU2Rep

namespace Checks.Parabolic

/-- A subgroup of `SL(2, K)` that contains all upper triangular matrices and one that is not upper
triangular is the whole group. -/
theorem eq_top_of_upperTriangular_le {K : Type*} [Field K] {P : Subgroup SL(2, K)}
    (hP : ∀ A : SL(2, K), (A : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 → A ∈ P) {M : SL(2, K)}
    (hM : M ∈ P) (h : (M : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) : P = ⊤ := by
  refine (Subgroup.eq_top_iff' P).2 fun N => ?_
  by_cases hN : (N : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · exact hP N hN
  -- `N = U M V` with `U` and `V` upper triangular
  set m := (M : Matrix (Fin 2) (Fin 2) K)
  set n := (N : Matrix (Fin 2) (Fin 2) K)
  let V : SL(2, K) := ⟨!![n 1 0 / m 1 0, (n 1 1 - m 1 1 * m 1 0 / n 1 0) / m 1 0;
    0, m 1 0 / n 1 0], by
    rw [det_fin_two_of, mul_zero, sub_zero, div_mul_div_cancel₀ h, div_self hN]⟩
  have hV : V ∈ P := hP V rfl
  have h1 : ((M * V : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) 1 0 = n 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
    change m 1 0 * (n 1 0 / m 1 0) + m 1 1 * 0 = n 1 0
    rw [mul_zero, add_zero, mul_div_cancel₀ _ h]
  have h2 : ((M * V : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) 1 1 = n 1 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
    change m 1 0 * ((n 1 1 - m 1 1 * m 1 0 / n 1 0) / m 1 0) + m 1 1 * (m 1 0 / n 1 0) = n 1 1
    rw [mul_div_cancel₀ _ h]
    ring
  have hU : N * (M * V)⁻¹ ∈ P := by
    apply hP
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two,
      mul_apply, Fin.sum_univ_two, h1, h2]
    simp only [of_apply, cons_val_zero, cons_val_one]
    ring
  have := P.mul_mem hU (P.mul_mem hM hV)
  rwa [inv_mul_cancel_right] at this

/-- **Irreducibility by parabolic subgroups.**  A representation `ρ` of a group in `SU(2)` is
irreducible if and only if its image lies in no proper parabolic subgroup of `SL(2, ℂ)`, that is,
in no proper subgroup that contains a conjugate of the group of upper triangular matrices. -/
theorem isIrreducible_iff_forall_parabolic {Γ : Type*} [Group Γ]
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducible ρ ↔ ∀ P : Subgroup SL(2, ℂ),
      (∃ g : SL(2, ℂ), ∀ A : SL(2, ℂ), (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 →
        g * A * g⁻¹ ∈ P) →
      (∀ γ, ∃ A ∈ P, (A : Matrix (Fin 2) (Fin 2) ℂ) = (ρ γ).1) → P = ⊤ := by
  have hinj : ∀ (g : SL(2, ℂ)) (u v : Fin 2 → ℂ), (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u =
      (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v → u = v := by
    intro g u v h
    have := congrArg (((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ·) h
    simpa only [mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mulVec] using this
  have hne0 : ∀ g : SL(2, ℂ), (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0] ≠ 0 := fun g h => by
    simpa using congrFun (hinj g _ 0 (h.trans (mulVec_zero _).symm)) 0
  -- `g⁻¹ A g` is upper triangular when the first column of `g` is an eigenvector of `A`
  have hcol : ∀ g A : SL(2, ℂ), ((g⁻¹ * A * g : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ↔
      ∃ c : ℂ, (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0]) =
        c • ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0]) := by
    intro g A
    have h1 : (A : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) =
        (g : Matrix (Fin 2) (Fin 2) ℂ) *
          ((g⁻¹ * A * g : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul]
      simp [mul_assoc]
    set M := ((g⁻¹ * A * g : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
    constructor
    · intro h
      refine ⟨M 0 0, ?_⟩
      rw [mulVec_mulVec, h1, ← mulVec_mulVec, ← mulVec_smul]
      congr 1
      ext k
      fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h]
    · rintro ⟨c, hc⟩
      rw [mulVec_mulVec, h1, ← mulVec_mulVec, ← mulVec_smul] at hc
      have := congrFun (hinj g _ _ hc) 1
      simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
  constructor
  · rintro hρ P ⟨g, hg⟩ hP
    by_contra hne
    -- the conjugate of `P` that contains the upper triangular matrices consists of them
    have key : ∀ A ∈ P, ((g⁻¹ * A * g : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      intro A hA
      by_contra h
      apply hne
      have h1 : P.map (MulAut.conj g⁻¹).toMonoidHom = ⊤ := by
        refine eq_top_of_upperTriangular_le (fun B hB => ?_) ⟨A, hA, rfl⟩ ?_
        · exact ⟨g * B * g⁻¹, hg B hB, by simp [mul_assoc]⟩
        · simpa using h
      refine (Subgroup.eq_top_iff' P).2 fun B => ?_
      obtain ⟨C, hC, hCB⟩ : g⁻¹ * B * g ∈ P.map (MulAut.conj g⁻¹).toMonoidHom :=
        h1 ▸ Subgroup.mem_top _
      have : C = B := by simpa using hCB
      exact this ▸ hC
    set u := (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0]
    have hinv : ∀ (γ : Γ), ∀ v ∈ ℂ ∙ u, (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ ℂ ∙ u := by
      intro γ v hv
      obtain ⟨A, hA, hAρ⟩ := hP γ
      obtain ⟨c, hc⟩ := (hcol g A).1 (key A hA)
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [← hAρ, mulVec_smul, hc]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
    rcases hρ _ hinv with h | h
    · exact hne0 g (Submodule.span_singleton_eq_bot.1 h)
    · have hfin : Module.finrank ℂ (ℂ ∙ u) = 1 := finrank_span_singleton (hne0 g)
      rw [h, finrank_top, Module.finrank_fin_fun] at hfin
      omega
  · intro H W hW
    by_contra! hne
    obtain ⟨hbot, htop⟩ := hne
    obtain ⟨h, hh⟩ := exists_su2_mulVec_mem hbot
    let g : SL(2, ℂ) := ⟨h.1, (mem_specialUnitaryGroup_iff.1 h.2).2⟩
    let B : Subgroup SL(2, ℂ) :=
      { carrier := {A | (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0}
        one_mem' := by simp
        mul_mem' := by
          intro A B hA hB
          simp only [Set.mem_ofPred_eq] at hA hB ⊢
          rw [Matrix.SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, hA, hB]
          ring
        inv_mem' := by
          intro A hA
          simp only [Set.mem_ofPred_eq] at hA ⊢
          rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
          simp [hA] }
    have hB : B.map (MulAut.conj g).toMonoidHom = ⊤ := by
      refine H _ ⟨g, fun A hA => ⟨A, hA, rfl⟩⟩ fun γ => ?_
      let A : SL(2, ℂ) := ⟨(ρ γ).1, (mem_specialUnitaryGroup_iff.1 (ρ γ).2).2⟩
      refine ⟨A, ⟨g⁻¹ * A * g, (hcol g A).2 ?_, by simp [mul_assoc]⟩, rfl⟩
      have hspan : ℂ ∙ ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0]) = W := by
        refine Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 hh) ?_
        have := Submodule.finrank_lt htop
        rw [Module.finrank_fin_fun] at this
        rw [finrank_span_singleton (hne0 g)]
        omega
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hspan ▸ hW γ _ hh)
      exact ⟨c, hc.symm⟩
    let s : SL(2, ℂ) := ⟨!![0, -1; 1, 0], by simp⟩
    obtain ⟨w, hw, hws⟩ : g * s * g⁻¹ ∈ B.map (MulAut.conj g).toMonoidHom :=
      hB ▸ Subgroup.mem_top _
    obtain rfl : w = s := by simpa using hws
    exact one_ne_zero hw

end Checks.Parabolic
