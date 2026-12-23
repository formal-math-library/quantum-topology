/-
Bases adapted to a long exact sequence of real vector spaces.
-/
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Real.Basic

/-!
# Adapted bases of a long exact sequence

A long exact sequence `A₀ → B₀ → C₀ → A₁ → ⋯` of finite-dimensional spaces has bases in which
every map carries the second part of one basis to the first part of the next one
(`BVBFV.exists_adapted_bases`).
-/

open Module

noncomputable section

namespace BVBFV

/-- A basis of the source from bases of the kernel and of the image of a linear map. -/
theorem exists_basis_of_ker_range {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] (f : X →ₗ[ℝ] Y) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (bK : Basis ι ℝ (LinearMap.ker f)) (bI : Basis κ ℝ (LinearMap.range f)) :
    ∃ bX : Basis (ι ⊕ κ) ℝ X,
      (∀ i, bX (.inl i) = bK i) ∧ ∀ j, f (bX (.inr j)) = bI j := by
  choose v hv using fun j => (bI j).2
  have hsum : ∀ c : κ → ℝ, f (∑ j, c j • v j) = ((∑ j, c j • bI j : LinearMap.range f) : Y) :=
    fun c => by simp [hv]
  have hfK : ∀ c : ι → ℝ, f (∑ i, c i • (bK i : X)) = 0 := fun c => by simp
  have hli : LinearIndependent ℝ (Sum.elim (fun i => (bK i : X)) v) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hc
    have h := congrArg f hc
    rw [map_add, hfK, zero_add, map_zero, hsum, ZeroMemClass.coe_eq_zero] at h
    have hI := Fintype.linearIndependent_iff.1 bI.linearIndependent _ h
    have hK : (∑ i, c (.inl i) • bK i : LinearMap.ker f) = 0 := Subtype.ext (by simpa [hI] using hc)
    rintro (i | j)
    exacts [Fintype.linearIndependent_iff.1 bK.linearIndependent _ hK i, hI j]
  refine ⟨Basis.mk hli fun x _ => ?_, fun i => Basis.mk_apply _ _ _, fun j => ?_⟩
  · set I : LinearMap.range f := ⟨f x, x, rfl⟩
    have hx : x - ∑ j, bI.repr I j • v j ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, hsum, bI.sum_repr, sub_self]
    have hxK : x - ∑ j, bI.repr I j • v j =
        ∑ i, bK.repr ⟨_, hx⟩ i • (bK i : X) := by
      have h := congrArg (LinearMap.ker f).subtype (bK.sum_repr ⟨_, hx⟩)
      simp only [map_sum, map_smul, Submodule.subtype_apply] at h
      exact h.symm
    rw [eq_add_of_sub_eq hxK]
    exact add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨.inl i, rfl⟩)) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨.inr j, rfl⟩))
  · rw [Basis.mk_apply]
    exact hv j

variable {A B C : ℕ → Type*} [∀ q, AddCommGroup (A q)] [∀ q, Module ℝ (A q)]
  [∀ q, FiniteDimensional ℝ (A q)] [∀ q, AddCommGroup (B q)] [∀ q, Module ℝ (B q)]
  [∀ q, FiniteDimensional ℝ (B q)] [∀ q, AddCommGroup (C q)] [∀ q, Module ℝ (C q)]
  {a : ∀ q, A q →ₗ[ℝ] B q} {b : ∀ q, B q →ₗ[ℝ] C q} {δ : ∀ q, C q →ₗ[ℝ] A (q + 1)}

/-- **Adapted bases of a long exact sequence.** -/
theorem exists_adapted_bases (hinj : Function.Injective (a 0))
    (hab : ∀ q, LinearMap.range (a q) = LinearMap.ker (b q))
    (hbδ : ∀ q, LinearMap.range (b q) = LinearMap.ker (δ q))
    (hδa : ∀ q, LinearMap.range (δ q) = LinearMap.ker (a (q + 1))) :
    ∃ r s t : ℕ → ℕ, r 0 = 0 ∧
      ∃ (bA : ∀ q, Basis (Fin (r q) ⊕ Fin (s q)) ℝ (A q))
        (bB : ∀ q, Basis (Fin (s q) ⊕ Fin (t q)) ℝ (B q))
        (bC : ∀ q, Basis (Fin (t q) ⊕ Fin (r (q + 1))) ℝ (C q)),
        (∀ q i, a q (bA q (.inl i)) = 0) ∧ (∀ q i, a q (bA q (.inr i)) = bB q (.inl i)) ∧
        (∀ q i, b q (bB q (.inl i)) = 0) ∧ (∀ q i, b q (bB q (.inr i)) = bC q (.inl i)) ∧
        (∀ q i, δ q (bC q (.inl i)) = 0) ∧ ∀ q i, δ q (bC q (.inr i)) = bA (q + 1) (.inl i) := by
  let K := fun q => finBasis ℝ (LinearMap.ker (a q))
  let I := fun q => finBasis ℝ (LinearMap.range (a q))
  let J := fun q => finBasis ℝ (LinearMap.range (b q))
  choose bA hA₁ hA₂ using fun q => exists_basis_of_ker_range (a q) (K q) (I q)
  choose bB hB₁ hB₂ using fun q =>
    exists_basis_of_ker_range (b q) ((I q).map (LinearEquiv.ofEq _ _ (hab q))) (J q)
  choose bC hC₁ hC₂ using fun q => exists_basis_of_ker_range (δ q)
    ((J q).map (LinearEquiv.ofEq _ _ (hbδ q))) ((K (q + 1)).map (LinearEquiv.ofEq _ _ (hδa q).symm))
  refine ⟨_, _, _, ?_, bA, bB, bC, fun q i => ?_, fun q i => ?_, fun q i => ?_, fun q i => ?_,
    fun q i => ?_, fun q i => ?_⟩
  · exact Submodule.finrank_eq_zero.2 (LinearMap.ker_eq_bot.2 hinj)
  · rw [hA₁]; exact (K q i).2
  · rw [hA₂, hB₁]; rfl
  · rw [hB₁]; exact ((I q).map (LinearEquiv.ofEq _ _ (hab q)) i).2
  · rw [hB₂, hC₁]; rfl
  · rw [hC₁]; exact ((J q).map (LinearEquiv.ofEq _ _ (hbδ q)) i).2
  · rw [hC₂, hA₁]; rfl

end BVBFV
