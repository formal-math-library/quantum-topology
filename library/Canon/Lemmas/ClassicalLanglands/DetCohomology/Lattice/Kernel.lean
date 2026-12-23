import Canon.Lemmas.ClassicalLanglands.DetCohomology.Lattice.Chart
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Perfectness of the two-term complex of a pair of charts

For two finite projective charts of a projective overlap module, every surjective extension of
`M₀ × M₁ → M` by a finite projective module has finite projective kernel, and its formation
commutes with every change of base. Such extensions exist, so the Čech complex is perfect.
-/

open Polynomial
open scoped TensorProduct

universe u v w

namespace ClassicalLanglands.DetCohomology.Lattice

variable {R : Type u} [CommRing R]

section Split

variable {D : Type*} [AddCommGroup D] [Module R D] {M : Type*} [AddCommGroup M] [Module R M]
  {d : D →ₗ[R] M} {σ : M →ₗ[R] D}

/-- The projection onto the kernel given by a section of a surjection. -/
noncomputable def kerProjection (hσ : d.comp σ = LinearMap.id) : D →ₗ[R] LinearMap.ker d :=
  (LinearMap.id - σ.comp d).codRestrict _ fun x ↦ by
    simp [show ∀ y, d (σ y) = y from LinearMap.congr_fun hσ]

theorem kerProjection_subtype (hσ : d.comp σ = LinearMap.id) :
    (kerProjection hσ).comp (LinearMap.ker d).subtype = LinearMap.id := by
  ext x
  simp [kerProjection]

/-- The kernel of a split surjection commutes with change of base. -/
theorem baseChange_ker [Module.Projective R M] (hd : Function.Surjective d) (R' : Type*)
    [CommRing R'] [Algebra R R'] :
    Function.Injective ((LinearMap.ker d).subtype.baseChange R') ∧
      LinearMap.range ((LinearMap.ker d).subtype.baseChange R') =
        LinearMap.ker (d.baseChange R') := by
  obtain ⟨σ, hσ⟩ := d.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hd)
  refine ⟨Function.LeftInverse.injective (g := (kerProjection hσ).baseChange R') fun x ↦ ?_,
    le_antisymm ?_ fun x hx ↦ ⟨(kerProjection hσ).baseChange R' x, ?_⟩⟩
  · rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, kerProjection_subtype,
      LinearMap.baseChange_id, LinearMap.id_apply]
  · rw [LinearMap.range_le_ker_iff, ← LinearMap.baseChange_comp, LinearMap.comp_ker_subtype,
      LinearMap.baseChange_zero]
  · have hπ : (LinearMap.ker d).subtype.comp (kerProjection hσ) = LinearMap.id - σ.comp d :=
      LinearMap.ext fun _ ↦ rfl
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hπ, LinearMap.baseChange_sub,
      LinearMap.baseChange_id, LinearMap.baseChange_comp]
    simp [LinearMap.mem_ker.1 hx]

end Split

/-- A projective module over `R[X]` is projective over `R`. -/
theorem projective_of_polynomial {P : Type*} [AddCommGroup P] [Module R[X] P] [Module R P]
    [IsScalarTower R R[X] P] [Module.Projective R[X] P] : Module.Projective R P := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (‹_› : Module.Projective R[X] P)
  exact Module.Projective.of_split (s.restrictScalars R)
    ((Finsupp.linearCombination R[X] (id : P → P)).restrictScalars R)
    (LinearMap.ext fun x ↦ LinearMap.congr_fun hs x)

variable {M₀ : Type v} [AddCommGroup M₀] [Module R[X] M₀] [Module R M₀] [IsScalarTower R R[X] M₀]
  {M₁ : Type v} [AddCommGroup M₁] [Module R[X] M₁] [Module R M₁] [IsScalarTower R R[X] M₁]
  {M : Type w} [AddCommGroup M] [Module R M]
  {t : M ≃ₗ[R] M} {ι : M₀ →ₗ[R] M} {ι' : M₁ →ₗ[R] M}

/-- The two-term complex of two finite charts becomes surjective on adding a finite free module. -/
theorem exists_surjective_coprod [Module.Finite R[X] M₀] (h : IsChart t ι)
    (h' : IsChart t.symm ι') :
    ∃ (n : ℕ) (ψ : (Fin n → R) →ₗ[R] M), Function.Surjective ((ι.coprod ι').coprod ψ) := by
  classical
  obtain ⟨U, ⟨S, hS⟩, htop, -⟩ := exists_fg_sup_eq_top h h'
  refine ⟨S.card, Fintype.linearCombination R (fun i ↦ (S.equivFin.symm i : M)),
    LinearMap.range_eq_top.1 ?_⟩
  rw [LinearMap.range_coprod, LinearMap.range_coprod, Fintype.range_linearCombination,
    show Set.range (fun i ↦ (S.equivFin.symm i : M)) = S from
      (S.equivFin.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe, hS, htop]

/-- After a twist of one chart by a high power of `t` the two-term complex is surjective. -/
theorem exists_surjective_twist [Module.Finite R[X] M₀] (h : IsChart t ι)
    (h' : IsChart t.symm ι') :
    ∃ a₀ : ℤ, ∀ a, a₀ ≤ a →
      Function.Surjective (ι.coprod ((t ^ a : M ≃ₗ[R] M).toLinearMap.comp ι')) := by
  obtain ⟨-, -, -, a₀, ha₀⟩ := exists_fg_sup_eq_top h h'
  exact ⟨a₀, fun a ha ↦ LinearMap.range_eq_top.1 (by rw [LinearMap.range_coprod, ha₀ a ha])⟩

/-- The kernel of a surjective extension of the two-term complex by a finite projective module is
finite projective. -/
theorem finite_projective_ker [Module.Finite R[X] M₀] [Module.Projective R[X] M₀]
    [Module.Finite R[X] M₁] [Module.Projective R[X] M₁] [Module.Projective R M]
    (h : IsChart t ι) (h' : IsChart t.symm ι') {C : Type*} [AddCommGroup C] [Module R C]
    [Module.Finite R C] [Module.Projective R C] (ψ : C →ₗ[R] M)
    (hd : Function.Surjective ((ι.coprod ι').coprod ψ)) :
    Module.Finite R (LinearMap.ker ((ι.coprod ι').coprod ψ)) ∧
      Module.Projective R (LinearMap.ker ((ι.coprod ι').coprod ψ)) := by
  set d := (ι.coprod ι').coprod ψ with hddef
  obtain ⟨σ, hσ⟩ := d.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hd)
  have := projective_of_polynomial (R := R) (P := M₀)
  have := projective_of_polynomial (R := R) (P := M₁)
  refine ⟨?_, Module.Projective.of_split (LinearMap.ker d).subtype (kerProjection hσ)
    (kerProjection_subtype hσ)⟩
  have hU : (LinearMap.range ψ).FG := Module.Finite.iff_fg.1 inferInstance
  obtain ⟨S, hS, hS'⟩ := h.exists_fg_comap (ι' := ι') h'.map_X hU
  obtain ⟨S₁, hS₁, hS₁'⟩ := h'.exists_fg_comap (ι' := ι)
    (fun p ↦ by rw [h.map_X, LinearEquiv.symm_symm]) hU
  refine Module.Finite.iff_fg.2 ?_
  have hker : LinearMap.ker d =
      ((S.prod S₁).prod (⊤ : Submodule R C)).map
        ((LinearMap.ker d).subtype.comp (kerProjection hσ)) := by
    refine le_antisymm (fun x hx ↦ ⟨x, ⟨⟨hS' ?_, hS₁' ?_⟩, trivial⟩, ?_⟩)
      (Submodule.map_le_iff_le_comap.2 fun x _ ↦ (kerProjection hσ x).2)
    · rw [Submodule.mem_comap,
        show ι x.1.1 = -(ι' x.1.2) + -(ψ x.2) from by
          rw [← neg_add, eq_neg_iff_add_eq_zero, ← add_assoc]
          simpa [hddef] using hx]
      exact add_mem (Submodule.mem_sup_left (neg_mem ⟨_, rfl⟩))
        (Submodule.mem_sup_right (neg_mem ⟨_, rfl⟩))
    · rw [Submodule.mem_comap,
        show ι' x.1.2 = -(ι x.1.1) + -(ψ x.2) from by
          rw [← neg_add, eq_neg_iff_add_eq_zero, ← add_assoc, add_comm (ι' _)]
          simpa [hddef] using hx]
      exact add_mem (Submodule.mem_sup_left (neg_mem ⟨_, rfl⟩))
        (Submodule.mem_sup_right (neg_mem ⟨_, rfl⟩))
    · exact congrArg Subtype.val (LinearMap.congr_fun (kerProjection_subtype hσ) ⟨x, hx⟩)
  rw [hker]
  exact (Submodule.FG.prod (Submodule.FG.prod hS hS₁) Module.Finite.fg_top).map _

end ClassicalLanglands.DetCohomology.Lattice
