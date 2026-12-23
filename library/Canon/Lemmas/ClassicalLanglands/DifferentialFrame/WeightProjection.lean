import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange

/-!
# Truncation by eigenvalues

Let the eigenvectors with rational eigenvalues of an operator span a vector space. Then those in an
invariant subspace span this subspace, and the sums of the eigenspaces whose eigenvalues have their
integral parts in a given set are the images of commuting projections.
-/

noncomputable section

open DirectSum Module Polynomial

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {E : Module.End ℚ V}

/-- The components of the elements of an invariant subspace in the eigenspaces. -/
theorem mem_of_sum_mem {N : Submodule ℚ V} (hN : ∀ v ∈ N, E v ∈ N) {f : ℚ →₀ V}
    (hf : ∀ μ, f μ ∈ E.eigenspace μ) (h : (f.sum fun _ x => x) ∈ N) (μ : ℚ) : f μ ∈ N := by
  by_cases hμ : μ ∈ f.support
  · let q : ℚ[X] := Lagrange.interpolate f.support id (Pi.single μ 1)
    have h1 : aeval E q (f.sum fun _ x => x) = f μ := by
      simp only [Finsupp.sum, map_sum]
      rw [Finset.sum_eq_single_of_mem μ hμ]
      · rw [aeval_apply_of_hasEigenvector ⟨hf μ, Finsupp.mem_support_iff.1 hμ⟩,
          show q.eval μ = 1 from (Lagrange.eval_interpolate_at_node (v := id) _
            Function.injective_id.injOn hμ).trans (Pi.single_eq_same _ _), one_smul]
      · intro ν hν hνμ
        rw [aeval_apply_of_hasEigenvector ⟨hf ν, Finsupp.mem_support_iff.1 hν⟩,
          show q.eval ν = 0 from (Lagrange.eval_interpolate_at_node (v := id) _
            Function.injective_id.injOn hν).trans (Pi.single_eq_of_ne hνμ _), zero_smul]
    have h2 (i : ℕ) : ∀ v ∈ N, (E ^ i) v ∈ N := by
      induction i with
      | zero => exact fun v hv => hv
      | succ i ih =>
        intro v hv
        rw [pow_succ]
        exact ih _ (hN v hv)
    rw [← h1, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
    exact sum_mem fun i _ => N.smul_mem _ (h2 i _ h)
  · rw [Finsupp.notMem_support_iff.1 hμ]
    exact zero_mem _

/-- The eigenvectors in an invariant subspace span it. -/
theorem iSup_eigenspace_inf (hE : ⨆ μ, E.eigenspace μ = ⊤) {N : Submodule ℚ V}
    (hN : ∀ v ∈ N, E v ∈ N) {v : V} (hv : v ∈ N) : v ∈ ⨆ μ, E.eigenspace μ ⊓ N := by
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ v).1 (hE ▸ Submodule.mem_top)
  exact (Submodule.mem_iSup_iff_exists_finsupp _ _).2
    ⟨f, fun μ => ⟨hf μ, mem_of_sum_mem hN hf hv μ⟩, rfl⟩

open Classical in
/-- An operator with eigenvectors that span has projections to the sums of the eigenspaces whose
eigenvalues have integral parts in a given set. They preserve all invariant subspaces. -/
theorem exists_floor_projection (hE : ⨆ μ, E.eigenspace μ = ⊤) :
    ∃ π : Set ℤ → Module.End ℚ V,
      (∀ S μ, ∀ v ∈ E.eigenspace μ, π S v = if ⌊μ⌋ ∈ S then v else 0) ∧
        ∀ N : Submodule ℚ V, (∀ v ∈ N, E v ∈ N) → ∀ S, ∀ v ∈ N, π S v ∈ N := by
  have hI := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top E.eigenspaces_iSupIndep hE
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap E.eigenspace) hI
  let π (S : Set ℤ) : Module.End ℚ V := DirectSum.toModule ℚ ℚ V
    (fun μ => if ⌊μ⌋ ∈ S then (E.eigenspace μ).subtype else 0) ∘ₗ e.symm.toLinearMap
  have h1 (S : Set ℤ) (μ : ℚ) (v : V) (hv : v ∈ E.eigenspace μ) :
      π S v = if ⌊μ⌋ ∈ S then v else 0 := by
    have h2 : e.symm v = DirectSum.lof ℚ ℚ (fun μ => E.eigenspace μ) μ ⟨v, hv⟩ :=
      e.symm_apply_eq.2 (DirectSum.coeLinearMap_lof E.eigenspace μ ⟨v, hv⟩).symm
    change DirectSum.toModule ℚ ℚ V _ (e.symm v) = _
    rw [h2, DirectSum.toModule_lof]
    split_ifs <;> rfl
  refine ⟨π, h1, fun N hN S v hv => ?_⟩
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ v).1 (hE ▸ Submodule.mem_top)
  rw [Finsupp.sum, map_sum]
  refine sum_mem fun μ _ => ?_
  rw [h1 S μ _ (hf μ)]
  split_ifs
  · exact mem_of_sum_mem hN hf hv μ
  · exact zero_mem _

end Module.End

end
