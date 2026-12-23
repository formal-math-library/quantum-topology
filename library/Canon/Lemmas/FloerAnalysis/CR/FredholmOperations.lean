/-
The Fredholm index under isomorphisms and finite products.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# The Fredholm index under isomorphisms and finite products

## Main results

* `FloerAnalysis.isFredholm_equiv_comp`: conjugating by isomorphisms keeps Fredholm operators and
  their index.
* `FloerAnalysis.isFredholm_piMap`: a block diagonal operator of Fredholm operators is Fredholm,
  its index is the sum of the indices.
-/

open Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis

variable {𝕜 X Y X' Y' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup X'] [NormedSpace 𝕜 X'] [NormedAddCommGroup Y'] [NormedSpace 𝕜 Y']

/-- Composing with isomorphisms on both sides keeps a Fredholm operator and its index. -/
theorem isFredholm_equiv_comp {u : X →L[𝕜] Y} (hu : IsFredholm u) (e : X' ≃L[𝕜] X)
    (f : Y ≃L[𝕜] Y') :
    IsFredholm ((f : Y →L[𝕜] Y') ∘L u ∘L (e : X' →L[𝕜] X)) ∧
      ((f : Y →L[𝕜] Y') ∘L u ∘L (e : X' →L[𝕜] X)).toLinearMap.index = u.toLinearMap.index := by
  obtain ⟨v, hv⟩ := hu.exists_isQuasiInverse
  refine ⟨.of_isQuasiInverse (v := (e.symm : X →L[𝕜] X') ∘L v ∘L (f.symm : Y' →L[𝕜] Y))
    (e.isQuasiInverse.comp (hv.comp f.isQuasiInverse)), ?_⟩
  have := hu.finite_ker
  have : FiniteDimensional 𝕜 (Y ⧸ u.range) := hu.finite_coker
  have : FiniteDimensional 𝕜 e.toLinearEquiv.toLinearMap.ker := by
    rw [LinearEquiv.ker]; infer_instance
  have : FiniteDimensional 𝕜 (X ⧸ e.toLinearEquiv.toLinearMap.range) := by
    rw [LinearEquiv.range]; infer_instance
  have hue : FiniteDimensional 𝕜 (u.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap).ker := by
    rw [LinearMap.ker_comp]; infer_instance
  have : FiniteDimensional 𝕜 (Y ⧸ (u.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap).range) := by
    rw [LinearMap.range_comp]; infer_instance
  have : FiniteDimensional 𝕜 f.toLinearEquiv.toLinearMap.ker := by
    rw [LinearEquiv.ker]; infer_instance
  have : FiniteDimensional 𝕜 (Y' ⧸ f.toLinearEquiv.toLinearMap.range) := by
    rw [LinearEquiv.range]; infer_instance
  show (f.toLinearEquiv.toLinearMap ∘ₗ u.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap).index = _
  rw [LinearMap.index_comp, LinearMap.index_comp, LinearEquiv.index_eq_zero,
    LinearEquiv.index_eq_zero, zero_add, add_zero]

variable {ι : Type*} [Fintype ι] {A B : ι → Type*}
  [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace 𝕜 (A i)] [∀ i, CompleteSpace (A i)]
  [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace 𝕜 (B i)] [∀ i, CompleteSpace (B i)]

/-- A block diagonal operator of Fredholm operators is Fredholm, and its index is the sum of
theirs. -/
theorem isFredholm_piMap (u : ∀ i, A i →L[𝕜] B i) (hu : ∀ i, IsFredholm (u i)) :
    IsFredholm (ContinuousLinearMap.piMap u) ∧
      (ContinuousLinearMap.piMap u).toLinearMap.index = ∑ i, (u i).toLinearMap.index := by
  classical
  have hk : ∀ i, FiniteDimensional 𝕜 (u i).ker := fun i => (hu i).finite_ker
  have hq : ∀ i, FiniteDimensional 𝕜 (B i ⧸ (u i).range) := fun i => (hu i).finite_coker
  have hker : (ContinuousLinearMap.piMap u).ker = Submodule.pi Set.univ fun i => (u i).ker := by
    ext x; simp [funext_iff]
  have hrange : (ContinuousLinearMap.piMap u).range =
      Submodule.pi Set.univ fun i => (u i).range := by
    ext y
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨x, rfl⟩ i -; exact ⟨x i, rfl⟩
    · choose x hx using fun i => h i (Set.mem_univ i)
      exact ⟨x, funext hx⟩
  let ek : (∀ i, (u i).ker) ≃ₗ[𝕜] (Submodule.pi Set.univ fun i => (u i).ker) :=
    { toFun := fun x => ⟨fun i => x i, fun i _ => (x i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x i => ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₁ : (∀ i, (u i).ker) ≃ₗ[𝕜] (ContinuousLinearMap.piMap u).ker :=
    ek.trans (LinearEquiv.ofEq _ _ hker.symm)
  let e₂ : ((∀ i, B i) ⧸ (ContinuousLinearMap.piMap u).range) ≃ₗ[𝕜] ∀ i, B i ⧸ (u i).range :=
    (Submodule.quotEquivOfEq _ _ hrange).trans (Submodule.quotientPi _)
  have hcl : IsClosed ((ContinuousLinearMap.piMap u).range : Set (∀ i, B i)) := by
    rw [hrange]
    exact isClosed_set_pi fun i _ => (hu i).isClosed_range
  refine ⟨isFredholm_of_semiFredholm e₁.finiteDimensional hcl e₂.symm.finiteDimensional, ?_⟩
  simp only [LinearMap.index_eq_finrank_sub]
  rw [← e₁.finrank_eq, e₂.finrank_eq, finrank_pi_fintype, finrank_pi_fintype]
  push_cast
  rw [Finset.sum_sub_distrib]

end FloerAnalysis
