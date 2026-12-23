import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Copies of Euclidean space are a manifold

Finitely many copies of `ℝⁿ` are a manifold of dimension `n`, so that there are locally constant
factorization algebras on them.

## Main results

* `FactorizationHomology.fact_copies`
-/

universe u

open Topology

namespace FactorizationHomology

/-- A copy of `ℝⁿ` is open. -/
theorem isOpenEmbedding_copy {n r : ℕ} (j : Fin r) :
    IsOpenEmbedding fun x : Fin n → ℝ => (j, ULift.up.{u} x) :=
  .of_continuous_injective_isOpenMap (continuous_const.prodMk continuous_uliftUp)
    (fun _ _ h => ULift.up_injective (Prod.ext_iff.1 h).2) fun U hU => by
      have e : (fun x : Fin n → ℝ => (j, ULift.up.{u} x)) '' U = {j} ×ˢ (ULift.down ⁻¹' U) := by
        ext ⟨i, ⟨x⟩⟩
        simp [eq_comm]
        tauto
      rw [e]
      exact (isOpen_discrete _).prod (hU.preimage continuous_uliftDown)

/-- Finitely many copies of `ℝⁿ` are a manifold of dimension `n`. -/
instance fact_copies (n r : ℕ) : Fact (T2Space (Fin r × ULift.{u} (Fin n → ℝ)) ∧
    SecondCountableTopology (Fin r × ULift.{u} (Fin n → ℝ)) ∧
      Nonempty (ChartedSpace (Fin n → ℝ) (Fin r × ULift.{u} (Fin n → ℝ)))) :=
  ⟨inferInstance, inferInstance, ⟨{
    atlas := Set.range fun j => (isOpenEmbedding_copy j).toOpenPartialHomeomorph.symm
    chartAt := fun x => (isOpenEmbedding_copy x.1).toOpenPartialHomeomorph.symm
    mem_chart_source := fun x => ⟨x.2.down, trivial, rfl⟩
    chart_mem_atlas := fun x => ⟨x.1, rfl⟩ }⟩⟩

end FactorizationHomology
