import Canon.AlgebraicTopology.SimplicialSpace.SemiSegal
import Mathlib.AlgebraicTopology.Quasicategory.Basic

namespace ClassifyingDiagramWidening

open CategoryTheory Simplicial Opposite

/-- The instance: for `C = Λ[2, 1]` the classifying diagram is defined, and its degree-`n` space
sits inside `Fun(Δ[n], Λ[2, 1])` with the same vertices (identities are invertible). -/
theorem classifyingDiagram_horn_vertices (n : ℕ) :
    ∃ ι : (Λ[2, 1] : SSet.{0}).classifyingDiagram.obj (op ⦋n⦌) ⟶
        (ihom (Δ[n] : SSet.{0})).obj Λ[2, 1],
      (∀ k, Function.Injective (ι.app k)) ∧ Function.Surjective (ι.app (op ⦋0⦌)) := by
  refine ⟨SSet.Subcomplex.ι _, fun _ => Subtype.val_injective, fun x => ⟨⟨x, ?_⟩, rfl⟩⟩
  intro α
  rw [Subsingleton.elim α (SimplexCategory.σ 0)]
  exact ⟨x, x, SSet.Edge.id x, SSet.Edge.id_edge x, ⟨SSet.Edge.InvStruct.invStructId x⟩⟩

/-- The dropped hypothesis fails at that instance: `Λ[2, 1]` is not a quasicategory. A filler
of the identity `Λ[2, 1] → Λ[2, 1]` would be a 2-simplex of `Λ[2, 1]` with faces `d₀ = (1, 2)`
and `d₂ = (0, 1)`; its vertices `0` and `2` are then hit, so it is not in the horn. -/
theorem not_quasicategory_horn : ¬ SSet.Quasicategory (Λ[2, 1] : SSet.{0}) := by
  intro hq
  obtain ⟨σ, hσ⟩ := hq.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  have key : ∀ (j : Fin 3) (hj : j ≠ 1),
      (Λ[2, 1] : SSet.{0}).δ j (SSet.yonedaEquiv σ) = SSet.horn.face 1 j hj := by
    intro j hj
    have h1 : SSet.horn.ι 1 j hj = SSet.stdSimplex.δ j ≫ σ := by
      rw [← SSet.horn.ι_ι 1 j hj, Category.assoc, ← hσ, Category.comp_id]
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← h1]
    rfl
  have h0 := congrArg (fun x => x.1 0) (key 2 (by decide))
  have h2 := congrArg (fun x => x.1 1) (key 0 (by decide))
  obtain ⟨j, hj, hr⟩ := (SSet.mem_horn_iff_notMem_range _ _).1 (SSet.yonedaEquiv σ).2
  fin_cases j
  · exact hr ⟨0, h0⟩
  · exact hj rfl
  · exact hr ⟨2, h2⟩

end ClassifyingDiagramWidening
