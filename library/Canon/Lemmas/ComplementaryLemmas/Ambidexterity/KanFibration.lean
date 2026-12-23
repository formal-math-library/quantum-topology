import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.BeckChevalleyIso
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible

/-!
# Kan fibrations are Beck–Chevalley fibrations

In a Kan fibration every edge is Cartesian and coCartesian, and the edges of the fibres are
invertible.

## Main results

* `ComplementaryLemmas.isBeckChevalleyFibration_of_fibration`.
-/

universe u

open CategoryTheory Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen

namespace ComplementaryLemmas

variable {C X : SSet.{u}} {q : C ⟶ X} [Fibration q]

/-- A Kan fibration lifts an edge with a prescribed end. -/
theorem exists_edge_of_fibration (i : Fin 2) {c : C _⦋0⦌} {s : X _⦋1⦌} (h : X.δ i s = q.app _ c) :
    ∃ e : C _⦋1⦌, C.δ i e = c ∧ q.app _ e = s := by
  have hi : ∀ i j : Fin 2, j ≠ i.rev ↔ j = i := by decide
  obtain ⟨φ, h₁, h₂⟩ := SSet.horn.IsCompatible.exists_lift (i := i.rev)
    (f := fun _ _ => SSet.yonedaEquiv.symm c) trivial q (SSet.yonedaEquiv.symm s) fun j hj => by
      rw [(hi i j).1 hj, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, h]
      exact SSet.yonedaEquiv.injective (by simp)
  refine ⟨SSet.yonedaEquiv φ, ?_, ?_⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h₁ i ((hi i i).2 rfl), Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]

variable (q) in
/-- **A Kan fibration over a quasicategory is a Beck–Chevalley fibration.** -/
theorem isBeckChevalleyFibration_of_fibration [SSet.Quasicategory X] :
    SSet.IsBeckChevalleyFibration q := by
  have hq : SSet.leftFibrations q := by
    rintro _ _ _ ⟨i, hi⟩
    infer_instance
  refine ⟨hq.innerFibration, fun c s h => ?_, fun c s h => ?_, ?_⟩
  · obtain ⟨e, he, hs⟩ := exists_edge_of_fibration 0 h
    exact ⟨e, he, hs, fun _ _ _ _ _ => inferInstance⟩
  · obtain ⟨e, he, hs⟩ := exists_edge_of_fibration 1 h
    exact ⟨e, he, hs, fun _ _ _ _ _ => inferInstance⟩
  · intro x'' x y'' y f'' g g'' f h τ₁ τ₂ _ c'' c d e e' a b' a' b v w k T₁ T₂ T₃ _ _ _ _ _ _ hT
    obtain ⟨I⟩ := hq.isInvertibleEdge_of_map (e := v.edge)
      ⟨(SSet.Edge.InvStruct.invStructId y'').ofEq
        (app_edges_of_compStruct (τ := .compId f'') T₃ hT).1.2.1.symm⟩
    exact ⟨I.ofEq rfl⟩

end ComplementaryLemmas
