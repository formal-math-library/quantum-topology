import Canon.Lemmas.DerivedGeometry.AnimatedDG.SphereFilling
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Simplicial abelian groups are Kan complexes, and spheres in weighted ones bound

* `DerivedGeometry.kanComplex_simplicialAddCommGrp`: the underlying simplicial set of a
  simplicial abelian group is a Kan complex.
* `DerivedGeometry.VertexWeights.exists_map_faces_eq`: with vertex weights, a compatible family
  of maps from a simplex bounds a map from the next simplex.
-/

universe u

open CategoryTheory Simplicial SSet

namespace DerivedGeometry

variable (A : SimplicialObject AddCommGrpCat.{u})

/-- The underlying simplicial set of a simplicial abelian group is a Kan complex. -/
theorem kanComplex_simplicialAddCommGrp : KanComplex (A ⋙ forget AddCommGrpCat : SSet.{u}) := by
  rw [KanComplex.iff]
  intro n k f hf
  let x : Fin (n + 2) → A _⦋n⦌ := fun j => if hj : j ≠ k then yonedaEquiv (f j hj) else 0
  have hx : IsHorn k x := by
    cases n with
    | zero => trivial
    | succ m =>
      intro i j hij hj hi
      have h := congrArg yonedaEquiv
        (hf i.castSucc j.succ hi hj (Fin.castSucc_lt_succ_iff.2 hij))
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h
      simp only [Fin.pred_succ, Fin.castPred_castSucc] at h
      simp only [x, dif_pos hi, dif_pos hj]
      exact h.symm
  obtain ⟨y, hy⟩ := exists_horn_eq hx
  refine ⟨yonedaEquiv.symm y, fun j hj => yonedaEquiv.injective ?_⟩
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact (hy j hj).trans (dif_pos hj)

variable {A}

/-- With vertex weights, every compatible family of faces on all sides bounds a simplex: the
underlying simplicial set fills every sphere. -/
theorem VertexWeights.exists_map_faces_eq (W : VertexWeights A) {n : ℕ}
    (f : Fin (n + 2) → ((Δ[n] : SSet.{u}) ⟶ A ⋙ forget AddCommGrpCat))
    (hf : IsSphere (A := A) fun j => yonedaEquiv (f j)) :
    ∃ φ : (Δ[n + 1] : SSet.{u}) ⟶ A ⋙ forget AddCommGrpCat,
      ∀ j, stdSimplex.δ j ≫ φ = f j := by
  obtain ⟨y, hy⟩ := W.exists_faces_eq hf
  refine ⟨yonedaEquiv.symm y, fun j => yonedaEquiv.injective ?_⟩
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact hy j

end DerivedGeometry
