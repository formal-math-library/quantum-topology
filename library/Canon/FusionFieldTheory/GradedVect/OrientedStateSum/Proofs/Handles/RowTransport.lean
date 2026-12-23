/-
Paths of simplices lifted to paths of pinned simplices with given marks.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PinnedFamilies
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.RowCells

/-!
# Pins along paths of rows

A path of simplices whose start is pinned is a path of pinned simplices with the same marks,
whose end is pinned by the pins moved along the paths of the vertices.  At a vertex where the
path and the pin are constant, so is the moved pin.  Then the cells of this path compare the
families of faces of two rows, and are invertible.

## Main results

* `HigherCat.Bridge.exists_pinnedPath`: **pins move along paths.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory
open CartesianMonoidalCategory (lift fst snd)

noncomputable section

namespace HigherCat.Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  [SSet.KanComplex ((Y _⦋0⦌).obj (op ⦋0⦌))] {N : ℕ} {z z' : levelPoint Y N}

/-- **Pins move along paths.** A path of simplices from a pinned one is the image of a family of
pinned simplices with the same marks, whose end is the end of the path pinned by the moved pins,
and which is constant at a vertex where the path and the pin are. -/
theorem exists_pinnedPath (γ : Δ[1] ⟶ (Y _⦋N⦌).obj (op ⦋0⦌))
    (h₀ : intervalVertex 0 ≫ γ = SSet.const z) (h₁ : intervalVertex 1 ≫ γ = SSet.const z')
    (Q : VertexPaths (N := op ⦋N⦌) (a := op ⦋0⦌) z) :
    ∃ (Q' : VertexPaths (N := op ⦋N⦌) (a := op ⦋0⦌) z')
      (P : VertexPathFamily (N := op ⦋N⦌) (a := op ⦋0⦌) γ),
      P.mark = Q.mark ∧ Q'.mark = Q.mark ∧
        intervalVertex 0 ≫ pinFamily P = SSet.const (pinPoint Q) ∧
        intervalVertex 1 ≫ pinFamily P = SSet.const (pinPoint Q') ∧
        ∀ v, γ ≫ (Y.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ v).op).app (op ⦋0⦌) =
            SSet.const (degeneratePoint (op ⦋0⦌) (Q.mark v)) →
          Q.path v = SSet.const (degeneratePoint (op ⦋0⦌) (Q.mark v)) →
            P.path v = SSet.const (degeneratePoint (op ⦋0⦌) (Q.mark v)) ∧
              Q'.path v = SSet.const (degeneratePoint (op ⦋0⦌) (Q.mark v)) := by
  classical
  let π := fun v : Fin (N + 1) ↦ γ ≫ (Y.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ v).op).app (op ⦋0⦌)
  let m := fun v : Fin (N + 1) ↦ degeneratePoint (op ⦋0⦌) (Q.mark v)
  have hπ : ∀ v, intervalVertex 0 ≫ Q.path v = intervalVertex 0 ≫ π v := fun v ↦
    (Q.path_start v).trans (((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₀).trans (SSet.const_comp _ _))).symm)
  have hF : ∀ v, ∃ F : Δ[1] ⊗ Δ[1] ⟶ (Y _⦋0⦌).obj (op ⦋0⦌),
      pathSpace.incl Δ[1] 0 ≫ F = π v ∧ pathSpace.incl Δ[1] 1 ≫ F = SSet.const (m v) ∧
        Δ[1] ◁ intervalVertex 0 ≫ F = fst _ _ ≫ Q.path v ∧
        (π v = SSet.const (m v) → Q.path v = SSet.const (m v) → F = SSet.const (m v)) := fun v ↦ by
    by_cases hv : π v = SSet.const (m v) ∧ Q.path v = SSet.const (m v)
    · refine ⟨SSet.const (m v), ?_, SSet.comp_const _ _, ?_, fun _ _ ↦ rfl⟩
      · rw [SSet.comp_const, hv.1]
      · rw [SSet.comp_const, hv.2, SSet.comp_const]
    · obtain ⟨F, f₀, f₁, f⟩ := exists_vertexFiller (π v) (Q.path v) (hπ v) (Q.path_end v)
      exact ⟨F, f₀, f₁, f, fun a b ↦ absurd ⟨a, b⟩ hv⟩
  choose F f₀ f₁ f fc using hF
  let r : Δ[1] ⟶ Δ[1] ⊗ Δ[1] := lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
  have hr : ∀ i, intervalVertex i ≫ r = intervalVertex 1 ≫ pathSpace.incl Δ[1] i := fun i ↦ by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp [r, pathSpace.incl, intervalVertex, SSet.comp_const]
  let Q' : VertexPaths (N := op ⦋N⦌) (a := op ⦋0⦌) z' :=
    { mark := Q.mark
      path := fun v ↦ r ≫ F v
      path_start := fun v ↦ by
        refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F v) (hr 0)).trans
          ((Category.assoc _ _ _).trans (congrArg (intervalVertex 1 ≫ ·) (f₀ v))))).trans ?_
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) h₁).trans (SSet.const_comp _ _))
      path_end := fun v ↦ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F v) (hr 1)).trans
        ((Category.assoc _ _ _).trans (congrArg (intervalVertex 1 ≫ ·) (f₁ v))))).trans
          (SSet.comp_const _ _) }
  let P : VertexPathFamily (N := op ⦋N⦌) (a := op ⦋0⦌) γ := ⟨Q.mark, F, f₀, f₁⟩
  refine ⟨Q', P, rfl, rfl, const_comp_pinFamily P _ Q h₀ rfl f,
    const_comp_pinFamily P _ Q' h₁ rfl fun v ↦ ?_, fun v a b ↦
      ⟨fc v a b, (congrArg (r ≫ ·) (fc v a b)).trans (SSet.comp_const _ _)⟩⟩
  refine Eq.trans (congrArg (· ≫ F v) (?_ : _ = fst _ _ ≫ r)) (Category.assoc _ _ _)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [r, intervalVertex, SSet.comp_const]

end HigherCat.Bridge
