/-
The long side of the first cut cell of a step as the closed cell of the step.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.StepMorphism
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutCell

/-!
# The long side of a step

The first cut cell of a step has as long side the face at the two outer values, between empty
slices.  That is the closed cell of dimension two on the long face of the step, so the morphism of
the step in the chain is, up to the isomorphisms of its ends
(`FusionFieldTheory.Handles.exists_iso_map_homOfEdge`), the long side of the cut morphism.

## Main results

* `FusionFieldTheory.Handles.heq_longSide`: **the long side is the closed cell of the step.**
* `FusionFieldTheory.Handles.comp_eqToHom_app_of_heq`: the image of a point in an equal space.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace Tower

/-- The image of a point under a map followed by an equality of spaces is the point heterogeneously
equal to its image. -/
theorem comp_eqToHom_app_of_heq {U V V' : NUpleSimplicialSpace.{0} 1} (f : U ⟶ V) (p : V = V')
    {K : Fin 1 → SimplexCategory} {x : (U.obj (op K)) _⦋0⦌} {x' : (V'.obj (op K)) _⦋0⦌}
    (h : HEq ((f.app (op K)).app (op ⦋0⦌) x) x') :
    ((f ≫ eqToHom p).app (op K)).app (op ⦋0⦌) x = x' := by
  subst p
  cases h
  rfl

variable {F F' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (α : F ⟶ F')
  {s : ((F.obj (1 : ℕ)).obj (op stepIndex)) _⦋0⦌}
  (ht : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋2⦌, bandIndex))
    (((F.obj (1 : ℕ)).map (triangleFace (SimplexCategory.δ 2)).op).app (op ⦋0⦌) s))

/-- The long face of a step is its part between the two outer values. -/
theorem partFace_eq_stepFace :
    partFace (SimplexCategory.δ 1 ≫ SimplexCategory.δ 2) = stepFace := by
  funext i
  fin_cases i
  · rfl
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    fin_cases a <;> rfl
  · rfl

/-- The long side of the first triangle of a step is the image of the closed cell on its long
face. -/
theorem δ_one_triangleCell
    (h₁ : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋1⦌, bandIndex))
      (((F.obj (1 : ℕ)).map stepFace.op).app (op ⦋0⦌) s)) :
    (((closedCells 1 (n := 2) F').curry.δ 1).app (op bandIndex)).app (op ⦋0⦌)
        (triangleCell α ht) =
      closedCells.ofCell 1 (n := 2) F' ((consFunctor 1).obj (⦋1⦌, bandIndex))
        (((α.app (1 : ℕ)).app (op (loopIndex 2 bandIndex))).app (op ⦋0⦌)
          (((F.obj (1 : ℕ)).map stepFace.op).app (op ⦋0⦌) s)) (h₁.app α) := by
  have hp : ((F.obj (1 : ℕ)).map stepFace.op).app (op ⦋0⦌) s =
      ((F.obj (1 : ℕ)).map (partFace (SimplexCategory.δ 1 ≫ SimplexCategory.δ 2)).op).app
        (op ⦋0⦌) s :=
    congrArg (fun φ => ((F.obj (1 : ℕ)).map (Quiver.Hom.op φ)).app (op ⦋0⦌) s)
      partFace_eq_stepFace.symm
  refine (δ_triangleCell α ht 1 rfl (hp ▸ h₁)).trans ?_
  refine (congrArg _ (closedCells.ofCell_congr 1 (n := 2) F _ _ h₁ hp.symm)).trans ?_
  exact closedCellsMap_app_ofCell 1 (n := 2) α _ _ h₁

/-- The closed cells given by cells of the source are the units of the arrows. -/
theorem ofZero_heq_relUnit {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) :
    HEq (closedCells.ofZero 1 (n := n) A) (relUnit (A.map (SegalGamma.unitHom (1 : ℕ)))) :=
  HEq.rfl

/-- A point equal to the closed cell of dimension one on a cell, with constant paths between
empty legs, is the closed cell of dimension two on the cell. -/
theorem heq_ofCell_two_of_eq {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {K : Fin 1 → SimplexCategory} (q : ((A.obj (1 : ℕ)).obj (op (loopIndex 2 K))) _⦋0⦌)
    (h₂ : closedCells.HasUnitFaces 2 (n := 1) A K q)
    (h₁ : closedCells.HasUnitFaces 1 (n := 2) A ((consFunctor 1).obj (⦋1⦌, K)) q)
    {W : NUpleSimplicialSpace.{0} 2} (hW : W = relHom (A.map (SegalGamma.unitHom (1 : ℕ))))
    {o : (A.obj (0 : ℕ)).curry _⦋1⦌ ⟶ W}
    (ho : HEq o (relUnit (A.map (SegalGamma.unitHom (1 : ℕ)))))
    {x : ((W.curry _⦋1⦌).obj (op K)) _⦋0⦌}
    (hx : HEq x (closedCells.ofCell 1 (n := 2) A ((consFunctor 1).obj (⦋1⦌, K)) q h₁))
    (y : (((((A.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌) ⊗
      (((A.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌)).obj (op K)) _⦋0⦌)
    (hy : (W.ends.app (op K)).app (op ⦋0⦌) x =
      (((curryMap o).app (op ⦋0⦌) ⊗ₘ (curryMap o).app (op ⦋0⦌)).app (op K)).app (op ⦋0⦌) y) :
    HEq (closedCells.ofCell 2 (n := 1) A K q h₂)
      (hoPullback.vertex (f := W.ends.app (op K))
        (g := ((curryMap o).app (op ⦋0⦌) ⊗ₘ (curryMap o).app (op ⦋0⦌)).app (op K)) x y hy) := by
  subst hW
  cases ho
  cases hx
  exact heq_ofCell_two K q h₂ h₁ y hy

/-- **The long side is the closed cell of the step.** Between empty legs the long side of the
first triangle of a step with constant paths is the closed cell of dimension two on the image of
the long face. -/
theorem heq_longSide
    (h₂ : closedCells.HasUnitFaces 2 (n := 1) F bandIndex
      (((F.obj (1 : ℕ)).map stepFace.op).app (op ⦋0⦌) s))
    (h₁ : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋1⦌, bandIndex))
      (((F.obj (1 : ℕ)).map stepFace.op).app (op ⦋0⦌) s))
    (y : ((((onesCells 1 (n := 2) (F'.obj (0 : ℕ))).curry _⦋0⦌) ⊗
      ((onesCells 1 (n := 2) (F'.obj (0 : ℕ))).curry _⦋0⦌)).obj (op bandIndex)) _⦋0⦌)
    (hy : ((closedCells 1 (n := 2) F').ends.app (op bandIndex)).app (op ⦋0⦌)
        ((((closedCells 1 (n := 2) F').curry.δ 1).app (op bandIndex)).app (op ⦋0⦌)
          (triangleCell α ht)) =
      (((curryMap (closedCells.ofZero 1 (n := 2) F')).app (op ⦋0⦌) ⊗ₘ
        (curryMap (closedCells.ofZero 1 (n := 2) F')).app (op ⦋0⦌)).app (op bandIndex)).app
          (op ⦋0⦌) y) :
    HEq (((closedCellsMap 2 α).app (op bandIndex)).app (op ⦋0⦌)
        (closedCells.ofCell 2 (n := 1) F bandIndex _ h₂))
      (hoPullback.vertex (f := (closedCells 1 (n := 2) F').ends.app (op bandIndex))
        (g := ((curryMap (closedCells.ofZero 1 (n := 2) F')).app (op ⦋0⦌) ⊗ₘ
          (curryMap (closedCells.ofZero 1 (n := 2) F')).app (op ⦋0⦌)).app (op bandIndex))
        ((((closedCells 1 (n := 2) F').curry.δ 1).app (op bandIndex)).app (op ⦋0⦌)
          (triangleCell α ht)) y hy) := by
  have hd := δ_one_triangleCell α ht h₁
  have h₂' := h₂.app α
  have h₁' := h₁.app α
  exact (heq_of_eq (closedCellsMap_app_ofCell 2 (n := 1) α bandIndex _ h₂)).trans
    (heq_ofCell_two_of_eq _ h₂' h₁' (W := closedCells 1 (n := 2) F') (relLooping_one _)
      (o := closedCells.ofZero 1 (n := 2) F') (ofZero_heq_relUnit F') (heq_of_eq hd) y hy)

end FusionFieldTheory.Handles
