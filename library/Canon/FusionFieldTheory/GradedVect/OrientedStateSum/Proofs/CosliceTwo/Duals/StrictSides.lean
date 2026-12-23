import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Lines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.EdgeOfSides

/-!
# The vertical line as edges of two sides

A cell with one step in the second direction, in the total space along the vertical line, is the
edge of its degenerate start and itself.

## Main results

* `FusionFieldTheory.CosliceTwo.comp_strictLine_edge`: **the edge of a vertical cell.**
-/

open CategoryTheory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (pairIndex pairHom toLevels edgeOfSides total)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (r : ℕ) {K : SSet.{0}}
  (x : K ⟶ (C.obj (r : SegalGamma)).obj
    (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌)))

/-- The vertical side of a vertical cell. -/
abbrev verticalSide : K ⟶ (C.obj (r : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋1⦌)) :=
  x ≫ (C.obj (r : SegalGamma)).map (verSlice.app ⦋1⦌).op

/-- The degenerate horizontal side of a vertical cell. -/
abbrev verticalStart : K ⟶ (C.obj (r : SegalGamma)).obj (op (pairIndex ⦋1⦌ ⦋0⦌)) :=
  verticalSide r x ≫ (C.obj (r : SegalGamma)).map
    (pairHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op

/-- The two sides of a vertical cell meet. -/
theorem verticalStart_meet :
    verticalStart r x ≫ (C.obj (r : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op =
      verticalSide r x ≫ (C.obj (r : SegalGamma)).map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op :=
  (Category.assoc _ _ _).trans (congrArg (verticalSide r x ≫ ·)
    (((C.obj (r : SegalGamma)).map_comp _ _).symm.trans
      (congrArg (C.obj (r : SegalGamma)).map ((op_comp).symm.trans ((congrArg Quiver.Hom.op
        (((Codiagonal.pairHom_comp _ _ _ _).trans (congrArg₂ pairHom
          (SimplexCategory.isTerminalZero.hom_ext _ _) (Category.id_comp _))))))))))

/-- **A vertical cell in the total space is the edge of its degenerate start and itself.** -/
theorem comp_strictLine_edge :
    x ≫ (strictLine C r).app (op ⦋1⦌) =
      edgeOfSides r (verticalStart r x) (verticalSide r x) (verticalStart_meet r x) := by
  have key : ∀ {a b : SimplexCategory} (g : b ⟶ ⦋1⦌) (f : a ⟶ ⦋1⦌) (h : Codiagonal.IsBelow f g)
      (f' : a ⟶ ⦋0⦌),
      (x ≫ (strictLine C r).app (op ⦋1⦌)) ≫ Codiagonal.restrict C r f g h =
        (verticalSide r x ≫ (C.obj (r : SegalGamma)).map (pairHom f' g).op) ≫
          (toLevels C r).app (op (pairIndex a b)) := fun {a b} g f h f' ↦ by
    refine (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (Codiagonal.verticalTotal_restrict f g h)))))).trans ?_)
    rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.isTerminalZero.from a) f']
    simp only [Category.assoc]
    exact congrArg (fun t ↦ x ≫ (C.obj (r : SegalGamma)).map (verSlice.app ⦋1⦌).op ≫ t)
      ((toLevels C r).naturality (pairHom f' g).op).symm
  refine Codiagonal.eq_edgeOfSides r _ _ _ (key _ _ _ _) ((key _ _ _ (𝟙 ⦋0⦌)).trans ?_)
  rw [Codiagonal.pairHom_id, op_id, CategoryTheory.Functor.map_id, Category.comp_id]

end FusionFieldTheory.CosliceTwo
