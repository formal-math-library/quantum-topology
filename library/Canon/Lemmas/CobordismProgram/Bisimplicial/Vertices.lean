/-
Degree zero of a bisimplicial set, in its diagonal.
-/
import Canon.Lemmas.CobordismProgram.Bisimplicial.DiagonalMono

/-!
# Degree zero maps to the diagonal

## Main definitions

* `CobordismProgram.Bisimplicial.vertexToDiag`: degree zero maps to the diagonal by degeneracies.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace CobordismProgram.Bisimplicial

variable {E B : SimplexCategoryᵒᵖ ⥤ SSet.{u}}

/-- The map from degree zero into a degree. -/
abbrev fromZero (a : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ a :=
  (SimplexCategory.isTerminalZero.from a.unop).op

/-- Degree zero maps to the diagonal by degeneracies. -/
def vertexToDiag (Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : Z.obj (op ⦋0⦌) ⟶ diag.obj Z where
  app l := ↾fun z ↦ (Z.map (fromZero l)).app l z
  naturality l l' f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    have e : fromZero l ≫ f = fromZero l' :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    rw [show fromZero l' = fromZero l ≫ f from e.symm]
    exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp (fromZero l) f) l') _).trans
      (congrArg ((Z.map f).app l') (NatTrans.naturality_apply (Z.map (fromZero l)) f z))).trans
        (NatTrans.naturality_apply (Z.map f) f ((Z.map (fromZero l)).app l z))

/-- Degeneracies into the diagonal are natural. -/
theorem vertexToDiag_naturality (p : E ⟶ B) :
    vertexToDiag E ≫ diag.map p = p.app (op ⦋0⦌) ≫ vertexToDiag B := by
  ext l z
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality (fromZero l)) l) z

end CobordismProgram.Bisimplicial
