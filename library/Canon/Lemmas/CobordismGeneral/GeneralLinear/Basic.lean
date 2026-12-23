import Canon.HigherCat.DerivedShape
import Canon.Lemmas.CobordismGeneral.Semilinear

/-!
# Constant chains in a homotopy colimit

The values of a diagram map to its homotopy colimit by the constant chains, naturally in the
diagram and compatibly with an action on it.

## Main definitions

* `CobordismGeneral.ofObj F j`: the constant chains in the homotopy colimit.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

namespace CobordismGeneral

variable {J : Type u} [SmallCategory J]

/-- The map from a value of a diagram to its homotopy colimit by the constant chains. -/
def ofObj (F : J ⥤ SSet.{u}) (j : J) : F.obj j ⟶ (homotopyColimit J).obj F where
  app k := ↾fun x => (Functor.const _).obj (⟨j, x⟩ : (F.flip.obj k).Elements)
  naturality k k' θ := by
    ext x
    rfl

/-- The constant chains are natural in the diagram. -/
theorem ofObj_naturality {F F' : J ⥤ SSet.{u}} (ψ : F ⟶ F') (j : J) :
    ψ.app j ≫ ofObj F' j = ofObj F j ≫ (homotopyColimit J).map ψ := by
  ext k x
  rfl

/-- The constant chains commute with the action on a diagram of simplicial sets with an
action. -/
theorem ofObj_smulApp {G : SSet.{u}} [MonObj G] (F : J ⥤ Mod SSet.{u} G) (j : J)
    {k : SimplexCategoryᵒᵖ} (g : G.obj k) (x : (F.obj j).X.obj k) :
    (ofObj (F ⋙ Mod.forget G) j).app k (smulApp G (F.obj j).X g x) =
      homotopyColimit.smulSimplex G F g ((ofObj (F ⋙ Mod.forget G) j).app k x) :=
  rfl

end CobordismGeneral
