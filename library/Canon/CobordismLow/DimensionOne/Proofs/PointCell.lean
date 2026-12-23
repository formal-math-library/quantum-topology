import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Canon.HigherCat.MonoidalFun

/-!
# The walking cell of the zero multi-index

The walking cell of the multi-index `0` is a point at every index, so the projection of a product
with it is an isomorphism.

## Main results

* `CobordismLow.DimensionOne.isIso_fst_zeroCell`: the projection is an isomorphism.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite HigherCat

namespace CobordismLow.DimensionOne

/-- The projection of the product with the cell of the multi-index `0` is an isomorphism. -/
theorem isIso_fst_zeroCell (F : Diagram) :
    IsIso (fst F (CategoryTheory.Prod.snd SegalGamma (Fin 1 → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} 1).obj (zeroIndex 1))) := by
  let p := fst F (CategoryTheory.Prod.snd SegalGamma (Fin 1 → SimplexCategory)ᵒᵖ ⋙
    (NUpleSimplicialSpace.cell.{0} 1).obj (zeroIndex 1))
  have : ∀ d q, IsIso ((p.app d).app q) := fun d q => by
    rw [isIso_iff_bijective]
    refine ⟨fun x y h => Prod.ext h ?_, fun x =>
      ⟨(x, ULift.up (Quot.mk _ (toZero d.2.unop))), rfl⟩⟩
    obtain ⟨_, ⟨⟨f⟩⟩⟩ := x
    obtain ⟨_, ⟨⟨g⟩⟩⟩ := y
    exact congrArg (fun e => ULift.up (Quot.mk _ e)) (funext fun _ => Subsingleton.elim _ _)
  have : ∀ d, IsIso (p.app d) := fun d => NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app p

end CobordismLow.DimensionOne
