/-
The value over the boundary of an oriented theory.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.BoundaryValue

/-!
# The value over the boundary of an oriented theory

Let `D` have three directions. If an oriented theory of dimension two in the truncation of `D`
has the value `d` at the point of positive sign, read in two directions, then its value over the
boundary is `d`.

* `FusionFieldTheory.π₀_mk_boundaryValue`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismLow (Opens.fieldBord objectIndex)
open CobordismGeneral.Slices
open FusionFieldTheory.Extension (Signs boundaryValue signPoint)

noncomputable section

namespace FusionFieldTheory

/-- The value over the boundary of an oriented theory is `d` when the value of the theory at the
point of positive sign is `d`, read in two directions. -/
theorem π₀_mk_boundaryValue {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    {d : (D.obj (1 : ℕ)).Obj}
    (hW : SSet.π₀.mk ((coherentNat.evalAt
        (G := Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))
        (objectIndex 2) signPoint).app (op ⦋0⦌) W) =
      SSet.π₀.mk (((D.obj (1 : ℕ)).map
        (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op).app (op ⦋0⦌) d)) :
    SSet.π₀.mk ((boundaryValue D).app (op ⦋0⦌) W) = SSet.π₀.mk (X := (D.obj (1 : ℕ)).core) d := by
  let c := (Functor.uncurry.obj D).map ((appendLastAdjunction 2).counit.app (objectIndex 3))
  rw [Extension.boundaryValue, Extension.frameAt_framesPoint]
  refine ((SSet.mapπ₀_mk c _).symm.trans ((congrArg (SSet.mapπ₀ c) hW).trans
    (SSet.mapπ₀_mk c _))).trans (congrArg SSet.π₀.mk ?_)
  have key : ∀ u : op (zeroIndex 3) ⟶ op (zeroIndex 3),
      ((D.obj (1 : ℕ)).map u).app (op ⦋0⦌) d = d := fun u => by
    obtain rfl : u = 𝟙 (op (zeroIndex 3)) :=
      Quiver.Hom.unop_inj (funext fun i => Subsingleton.elim _ _)
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((D.obj (1 : ℕ)).map_id (op (zeroIndex 3))) (op ⦋0⦌)) d
  change ((((D.map (𝟙 _)).app _) ≫ (D.obj _).map _).app (op ⦋0⦌)) _ = _
  rw [D.map_id]
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app ((D.obj (1 : ℕ)).map_comp _ _).symm (op ⦋0⦌)) d).trans (key _)

end FusionFieldTheory
