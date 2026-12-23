/-
The data of a braided square-zero extension on marked and unmarked planes have projections.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesSelections
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.MarkedProjections
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedStable

/-!
# Projections in the marked algebra

Selections of marked and unmarked planes are selections of planes after forgetting the marks, and
the algebra of planes reads these as selections.  So the coherent data of a braided square-zero
extension on unions of marked and unmarked planes send the morphisms that keep one member to
projections.

* `hasMarkedProjections_markedPlanes`: data on the planes that read selections as selections give
  data with projections.
* `hasMarkedProjections_markedAlgebra`: the marked algebra has projections.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve MonoidalCategory MonoidalRightAction Canon

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface PrTensor

universe w

/-- The plane is the same after forgetting the marks of equal kinds. -/
theorem forgetMarksFunctor_map_eqToHom {b b' : Bool} (h : b = b') :
    forgetMarksFunctor.map (eqToHom (congrArg markedPiece.{w} h)) =
      𝟙 (Surface.plane.{w} false) := by
  subst h
  exact forgetMarksFunctor.map_id _

/-- Forgetting the marks keeps selections. -/
theorem markedForget_eq_inr_id {m n : ℕ} {c : Fin m → Bool} {d : Fin n → Bool}
    (f : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.{w + 1}.pieces markedPiece d)
    {i : Fin m} {j : Fin n} (h : c i = d j)
    (hi : f.1.1 i = Sum.inr ⟨j, eqToHom (congrArg markedPiece h)⟩) :
    (markedForget.map c d f).1 i = Sum.inr ⟨j, 𝟙 (Surface.plane.{w + 1} false)⟩ :=
  (congrArg (mapComponent (U' := Surface.forget.{w + 1} false)
      (hC' := Surface.continuous_comp.{w + 1} false)
      (hC := MarkedPointSurface.continuous_comp.{w + 1}) forgetMarksFunctor) hi).trans
    (congrArg (fun g => (Sum.inr ⟨j, g⟩ :
        PUnit.{w + 2} ⊕ Σ _ : Fin n, (Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false)))
      (forgetMarksFunctor_map_eqToHom h))

variable {k : Type w} [Field k] {A M : Pr.{w, w, w+1} k}

/-- Data on planes that read selections as selections give data on unions of marked and unmarked
planes that send the morphisms that keep one member to projections. -/
theorem hasMarkedProjections_markedPlanes {V : PlanesPseudo (SquareZero.pr A M)}
    (hV : (SquareZero.sides A M).IsStable markedForget V) (hS : V.HasSelections) :
    (markedPlanes hV).toMarkedPseudo.HasMarkedProjections :=
  (markedPlanes hV).toMarkedPseudo_hasMarkedProjections
    (Parts.hasSelections_toPieces hV hS markedForget_eq_inr_id)

variable [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M]
  [BraidedCategory (SquareZero A M)] [BalancedBraided (SquareZero A M)]
  {σ : DiscCocone k (SquareZero A M) (SquareZero A M) HalfPlane.orientation}
  {ψ : σ.oneDisc HalfPlane.whole ≅ 𝟭 (SquareZero A M)}
  (V : HalfPlane.ValComparison σ ψ)

/-- **The data of a braided square-zero extension on unions of marked and unmarked planes send the
morphisms that keep one member to projections.** -/
theorem hasMarkedProjections_markedAlgebra : (markedAlgebra V).HasMarkedProjections :=
  hasMarkedProjections_markedPlanes (isStable_planesPseudo V)
    (HalfPlane.ValComparison.hasSelections_planesPseudo (A := SquareZero.pr A M) V)

end FactorizationHomology.Bridge

end
