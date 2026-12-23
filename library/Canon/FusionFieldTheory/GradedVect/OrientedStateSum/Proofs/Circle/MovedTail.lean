/-
Shifted cells moved along a homotopy of their rows.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.HeadedLift

/-!
# Moved outer faces

Shifted cells with first column at the unit whose outer faces are the rows of a diagram of curves
move along any homotopy of these rows, keeping the first column: the cells over the cylinder have
as outer faces the rows of the cylinder.  So both ends and the cylinder are strict boundaries, and
rows which forget colours up to homotopy may be taken to forget them.

## Main results

* `FusionFieldTheory.CircleValue.exists_movedRows`: **moved rows.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  CobordismLow
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex joinRight)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Moved rows.** Shifted cells with outer faces the rows `φ` move to ones with outer
faces any rows `φ'` in the component of `φ`, through cells over the cylinder with outer faces the
rows of a homotopy. -/
theorem exists_movedRows (hC : IsTarget C)
    (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌) {X : Local.Diagram 1}
    (W : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C)
    (hW : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    {φ φ' : forgetLast ⋙ X ⟶ model C}
    (ht : W ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ)
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom φ) = SSet.π₀.mk (Canon.mapSpace.ofHom φ')) :
    ∃ (W' : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C)
      (Φ : forgetLast ⋙ (X ⋙ tensorRight (Δ[1] : SSet.{0})) ⟶ model C)
      (H : joinIndex ⋙ (X ⋙ tensorRight (Δ[1] : SSet.{0})) ⟶ onLevels shiftLevels ⋙ model C),
      W' ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        W' ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ' ∧
        H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        H ≫ tailRestrict (model C) = Functor.whiskerRight joinRight _ ≫ Φ ∧
        (∀ d, SSet.ι₀ ≫ H.app d = W.app d) ∧ ∀ d, SSet.ι₁ ≫ H.app d = W'.app d := by
  have hM : Canon.IsInjectivelyFibrant (model C) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hC.kan x
  obtain ⟨Φ, h₀, h₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq hM h
  let j₀ : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}) := { app _ := SSet.ι₀ }
  let j₁ : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}) := { app _ := SSet.ι₁ }
  let K : (joinIndex ⋙ X) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C :=
    Functor.whiskerRight joinRight (X ⋙ tensorRight (Δ[1] : SSet.{0})) ≫ Φ
  have hends : ∀ (j : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0})) {ψ : forgetLast ⋙ X ⟶ model C},
      (∀ d, j.app (forgetLast.obj d) ≫ Φ.app d = ψ.app d) →
      ∀ d, j.app (joinIndex.obj d) ≫ K.app d =
        (Functor.whiskerRight joinRight X ≫ ψ).app d := fun j ψ e d ↦
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ.app d) (j.naturality _).symm).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (e d))))
  have hK : ∀ d, SSet.ι₀ ≫ K.app d = (W ≫ tailRestrict (model C)).app d := fun d ↦
    (hends j₀ h₀ d).trans (NatTrans.congr_app ht d).symm
  obtain ⟨W', H, hh, ht', hH₀, hH₁, hHh, hHt⟩ := exists_movedTail hC p W hW K hK
  refine ⟨W', Φ, H, hh, ?_, hHh, hHt, hH₀, hH₁⟩
  ext1
  funext d
  exact (ht' d).trans (hends j₁ h₁ d)

end FusionFieldTheory.CircleValue
