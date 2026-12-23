import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.CellPushout
import Canon.Lemmas.DerivedGeometry.Cells.ExtensionFibration
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization

/-!
# Cobase changes of cell extensions are pushouts of dg algebras

Let `B → B'` be a map of semifree commutative dg algebras over a `ℚ`-algebra and `E` any cell
extension of `B`.  The strict square on `B`, `E`, `B'` and the cobase change of `E` is a pushout
square in the infinity-category of dg algebras.

* `DerivedGeometry.CellExtension.pushSquare`: the square.
* `DerivedGeometry.CellExtension.isPushoutSquare_pushSquare`: it is a pushout square.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory CoherentNerve SSet InfinityCat HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace DerivedGeometry.CellExtension

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B B' : (semifreeAlgebras k).Obj}
  (E : CellExtension B.1) (φ : B.1 ⟶ B'.1)

/-- The square of a cell extension and its cobase change commutes in semifree algebras. -/
theorem homOfMap_push_comm :
    homOfMap (X := B) (Y := E.semifreeTotal) E.incl ≫
        homOfMap (Y := (E.push φ).semifreeTotal) (E.pushHom φ) =
      homOfMap φ ≫ homOfMap (Y := (E.push φ).semifreeTotal) (E.push φ).incl := by
  rw [← homOfMap_comp, ← homOfMap_comp, E.incl_pushHom]

/-- The square of a cell extension and its cobase change. -/
noncomputable def pushSquare : Fin 2 × Fin 2 ⥤ (semifreeAlgebras k).Obj :=
  squareOf (E.homOfMap_push_comm φ)

/-- **The cobase change of a cell extension is a pushout square of dg algebras.** -/
theorem isPushoutSquare_pushSquare :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (strictSquare (E.pushSquare φ)))
      ((unitSquareTriangle 1 0).map (strictSquare (E.pushSquare φ))) := by
  have : ∀ R S : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom R S) := fun R S =>
    kanComplex_mapsUnderForms S.1 R.2
  refine isPushoutSquare_strictSquare (E.pushSquare φ) (fun T => ?_) (fun T => ?_)
  · rw [pushSquare, squareOf_first, squareOf_second, squareOf_third, squareOf_fourth]
    erw [eHomWhiskerRight_homOfMap, eHomWhiskerRight_homOfMap, eHomWhiskerRight_homOfMap,
      eHomWhiskerRight_homOfMap]
    exact isPullback_mapsPrecomp_of_isPushout (E.isPushout_pushHom φ) T.1
  · rw [pushSquare, squareOf_first]
    erw [eHomWhiskerRight_homOfMap]
    exact E.fibration_mapsPrecomp_incl
      (fun m hm a ha => (Submodule.eq_bot_iff _).1 (B.2.deg_eq_bot m hm) a ha) T.1

end DerivedGeometry.CellExtension
