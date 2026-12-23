/-
Time reversal as a reversal of the 2-cells of the bordism bicategory.
-/
import Canon.Bordism.BordismBicat
import Canon.Lemmas.BordismPresentation.Model.RigidityReversal
import Canon.Lemmas.BordismPresentation.Model.TimeReverseLaws

/-!
# The reversal of the 2-cells of the bordism bicategory

Time reversal sends a 2-cell `f ⟶ g` of the bordism bicategory to a 2-cell `g ⟶ f`.  It turns the
vertical composition around, commutes with whiskering and with the disjoint union, and inverts
every 2-isomorphism made of mapping cylinders, so every structure cell.

## Main definitions

* `BordismPresentation.Model.cellReverse η`: the reversed 2-cell.
* `BordismPresentation.Model.cellReversal m`: the reversal of the 2-cells of `BordismBicat m`.

## Main results

* `BordismPresentation.Model.cellReverse_mapCyl`, `cellReverse_eqToIso`, `cellReverse_trans`:
  the isomorphisms which reversal inverts contain mapping cylinders and are closed under
  composition.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
open BordismB BordismB.TwoBordism Oriented.CobBicat

noncomputable section

namespace BordismPresentation.Model

open Oriented (CobBicat)

variable {m : ℕ} {X Y Z W : CobBicat m}

/-- The time reversal of a 2-cell of the bordism bicategory. -/
def cellReverse {f g : X ⟶ Y} (η : f ⟶ g) : g ⟶ f :=
  classTimeReverse (M := X.as) (N := Y.as) η

/-- Reversing a 2-cell twice gives it back. -/
theorem cellReverse_cellReverse {f g : X ⟶ Y} (η : f ⟶ g) : cellReverse (cellReverse η) = η :=
  classTimeReverse_classTimeReverse (M := X.as) (N := Y.as) η

/-- Reversal fixes identity 2-cells. -/
theorem cellReverse_id (f : X ⟶ Y) : cellReverse (𝟙 f) = 𝟙 f :=
  classTimeReverse_id (M := X.as) (N := Y.as) f

/-- Reversal turns a vertical composite around. -/
theorem cellReverse_comp {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) :
    cellReverse (η ≫ θ) = cellReverse θ ≫ cellReverse η :=
  classTimeReverse_vcomp (M := X.as) (N := Y.as) η θ

/-- Reversal commutes with whiskering on the left. -/
theorem cellReverse_whiskerLeft (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) :
    cellReverse (f ◁ η) = f ◁ cellReverse η :=
  (classTimeReverse_hglue (Class.id (M := X.as) (N := Y.as) f) η).trans
    (congrArg (fun c => Class.hglue c (classTimeReverse η))
      (classTimeReverse_id (M := X.as) (N := Y.as) f))

/-- Reversal commutes with whiskering on the right. -/
theorem cellReverse_whiskerRight {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) :
    cellReverse (η ▷ h) = cellReverse η ▷ h :=
  (classTimeReverse_hglue η (Class.id (M := Y.as) (N := Z.as) h)).trans
    (congrArg (Class.hglue (classTimeReverse η))
      (classTimeReverse_id (M := Y.as) (N := Z.as) h))

/-- Reversal inverts the 2-isomorphism of an isomorphism of bordisms. -/
theorem cellReverse_mapCyl {f g : X ⟶ Y} (p : CollarDiffeo (M := X.as) (N := Y.as) f g) :
    cellReverse (mapCyl p).hom = (mapCyl p).inv :=
  classTimeReverse_ofDiffeo (M := X.as) (N := Y.as) p

/-- If reversal inverts an isomorphism, it inverts the inverse isomorphism. -/
theorem cellReverse_inv {f g : X ⟶ Y} {e : f ≅ g} (h : cellReverse e.hom = e.inv) :
    cellReverse e.inv = e.hom := by
  rw [← h, cellReverse_cellReverse]

/-- Reversal inverts the isomorphism of an equation. -/
theorem cellReverse_eqToIso {f g : X ⟶ Y} (h : f = g) :
    cellReverse (eqToIso h).hom = (eqToIso h).inv := by
  subst h
  exact cellReverse_id f

/-- If reversal inverts two isomorphisms, it inverts their composite. -/
theorem cellReverse_trans {f g h : X ⟶ Y} {e : f ≅ g} {e' : g ≅ h}
    (he : cellReverse e.hom = e.inv) (he' : cellReverse e'.hom = e'.inv) :
    cellReverse (e ≪≫ e').hom = (e ≪≫ e').inv :=
  (cellReverse_comp e.hom e'.hom).trans
    ((congrArg (fun t => t ≫ cellReverse e.hom) he').trans (congrArg (fun t => e'.inv ≫ t) he))

/-- Reversal inverts the cancellation of two inverse companions. -/
theorem cellReverse_cancelIso {φ : Tight X Y} {ψ : Tight Y X}
    (h : φ.trans ψ = Tight.refl X) :
    cellReverse ((companions m).cancelIso (φ := φ) (ψ := ψ) h).hom =
      ((companions m).cancelIso (φ := φ) (ψ := ψ) h).inv :=
  cellReverse_trans (cellReverse_mapCyl _)
    (cellReverse_trans (cellReverse_eqToIso _) (cellReverse_id _))

/-- **The reversal of the 2-cells of the bordism bicategory.** -/
def cellReversal (m : ℕ) : CellReversal (BordismBicat m) where
  rev η := cellReverse η
  rev_id f := cellReverse_id f
  rev_comp x y := cellReverse_comp x y
  rev_whiskerLeft f _ _ x := cellReverse_whiskerLeft f x
  rev_whiskerRight x h := cellReverse_whiskerRight x h
  rev_associator _ _ _ := cellReverse_mapCyl _
  rev_associator_inv f g h := cellReverse_inv (e := α_ f g h) (cellReverse_mapCyl _)
  rev_leftUnitor _ := cellReverse_mapCyl _
  rev_rightUnitor_inv f := cellReverse_inv (e := ρ_ f) (cellReverse_mapCyl _)
  rev_tensorMap₂ x y := classTimeReverse_sum x y
  rev_tensorComp f f' g g' := cellReverse_inv
    (e := (CobBicat.tensor m).mapComp (f ×ₘ g) (f' ×ₘ g')) (cellReverse_mapCyl _)
  rev_tensorIdIso X Y := classTimeReverse_ofDiffeo
    (Classical.choose (⟨_, isSumCylinder_cylinderSumIso X Y⟩ : ∃ p, IsSumCylinder X Y p))
  rev_assocCounit X Y Z := cellReverse_cancelIso
    (φ := (Tight.sumAssoc X Y Z).symm) (ψ := Tight.sumAssoc X Y Z)
    ((monoidalCompanions m).assoc.inv_hom_app ((X, Y), Z))

end BordismPresentation.Model
