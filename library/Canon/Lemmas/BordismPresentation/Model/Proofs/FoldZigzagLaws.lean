/-
The four zigzags of the data of the circle.
-/
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Model.Fold.Reverse
import Canon.Lemmas.BordismPresentation.Model.Proofs.FoldZigzag

/-!
# The zigzags of folds

Time reversal exchanges folds and cofolds, and reverses a right zigzag into a left one.  So the
right zigzag of a fold and a cofold is trivial as well, and the four Biadjoint equations between
the units and counits of the pants and of the disc hold.

## Main results

* `BordismPresentation.Model.rightZigzag_eq_of_isFold`: the right zigzag.
* `BordismPresentation.Model.BuildInput.IsCircleInput.leftZigzag_eta_epsilon` and its three
  companions: the equations for the data of the circle.
-/

open scoped ContDiff
open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Model

/-- The right zigzag of a fold and a cofold is the identity, up to the unitors. -/
theorem rightZigzag_eq_of_isFold {X Y : CobBicat 1} {f : X ⟶ Y} {g : Y ⟶ X}
    (r : f.carrier ≃ₜ g.carrier)
    (hin : ∀ x, r (f.inCollar (halfLineMk 0, x)) = g.outCollar (halfLineMk 0, x))
    (hout : ∀ y, r (f.outCollar (halfLineMk 0, y)) = g.inCollar (halfLineMk 0, y))
    {η : 𝟙 X ⟶ f ≫ g} {μ : g ≫ f ⟶ 𝟙 Y}
    (hη : ∃ W q, Class.mk (M := X.as) (N := X.as) W = η ∧
      Fold.IsFoldMap (M := X.as) (N := Y.as) (S := f) (S' := g) r W q)
    (hε : ∃ W q, Class.mk (M := Y.as) (N := Y.as) W = μ ∧
      Fold.IsCofoldMap (M := X.as) (N := Y.as) (S := f) (S' := g) r W q) :
    rightZigzag η μ = (ρ_ g).hom ≫ (λ_ g).inv := by
  obtain ⟨W, q, rfl, hq⟩ := hη
  obtain ⟨W', q', rfl, hq'⟩ := hε
  have h := leftZigzag_eq_of_isFold (f := g) (g := f) r.symm r.symm.surjective
    (η := cellReverse (Class.mk W')) (μ := cellReverse (Class.mk W))
    ⟨_, _, rfl, hq'.timeReverse r hin hout⟩ ⟨_, _, rfl, hq.timeReverse r hin hout⟩
  have h' := ((cellReversal 1).rev_leftZigzag (cellReverse (Class.mk W'))
    (cellReverse (Class.mk W))).symm.trans
      ((congrArg (cellReversal 1).rev h).trans ((cellReversal 1).rev_comp _ _))
  have e₁ : (cellReversal 1).rev (ρ_ g).inv = (ρ_ g).hom :=
    cellReverse_inv (e := ρ_ g) (cellReverse_mapCyl _)
  have e₂ : (cellReversal 1).rev (λ_ g).hom = (λ_ g).inv := (cellReversal 1).rev_leftUnitor g
  rw [show Class.mk (M := X.as) (N := X.as) W = cellReverse (cellReverse (Class.mk W)) from
      (cellReverse_cellReverse _).symm,
    show Class.mk (M := Y.as) (N := Y.as) W' = cellReverse (cellReverse (Class.mk W')) from
      (cellReverse_cellReverse _).symm]
  refine h'.trans ?_
  rw [e₁, e₂]
  rfl

namespace BuildInput.IsCircleInput

variable {I : BuildInput} (hI : IsCircleInput I)
include hI

/-- The left zigzag of the unit and the counit of the pants. -/
theorem leftZigzag_eta_epsilon : leftZigzag I.eta I.epsilon = (λ_ _).hom ≫ (ρ_ _).inv :=
  leftZigzag_eq_of_isFold (f := I.mul) _ Function.surjective_id hI.eta hI.epsilon

/-- The right zigzag of the unit and the counit of the pants. -/
theorem rightZigzag_eta_epsilon : rightZigzag I.eta I.epsilon = (ρ_ _).hom ≫ (λ_ _).inv :=
  rightZigzag_eq_of_isFold (f := I.mul) (g := BordismB.reverse I.mul)
    (@Homeomorph.refl _ I.mul.topologicalSpace) (fun _ => rfl) (fun _ => rfl) hI.eta hI.epsilon

/-- The left zigzag of the unit and the counit of the disc. -/
theorem leftZigzag_nu_mu : leftZigzag I.nu I.mu = (λ_ _).hom ≫ (ρ_ _).inv :=
  leftZigzag_eq_of_isFold (f := I.unit) _ Function.surjective_id hI.nu hI.mu

/-- The right zigzag of the unit and the counit of the disc. -/
theorem rightZigzag_nu_mu : rightZigzag I.nu I.mu = (ρ_ _).hom ≫ (λ_ _).inv :=
  rightZigzag_eq_of_isFold (f := I.unit) (g := BordismB.reverse I.unit)
    (@Homeomorph.refl _ I.unit.topologicalSpace) (fun _ => rfl) (fun _ => rfl) hI.nu hI.mu

end BuildInput.IsCircleInput

end BordismPresentation.Model
