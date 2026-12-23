import Canon.CobordismLow.Structured.Proofs.Local.DiagonalWeakEquivalence
import Canon.CobordismSingularities.Proofs.Assembly.Squares
import Canon.CobordismSingularities.Proofs.Assembly.Sums

/-!
# The square of the generators in a model

A family of generators is seen by a target as attached along its boundaries exactly when its
images in a model are, for maps to the model that the target sees as equivalences.

## Main results

* `CobordismSingularities.isCocartesianFor_iff_image`: cells compared in a model.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat CobordismLow.Local
open CobordismLow.Local.DiagonalCylinder (start finish isLocal_start)
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}

variable {J : Type} {S T : J → Diagram N} {l : ∀ j, S j ⟶ T j} {A B : Diagram N} {ι : B ⟶ A}

/-- **Cells compared in a model.**  Let equivalences compare `B` and `A` with a part `U` of a
model `D`.  Cells in `A` with boundaries in `B` are attached by a cocartesian square when their
images in the model are. -/
theorem isCocartesianFor_iff_image (hC : IsTarget C) {U D : Diagram N} {ι' : U ⟶ D} {g : B ⟶ U}
    {f : A ⟶ D} (hg : IsEquivFor C g) (hf : IsEquivFor C f) (wι : ι ≫ f = g ≫ ι')
    (t : ∀ j, S j ⟶ B) (b : ∀ j, T j ⟶ A) (w : ∀ j, t j ≫ ι = l j ≫ b j) :
    IsCocartesianFor C (sigmaDesc t) (sigmaMap l) ι (sigmaDesc b) ↔
      IsCocartesianFor C (sigmaDesc fun j ↦ t j ≫ g) (sigmaMap l) ι'
        (sigmaDesc fun j ↦ b j ≫ f) := by
  have hid : ∀ X : Diagram N, IsEquivFor C (𝟙 X) := fun X ↦
    .of_isLocal (isLocal_of_isIso _) hC
  refine isCocartesianFor_iff_of_isEquivFor (α := 𝟙 _) (β := g) (ν := 𝟙 _) (δ := f)
    (hid _) hg (hid _) hf ?_ (by simp) wι ?_
    (sigma_hom_ext fun j ↦ w j) (sigma_hom_ext fun j ↦ ?_)
  · rw [Category.id_comp]
    exact sigma_hom_ext fun j ↦ rfl
  · rw [Category.id_comp]
    exact sigma_hom_ext fun j ↦ rfl
  · change (t j ≫ g) ≫ ι' = l j ≫ b j ≫ f
    rw [Category.assoc, ← wι, ← Category.assoc (t j), w j, Category.assoc]

end CobordismSingularities
