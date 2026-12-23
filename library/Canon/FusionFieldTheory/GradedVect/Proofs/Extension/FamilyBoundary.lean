/-
Families along parameters as maps into powers of their targets.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerReduction
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.HeadedLift
import Canon.FusionFieldTheory.Proofs.Extension.RowCells

/-!
# Families, read in powers

A map out of the product with the parameters gives along every map of parameters one into the
power of its target; for a constant family this is the map read by constants.

## Main definitions

* `FusionFieldTheory.Extension.familyHom`: a family along parameters, as a map into a power.

## Main results

* `FusionFieldTheory.Extension.familyHom_comp`, `familyHom_proj`: its rules.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open CobordismLow.DimensionOne (constPower)

noncomputable section

namespace FusionFieldTheory.Extension

section Family

variable {J : Type} [SmallCategory J] {X : J ⥤ SSet.{0}} {Y Y' : J ⥤ SSet.{0}} {S K K' : SSet.{0}}

/-- A family along parameters, as a map into the power by them. -/
def familyHom (Φ : X ⋙ tensorRight S ⟶ Y) (l : K ⟶ S) : X ⟶ Y ⋙ ihom K where
  app d := curry ((β_ K (X.obj d)).hom ≫ X.obj d ◁ l ≫ Φ.app d)
  naturality d d' a := by
    change X.map a ≫ curry _ = curry _ ≫ (ihom K).map (Y.map a)
    rw [← curry_natural_left, ← curry_natural_right, Category.assoc, Category.assoc,
      BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc]
    exact congrArg (fun t ↦ curry ((β_ K (X.obj d)).hom ≫ X.obj d ◁ l ≫ t)) (Φ.naturality a)

/-- A map of the target acts on the power. -/
theorem familyHom_comp (Φ : X ⋙ tensorRight S ⟶ Y) (ψ : Y ⟶ Y') (l : K ⟶ S) :
    familyHom (Φ ≫ ψ) l = familyHom Φ l ≫ Functor.whiskerRight ψ (ihom K) :=
  NatTrans.ext (funext fun d ↦ by
    simp [familyHom, ← curry_natural_right])

/-- A constant family is read by constants. -/
theorem familyHom_proj (f : X ⟶ Y) (l : K ⟶ S) :
    familyHom (Canon.mapSpace.proj X S ≫ f) l = f ≫ constPower Y K := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  change curry ((β_ K (X.obj d)).hom ≫ X.obj d ◁ l ≫ fst (X.obj d) S ≫ f.app d) =
    f.app d ≫ curry (snd K (Y.obj d))
  rw [← curry_natural_left, whiskerLeft_fst_assoc, braiding_hom_fst_assoc, whiskerLeft_snd]

end Family

end FusionFieldTheory.Extension
