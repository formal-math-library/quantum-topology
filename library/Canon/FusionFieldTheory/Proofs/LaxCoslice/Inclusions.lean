import Canon.FusionFieldTheory.Proofs.LaxCoslice.Final

/-!
# Pairings under the units which are counits on the first object

Over two labels there is one arrow from the first component beside the unit to an object which is
the identity on the first component and tight on the second; its fold compares the first object
with the fold of the pair.  A pairing is a left counit when, read through it, it is final, as the
counit of a left adjoint of the 1-morphism of the first object is.

## Main definitions and results

* `FusionFieldTheory.UnderUnits.IsInclusion`, `IsLeftCounit`.
* `FusionFieldTheory.UnderUnits.exists_isInclusion`.
-/

universe u

open CategoryTheory HigherCat
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.UnderUnits

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')

/-- One label put first is that label first. -/
theorem inlLabel_fst : inlLabel ≫ fstLabel = 𝟙 oneLabel :=
  SegalGamma.hom_ext (by decide +revert)

/-- One label put first is none second. -/
theorem inlLabel_snd : inlLabel ≫ sndLabel = unitLabel :=
  SegalGamma.hom_ext (by decide +revert)

/-- One label put first folds to itself. -/
theorem inlLabel_fold : inlLabel ≫ gammaFold = 𝟙 oneLabel :=
  SegalGamma.hom_ext (by decide +revert)

/-- The first component beside the unit has that component first. -/
theorem push_fst_inl (X : BicatCoslice (U oneLabel)) :
    (push hU fstLabel).obj ((push hU inlLabel).obj X) = X :=
  (push_obj_push hU inlLabel_fst X).trans (push_obj_id hU X)

/-- The first component beside the unit folds to that component. -/
theorem push_fold_inl (X : BicatCoslice (U oneLabel)) :
    (push hU gammaFold).obj ((push hU inlLabel).obj X) = X :=
  (push_obj_push hU inlLabel_fold X).trans (push_obj_id hU X)

/-- The second component beside the unit has an invertible 1-morphism from the unit. -/
theorem isInvertible_hom_snd_inl (X : BicatCoslice (U oneLabel)) :
    IsInvertible ((push hU sndLabel).obj ((push hU inlLabel).obj X)).hom := by
  rw [push_obj_push hU inlLabel_snd X]
  exact isInvertible_hom_push hU (g₁ := gammaToZero 1) (g₂ := SegalGamma.unitHom oneLabel) rfl X

/-- Arrows to an object over two labels from its first component beside the unit which are the
identity on the first component and tight on the second. -/
def IsInclusion {P : BicatCoslice (U twoLabel)}
    (d : (push hU inlLabel).obj ((push hU fstLabel).obj P) ⟶ P) : Prop :=
  (push hU fstLabel).map d = eqToHom (push_fst_inl hU _) ∧
    BicatCoslice.IsTight ((push hU sndLabel).map d)

/-- The inclusion exists. -/
theorem exists_isInclusion (P : BicatCoslice (U twoLabel)) :
    ∃ d : (push hU inlLabel).obj ((push hU fstLabel).obj P) ⟶ P, IsInclusion hU d := by
  obtain ⟨t, ht⟩ := BicatCoslice.exists_tight_of_isInvertible
    (isInvertible_hom_snd_inl hU ((push hU fstLabel).obj P)) ((push hU sndLabel).obj P)
  obtain ⟨d, hd⟩ := (bijective_pushPair hU (isWeakEquivalence_lift_segalMorphism hC) _ _).2
    (eqToHom (push_fst_inl hU _), t)
  refine ⟨d, congrArg Prod.fst hd, ?_⟩
  rw [show (push hU sndLabel).map d = t from congrArg Prod.snd hd]
  exact ht

/-- A pairing of the two components of an object over two labels is a left counit when it is
final through the inclusion, as a counit is. -/
def IsLeftCounit (P : BicatCoslice (U twoLabel))
    (e : (push hU gammaFold).obj P ⟶ base oneLabel) : Prop :=
  ∀ d, IsInclusion hU d →
    BicatCoslice.IsFinal (eqToHom (push_fold_inl hU ((push hU fstLabel).obj P)).symm ≫
      (push hU gammaFold).map d ≫ e)

end FusionFieldTheory.UnderUnits
