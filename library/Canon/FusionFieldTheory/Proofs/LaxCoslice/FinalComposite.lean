/-
Folds of arrows from an object beside the unit to the object after the unit.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorFunctor
import Canon.FusionFieldTheory.Proofs.LaxCoslice.Final
import Canon.FusionFieldTheory.Proofs.LaxCoslice.UnderUnits

/-!
# Folded arrows with a final first component

An object over one label is put in the first and in the second of two places. When an arrow from
the first to the second has a final first component and a tight second component, every
endomorphism of the object restricts its fold: this is the zigzag of a cap whose adjoint is given.

## Main results

* `FusionFieldTheory.UnderUnits.restricts_fold_of_isFinal`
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

/-- An object put in a place of two labels has itself as the image along a map back to it. -/
theorem push_obj_back {g : oneLabel ⟶ twoLabel} {g' : twoLabel ⟶ oneLabel}
    (e : g ≫ g' = 𝟙 oneLabel) (X : BicatCoslice (U oneLabel)) :
    (push hU g').obj ((push hU g).obj X) = X :=
  (push_obj_push hU e X).trans (push_obj_id hU X)

/-- An arrow put in a place of two labels has itself as the image along a map back to it. -/
theorem push_map_back {g : oneLabel ⟶ twoLabel} {g' : twoLabel ⟶ oneLabel}
    (e : g ≫ g' = 𝟙 oneLabel) {X Y : BicatCoslice (U oneLabel)} (r : X ⟶ Y) :
    (push hU g').map ((push hU g).map r) =
      eqToHom (push_obj_back hU e X) ≫ r ≫ eqToHom (push_obj_back hU e Y).symm := by
  rw [push_map_push hU e, push_map_id]
  simp

/-- **The zigzag of a final cap.** -/
theorem restricts_fold_of_isFinal (X : BicatCoslice (U oneLabel))
    (Z : (push hU inlLabel).obj X ⟶ (push hU inrLabel).obj X)
    (h₁ : BicatCoslice.IsFinal ((push hU fstLabel).map Z))
    (h₂ : BicatCoslice.IsTight ((push hU sndLabel).map Z))
    (r : (push hU gammaFold).obj ((push hU inlLabel).obj X) ⟶
      (push hU gammaFold).obj ((push hU inrLabel).obj X)) :
    BicatCoslice.IsRestriction r ((push hU gammaFold).map Z) := by
  have e₁ : inlLabel ≫ fstLabel = 𝟙 oneLabel := SegalGamma.hom_ext (by decide +revert)
  have e₃ : inlLabel ≫ gammaFold = 𝟙 oneLabel := SegalGamma.hom_ext (by decide +revert)
  have e₀ : inlLabel ≫ sndLabel = SegalGamma.ofFun ![0] :=
    SegalGamma.hom_ext (by decide +revert)
  have e₀' : SegalGamma.ofFun ![0] ≫ SegalGamma.ofFun ![] =
      (SegalGamma.ofFun ![0] : oneLabel ⟶ oneLabel) := SegalGamma.hom_ext (by decide +revert)
  let F := (push hU fstLabel).obj ((push hU inrLabel).obj X)
  let b : X ⟶ F := eqToHom (push_obj_back hU e₁ X).symm ≫ (push hU fstLabel).map Z
  have hinv : ∀ W : BicatCoslice (U oneLabel),
      IsInvertible ((push hU sndLabel).obj ((push hU inlLabel).obj W)).hom := fun W => by
    rw [push_obj_push hU e₀]
    exact isInvertible_hom_push hU (g₁ := SegalGamma.ofFun ![0]) (g₂ := SegalGamma.ofFun ![]) e₀' W
  obtain ⟨p, hp⟩ := BicatCoslice.exists_tight_of_isInvertible (hinv F)
    ((push hU sndLabel).obj ((push hU inrLabel).obj X))
  obtain ⟨Z₂, hZ₂⟩ := (bijective_pushPair hU (isWeakEquivalence_lift_segalMorphism hC)
    ((push hU inlLabel).obj F) ((push hU inrLabel).obj X)).2
      (eqToHom (push_obj_back hU e₁ F), p)
  have hfst : (push hU fstLabel).map Z₂ = eqToHom (push_obj_back hU e₁ F) :=
    congrArg Prod.fst hZ₂
  have hsnd : (push hU sndLabel).map Z₂ = p := congrArg Prod.snd hZ₂
  have hZ : Z = (push hU inlLabel).map b ≫ Z₂ := by
    refine (bijective_pushPair hU (isWeakEquivalence_lift_segalMorphism hC) _ _).1
      (Prod.ext ?_ ?_)
    · show (push hU fstLabel).map Z = (push hU fstLabel).map (_ ≫ Z₂)
      rw [Functor.map_comp, push_map_back hU e₁, hfst]
      simp [b]
    · refine BicatCoslice.tight_eq_of_isInvertible (hinv X) h₂ ?_
      change BicatCoslice.IsTight ((push hU sndLabel).map ((push hU inlLabel).map b ≫ Z₂))
      rw [Functor.map_comp, hsnd, push_map_push hU e₀]
      exact ((BicatCoslice.isTight_eqToHom _).comp ((isTight_push hU
        (g₁ := SegalGamma.ofFun ![0]) (g₂ := SegalGamma.ofFun ![]) e₀' b).comp
        (BicatCoslice.isTight_eqToHom _))).comp hp
  have h₃ : BicatCoslice.IsTight Z₂ :=
    isTight_of_components hU (isWeakEquivalence_lift_segalMorphism hC)
      (by rw [hfst]; exact BicatCoslice.isTight_eqToHom _)
      (by rw [hsnd]; exact hp)
  have hb : BicatCoslice.IsFinal (eqToHom (push_obj_back hU e₃ X) ≫ b) :=
    BicatCoslice.IsFinal.iso_comp (BicatCoslice.IsFinal.iso_comp h₁ _) _
  rw [hZ, Functor.map_comp, push_map_back hU e₃, Category.assoc, Category.assoc,
    ← Category.assoc]
  exact hb _ ((BicatCoslice.isTight_eqToHom _).comp (h₃.map _ _)) r

end FusionFieldTheory.UnderUnits
