/-
The multiplication carrying the action by the first factor, normalised at the unit.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.JoinSwap.TorusSlides

/-!
# A carrying square normalised at the unit

A square carrying an action may be changed by any automorphism of the 1-cell carried, without
changing how it compares with itself pulled along a 1-cell of the acting factor.  Whiskering by a
unitor is an equivalence, so one such change makes it compatible with given unit cells of the two
actions.  For the multiplication and the action of `A` on `A ⊗ A` by the first factor this gives
a square compatible both with the left unitor and with the slide of a torus.

## Main results

* `BordismPresentation.ScalarSlide.exists_isCompatible_pull_unit`.
* `BordismPresentation.JoinSwap.exists_carries`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod
open Canon Canon.BicatSquare Canon.SymmetricMonoidalBicategoryData
open Canon.SymmetricMonoidalBicategory

noncomputable section

namespace BordismPresentation.ScalarSlide

section Twist

variable {M : Type u} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M]
  {a X Y : M} {p : tensorObj a X ⟶ X} {p' : tensorObj a Y ⟶ Y} {F : X ⟶ Y}

/-- A carrying square changed by an automorphism of the 1-cell carried. -/
abbrev twistCarries (δ : F ≅ F) (e : Push.Forest.Carries p p' F) :
    Push.Forest.Carries p p' F :=
  whiskerRightIso (tensorIso (Iso.refl (𝟙 a)) δ) p' ≪≫ e

/-- A changed square pulled is the pulled square changed. -/
theorem pull_twistCarries {b : M} (y : b ⟶ a) (δ : F ≅ F) (e : Push.Forest.Carries p p' F) :
    (pull y (twistCarries δ e)).hom =
      tensorHom₂ (𝟙 (𝟙 b)) δ.hom ▷ (tensorHom y (𝟙 Y) ≫ p') ≫ (pull y e).hom := by
  have hn : (interchange y F).inv ≫ tensorHom y (𝟙 X) ◁ tensorHom₂ (𝟙 (𝟙 a)) δ.hom =
      tensorHom₂ (𝟙 (𝟙 b)) δ.hom ▷ tensorHom y (𝟙 Y) ≫ (interchange y F).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact HomFunctor.interchange_natural y δ.hom
  simp only [pull, twistCarries, BicatSquare.paste, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  generalize interchange y F = I at hn ⊢
  calc _ = 𝟙 _ ⊗≫ (I.inv ≫ tensorHom y (𝟙 X) ◁ tensorHom₂ (𝟙 (𝟙 a)) δ.hom) ▷ p' ⊗≫
        tensorHom y (𝟙 X) ◁ e.hom ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hn]; bicategory

/-- A changed square compares with itself pulled as the square does. -/
theorem isCompatible_pull_twistCarries {y : a ⟶ a} {k : X ⟶ X} {k' : Y ⟶ Y}
    {e : Push.Forest.Carries p p' F} {ι : BicatSquare k k' F F}
    {c : tensorHom y (𝟙 X) ≫ p ≅ p ≫ k} {c' : tensorHom y (𝟙 Y) ≫ p' ≅ p' ≫ k'}
    (h : IsCompatible (pull y e) (BicatSquare.paste e ι) c c') (δ : F ≅ F) :
    IsCompatible (pull y (twistCarries δ e)) (BicatSquare.paste (twistCarries δ e) ι) c c' := by
  simp only [IsCompatible] at h ⊢
  rw [pull_twistCarries, Category.assoc, ← h, ← Category.assoc, ← whisker_exchange]
  simp only [BicatSquare.paste, twistCarries, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  bicategory

/-- **A carrying square changed to be compatible with given cells at the unit.** -/
theorem exists_isCompatible_pull_unit (x : (unit : M) ⟶ a) (e : Push.Forest.Carries p p' F)
    (s : (Canon.SymmetricMonoidalBicategoryData.leftUnitor X).hom ≅ tensorHom x (𝟙 X) ≫ p)
    (s' : (Canon.SymmetricMonoidalBicategoryData.leftUnitor Y).hom ≅ tensorHom x (𝟙 Y) ≫ p') :
    ∃ δ : F ≅ F, IsCompatible (leftUnitorNat F) (pull x (twistCarries δ e)) s s' := by
  let u := (Canon.SymmetricMonoidalBicategoryData.leftUnitor X).hom
  let Φ : u ≫ F ≅ u ≫ F :=
    (leftUnitorNat F).symm ≪≫ whiskerLeftIso _ s' ≪≫ pull x e ≪≫ (whiskerRightIso s F).symm
  have := HomFunctor.isEquivalence_precomp
    (WeakInverse.ofEquivalence (Canon.SymmetricMonoidalBicategoryData.leftUnitor X)) Y
  let δ := (precomp Y u).preimageIso Φ.symm
  have hδ : u ◁ δ.hom = Φ.inv := (precomp Y u).map_preimage Φ.inv
  refine ⟨δ, ?_⟩
  have hn := SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_natural δ.hom
  simp only [IsCompatible]
  rw [pull_twistCarries, ← Category.assoc, whisker_exchange, Category.assoc,
    ← cancel_epi (leftUnitorNat F).inv, Iso.inv_hom_id_assoc]
  have hk : (leftUnitorNat F).inv ≫ tensorHom₂ (𝟙 (𝟙 unit)) δ.hom ▷
      (Canon.SymmetricMonoidalBicategoryData.leftUnitor Y).hom = Φ.inv ≫ (leftUnitorNat F).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hn, hδ]
  rw [reassoc_of% hk]
  simp only [Φ]
  generalize pull x e = P
  simp

end Twist

end BordismPresentation.ScalarSlide

namespace BordismPresentation.JoinSwap

open BordismPresentation.MappingClass BordismPresentation.Planar BordismPresentation.ScalarSlide

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u}} {D : ModularObjectData N}

variable (D) in
/-- The unit inserted as the acting factor of `A` on `A ⊗ A` is the left unitor. -/
def unitPair :
    N.monoidal.tensorUnit.lApp (N.monoidal.tensorObj D.obj D.obj) ≅
      N.monoidal.tensorHom D.unit (𝟙 (N.monoidal.tensorObj D.obj D.obj)) ≫ pairAction D :=
  ((α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerRightIso (N.monoidal.tensorHomIso (Iso.refl D.unit)
        (N.monoidal.tensorIdIso D.obj D.obj).symm) _ ≪≫
      N.monoidal.assocInvNat D.unit (𝟙 D.obj) (𝟙 D.obj)) _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso _ ((N.monoidal.tensorCompRight _ D.mul D.obj).symm ≪≫
      N.monoidal.tensorHomIso D.leftUnit (Iso.refl (𝟙 D.obj)) ≪≫
      (N.monoidal.twoUnitors.leftApp D.obj D.obj).symm) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (N.monoidal.assocCounitIso _ _ _) _ ≪≫ λ_ _).symm

/-- **The multiplication carries the first-factor action compatibly with the left unitor and
with the slide of a torus.** -/
theorem exists_carries (h : D.IsRibbon) :
    ∃ (e : Push.Forest.Carries (pairAction D) D.mul D.mul)
      (s : (Canon.SymmetricMonoidalBicategoryData.leftUnitor (tensorObj D.obj D.obj)).hom ≅
        tensorHom D.unit (𝟙 (tensorObj D.obj D.obj)) ≫ pairAction D),
      IsCompatible (leftUnitorNat D.mul) (pull D.unit e) s D.leftUnit.symm ∧
        ∃ z, IsCompatible (pull (torus D) e)
          (BicatSquare.paste e (u' := tensorHom (torus D) (𝟙 D.obj)) (v' := torus D) (h := D.mul)
            (iotaL h)) z (iotaL h).symm := by
  obtain ⟨δ, hδ⟩ :=
    exists_isCompatible_pull_unit D.unit (mulCarries D) (unitPair D) D.leftUnit.symm
  obtain ⟨z, hz⟩ := exists_pull_iotaL h
  exact ⟨twistCarries δ (mulCarries D), unitPair D, hδ, z,
    isCompatible_pull_twistCarries hz δ⟩

end BordismPresentation.JoinSwap
