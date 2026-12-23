/-
Restriction of bimodule categories of `Alg₁(Cat_k)` along right exact monoidal functors.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Cells
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.Other.Proofs.Category.RestrictedAction

/-!
# Restricted bimodule categories

Monoidal functors `J : A ⥤ C` and `K : B ⥤ D` turn a bimodule category over `C` and `D` into one
over `A` and `B`.

* `Checks.restrictBimoduleCategory`: the middle associator of the restricted actions.
* `Checks.BimodCatC.restrict`: the restriction of a 1-morphism of `Alg₁(Cat_k)`.
-/

open CategoryTheory MonoidalCategory TensorCat HigherFusion

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

namespace Checks

universe w v u

section

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {B : Type u} [Category.{v} B] [MonoidalCategory B]
  {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u} [Category.{v} D] [MonoidalCategory D]
  (J : A ⥤ C) [J.Monoidal] (K : B ⥤ D) [K.Monoidal]
  (M : Type u) [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

/-- A bimodule category over `C` and `D`, with both actions restricted along monoidal functors. -/
@[instance_reducible]
def restrictBimoduleCategory :
    letI := Canon.restrictLeftAction J M
    letI := Canon.restrictRightAction K M
    BimoduleCategory A B M :=
  letI := Canon.restrictLeftAction J M
  letI := Canon.restrictRightAction K M
  have hl {c c' : C} (f : c ⟶ c') (m : M) (d : D) :
      (f ⊵ₗ m) ⊵ᵣ d ≫ (BimoduleCategory.middleAssocIso c' m d).hom =
        (BimoduleCategory.middleAssocIso c m d).hom ≫ f ⊵ₗ (m ⊙ᵣ d) := by
    simpa using BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)
  have hr (c : C) (m : M) {d d' : D} (g : d ⟶ d') :
      (c ⊙ₗ m) ⊴ᵣ g ≫ (BimoduleCategory.middleAssocIso c m d').hom =
        (BimoduleCategory.middleAssocIso c m d).hom ≫ c ⊴ₗ (m ⊴ᵣ g) := by
    simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) g
  { middleAssocIso a m b := BimoduleCategory.middleAssocIso (J.obj a) m (K.obj b)
    middleAssocIso_hom_naturality f g h :=
      BimoduleCategory.middleAssocIso_hom_naturality (J.map f) g (K.map h)
    pentagon_left a a' m b := by
      change (δ J a a' ⊵ₗ m ≫ (αₗ (J.obj a) (J.obj a') m).hom) ⊵ᵣ K.obj b ≫ _ ≫ _ =
        _ ≫ δ J a a' ⊵ₗ (m ⊙ᵣ K.obj b) ≫ (αₗ (J.obj a) (J.obj a') (m ⊙ᵣ K.obj b)).hom
      rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, ← reassoc_of% hl,
        ← BimoduleCategory.pentagon_left]
      rfl
    pentagon_right a m b b' := by
      change _ ≫ J.obj a ⊴ₗ (m ⊴ᵣ δ K b b' ≫ (αᵣ m (K.obj b) (K.obj b')).hom) =
        ((J.obj a ⊙ₗ m) ⊴ᵣ δ K b b' ≫ (αᵣ (J.obj a ⊙ₗ m) (K.obj b) (K.obj b')).hom) ≫ _ ≫ _
      rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, ← reassoc_of% hr,
        BimoduleCategory.pentagon_right]
      rfl
    triangle_left m b := by
      change _ ≫ η J ⊵ₗ (m ⊙ᵣ K.obj b) ≫ (λₗ (m ⊙ᵣ K.obj b)).hom =
        (η J ⊵ₗ m ≫ (λₗ m).hom) ⊵ᵣ K.obj b
      rw [MonoidalRightAction.comp_actionHomLeft, ← BimoduleCategory.triangle_left,
        reassoc_of% hl]
    triangle_right a m := by
      change _ ≫ J.obj a ⊴ₗ (m ⊴ᵣ η K ≫ (ρᵣ m).hom) =
        (J.obj a ⊙ₗ m) ⊴ᵣ η K ≫ (ρᵣ (J.obj a ⊙ₗ m)).hom
      rw [MonoidalLeftAction.actionHomRight_comp, ← BimoduleCategory.triangle_right,
        reassoc_of% hr] }

end

variable {k : Type w} [Field k] {A B C D : TensorCatC k}
  {J : A.carrier ⥤ C.carrier} [J.Monoidal] (hJ : IsRightExactLinear k J)
  {K : B.carrier ⥤ D.carrier} [K.Monoidal] (hK : IsRightExactLinear k K)

/-- A 1-morphism `P : D → C` of `Alg₁(Cat_k)`, restricted along right exact monoidal functors
`J : A ⥤ C` and `K : B ⥤ D`. -/
def BimodCatC.restrict (P : BimodCatC k D C) : BimodCatC k B A where
  carrier := P.carrier
  leftAction := Canon.restrictLeftAction J P.carrier
  rightAction := Canon.restrictRightAction K P.carrier
  bimodule := restrictBimoduleCategory J K P.carrier
  leftAction_bilinear :=
    ⟨fun a => P.leftAction_bilinear.1 (J.obj a), fun m => hJ.comp (P.leftAction_bilinear.2 m)⟩
  rightAction_bilinear :=
    ⟨fun b => P.rightAction_bilinear.1 (K.obj b), fun m => hK.comp (P.rightAction_bilinear.2 m)⟩

end Checks
