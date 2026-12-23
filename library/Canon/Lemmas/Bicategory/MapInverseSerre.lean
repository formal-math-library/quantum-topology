/-
Symmetric monoidal homomorphisms preserve the inverse of the Serre automorphism.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauImage
import Canon.Lemmas.Bicategory.SerreCharacterisation

/-!
# The image of the inverse Serre automorphism

The composite that defines the Serre automorphism, formed with a left adjoint `ev^L` of the
evaluation in place of the right adjoint, is inverse to the Serre automorphism.  A symmetric
monoidal homomorphism `Z` carries `ev^L` to a left adjoint of the image of the evaluation, and
the composite formed with `ev^L` to the one formed with this image; so it carries the inverse of
the Serre automorphism of `X` to the inverse of the Serre automorphism of `Z X`.

## Main results

* `AdjointDualPair.nonempty_serre_comp_serreComposite_iso`: the composite formed with `ev^L` is
  inverse to the Serre automorphism.
* `MonoidalHomomorphism.mapEvLeftAdjunction`: the image of `ev^L` is left adjoint to the image
  of `ev`.
* `SymmetricMonoidalHomomorphism.nonempty_mapInverseSerre`: the inverse Serre automorphism is
  preserved, and is inverse to the Serre automorphism of the image.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

namespace SymMonBicat.AdjointDualPair

variable {C : SymMonBicat.{w, v, u}} (D : C.AdjointDualPair)

/-- For a dual pair whose evaluation has both adjoints and whose coevaluation has a right
adjoint, the composite formed with the left adjoint of the evaluation is inverse to the Serre
automorphism on both sides. -/
theorem nonempty_serre_comp_serreComposite_iso
    {coevR : C.monoidal.tensorObj D.pair.right D.pair.left ⟶ C.monoidal.tensorUnit.unit}
    (hc : D.pair.coev ⊣ coevR)
    {evL : C.monoidal.tensorUnit.unit ⟶ C.monoidal.tensorObj D.pair.left D.pair.right}
    (hL : evL ⊣ D.pair.ev) :
    Nonempty (D.serre ≫ C.monoidal.serreComposite C.symmetric.toBraidedMonoidalBicategory evL
        D.pair.ev ≅ 𝟙 _) ∧
      Nonempty (C.monoidal.serreComposite C.symmetric.toBraidedMonoidalBicategory evL
        D.pair.ev ≫ D.serre ≅ 𝟙 _) := by
  obtain ⟨T, ⟨t⟩, ⟨i⟩, ⟨j⟩⟩ := D.exists_inverse_of_leftAdjoint hc hL
  let := Ho.monoidalCategory C.monoidal
  let := Ho.symmetricCategory C
  let := Ho.exactPairing D.pair
  obtain ⟨e⟩ : Nonempty (C.monoidal.serreComposite C.symmetric.toBraidedMonoidalBicategory evL
      D.pair.ev ≅ T) :=
    Ho.nonempty_iso_of_homMk_eq
      (SymmetricCategory.eq_of_coev_braiding_comp_whiskerRight_eq (R := ⟨D.pair.right⟩)
        (L := (⟨D.pair.left⟩ : Ho C.carrier)) (f' := Ho.homMk T)
        ((SymmetricCategory.coev_braiding_comp_whiskerRight (R := ⟨D.pair.right⟩)
          (L := (⟨D.pair.left⟩ : Ho C.carrier)) (Ho.homMk evL)).trans (Ho.homMk_congr t).symm))
  exact ⟨⟨whiskerLeftIso _ e ≪≫ i⟩, ⟨whiskerRightIso e _ ≪≫ j⟩⟩

end SymMonBicat.AdjointDualPair

namespace MonoidalHomomorphism

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : MonoidalBicategory A} {C' : MonoidalBicategory B} (H : MonoidalHomomorphism C C')

/-- The image of a left adjoint is left adjoint to the image of a 1-cell `X ⊗ Y ⟶ I`. -/
def mapEvLeftAdjunction {X Y : A} {e : C.tensorObj X Y ⟶ C.tensorUnit.unit}
    {c : C.tensorUnit.unit ⟶ C.tensorObj X Y} (adj : c ⊣ e) :
    (H.ι.hom ≫ H.map c) ≫ H.χ.inv.app (X, Y) ⊣ H.mapEv e :=
  (H.ι.homAdj.comp (H.toPseudofunctor.mapAdjunction adj)).comp
    (H.χ.appEquivalence (X, Y)).invAdj

end MonoidalHomomorphism

namespace SymmetricMonoidalHomomorphism

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

/-- A symmetric monoidal homomorphism preserves the inverse Serre automorphism: it carries the
composite formed with a left adjoint `ev^L` of the evaluation to the composite formed with the
image of `ev^L`, which is left adjoint to the image of the evaluation, and the latter composite
is inverse to the Serre automorphism of the image on both sides. -/
theorem nonempty_mapInverseSerre (Z : SymmetricMonoidalHomomorphism M M') (D : M.AdjointDualPair)
    {coevR : M.monoidal.tensorObj D.pair.right D.pair.left ⟶ M.monoidal.tensorUnit.unit}
    (hc : D.pair.coev ⊣ coevR)
    {evL : M.monoidal.tensorUnit.unit ⟶ M.monoidal.tensorObj D.pair.left D.pair.right}
    (hL : evL ⊣ D.pair.ev) :
    Nonempty ((Z.ι.hom ≫ Z.map evL) ≫ Z.χ.inv.app (D.pair.left, D.pair.right) ⊣
        Z.mapEv D.pair.ev) ∧
      Nonempty (Z.map (M.monoidal.serreComposite M.symmetric.toBraidedMonoidalBicategory evL
          D.pair.ev) ≅
        M'.monoidal.serreComposite M'.symmetric.toBraidedMonoidalBicategory
          ((Z.ι.hom ≫ Z.map evL) ≫ Z.χ.inv.app (D.pair.left, D.pair.right))
          (Z.mapEv D.pair.ev)) ∧
      Nonempty (M'.monoidal.serreComposite M'.symmetric.toBraidedMonoidalBicategory
            ((Z.ι.hom ≫ Z.map D.evR) ≫ Z.χ.inv.app (D.pair.left, D.pair.right))
            (Z.mapEv D.pair.ev) ≫
          M'.monoidal.serreComposite M'.symmetric.toBraidedMonoidalBicategory
            ((Z.ι.hom ≫ Z.map evL) ≫ Z.χ.inv.app (D.pair.left, D.pair.right))
            (Z.mapEv D.pair.ev) ≅ 𝟙 (Z.obj D.pair.left)) ∧
      Nonempty (M'.monoidal.serreComposite M'.symmetric.toBraidedMonoidalBicategory
            ((Z.ι.hom ≫ Z.map evL) ≫ Z.χ.inv.app (D.pair.left, D.pair.right))
            (Z.mapEv D.pair.ev) ≫
          M'.monoidal.serreComposite M'.symmetric.toBraidedMonoidalBicategory
            ((Z.ι.hom ≫ Z.map D.evR) ≫ Z.χ.inv.app (D.pair.left, D.pair.right))
            (Z.mapEv D.pair.ev) ≅ 𝟙 (Z.obj D.pair.left)) := by
  obtain ⟨⟨i⟩, ⟨j⟩⟩ := D.nonempty_serre_comp_serreComposite_iso hc hL
  let t := TensorComparison.serreSquarePasting Z.χ.hom Z.ι.hom Z.ω Z.δ Z.u D.pair.ev evL
    (Z.mapEv D.pair.ev) _ (Z.mapEvSquare D.pair.ev)
    (α_ _ _ _ ≪≫ whiskerLeftIso (Z.ι.hom ≫ Z.map evL)
      (Z.χ.appEquivalence (D.pair.left, D.pair.right)).counit ≪≫ ρ_ _)
  let s := TensorComparison.mapSerreAutomorphism Z D
  exact ⟨⟨Z.mapEvLeftAdjunction hL⟩, ⟨t⟩,
    ⟨whiskerRightIso s.symm _ ≪≫ whiskerLeftIso _ t.symm ≪≫ (Z.mapComp _ _).symm ≪≫
      Z.map₂Iso i ≪≫ Z.mapId _⟩,
    ⟨whiskerRightIso t.symm _ ≪≫ whiskerLeftIso _ s.symm ≪≫ (Z.mapComp _ _).symm ≪≫
      Z.map₂Iso j ≪≫ Z.mapId _⟩⟩

end SymmetricMonoidalHomomorphism

end CategoryTheory.Bicategory
