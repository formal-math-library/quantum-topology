/-
The structure 1-cells at the unit object of a braided monoidal bicategory can be marked.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitCoherence.Structure

/-!
# Markings at the unit object

At the unit object `I` the two unitors are isomorphic, and the associator and the braiding are
compatible with the equivalences between the tensor powers of `I` and `I`.

## Main results

* `ComplementaryLemmas.UnitCoherence.nonempty_unitorMark`, `ComplementaryLemmas.UnitCoherence.assocMark`,
  `ComplementaryLemmas.UnitCoherence.nonempty_braidMark`: the markings.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.UnitCoherence

open Marked (mark)

open FurtherNotions.UnitUnique

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}

/-- Two 1-cells that become isomorphic after tensoring with the unit are isomorphic. -/
theorem nonempty_iso_of_tensor_unit {X Y : M} {f g : X ⟶ Y}
    (i : S.tensorHom f (𝟙 U.unit) ≅ S.tensorHom g (𝟙 U.unit)) : Nonempty (f ≅ g) :=
  nonempty_iso_of_comp (isEquivalence_rApp U X)
    ((U.rNat f).symm ≪≫ whiskerRightIso i _ ≪≫ U.rNat g)

/-- The left unitor at `I ⊗ I` is the tensor product of `I` with the left unitor. -/
theorem nonempty_leftUnitor_tensor (U : TensorUnit S) :
    Nonempty (U.lApp (S.tensorObj U.unit U.unit) ≅ S.tensorHom (𝟙 U.unit) (U.lApp U.unit)) :=
  nonempty_iso_of_comp_right (isEquivalence_lApp U U.unit) (U.lNat (U.lApp U.unit)).symm

/-- The two unitors at the unit object are isomorphic. -/
theorem nonempty_unitorMark (ν : TwoUnitors U) : Nonempty (UnitorMark U) := by
  obtain ⟨i⟩ := nonempty_leftUnitor_tensor U
  obtain ⟨j⟩ := nonempty_iso_of_tensor_unit (U := U)
    (ν.mu U.unit U.unit ≪≫ whiskerLeftIso _ i.symm ≪≫ (ν.lambda U.unit U.unit).symm)
  exact ⟨⟨j⟩⟩

/-- The 2-unitor `λ` marks the associator at the unit object. -/
@[reducible] def assocMark [UnitorMark U] (ν : TwoUnitors U) : AssocMark U :=
  ⟨⟨whiskerLeftIso _ (mark U.unit (U.lApp (S.tensorObj U.unit U.unit))).symm ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (ν.lambda U.unit U.unit).symm _ ≪≫ mark U.unit _⟩⟩

/-- The braiding of the unit object with itself, followed by the left unitor, is the left
unitor. -/
theorem nonempty_braidMark [UnitorMark U] (ν : TwoUnitors U) {β : Braiding S}
    (H : Hexagonators β) : Nonempty (BraidMark U β) := by
  let b := β.bApp U.unit U.unit
  let l := U.lApp U.unit
  let a := S.assocApp U.unit U.unit U.unit
  let b' := β.bApp U.unit (S.tensorObj U.unit U.unit)
  -- both sides of the hexagonator, followed by `(I ⊗ l) ≫ l`
  let m : a ≫ S.tensorHom (𝟙 U.unit) l ≅ S.tensorHom l (𝟙 U.unit) :=
    (ν.mu U.unit U.unit).symm ≪≫ S.tensorHomIso (UnitorMark.iso U) (Iso.refl _)
  let L : (a ≫ b' ≫ a) ≫ S.tensorHom (𝟙 U.unit) l ≫ l ≅ S.tensorHom l (𝟙 U.unit) ≫ b ≫ l :=
    Iso.refl _ ≪⊗≫ whiskerLeftIso (a ≫ b') (whiskerRightIso m l) ≪⊗≫
      whiskerLeftIso a (whiskerRightIso (β.bNat (𝟙 U.unit) l).symm l) ≪⊗≫
      whiskerRightIso m (b ≫ l) ≪⊗≫ Iso.refl _
  let R : (S.tensorHom b (𝟙 U.unit) ≫ a ≫ S.tensorHom (𝟙 U.unit) b) ≫
      S.tensorHom (𝟙 U.unit) l ≫ l ≅ S.tensorHom (b ≫ l) (𝟙 U.unit) ≫ b ≫ l :=
    Iso.refl _ ≪⊗≫ whiskerLeftIso (S.tensorHom b (𝟙 U.unit) ≫ a) (whiskerRightIso
        (tensorator S.tensor (𝟙 U.unit) (𝟙 U.unit) b l ≪≫
          S.tensorHomIso (λ_ _) (Iso.refl (b ≫ l))) l ≪≫ U.lNat (b ≫ l)) ≪⊗≫
      whiskerLeftIso (S.tensorHom b (𝟙 U.unit))
        (whiskerRightIso (ν.lambda U.unit U.unit).symm (b ≫ l)) ≪⊗≫
      whiskerRightIso (tensorator S.tensor b l (𝟙 U.unit) (𝟙 U.unit) ≪≫
          S.tensorHomIso (Iso.refl (b ≫ l)) (λ_ _)) (b ≫ l) ≪⊗≫ Iso.refl _
  have hb : IsEquivalence (b ≫ l) := IsEquivalence.comp (FurtherTheory.isEquivalence_app
    (θ := β.hom) ⟨_, ⟨β.unit⟩, ⟨β.counit⟩⟩ (U.unit, U.unit)) (isEquivalence_lApp U U.unit)
  obtain ⟨i⟩ := nonempty_iso_of_comp_right hb
    (R.symm ≪≫ whiskerRightIso (H.hexR U.unit U.unit U.unit).symm _ ≪≫ L)
  obtain ⟨j⟩ := nonempty_iso_of_tensor_unit i
  let k : S.tensorHom (𝟙 U.unit) (𝟙 U.unit) ≫ l ≅ l :=
    whiskerRightIso (S.tensorIdIso U.unit U.unit) l ≪≫ λ_ l
  exact ⟨⟨⟨whiskerLeftIso b k ≪≫ j ≪≫ k.symm⟩⟩⟩

end ComplementaryLemmas.UnitCoherence
