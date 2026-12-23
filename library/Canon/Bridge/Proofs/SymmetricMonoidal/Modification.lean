/-
The coherence cells of a bundled symmetric monoidal bicategory are modifications.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Transformation
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.TransportNatural
import Canon.Other.Proofs.Lemmas.Category.TensorSquare

/-!
# The coherence cells are modifications

For the data `Canon.Bridge.symMonData` of a bundled symmetric monoidal bicategory the seven
coherence families satisfy `Canon.SymmetricMonoidalBicategoryData.IsModification`. The cells `μ`,
`ρ` and `σ`, which are mates of the bundled ones, are handled by the calculus of compatible
squares.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

variable (M : SymMonBicat.{w, v, u})

open BicatSquare in
/-- The component of the counit of an equivalence of pseudofunctors, as a compatibility of
squares. -/
theorem counitAppIso_isCompatible {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]
    {F G : B ⥤ᵖ C} (e : F ≌ G) {x y : B} (f : x ⟶ y) :
    IsCompatible (BicatSquare.paste (e.inv.naturality f) (e.hom.naturality f))
      (BicatSquare.id (G.map f)) (e.counitAppIso x) (e.counitAppIso y) :=
  e.counit.hom.as.naturality f

open BicatSquare in
/-- The component of the unit of an equivalence of pseudofunctors, as a compatibility of
squares. -/
theorem unitAppIso_isCompatible {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]
    {F G : B ⥤ᵖ C} (e : F ≌ G) {x y : B} (f : x ⟶ y) :
    IsCompatible (BicatSquare.id (F.map f))
      (BicatSquare.paste (e.hom.naturality f) (e.inv.naturality f))
      (e.unitAppIso x) (e.unitAppIso y) :=
  e.unit.hom.as.naturality f

/-- The square of the inverse associator is the mate of that of the associator. -/
theorem associatorInvNat_eq {a a' b b' c c' : M.carrier} (f : a ⟶ a') (g : b ⟶ b')
    (h : c ⟶ c') :
    @SymmetricMonoidalBicategoryData.associatorInvNat M.carrier _ (symMonData M) a a' b b' c c'
      f g h = M.monoidal.assocInvNat f g h :=
  (M.monoidal.associator.inv_naturality_eq_mateNatIso ((f ×ₘ g) ×ₘ h)).symm

/-- The seven coherence families of a bundled symmetric monoidal bicategory are modifications. -/
theorem symMonData_isModification :
    @SymmetricMonoidalBicategoryData.IsModification M.carrier _ (symMonData M) := by
  refine @SymmetricMonoidalBicategoryData.IsModification.mk M.carrier _ (symMonData M)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a a' b b' c c' d d' f g h k
    exact M.monoidal.pentagonator.naturality f g h k
  · intro a a' b b' f g
    let := symMonData M
    have h₁ : BicatSquare.IsCompatible
        (BicatSquare.paste
          (M.monoidal.assocNat f (𝟙 M.monoidal.tensorUnit.unit) g)
          (BicatSquare.tensor (BicatSquare.id f) (M.monoidal.tensorUnit.lNat g)))
        (BicatSquare.tensor (M.monoidal.tensorUnit.rNat f) (BicatSquare.id g))
        (M.monoidal.twoUnitors.middleApp a b) (M.monoidal.twoUnitors.middleApp a' b') :=
      M.monoidal.twoUnitors.middle_naturality f g
    have h₂ := h₁.pasteLeft
      (BicatSquare.tensor (SymmetricMonoidalBicategoryData.rightUnitorNat f) (BicatSquare.id g))
    have h₃ := BicatSquare.isCompatible_tensor_paste
      (SymmetricMonoidalBicategoryData.rightUnitorNat f) (M.monoidal.tensorUnit.rNat f)
      (BicatSquare.id g) (BicatSquare.id g)
    have h₄ := (counitAppIso_isCompatible M.monoidal.tensorUnit.rightUnitor f).tensor
      (BicatSquare.isCompatible_id_paste (BicatSquare.id g))
    have h₅ := BicatSquare.isCompatible_tensor_id f g
    exact h₂.trans (h₃.symm.trans (h₄.trans h₅))
  · intro a a' b b' f g
    have h₁ : BicatSquare.IsCompatible
        (pasteNat (M.monoidal.assocNat (𝟙 M.monoidal.tensorUnit.unit) f g)
          (M.monoidal.tensorUnit.lNat (M.monoidal.tensorHom f g)))
        (M.monoidal.tensorNat (M.monoidal.tensorUnit.lNat f) (idNat g))
        (M.monoidal.twoUnitors.leftApp a b) (M.monoidal.twoUnitors.leftApp a' b') :=
      M.monoidal.twoUnitors.left_naturality f g
    exact h₁.symm
  · intro a a' b b' f g
    let := symMonData M
    let rI := fun {x y : M.carrier} (k : x ⟶ y) =>
      M.monoidal.tensorUnit.rightUnitor.inv.naturality k
    let X := BicatSquare.tensor (BicatSquare.id f) (rI g)
    have hc := (counitAppIso_isCompatible M.monoidal.tensorUnit.rightUnitor
      (SymmetricMonoidalBicategoryData.tensorHom f g)).symm.pasteRight X
    have hρ : BicatSquare.IsCompatible
        (BicatSquare.paste (M.monoidal.assocNat f g (𝟙 M.monoidal.tensorUnit.unit))
          (BicatSquare.tensor (BicatSquare.id f) (M.monoidal.tensorUnit.rNat g)))
        (M.monoidal.tensorUnit.rNat (SymmetricMonoidalBicategoryData.tensorHom f g))
        (M.monoidal.twoUnitors.rightApp a b) (M.monoidal.twoUnitors.rightApp a' b') :=
      M.monoidal.twoUnitors.right_naturality f g
    have hρ' := (hρ.symm.pasteLeft
      (rI (SymmetricMonoidalBicategoryData.tensorHom f g))).pasteRight X
    have ht := (BicatSquare.isCompatible_tensor_paste (BicatSquare.id f) (BicatSquare.id f)
      (M.monoidal.tensorUnit.rNat g) (rI g)).symm.trans
      (((BicatSquare.isCompatible_id_paste (BicatSquare.id f)).tensor
        (unitAppIso_isCompatible M.monoidal.tensorUnit.rightUnitor g).symm).trans
        (BicatSquare.isCompatible_tensor_id f
          (SymmetricMonoidalBicategoryData.tensorHom g (𝟙 M.monoidal.tensorUnit.unit))))
    have hin := (BicatSquare.isCompatible_paste_assoc
        (M.monoidal.assocNat f g (𝟙 M.monoidal.tensorUnit.unit))
        (BicatSquare.tensor (BicatSquare.id f) (M.monoidal.tensorUnit.rNat g)) X).trans
      ((ht.pasteLeft (M.monoidal.assocNat f g (𝟙 M.monoidal.tensorUnit.unit))).trans
        (BicatSquare.isCompatible_paste_id
          (M.monoidal.assocNat f g (𝟙 M.monoidal.tensorUnit.unit))))
    exact (BicatSquare.isCompatible_id_paste X).symm.trans (hc.trans (hρ'.trans
      ((BicatSquare.isCompatible_paste_assoc _ _ X).trans
        (hin.pasteLeft (rI (SymmetricMonoidalBicategoryData.tensorHom f g))))))
  · intro a a' b b' c c' f g h
    exact M.symmetric.hexagonators.hexR_naturality f g h
  · intro a a' b b' c c' f g h
    simp only [associatorInvNat_eq M]
    exact M.symmetric.hexagonators.hexS_naturality f g h
  · intro a a' b b' f g
    have h₁ : BicatSquare.IsCompatible (M.symmetric.braiding.bNat f g)
        (M.symmetric.braiding.bInvNat g f)
        (M.symmetric.syllepsis.app a b) (M.symmetric.syllepsis.app a' b') :=
      M.symmetric.syllepsis.naturality f g
    exact ((h₁.pasteRight (M.symmetric.braiding.bNat g f)).trans
      (counitAppIso_isCompatible M.symmetric.braiding (g ×ₘ f))).symm

end Canon.Bridge
