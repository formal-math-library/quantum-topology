/-
The torus moved past the copants.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.ConjugateCounit
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.TensorAdjunction
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Natural
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The torus moved past the copants

The left Frobeniusator and the mate of the associator carry `T ≫ Δ` to `Δ ≫ (T ⊗ 1)`.  The inverse
of this isomorphism is the mate, for `m ⊣ Δ`, of the inverse of `iotaL : m ≫ T ≅ (T ⊗ 1) ≫ m`, so
it carries every pair of cells which `iotaL` carries.

## Main definitions

* `BordismPresentation.Planar.turnAssoc`: the mate of the associator between the right adjoints.
* `BordismPresentation.Planar.torusComul`: `T ≫ Δ ≅ Δ ≫ (T ⊗ 1)`.

## Main results

* `torusComul_segmentTwist`, `torusComul_natural`: the cells it carries.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Planar

section Mate

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {m : b ⟶ a} {d : a ⟶ b}
  (adj : Bicategory.Adjunction m d)

/-- Mates of squares carry the cells which the squares carry. -/
theorem mate_natural {g₁ g₂ : b ⟶ b} {h₁ h₂ : a ⟶ a} (σ₁ : g₁ ≫ m ⟶ m ≫ h₁)
    (σ₂ : g₂ ≫ m ⟶ m ≫ h₂) (y : g₁ ⟶ g₂) (x : h₁ ⟶ h₂) (h : y ▷ m ≫ σ₂ = σ₁ ≫ m ◁ x) :
    d ◁ y ≫ mateEquiv adj adj σ₂ = mateEquiv adj adj σ₁ ≫ x ▷ d := by
  simp only [mateEquiv_apply']
  calc _ = 𝟙 _ ⊗≫ d ◁ (y ▷ 𝟙 b ≫ g₂ ◁ adj.unit) ⊗≫ d ◁ σ₂ ▷ d ⊗≫ adj.counit ▷ h₂ ▷ d ⊗≫
        𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ d ◁ g₁ ◁ adj.unit ⊗≫ d ◁ (y ▷ m ≫ σ₂) ▷ d ⊗≫ adj.counit ▷ h₂ ▷ d ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ d ◁ g₁ ◁ adj.unit ⊗≫ d ◁ σ₁ ▷ d ⊗≫
        ((d ≫ m) ◁ x ≫ adj.counit ▷ h₂) ▷ d ⊗≫ 𝟙 _ := by
        rw [h]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end Mate

section Turn

variable {B : Type u} [Bicategory.{w, v} B] {a b s t : B} {m : b ⟶ a} {d : a ⟶ b}
  {dr : b ⟶ s} {mr : s ⟶ b} {dl : b ⟶ t} {ml : t ⟶ b} {a₀ : s ⟶ t} {a₁ : t ⟶ s}
  (adj : Bicategory.Adjunction m d) (adjr : Bicategory.Adjunction mr dr)
  (adjl : Bicategory.Adjunction ml dl) (adja : Bicategory.Adjunction a₀ a₁)
  (α : mr ≫ m ≅ a₀ ≫ ml ≫ m)

/-- The mate of an associator between the composites of right adjoints. -/
def turnAssoc : (d ≫ dl) ≫ a₁ ≅ d ≫ dr :=
  conjugateIsoEquiv (adja.comp (adjl.comp adj)) (adjr.comp adj) α

/-- The square of a multiplication and a torus made by an associator and a seam. -/
def turnSquare : (dr ≫ mr) ≫ m ⟶ m ≫ d ≫ m :=
  𝟙 _ ⊗≫ dr ◁ α.hom ⊗≫ closeSeam adj.unit adjr.counit α.inv ▷ m ⊗≫ 𝟙 _

/-- The seam closed on the other side of the associator. -/
def turnSeam : dl ≫ a₁ ≫ mr ⟶ m ≫ d :=
  closeSeam adj.unit adjl.counit (𝟙 _ ⊗≫ a₁ ◁ α.hom ⊗≫ adja.counit ▷ (ml ≫ m) ⊗≫ 𝟙 _)

/-- The mate of the square is the seam after the mate of the associator. -/
theorem turnAssoc_mate :
    𝟙 _ ⊗≫ (turnAssoc adj adjr adjl adja α).hom ▷ mr ⊗≫
        mateEquiv adj adj (turnSquare adj adjr α) =
      𝟙 (((d ≫ dl) ≫ a₁) ≫ mr) ⊗≫ d ◁ turnSeam adj adjl adja α ⊗≫ 𝟙 ((d ≫ m) ≫ d) := by
  let t : (d ≫ dl) ≫ a₁ ⟶ d ≫ dr := (turnAssoc adj adjr adjl adja α).hom
  let X : mr ⟶ (mr ≫ m) ≫ d ≫ m ≫ d :=
    𝟙 _ ⊗≫ mr ◁ adj.unit ⊗≫ α.hom ▷ d ⊗≫ (a₀ ≫ ml) ◁ adj.unit ▷ (m ≫ d) ⊗≫
      α.inv ▷ (d ≫ m ≫ d) ⊗≫ 𝟙 _
  have ht : t ▷ (mr ≫ m) ≫ (adjr.comp adj).counit =
      ((d ≫ dl) ≫ a₁) ◁ α.hom ≫ (adja.comp (adjl.comp adj)).counit :=
    conjugateEquiv_counit _ _ _
  calc _ = 𝟙 _ ⊗≫ (t ▷ mr ≫ (d ≫ dr) ◁ X) ⊗≫
        (adjr.comp adj).counit ▷ (d ≫ m ≫ d) ⊗≫ 𝟙 _ := by
        simp only [mateEquiv_apply', turnSquare, closeSeam, X, t, Bicategory.Adjunction.comp,
          Bicategory.Adjunction.compCounit]
        bicategory
    _ = 𝟙 _ ⊗≫ ((d ≫ dl) ≫ a₁) ◁ X ⊗≫
        (t ▷ (mr ≫ m) ≫ (adjr.comp adj).counit) ▷ (d ≫ m ≫ d) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((d ≫ dl) ≫ a₁) ◁ (mr ◁ adj.unit ⊗≫ α.hom ▷ d ⊗≫
          (a₀ ≫ ml) ◁ adj.unit ▷ (m ≫ d) ⊗≫ (α.inv ≫ α.hom) ▷ (d ≫ m ≫ d)) ⊗≫
        (adja.comp (adjl.comp adj)).counit ▷ (d ≫ m ≫ d) ⊗≫ 𝟙 _ := by
        rw [ht]; simp only [X]; bicategory
    _ = 𝟙 _ ⊗≫ ((d ≫ dl) ≫ a₁) ◁ (mr ◁ adj.unit ⊗≫ α.hom ▷ d) ⊗≫
        d ◁ (((dl ≫ a₁) ≫ a₀ ≫ ml) ◁ (adj.unit ▷ (m ≫ d)) ≫
          (𝟙 _ ⊗≫ dl ◁ adja.counit ▷ ml ⊗≫ adjl.counit ⊗≫ 𝟙 (𝟙 b)) ▷ ((m ≫ d) ≫ m ≫ d)) ⊗≫
        adj.counit ▷ (d ≫ m ≫ d) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]
        simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit]
        bicategory
    _ = 𝟙 _ ⊗≫ d ◁ ((dl ≫ a₁ ≫ mr) ◁ adj.unit ⊗≫ dl ◁ a₁ ◁ α.hom ▷ d ⊗≫
          dl ◁ adja.counit ▷ (ml ≫ m) ▷ d ⊗≫ adjl.counit ▷ (m ≫ d)) ⊗≫
        rightZigzag adj.unit adj.counit ▷ (m ≫ d) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [rightZigzag]; bicategory
    _ = _ := by
        rw [adj.right_triangle]; simp only [turnSeam, closeSeam]; bicategory

end Turn

section Torus

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

open MappingClass

/-- The mate of the associator, between the right adjoints of the two triple products. -/
def comulAssoc (hB : D.BiadjointLaw) :
    (D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul) ≫
        N.monoidal.assocInvApp D.obj D.obj D.obj ≅
      D.comul ≫ N.monoidal.tensorHom D.comul (𝟙 D.obj) :=
  turnAssoc (mulAdjunction D hB)
    (rightTensorAdjunction N.monoidal.toTensorAssociator (mulAdjunction D hB) D.obj)
    (leftTensorAdjunction N.monoidal.toTensorAssociator D.obj (mulAdjunction D hB))
    (N.monoidal.assocAdjunction D.obj D.obj D.obj) D.assoc

/-- The left Frobeniusator is the seam closed on the left of the associator. -/
theorem frobeniusatorLeft_eq_turnSeam (hB : D.BiadjointLaw) :
    D.frobeniusatorLeft = turnSeam (mulAdjunction D hB)
      (leftTensorAdjunction N.monoidal.toTensorAssociator D.obj (mulAdjunction D hB))
      (N.monoidal.assocAdjunction D.obj D.obj D.obj) D.assoc := by
  rw [frobeniusatorLeft_eq_closeSeam]
  simp only [turnSeam, closeSeam, Pseudomonoid.assocInv, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv,
    show (N.monoidal.assocAdjunction D.obj D.obj D.obj).counit =
      (N.monoidal.assocCounitIso D.obj D.obj D.obj).hom from rfl]
  simp only [mulAdjunction, leftTensorAdjunction]
  bicategory

/-- `T ≫ Δ ≅ Δ ≫ (T ⊗ 1)`, by the left Frobeniusator and the mate of the associator. -/
def torusComul (h : D.IsRibbon) :
    torus D ≫ D.comul ≅ D.comul ≫ N.monoidal.tensorHom (torus D) (𝟙 D.obj) :=
  α_ _ _ _ ≪≫ whiskerLeftIso D.comul (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h)).symm ≪≫
    (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (comulAssoc D (biadjointLaw_of_isRibbon h)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso D.comul (N.monoidal.tensorCompRight D.comul D.mul D.obj).symm

/-- The inverse of `torusComul` is the mate of the inverse of `iotaL`. -/
theorem torusComul_inv (h : D.IsRibbon) :
    (torusComul D h).inv =
      mateEquiv (mulAdjunction D (biadjointLaw_of_isRibbon h))
          (mulAdjunction D (biadjointLaw_of_isRibbon h))
        (iotaL h).inv := by
  have hB := biadjointLaw_of_isRibbon h
  have hR := rigidityLaw_of_isRibbon h
  let adjr := rightTensorAdjunction N.monoidal.toTensorAssociator (mulAdjunction D hB) D.obj
  have hs : (iotaL h).inv = (N.monoidal.tensorCompRight D.comul D.mul D.obj).hom ▷ D.mul ≫
      turnSquare (mulAdjunction D hB) adjr D.assoc := by
    simp only [iotaL, slide, frobeniusatorRightIso, turnSquare, frobeniusatorRight_eq_closeSeam,
      adjr, mulAdjunction, rightTensorAdjunction, Iso.trans_inv, whiskerRightIso_inv,
      Iso.symm_inv, whiskerLeftIso_inv]
    bicategory
  have hn : mateEquiv (mulAdjunction D hB) (mulAdjunction D hB) (iotaL h).inv =
      D.comul ◁ (N.monoidal.tensorCompRight D.comul D.mul D.obj).hom ≫
        mateEquiv (mulAdjunction D hB) (mulAdjunction D hB)
          (turnSquare (mulAdjunction D hB) adjr D.assoc) := by
    have e := mate_natural (mulAdjunction D hB) (iotaL h).inv
      (turnSquare (mulAdjunction D hB) adjr D.assoc)
      (N.monoidal.tensorCompRight D.comul D.mul D.obj).hom (𝟙 _) (by rw [hs]; simp)
    rw [e]
    simp
  have key := turnAssoc_mate (mulAdjunction D hB) adjr
    (leftTensorAdjunction N.monoidal.toTensorAssociator D.obj (mulAdjunction D hB))
    (N.monoidal.assocAdjunction D.obj D.obj D.obj) D.assoc
  rw [← frobeniusatorLeft_eq_turnSeam D hB] at key
  rw [← cancel_epi (torusComul D h).hom, Iso.hom_inv_id, hn]
  simp only [torusComul, frobeniusatorLeftIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_inv_hom_assoc]
  symm
  calc _ = 𝟙 _ ⊗≫ D.comul ◁ D.frobeniusatorLeftInv ⊗≫
        (𝟙 (((D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul) ≫
            N.monoidal.assocInvApp D.obj D.obj D.obj) ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ⊗≫
          (comulAssoc D hB).hom ▷ N.monoidal.tensorHom D.mul (𝟙 D.obj) ⊗≫
            mateEquiv (mulAdjunction D hB) (mulAdjunction D hB)
              (turnSquare (mulAdjunction D hB) adjr D.assoc)) := by bicategory
    _ = 𝟙 _ ⊗≫ D.comul ◁ (D.frobeniusatorLeftInv ≫ D.frobeniusatorLeft) ⊗≫ 𝟙 _ := by
        rw [show (comulAssoc D hB).hom = (turnAssoc (mulAdjunction D hB) adjr
          (leftTensorAdjunction N.monoidal.toTensorAssociator D.obj (mulAdjunction D hB))
          (N.monoidal.assocAdjunction D.obj D.obj D.obj) D.assoc).hom from rfl, key]
        bicategory
    _ = _ := by rw [hR.1.2]; bicategory

/-- The twist II at the source becomes the twist of the right tube next to the identity. -/
theorem torusComul_segmentTwist (h : D.IsRibbon) :
    (α_ D.comul D.mul D.comul).hom ≫ D.comul ◁ (segmentTwist D h).hom ≫
        (α_ D.comul D.mul D.comul).inv ≫ (torusComul D h).hom =
      (torusComul D h).hom ≫
        D.comul ◁ tensorMap₂ N.monoidal.tensor (rightTube D).hom (𝟙 (𝟙 D.obj)) := by
  have hθ : tensorMap₂ N.monoidal.tensor (rightTube D).hom (𝟙 (𝟙 D.obj)) =
      (N.monoidal.tensorCompRight D.comul D.mul D.obj).hom ≫
        N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁
          inLoop (pairLoop _ (pairLoop _ (𝟙 _) D.twist.hom) (𝟙 _))
            (N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
        (N.monoidal.tensorCompRight D.comul D.mul D.obj).inv := by
    rw [← tensorMap₂_inLoop_left, ← tensorMap₂_whiskerLeft_left]
    rfl
  have hm : D.middleCircle D.twist.hom = (α_ _ _ _).inv ≫
      outLoop (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
          N.monoidal.assocInvApp D.obj D.obj D.obj)
        (pairLoop _ (pairLoop _ (𝟙 _) D.twist.hom) (𝟙 _)) ▷
          N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ (α_ _ _ _).hom := by
    simp only [ModularObjectData.middleCircle, outLoop]
    change _ = _ ≫ (_ ≫ _ ◁ pairLoop _ (pairLoop _ _ _) _ ≫ _) ▷ _ ≫ _
    bicategory
  have hc := outLoop_natural (comulAssoc D (biadjointLaw_of_isRibbon h)).hom
    (pairLoop N.monoidal.toTensorAssociator
      (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.hom) (𝟙 _))
  rw [hθ, segmentTwist_hom, ModularObjectData.dehnTwistII]
  simp only [torusComul, frobeniusatorLeftIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp]
  rw [← whiskerLeft_comp_assoc D.comul D.frobeniusatorLeft, (rigidityLaw_of_isRibbon h).1.1, hm]
  rw [whiskerLeft_inv_hom_assoc, ← outLoop_whiskerRight]
  simp only [whiskerLeft_id, Category.id_comp, whiskerLeft_comp, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ D.comul ◁ D.frobeniusatorLeftInv ⊗≫
        (outLoop ((D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul) ≫
            N.monoidal.assocInvApp D.obj D.obj D.obj)
          (pairLoop N.monoidal.toTensorAssociator
            (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.hom) (𝟙 _)) ≫
          (comulAssoc D (biadjointLaw_of_isRibbon h)).hom) ▷ N.monoidal.tensorHom D.mul (𝟙 D.obj) ⊗≫
          D.comul ◁ (N.monoidal.tensorCompRight D.comul D.mul D.obj).inv := by
        simp only [outLoop_comp₂]; bicategory
    _ = _ := by rw [hc]; simp only [outLoop_comp₂]; bicategory

/-- Cells carried by `iotaL` are carried by `torusComul`. -/
theorem torusComul_natural (h : D.IsRibbon) (x : torus D ⟶ torus D)
    (y : N.monoidal.tensorHom (torus D) (𝟙 D.obj) ⟶ N.monoidal.tensorHom (torus D) (𝟙 D.obj))
    (hxy : D.mul ◁ x ≫ (iotaL h).hom = (iotaL h).hom ≫ y ▷ D.mul) :
    x ▷ D.comul ≫ (torusComul D h).hom = (torusComul D h).hom ≫ D.comul ◁ y := by
  have e : y ▷ D.mul ≫ (iotaL h).inv = (iotaL h).inv ≫ D.mul ◁ x := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hxy]; simp
  rw [← Iso.eq_comp_inv, Category.assoc, torusComul_inv D h,
    mate_natural _ _ _ y x e, ← torusComul_inv D h, Iso.hom_inv_id_assoc]

end Torus

end BordismPresentation.Planar
