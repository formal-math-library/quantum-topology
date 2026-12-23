/-
The hexagon equations of the image of a braided pseudomonoid.
-/
import Canon.Lemmas.Bicategory.CompositeHomomorphismBHA2
import Canon.Lemmas.Bicategory.PseudomonoidHexagon
import Canon.Lemmas.Bicategory.PseudomonoidImagePentagon

/-!
# The hexagon equations of the image of a braided pseudomonoid

The squares of the hexagon equations of the image are the pastings of the squares of a braided
monoidal homomorphism, in its axioms (BHA1) and (BHA2), with the images of the squares of the
pseudomonoid.

## Main results

* `BraidedMonoidalHomomorphismData.hexagonLaw_image`: for components that satisfy (BHA1).
* `BraidedMonoidalHomomorphismData.hexagonLaw'_image`: for components that satisfy (BHA2).
* `BraidedMonoidalHomomorphism.hexagonLaw_image`, `BraidedMonoidalHomomorphism.hexagonLaw'_image`:
  for a braided monoidal homomorphism.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section UnitLeg

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u} [Bicategory.{w, v} D] (F : B ⥤ᵖ D)
  {b : B} {a₀ a₁ a₂ a₃ : D} {p₁ : a₀ ⟶ a₁} {p₂ : a₁ ⟶ a₂} {p₃ : a₂ ⟶ a₃} {x₀ : a₀ ⟶ F.obj b}
  {x₁ : a₁ ⟶ F.obj b} {x₂ : a₂ ⟶ F.obj b} {x₃ : a₃ ⟶ F.obj b}

/-- Three pasted squares commute with their pasting after the change of the right legs. -/
theorem legsComm_unitLeg₃ (n₁ : p₁ ≫ x₁ ≅ x₀ ≫ F.map (𝟙 b)) (n₂ : p₂ ≫ x₂ ≅ x₁ ≫ F.map (𝟙 b))
    (n₃ : p₃ ≫ x₃ ≅ x₂ ≫ F.map (𝟙 b)) :
    LegsComm (sqVPaste n₁ (sqVPaste n₂ n₃))
      (sqVPaste (unitLeg F n₁) (sqVPaste (unitLeg F n₂) (unitLeg F n₃)))
      (Iso.refl (p₁ ≫ p₂ ≫ p₃)).hom
      (whiskerRightIso (F.mapId b) _ ≪≫ whiskerLeftIso _
        (whiskerRightIso (F.mapId b) _ ≪≫ whiskerLeftIso _ (F.mapId b))).hom := by
  simpa using (legsComm_unitLeg F n₁).sqVPaste
    ((legsComm_unitLeg F n₂).sqVPaste (legsComm_unitLeg F n₃))

/-- A relation between legs of two pastings of three squares with images of identities as right
legs, after the change of these legs. -/
theorem legsComm_unitLegs₃ {c₁ c₂ : D} {q₁ : a₀ ⟶ c₁} {q₂ : c₁ ⟶ c₂} {q₃ : c₂ ⟶ a₃}
    {y₁ : c₁ ⟶ F.obj b} {y₂ : c₂ ⟶ F.obj b} {n₁ : p₁ ≫ x₁ ≅ x₀ ≫ F.map (𝟙 b)}
    {n₂ : p₂ ≫ x₂ ≅ x₁ ≫ F.map (𝟙 b)} {n₃ : p₃ ≫ x₃ ≅ x₂ ≫ F.map (𝟙 b)}
    {m₁ : q₁ ≫ y₁ ≅ x₀ ≫ F.map (𝟙 b)} {m₂ : q₂ ≫ y₂ ≅ y₁ ≫ F.map (𝟙 b)}
    {m₃ : q₃ ≫ x₃ ≅ y₂ ≫ F.map (𝟙 b)} {s : p₁ ≫ p₂ ≫ p₃ ⟶ q₁ ≫ q₂ ≫ q₃}
    (h : LegsComm (sqVPaste n₁ (sqVPaste n₂ n₃)) (sqVPaste m₁ (sqVPaste m₂ m₃)) s (𝟙 _)) :
    LegsComm (sqVPaste (unitLeg F n₁) (sqVPaste (unitLeg F n₂) (unitLeg F n₃)))
      (sqVPaste (unitLeg F m₁) (sqVPaste (unitLeg F m₂) (unitLeg F m₃))) s (𝟙 _) := by
  have h' := ((legsComm_unitLeg₃ F n₁ n₂ n₃).inv _ _).comp (h.comp (legsComm_unitLeg₃ F m₁ m₂ m₃))
  rw [Category.id_comp, Iso.inv_hom_id] at h'
  simpa using h'

/-- A relation between legs of two pastings of three squares, pasted with the image of such a
relation between squares with identities as right legs. -/
theorem legsComm_pasteNat_image₃ {c₁ c₂ : D} {q₁ : a₀ ⟶ c₁} {q₂ : c₁ ⟶ c₂} {q₃ : c₂ ⟶ a₃}
    {d₀ d₁ d₂ d₃ e₁ e₂ : B} {p₁' : d₀ ⟶ d₁} {p₂' : d₁ ⟶ d₂} {p₃' : d₂ ⟶ d₃} {q₁' : d₀ ⟶ e₁}
    {q₂' : e₁ ⟶ e₂} {q₃' : e₂ ⟶ d₃} {X₀ : a₀ ⟶ F.obj d₀} {X₁ : a₁ ⟶ F.obj d₁}
    {X₂ : a₂ ⟶ F.obj d₂} {X₃ : a₃ ⟶ F.obj d₃} {Y₁ : c₁ ⟶ F.obj e₁} {Y₂ : c₂ ⟶ F.obj e₂}
    {Z₀ : d₀ ⟶ b} {Z₁ : d₁ ⟶ b} {Z₂ : d₂ ⟶ b} {Z₃ : d₃ ⟶ b} {W₁ : e₁ ⟶ b} {W₂ : e₂ ⟶ b}
    {n₁ : p₁ ≫ X₁ ≅ X₀ ≫ F.map p₁'} {n₂ : p₂ ≫ X₂ ≅ X₁ ≫ F.map p₂'}
    {n₃ : p₃ ≫ X₃ ≅ X₂ ≫ F.map p₃'} {m₁ : q₁ ≫ Y₁ ≅ X₀ ≫ F.map q₁'}
    {m₂ : q₂ ≫ Y₂ ≅ Y₁ ≫ F.map q₂'} {m₃ : q₃ ≫ X₃ ≅ Y₂ ≫ F.map q₃'}
    {n₁' : p₁' ≫ Z₁ ≅ Z₀ ≫ 𝟙 b} {n₂' : p₂' ≫ Z₂ ≅ Z₁ ≫ 𝟙 b} {n₃' : p₃' ≫ Z₃ ≅ Z₂ ≫ 𝟙 b}
    {m₁' : q₁' ≫ W₁ ≅ Z₀ ≫ 𝟙 b} {m₂' : q₂' ≫ W₂ ≅ W₁ ≫ 𝟙 b} {m₃' : q₃' ≫ Z₃ ≅ W₂ ≫ 𝟙 b}
    {s : p₁ ≫ p₂ ≫ p₃ ⟶ q₁ ≫ q₂ ≫ q₃} {t : p₁' ≫ p₂' ≫ p₃' ≅ q₁' ≫ q₂' ≫ q₃'}
    (h : LegsComm (sqVPaste n₁ (sqVPaste n₂ n₃)) (sqVPaste m₁ (sqVPaste m₂ m₃)) s
      ((F.mapComp₃ p₁' p₂' p₃').symm ≪≫ F.map₂Iso t ≪≫ F.mapComp₃ q₁' q₂' q₃').hom)
    (h' : LegsComm (sqVPaste n₁' (sqVPaste n₂' n₃')) (sqVPaste m₁' (sqVPaste m₂' m₃')) t.hom
      (𝟙 _)) :
    LegsComm
      (sqVPaste (unitLeg F (pasteNat n₁ (F.mapSquare n₁')))
        (sqVPaste (unitLeg F (pasteNat n₂ (F.mapSquare n₂')))
          (unitLeg F (pasteNat n₃ (F.mapSquare n₃')))))
      (sqVPaste (unitLeg F (pasteNat m₁ (F.mapSquare m₁')))
        (sqVPaste (unitLeg F (pasteNat m₂ (F.mapSquare m₂')))
          (unitLeg F (pasteNat m₃ (F.mapSquare m₃'))))) s (𝟙 _) := by
  have hM := (F.mapSquare_sqVPaste₃ _ _ _).comp ((F.mapSquare_legsComm h').comp
    (LegsComm.inv (F.mapComp₃ _ _ _).symm (F.mapComp₃ _ _ _).symm (F.mapSquare_sqVPaste₃ _ _ _)))
  have hp : LegsComm _ _ _ _ := SymBicatComp.core_pasteNat_natural _ _ _ h hM
  rw [pasteNat_sqVPaste, pasteNat_sqVPaste, pasteNat_sqVPaste, pasteNat_sqVPaste] at hp
  refine legsComm_unitLegs₃ F ?_
  simpa using hp

/-- The mate of a square with the identity as right leg, with the image of an identity as right
leg. -/
theorem unitLeg_mateSquare {a a' : D} {l : a ⟶ a'} {r : a' ⟶ a} {X : a ⟶ F.obj b}
    {X' : a' ⟶ F.obj b} (ε : r ≫ l ≅ 𝟙 a') (n : l ≫ X' ≅ X ≫ 𝟙 (F.obj b)) :
    unitLeg F (mateSquare (F.mapUnitIso (λ_ (𝟙 b)).symm) ε (imageLeg F n)) =
      mateSquare (λ_ (𝟙 (F.obj b))).symm ε n := by
  have hη : (F.mapUnitIso (λ_ (𝟙 b)).symm).hom =
      (λ_ _).inv ≫ 𝟙 _ ◁ (F.mapId b).inv ≫ (F.mapId b).inv ▷ F.map (𝟙 b) := by
    simp only [Pseudofunctor.mapUnitIso, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom]
    rw [Pseudofunctor.mapComp_id_left_hom, ← F.map₂_comp_assoc, Iso.inv_hom_id, F.map₂_id,
      Category.id_comp, leftUnitor_inv_naturality_assoc]
  ext
  simp only [unitLeg, mateSquare, imageLeg, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, hη]
  calc
    _ = 𝟙 _ ⊗≫ r ◁ X ◁ (𝟙 _ ◁ (F.mapId b).inv ≫
          ((F.mapId b).inv ≫ (F.mapId b).hom) ▷ F.map (𝟙 b)) ⊗≫ r ◁ n.inv ▷ F.map (𝟙 b) ⊗≫
          (ε.hom ▷ (X' ≫ F.map (𝟙 b)) ≫ 𝟙 _ ◁ X' ◁ (F.mapId b).hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ r ◁ X ◁ 𝟙 _ ◁ (F.mapId b).inv ⊗≫ r ◁ (n.inv ▷ F.map (𝟙 b) ≫
          (l ≫ X') ◁ (F.mapId b).hom) ⊗≫ ε.hom ▷ (X' ≫ 𝟙 _) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ r ◁ X ◁ 𝟙 _ ◁ ((F.mapId b).inv ≫ (F.mapId b).hom) ⊗≫ r ◁ n.inv ▷ 𝟙 _ ⊗≫
          ε.hom ▷ (X' ≫ 𝟙 _) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end UnitLeg

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {C : MonoidalBicategory M} {C' : MonoidalBicategory M'}
  {Br : BraidedMonoidalBicategory C.toTensorAssociator C.pentagonator C.associahedron
    C.tensorUnit C.twoUnitors}
  {Br' : BraidedMonoidalBicategory C'.toTensorAssociator C'.pentagonator C'.associahedron
    C'.tensorUnit C'.twoUnitors}

namespace PseudomonoidImage

open PseudomonoidSquares MonoidalHomomorphismData

/-- The square of a braiding pasted with an image, over plain cells. -/
theorem core_braidSquare {D : Type*} [Bicategory D] (F : M ⥤ᵖ D) {Q Q' : D} {X Y : M}
    {b' : Q ⟶ Q'} {χ : Q' ⟶ F.obj X} {χ' : Q ⟶ F.obj X} {b : X ⟶ X} {m : X ⟶ Y}
    (u : b' ≫ χ ≅ χ' ≫ F.map b) (c : m ≅ b ≫ m) :
    pasteNat u (F.mapSquare (c.symm ≪≫ (ρ_ m).symm)) =
      imageLeg F ((whiskerLeftIso χ' (F.map₂Iso c ≪≫ F.mapComp b m) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso u.symm (F.map m) ≪≫ α_ _ _ _).symm ≪≫ (ρ_ _).symm) := by
  have hρ : F.map₂ (ρ_ m).inv ≫ (F.mapComp m (𝟙 Y)).hom =
      (ρ_ (F.map m)).inv ≫ F.map m ◁ (F.mapId Y).inv := by
    rw [← cancel_epi (F.map₂ (ρ_ m).hom), F.map₂_hom_inv_assoc,
      Pseudofunctor.map₂_right_unitor]
    simp
  ext
  simp only [imageLeg, pasteNat, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    PrelaxFunctor.map₂_comp, Category.assoc, hρ]
  simp

variable (K : BraidedMonoidalHomomorphismData Br Br') (P : Pseudomonoid C)
  (c : P.mul ≅ Br.braiding.bApp P.carrier P.carrier ≫ P.mul)

/-- The square of the braiding of the image is the pasting of `u` with the image of the square of
the braiding. -/
theorem braidSquare_image :
    pasteNat (K.u P.carrier P.carrier) (K.mapSquare (braidSquare P.mul c)) =
      imageLeg K.toPseudofunctor
        (braidSquare (mul K.toMonoidalHomomorphismData P)
          (TensorComparison.mapBraid K.χ.hom K.u c)) :=
  core_braidSquare K.toPseudofunctor (K.u P.carrier P.carrier) c

/-- The square of `c ⊗ 1` of the image is the pasting of that of `u ⊗ 1` with the image of that
of `c ⊗ 1`. -/
theorem braidLeft_image :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.braidLeft P.carrier P.carrier P.carrier)
          (K.mapSquare (braidLeft P.mul c))))
      (braidLeft (mul K.toMonoidalHomomorphismData P) (TensorComparison.mapBraid K.χ.hom K.u c))
      (leftEnd K.toMonoidalHomomorphismData P).hom
      (leftEnd K.toMonoidalHomomorphismData P).hom := by
  have h := mulSquare_image K.toMonoidalHomomorphismData P
    (σK := K.u P.carrier P.carrier) (σH := braidSquare P.mul c) (e₁ := Iso.refl _)
    (e₁' := Iso.refl _) (σc := imageLeg K.toPseudofunctor
        (braidSquare (mul K.toMonoidalHomomorphismData P)
          (TensorComparison.mapBraid K.χ.hom K.u c)))
    (braidSquare_image K P c ▸ SquareComm.refl _)
    (idSquare_image K.toMonoidalHomomorphismData P)
  rw [unitLeg_imageLeg, unitLeg_imageLeg] at h
  rw [leftEnd_eq]
  exact h

/-- The square of `1 ⊗ c` of the image is the pasting of that of `1 ⊗ u` with the image of that
of `1 ⊗ c`. -/
theorem braidRight_image :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.braidRight P.carrier P.carrier P.carrier)
          (K.mapSquare (braidRight P.mul c))))
      (braidRight (mul K.toMonoidalHomomorphismData P) (TensorComparison.mapBraid K.χ.hom K.u c))
      (rightEnd K.toMonoidalHomomorphismData P).hom
      (rightEnd K.toMonoidalHomomorphismData P).hom := by
  have h := mulSquare_image K.toMonoidalHomomorphismData P
    (τK := K.u P.carrier P.carrier) (τH := braidSquare P.mul c) (e₂ := Iso.refl _)
    (e₂' := Iso.refl _) (τc := imageLeg K.toPseudofunctor
        (braidSquare (mul K.toMonoidalHomomorphismData P)
          (TensorComparison.mapBraid K.χ.hom K.u c)))
    (idSquare_image K.toMonoidalHomomorphismData P)
    (braidSquare_image K P c ▸ SquareComm.refl _)
  rw [unitLeg_imageLeg, unitLeg_imageLeg] at h
  rw [rightEnd_eq]
  exact h

/-- The square of `c` on the braiding of `A` with `A ⊗ A` for the image is the pasting of that of
`u` with the image of that of `c`. -/
theorem braidOuter_image :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.braidOuter P.carrier P.carrier P.carrier)
          (K.mapSquare (braidOuter P.mul c))))
      (braidOuter (mul K.toMonoidalHomomorphismData P) (TensorComparison.mapBraid K.χ.hom K.u c))
      (rightEnd K.toMonoidalHomomorphismData P).hom
      (leftEnd K.toMonoidalHomomorphismData P).hom := by
  have h₀ := SquareComm.transpose (Br'.braiding.bNat (K.map (𝟙 P.carrier)) (K.map P.mul))
    (tensorComparisonNat K.χ.hom P.mul (𝟙 P.carrier))
    (tensorComparisonNat K.χ.hom (𝟙 P.carrier) P.mul)
    (K.mapSquare (Br.braiding.bNat (𝟙 P.carrier) P.mul)) (K.u _ _) (K.u _ _)
    (K.u_naturality (𝟙 P.carrier) P.mul)
  erw [← K.toPseudofunctor.mapSquare_symm] at h₀
  have h : SquareComm
      (pasteNat (K.braidOuter P.carrier P.carrier P.carrier)
        (K.mapSquare (braidOuter P.mul c)))
      (pasteNat (Br'.braiding.bNat (𝟙 (K.obj P.carrier))
          (mul K.toMonoidalHomomorphismData P)).symm
        (pasteNat (K.u P.carrier P.carrier) (K.mapSquare (braidSquare P.mul c))))
      (rightEnd K.toMonoidalHomomorphismData P).hom
      (leftEnd K.toMonoidalHomomorphismData P).hom :=
    (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    (SquareComm.whiskerLeft _ ((SquareComm.associator_inv _ _ _).comp <|
      (h₀.whiskerRight _).comp (SquareComm.associator_hom _ _ _))).comp <|
    (SquareComm.associator_inv _ _ _).comp <|
    SquareComm.whiskerRight (SymBicatComp.bNat_symm_squareComm Br'.braiding _ _
      (idEnd K.toMonoidalHomomorphismData P) (Iso.refl _)) _
  have h' := h.unitLeg K.toPseudofunctor
  rw [unitLeg_pasteNat K.toPseudofunctor (Br'.braiding.bNat _ _).symm, braidSquare_image] at h'
  erw [unitLeg_imageLeg] at h'
  exact h'

/-- The square of `c` on the braiding of `A ⊗ A` with `A` for the image is the pasting of that of
`u` with the image of that of `c`. -/
theorem braidOuterLeft_image :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.braidOuterLeft P.carrier P.carrier P.carrier)
          (K.mapSquare (braidOuterLeft P.mul c))))
      (braidOuterLeft (mul K.toMonoidalHomomorphismData P)
        (TensorComparison.mapBraid K.χ.hom K.u c))
      (leftEnd K.toMonoidalHomomorphismData P).hom
      (rightEnd K.toMonoidalHomomorphismData P).hom := by
  have h₀ := SquareComm.transpose (Br'.braiding.bNat (K.map P.mul) (K.map (𝟙 P.carrier)))
    (tensorComparisonNat K.χ.hom (𝟙 P.carrier) P.mul)
    (tensorComparisonNat K.χ.hom P.mul (𝟙 P.carrier))
    (K.mapSquare (Br.braiding.bNat P.mul (𝟙 P.carrier))) (K.u _ _) (K.u _ _)
    (K.u_naturality P.mul (𝟙 P.carrier))
  erw [← K.toPseudofunctor.mapSquare_symm] at h₀
  have h : SquareComm
      (pasteNat (K.braidOuterLeft P.carrier P.carrier P.carrier)
        (K.mapSquare (braidOuterLeft P.mul c)))
      (pasteNat (Br'.braiding.bNat (mul K.toMonoidalHomomorphismData P)
          (𝟙 (K.obj P.carrier))).symm
        (pasteNat (K.u P.carrier P.carrier) (K.mapSquare (braidSquare P.mul c))))
      (leftEnd K.toMonoidalHomomorphismData P).hom
      (rightEnd K.toMonoidalHomomorphismData P).hom :=
    (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    (SquareComm.whiskerLeft _ ((SquareComm.associator_inv _ _ _).comp <|
      (h₀.whiskerRight _).comp (SquareComm.associator_hom _ _ _))).comp <|
    (SquareComm.associator_inv _ _ _).comp <|
    SquareComm.whiskerRight (SymBicatComp.bNat_symm_squareComm Br'.braiding _ _
      (Iso.refl _) (idEnd K.toMonoidalHomomorphismData P)) _
  have h' := h.unitLeg K.toPseudofunctor
  rw [unitLeg_pasteNat K.toPseudofunctor (Br'.braiding.bNat _ _).symm, braidSquare_image] at h'
  erw [unitLeg_imageLeg] at h'
  exact h'

/-- The square of the inverse associator of the image is the pasting of that of `ω*` with the
image of that of the inverse associator. -/
theorem assocInvSquare_image :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.ωStarSquare P.carrier P.carrier P.carrier)
          (K.mapSquare (assocInvSquare P.mul P.assoc))))
      (assocInvSquare (mul K.toMonoidalHomomorphismData P)
        (TensorComparison.mapAssoc K.χ.hom P K.ω))
      (rightEnd K.toMonoidalHomomorphismData P).hom
      (leftEnd K.toMonoidalHomomorphismData P).hom := by
  rw [BraidedMonoidalHomomorphismData.ωStarSquare_eq, assocInvSquare_eq, assocInvSquare_eq,
    Pseudofunctor.mapSquare_mateSquare, ← unitLeg_mateSquare K.toPseudofunctor]
  exact (SquareComm.pasteNat_mateSquare _ _
    (K.toPseudofunctor.mapAdjunction
      (C.assocAdjunction P.carrier P.carrier P.carrier)).left_triangle rfl _
    (assocSquare_image K.toMonoidalHomomorphismData P)).unitLeg K.toPseudofunctor

end PseudomonoidImage

open PseudomonoidImage PseudomonoidSquares

/-- The image of a braiding with the hexagon equation for one factor braided past two, under
components with (BHA1), satisfies this equation. -/
theorem BraidedMonoidalHomomorphismData.hexagonLaw_image
    (K : BraidedMonoidalHomomorphismData Br Br') (hK : K.BHA1) (P : Pseudomonoid C)
    (c : P.mul ≅ Br.braiding.bApp P.carrier P.carrier ≫ P.mul)
    (h : BalancedPseudomonoid.HexagonLaw Br.hexagonators P.mul P.assoc c) :
    BalancedPseudomonoid.HexagonLaw Br'.hexagonators (TensorComparison.mapMul K.χ.hom P)
      (TensorComparison.mapAssoc K.χ.hom P K.ω) (TensorComparison.mapBraid K.χ.hom K.u c) := by
  refine (hexagonLaw_iff_legsComm _ _ _ _).2 ?_
  have h' := legsComm_pasteNat_image₃ K.toPseudofunctor
    ((BraidedMonoidalHomomorphismData.bha1_iff _).1 hK P.carrier P.carrier P.carrier)
    ((hexagonLaw_iff_legsComm _ _ _ _).1 h)
  have hA := (assocSquare_image K.toMonoidalHomomorphismData P).unitLeg K.toPseudofunctor
  rw [unitLeg_imageLeg] at hA
  exact h'.congr_ends _ _ (hA.sqVPaste ((braidOuter_image K P c).sqVPaste hA))
    ((braidLeft_image K P c).sqVPaste (hA.sqVPaste (braidRight_image K P c)))

/-- The image of a braiding with the hexagon equation for two factors braided past one, under
components with (BHA2), satisfies this equation. -/
theorem BraidedMonoidalHomomorphismData.hexagonLaw'_image
    (K : BraidedMonoidalHomomorphismData Br Br') (hK : K.BHA2) (P : Pseudomonoid C)
    (c : P.mul ≅ Br.braiding.bApp P.carrier P.carrier ≫ P.mul)
    (h : BalancedPseudomonoid.HexagonLaw' Br.hexagonators P.mul P.assoc c) :
    BalancedPseudomonoid.HexagonLaw' Br'.hexagonators (TensorComparison.mapMul K.χ.hom P)
      (TensorComparison.mapAssoc K.χ.hom P K.ω) (TensorComparison.mapBraid K.χ.hom K.u c) := by
  refine (hexagonLaw'_iff_legsComm _ _ _ _).2 ?_
  have h' := legsComm_pasteNat_image₃ K.toPseudofunctor
    ((BraidedMonoidalHomomorphismData.bha2_iff _).1 hK P.carrier P.carrier P.carrier)
    ((hexagonLaw'_iff_legsComm _ _ _ _).1 h)
  have hA := assocInvSquare_image K P
  exact h'.congr_ends _ _ (hA.sqVPaste ((braidOuterLeft_image K P c).sqVPaste hA))
    ((braidRight_image K P c).sqVPaste (hA.sqVPaste (braidLeft_image K P c)))

/-- The image of a braiding with the hexagon equation for one factor braided past two, under a
braided monoidal homomorphism, satisfies this equation. -/
theorem BraidedMonoidalHomomorphism.hexagonLaw_image (H : BraidedMonoidalHomomorphism Br Br')
    (P : Pseudomonoid C) (c : P.mul ≅ Br.braiding.bApp P.carrier P.carrier ≫ P.mul)
    (h : BalancedPseudomonoid.HexagonLaw Br.hexagonators P.mul P.assoc c) :
    BalancedPseudomonoid.HexagonLaw Br'.hexagonators (H.mapMul P) (H.mapAssoc P) (H.mapBraid c) :=
  H.toBraidedMonoidalHomomorphismData.hexagonLaw_image H.bha1 P c h

/-- The image of a braiding with the hexagon equation for two factors braided past one, under a
braided monoidal homomorphism, satisfies this equation. -/
theorem BraidedMonoidalHomomorphism.hexagonLaw'_image (H : BraidedMonoidalHomomorphism Br Br')
    (P : Pseudomonoid C) (c : P.mul ≅ Br.braiding.bApp P.carrier P.carrier ≫ P.mul)
    (h : BalancedPseudomonoid.HexagonLaw' Br.hexagonators P.mul P.assoc c) :
    BalancedPseudomonoid.HexagonLaw' Br'.hexagonators (H.mapMul P) (H.mapAssoc P) (H.mapBraid c) :=
  H.toBraidedMonoidalHomomorphismData.hexagonLaw'_image H.bha2 P c h

end CategoryTheory.Bicategory
