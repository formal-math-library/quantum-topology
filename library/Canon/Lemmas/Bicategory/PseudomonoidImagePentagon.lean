/-
The pentagon equation of the image of a pseudomonoid.
-/
import Canon.Lemmas.Bicategory.PseudomonoidImageSquares
import Canon.Lemmas.Bicategory.PseudomonoidPentagonSquares

/-!
# The pentagon equation of the image of a pseudomonoid

The five squares of the pentagon equation of the image of a pseudomonoid are the pastings of the
five squares of a monoidal homomorphism in its axiom (HTA1) with the images of the squares of the
pseudomonoid.  So the pentagon equation of the image follows from (HTA1) and the pentagon equation
of the pseudomonoid, by the interchange of the two pastings.

## Main results

* `MonoidalHomomorphismData.pentagonLaw_image`: for components that satisfy (HTA1).
* `MonoidalHomomorphism.pentagonLaw_image`: for a monoidal homomorphism.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section UnitLeg

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u} [Bicategory.{w, v} D] (F : B ⥤ᵖ D)
  {b : B}

/-- A relation between legs after invertible changes of the right legs. -/
theorem LegsComm.congr_right_iff {a c a' c' : D} {x : a ⟶ c} {x' : a' ⟶ c'} {u u₂ : a ⟶ a'}
    {v v' v₂ v₂' : c ⟶ c'} {n : u ≫ x' ≅ x ≫ v} {n' : u ≫ x' ≅ x ≫ v'} {m : u₂ ≫ x' ≅ x ≫ v₂}
    {m' : u₂ ≫ x' ≅ x ≫ v₂'} {s : u ⟶ u₂} {t : v ⟶ v₂} {t' : v' ⟶ v₂'} {i : v ⟶ v'}
    {j : v₂ ⟶ v₂'} [IsIso j] (hn : LegsComm n n' (𝟙 u) i) (hm : LegsComm m m' (𝟙 u₂) j)
    (ht : t ≫ j = i ≫ t') : LegsComm n m s t ↔ LegsComm n' m' s t' := by
  unfold LegsComm at *
  simp only [id_whiskerRight, Category.id_comp] at hn hm
  rw [hn, hm, Category.assoc, ← whiskerLeft_comp, ← ht, whiskerLeft_comp, ← Category.assoc,
    ← Category.assoc, cancel_mono]

/-- A relation between legs of three and two squares with images of identities as right legs,
after the change of these legs. -/
theorem LegsComm.unitLegs₃_iff {a₀ a₁ a₂ a₃ a₄ : D} {p₁ : a₀ ⟶ a₁} {p₂ : a₁ ⟶ a₂} {p₃ : a₂ ⟶ a₃}
    {p₄ : a₀ ⟶ a₄} {p₅ : a₄ ⟶ a₃} {x₀ : a₀ ⟶ F.obj b} {x₁ : a₁ ⟶ F.obj b} {x₂ : a₂ ⟶ F.obj b}
    {x₃ : a₃ ⟶ F.obj b} {x₄ : a₄ ⟶ F.obj b} {n₁ : p₁ ≫ x₁ ≅ x₀ ≫ F.map (𝟙 b)}
    {n₂ : p₂ ≫ x₂ ≅ x₁ ≫ F.map (𝟙 b)} {n₃ : p₃ ≫ x₃ ≅ x₂ ≫ F.map (𝟙 b)}
    {n₄ : p₄ ≫ x₄ ≅ x₀ ≫ F.map (𝟙 b)} {n₅ : p₅ ≫ x₃ ≅ x₄ ≫ F.map (𝟙 b)}
    {s : p₁ ≫ p₂ ≫ p₃ ⟶ p₄ ≫ p₅}
    {t : F.map (𝟙 b) ≫ F.map (𝟙 b) ≫ F.map (𝟙 b) ⟶ F.map (𝟙 b) ≫ F.map (𝟙 b)}
    (ht : t = (F.mapComp₃ (𝟙 b) (𝟙 b) (𝟙 b)).inv ≫ F.map₂ (λ_ (𝟙 b ≫ 𝟙 b)).hom ≫
      (F.mapComp (𝟙 b) (𝟙 b)).hom) :
    LegsComm (Bicategory.sqVPaste n₁ (Bicategory.sqVPaste n₂ n₃)) (Bicategory.sqVPaste n₄ n₅) s t ↔
    LegsComm
      (Bicategory.sqVPaste (Bicategory.unitLeg F n₁)
        (Bicategory.sqVPaste (Bicategory.unitLeg F n₂) (Bicategory.unitLeg F n₃)))
      (Bicategory.sqVPaste (Bicategory.unitLeg F n₄) (Bicategory.unitLeg F n₅)) s
      (λ_ (𝟙 (F.obj b) ≫ 𝟙 (F.obj b))).hom := by
  have hn := (legsComm_unitLeg F n₁).sqVPaste
    ((legsComm_unitLeg F n₂).sqVPaste (legsComm_unitLeg F n₃))
  have hm := (legsComm_unitLeg F n₄).sqVPaste (legsComm_unitLeg F n₅)
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp] at hn hm
  refine LegsComm.congr_right_iff hn hm ?_
  rw [ht, Pseudofunctor.mapComp₃, Iso.trans_inv, whiskerLeftIso_inv,
    Pseudofunctor.map₂_left_unitor]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc, whisker_exchange_assoc, leftUnitor_naturality_assoc,
    Iso.inv_hom_id_assoc, leftUnitor_naturality]

end UnitLeg


variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {C : MonoidalBicategory M} {C' : MonoidalBicategory M'}

namespace PseudomonoidImage

open PseudomonoidSquares MonoidalHomomorphismData

variable (K : MonoidalHomomorphismData C.tensorUnit C'.tensorUnit) (P : Pseudomonoid C)

variable {K P} in
/-- The comparison of ends is natural in the 1-cells. -/
theorem imageEnd_congr {Q₁ Q₂ : M'} {A' B' : M} {X₁ X₁' : Q₁ ⟶ K.obj A'} {X₂ X₂' : Q₂ ⟶ K.obj B'}
    {Y₁ Y₁' : A' ⟶ P.carrier} {Y₂ Y₂' : B' ⟶ P.carrier} {Z₁ Z₁' : Q₁ ⟶ K.obj P.carrier}
    {Z₂ Z₂' : Q₂ ⟶ K.obj P.carrier} {e₁ : X₁ ≫ K.map Y₁ ≅ Z₁} {e₁' : X₁' ≫ K.map Y₁' ≅ Z₁'}
    {e₂ : X₂ ≫ K.map Y₂ ≅ Z₂} {e₂' : X₂' ≫ K.map Y₂' ≅ Z₂'} {x₁ : X₁ ≅ X₁'} {x₂ : X₂ ≅ X₂'}
    {y₁ : Y₁ ≅ Y₁'} {y₂ : Y₂ ≅ Y₂'} {z₁ : Z₁ ≅ Z₁'} {z₂ : Z₂ ≅ Z₂'}
    (h₁ : (whiskerRightIso x₁ _ ≪≫ whiskerLeftIso _ (K.map₂Iso y₁)).hom ≫ e₁'.hom =
      e₁.hom ≫ z₁.hom)
    (h₂ : (whiskerRightIso x₂ _ ≪≫ whiskerLeftIso _ (K.map₂Iso y₂)).hom ≫ e₂'.hom =
      e₂.hom ≫ z₂.hom) :
    (whiskerRightIso (K.tensorEndIso x₁ x₂) _ ≪≫
        whiskerLeftIso _ (K.map₂Iso (mulEndIso P.mul y₁ y₂))).hom ≫ (imageEnd e₁' e₂').hom =
      (imageEnd e₁ e₂).hom ≫ (mulEndIso (mul K P) z₁ z₂).hom := by
  exact core_move_congr K.χ.hom
    (x := C'.tensorHom X₁ X₂) (f := (Y₁ ×ₘ Y₂ : (A', B') ⟶ _))
    (f' := (Y₁' ×ₘ Y₂' : (A', B') ⟶ _)) (C'.tensorHomIso x₁ x₂).hom (Iso.prod y₁ y₂).hom
    (K.map₂ (mulEndIso P.mul y₁ y₂).hom) _ (K.mapComp _ _).hom (core_map₂_whiskerRight _ _ _) _ _
    (C'.tensorHomIso z₁ z₂).hom
    (core_merge_congr C'.tensor (x := (X₁ ×ₘ X₂ : (Q₁, Q₂) ⟶ _))
      (x' := (X₁' ×ₘ X₂' : (Q₁, Q₂) ⟶ _))
      (f := (K.map Y₁ ×ₘ K.map Y₂ : (K.obj A', K.obj B') ⟶ _))
      (f' := (K.map Y₁' ×ₘ K.map Y₂' : (K.obj A', K.obj B') ⟶ _))
      (z := (Z₁ ×ₘ Z₂ : (Q₁, Q₂) ⟶ _)) (z' := (Z₁' ×ₘ Z₂' : (Q₁, Q₂) ⟶ _)) (Iso.prod x₁ x₂).hom
      (Iso.prod (K.map₂Iso y₁) (K.map₂Iso y₂)).hom (Iso.prod e₁ e₂).hom
      (Iso.prod e₁' e₂').hom (Iso.prod z₁ z₂).hom (Prod.ext h₁ h₂))

/-- The comparison of the end `(m ⊗ 1) ≫ m` is a comparison of ends. -/
theorem leftEnd_eq :
    leftEnd K P = imageEnd (X₁ := K.χApp P.carrier P.carrier) (Y₁ := P.mul) (Iso.refl _)
      (idEnd K P) :=
  core_move_merge K.χ.hom
    (g := (P.mul ×ₘ 𝟙 P.carrier : (C.tensorObj P.carrier P.carrier, P.carrier) ⟶ _))
    (K.mapComp _ _) _

/-- The comparison of the end `(1 ⊗ m) ≫ m` is a comparison of ends. -/
theorem rightEnd_eq :
    rightEnd K P = imageEnd (X₂ := K.χApp P.carrier P.carrier) (Y₂ := P.mul) (idEnd K P)
      (Iso.refl _) :=
  core_move_merge K.χ.hom
    (g := (𝟙 P.carrier ×ₘ P.mul : (P.carrier, C.tensorObj P.carrier P.carrier) ⟶ _))
    (K.mapComp _ _) _

/-- The square of `α ⊗ 1` of the image. -/
theorem assocFirst_image :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.pentagonFirst P.carrier P.carrier P.carrier P.carrier)
          (K.mapSquare (mulSquare P.mul (assocSquare P.mul P.assoc)
            (Iso.refl (𝟙 P.carrier ≫ 𝟙 P.carrier))))))
      (mulSquare (mul K P) (assocSquare (mul K P) (TensorComparison.mapAssoc K.χ.hom P K.ω))
        (Iso.refl (𝟙 (K.obj P.carrier) ≫ 𝟙 (K.obj P.carrier))))
      (imageEnd (leftEnd K P) (idEnd K P)).hom (imageEnd (rightEnd K P) (idEnd K P)).hom := by
  have h := mulSquare_image K P (assocSquare_image K P) (idSquare_image K P)
  rw [unitLeg_imageLeg, unitLeg_imageLeg] at h
  exact h

/-- The square of `1 ⊗ α` of the image. -/
theorem assocLast_image :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.pentagonLast P.carrier P.carrier P.carrier P.carrier)
          (K.mapSquare (mulSquare P.mul (Iso.refl (𝟙 P.carrier ≫ 𝟙 P.carrier))
            (assocSquare P.mul P.assoc)))))
      (mulSquare (mul K P) (Iso.refl (𝟙 (K.obj P.carrier) ≫ 𝟙 (K.obj P.carrier)))
        (assocSquare (mul K P) (TensorComparison.mapAssoc K.χ.hom P K.ω)))
      (imageEnd (idEnd K P) (leftEnd K P)).hom (imageEnd (idEnd K P) (rightEnd K P)).hom := by
  have h := mulSquare_image K P (idSquare_image K P) (assocSquare_image K P)
  rw [unitLeg_imageLeg, unitLeg_imageLeg] at h
  exact h

/-- The middle square of the pentagon of the image. -/
theorem assocMiddle_image :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.pentagonMiddle P.carrier P.carrier P.carrier P.carrier)
          (K.mapSquare (assocSquareAt P.mul P.assoc (𝟙 P.carrier) P.mul (𝟙 P.carrier)))))
      (assocSquareAt (mul K P) (TensorComparison.mapAssoc K.χ.hom P K.ω) (𝟙 _) (mul K P) (𝟙 _))
      (imageEnd (rightEnd K P) (idEnd K P)).hom (imageEnd (idEnd K P) (leftEnd K P)).hom := by
  rw [leftEnd_eq, rightEnd_eq]
  exact assocSquareAt_image K P (idEnd K P) (X₂ := K.χApp P.carrier P.carrier) (Y₂ := P.mul)
    (Iso.refl _) (idEnd K P)

/-- The second square of the pentagon of the image. -/
theorem assocSecond_image :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.pentagonSecond P.carrier P.carrier P.carrier P.carrier)
          (K.mapSquare (assocSecond P.mul P.assoc))))
      (assocSecond (mul K P) (TensorComparison.mapAssoc K.χ.hom P K.ω))
      (imageEnd (leftEnd K P) (idEnd K P)).hom
      (imageEnd (X₁ := K.χApp P.carrier P.carrier) (Y₁ := P.mul)
        (X₂ := K.χApp P.carrier P.carrier) (Y₂ := P.mul) (Iso.refl _) (Iso.refl _)).hom := by
  have hω := assocSquareAt_image K P (X₁ := K.χApp P.carrier P.carrier) (Y₁ := P.mul)
    (Iso.refl _) (idEnd K P) (idEnd K P)
  have hc := SquareComm.pasteNat_conjSquare K.toPseudofunctor
    (K.ωSquareAt (K.χApp P.carrier P.carrier) (𝟙 (K.obj P.carrier)) (𝟙 (K.obj P.carrier)))
    (assocSquareAt P.mul P.assoc P.mul (𝟙 P.carrier) (𝟙 P.carrier)) (Iso.refl _)
    (K.tensorEndIso (Iso.refl _) (K.unitEnd P.carrier P.carrier)) (Iso.refl _)
    (mulEndIso P.mul (Iso.refl _) (mulUnitEnd P.mul))
  have h := (((SquareComm.inv _ _ hc).unitLeg K.toPseudofunctor).comp hω).comp
    (conjSquare_squareComm _ (Iso.refl _)
      (mulEndIso (mul K P) (Iso.refl _) (mulUnitEnd (mul K P))))
  refine (congrArg₂ (SquareComm _ _) ?_ ?_).mp h
  · rw [leftEnd_eq]
    exact core_refl_end _ _
  · exact core_inv_comp _ (imageEnd_congr (core_refl_congr _ _ _) ((Category.comp_id _).trans
      (imageEnd_unitEnd K P)))

/-- The fourth square of the pentagon of the image. -/
theorem assocFourth_image :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.pentagonFourth P.carrier P.carrier P.carrier P.carrier)
          (K.mapSquare (assocFourth P.mul P.assoc))))
      (assocFourth (mul K P) (TensorComparison.mapAssoc K.χ.hom P K.ω))
      (imageEnd (X₁ := K.χApp P.carrier P.carrier) (Y₁ := P.mul)
        (X₂ := K.χApp P.carrier P.carrier) (Y₂ := P.mul) (Iso.refl _) (Iso.refl _)).hom
      (imageEnd (idEnd K P) (rightEnd K P)).hom := by
  have hω := assocSquareAt_image K P (X₃ := K.χApp P.carrier P.carrier) (Y₃ := P.mul)
    (idEnd K P) (idEnd K P) (Iso.refl _)
  have hc := SquareComm.pasteNat_conjSquare K.toPseudofunctor
    (K.ωSquareAt (𝟙 (K.obj P.carrier)) (𝟙 (K.obj P.carrier)) (K.χApp P.carrier P.carrier))
    (assocSquareAt P.mul P.assoc (𝟙 P.carrier) (𝟙 P.carrier) P.mul)
    (K.tensorEndIso (K.unitEnd P.carrier P.carrier) (Iso.refl _)) (Iso.refl _)
    (mulEndIso P.mul (mulUnitEnd P.mul) (Iso.refl _)) (Iso.refl _)
  have h := (((SquareComm.inv _ _ hc).unitLeg K.toPseudofunctor).comp hω).comp
    (conjSquare_squareComm _ (mulEndIso (mul K P) (mulUnitEnd (mul K P)) (Iso.refl _))
      (Iso.refl _))
  refine (congrArg₂ (SquareComm _ _) ?_ ?_).mp h
  · exact core_inv_comp _ (imageEnd_congr ((Category.comp_id _).trans (imageEnd_unitEnd K P))
      (core_refl_congr _ _ _))
  · rw [rightEnd_eq]
    exact core_refl_end _ _

end PseudomonoidImage

open PseudomonoidImage PseudomonoidSquares

/-- The image of a pseudomonoid under components with (HTA1) satisfies the pentagon equation. -/
theorem MonoidalHomomorphismData.pentagonLaw_image
    (K : MonoidalHomomorphismData C.tensorUnit C'.tensorUnit) (hK : K.HTA1 C C')
    (P : Pseudomonoid C) :
    Pseudomonoid.PentagonLaw C'.pentagonator (TensorComparison.mapMul K.χ.hom P)
      (TensorComparison.mapAssoc K.χ.hom P K.ω) := by
  refine (pentagonLaw_iff_legsComm _ _ _).2 ?_
  have hK' := (hta1_iff K).1 hK P.carrier P.carrier P.carrier P.carrier
  have hP := (pentagonLaw_iff_legsComm _ _ _).1 P.pentagon
  have hM := (K.toPseudofunctor.mapSquare_sqVPaste₃ _ _ _).comp
    ((K.toPseudofunctor.mapSquare_legsComm hP).comp
      (LegsComm.inv (K.mapComp _ _).symm (K.mapComp _ _).symm
        (K.toPseudofunctor.mapSquare_sqVPaste _ _)))
  have hp : LegsComm _ _ _ _ := SymBicatComp.core_pasteNat_natural _ _ _ hK' hM
  rw [pasteNat_sqVPaste, pasteNat_sqVPaste, pasteNat_sqVPaste] at hp
  have hu := (LegsComm.unitLegs₃_iff K.toPseudofunctor rfl).1 hp
  exact hu.congr_ends (imageEnd (leftEnd K P) (idEnd K P)) (imageEnd (idEnd K P) (rightEnd K P))
    ((assocFirst_image K P).sqVPaste ((assocMiddle_image K P).sqVPaste (assocLast_image K P)))
    ((assocSecond_image K P).sqVPaste (assocFourth_image K P))

/-- The image of a pseudomonoid under a monoidal homomorphism satisfies the pentagon equation. -/
theorem MonoidalHomomorphism.pentagonLaw_image (H : MonoidalHomomorphism C C')
    (P : Pseudomonoid C) :
    Pseudomonoid.PentagonLaw C'.pentagonator (H.mapMul P) (H.mapAssoc P) :=
  H.toMonoidalHomomorphismData.pentagonLaw_image H.hta1 P

end CategoryTheory.Bicategory
