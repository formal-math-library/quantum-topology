/-
Composites of monoidal homomorphism data satisfy the axiom (HTA1).
-/
import Canon.Lemmas.Bicategory.PentagonSquares

/-!
# Composites satisfy (HTA1)

The five squares of the pentagon of a composite `KH` are, through the comparisons of the ends,
the pastings of those of `K` with the images of those of `H` (`compPentagonFirst` to
`compPentagonFourth`); so the relation of `hta1_iff` for `KH` follows from those of `K` and `H`
by the interchange of the two pastings (`compMonoidal_hta1`).
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M'']

/-- An inverse moved to the other side of a commuting square. -/
theorem core_inv_comp {C : Type*} [Category C] {X Y Z W : C} (w : X ≅ Y) {e : X ⟶ Z} {d : Y ⟶ W}
    {t : Z ⟶ W} (h : w.hom ≫ d = e ≫ t) : (w.inv ≫ e) ≫ t = d := by
  rw [Category.assoc, Iso.inv_comp_eq, h]

/-- An end compared along identities. -/
theorem core_refl_end {D E : Type*} [Bicategory D] [Bicategory E] (K : E ⥤ᵖ D) {a : D} {b c : E}
    {x : a ⟶ K.obj b} {f : b ⟶ c} {z : a ⟶ K.obj c} (e : x ≫ K.map f ⟶ z) :
    ((whiskerRightIso (Iso.refl x) (K.map f) ≪≫
        whiskerLeftIso x (K.map₂Iso (Iso.refl f))).inv ≫ e) ≫ (Iso.refl z).hom = e := by
  rw [Iso.trans_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv]
  simp

/-- Identities compare an end with itself. -/
theorem core_refl_congr {D E : Type*} [Bicategory D] [Bicategory E] (K : E ⥤ᵖ D) {a : D} {b c : E}
    (x : a ⟶ K.obj b) (f : b ⟶ c) :
    (whiskerRightIso (Iso.refl x) (K.map f) ≪≫ whiskerLeftIso x (K.map₂Iso (Iso.refl f))).hom ≫
        (Iso.refl (x ≫ K.map f)).hom =
      (Iso.refl (x ≫ K.map f)).hom ≫ (Iso.refl (x ≫ K.map f)).hom := by
  rw [Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom]
  simp

section

variable {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}
  (H : MonoidalHomomorphismData U U') (K : MonoidalHomomorphismData U' U'')

/-- The comparison of the first and last ends of the pentagon of a composite. -/
abbrev pentagonEndLeft (A B C D : M) :=
  compTensorEnd (H.compEndLeft K A B C) (H.idEndIso K D)

/-- The comparison of the second end of the pentagon of a composite. -/
abbrev pentagonEndSecond (A B C D : M) :=
  compTensorEnd (H.compEndRight K A B C) (H.idEndIso K D)

/-- The comparison of the third end of the pentagon of a composite. -/
abbrev pentagonEndThird (A B C D : M) :=
  compTensorEnd (H.idEndIso K A) (H.compEndLeft K B C D)

/-- The comparison of the last end of the pentagon of a composite. -/
abbrev pentagonEndRight (A B C D : M) :=
  compTensorEnd (H.idEndIso K A) (H.compEndRight K B C D)

/-- The comparison of the middle end of the lower side of the pentagon of a composite. -/
abbrev pentagonEndMiddle (A B C D : M) :=
  compTensorEnd (H := H) (X₁ := K.χApp (H.obj A) (H.obj B)) (Y₁ := H.χApp A B)
    (Z₁ := (SymBicatComp.compMonoidal H K).χApp A B) (X₂ := K.χApp (H.obj C) (H.obj D))
    (Y₂ := H.χApp C D) (Z₂ := (SymBicatComp.compMonoidal H K).χApp C D) (Iso.refl _) (Iso.refl _)

/-- The first pentagon square of a composite. -/
theorem compPentagonFirst (A B C D : M) :
    SquareComm (pasteNat (K.pentagonFirst (H.obj A) (H.obj B) (H.obj C) (H.obj D))
        (K.mapSquare (H.pentagonFirst A B C D)))
      ((SymBicatComp.compMonoidal H K).pentagonFirst A B C D)
      (H.pentagonEndLeft K A B C D).hom (H.pentagonEndSecond K A B C D).hom :=
  compTensorSquare (H.compωSquare K A B C) (H.compIdSquare K D)

/-- The last pentagon square of a composite. -/
theorem compPentagonLast (A B C D : M) :
    SquareComm (pasteNat (K.pentagonLast (H.obj A) (H.obj B) (H.obj C) (H.obj D))
        (K.mapSquare (H.pentagonLast A B C D)))
      ((SymBicatComp.compMonoidal H K).pentagonLast A B C D)
      (H.pentagonEndThird K A B C D).hom (H.pentagonEndRight K A B C D).hom :=
  compTensorSquare (H.compIdSquare K A) (H.compωSquare K B C D)

/-- The middle pentagon square of a composite. -/
theorem compPentagonMiddle (A B C D : M) :
    SquareComm (pasteNat (K.pentagonMiddle (H.obj A) (H.obj B) (H.obj C) (H.obj D))
        (K.mapSquare (H.pentagonMiddle A B C D)))
      ((SymBicatComp.compMonoidal H K).pentagonMiddle A B C D)
      (H.pentagonEndSecond K A B C D).hom (H.pentagonEndThird K A B C D).hom := by
  unfold pentagonEndSecond pentagonEndThird
  rw [compEndRight_eq, compEndLeft_eq]
  exact compωSquareAt H K (H.idEndIso K A)
    (X₂ := K.χApp (H.obj B) (H.obj C)) (Y₂ := H.χApp B C)
    (Z₂ := (SymBicatComp.compMonoidal H K).χApp B C) (Iso.refl _) (H.idEndIso K D)

/-- The second pentagon square of a composite. -/
theorem compPentagonSecond (A B C D : M) :
    SquareComm (pasteNat (K.pentagonSecond (H.obj A) (H.obj B) (H.obj C) (H.obj D))
        (K.mapSquare (H.pentagonSecond A B C D)))
      ((SymBicatComp.compMonoidal H K).pentagonSecond A B C D)
      (H.pentagonEndLeft K A B C D).hom (H.pentagonEndMiddle K A B C D).hom := by
  have hω := compωSquareAt H K (X₁ := K.χApp (H.obj A) (H.obj B)) (Y₁ := H.χApp A B)
    (Z₁ := (SymBicatComp.compMonoidal H K).χApp A B) (Iso.refl _) (H.idEndIso K C) (H.idEndIso K D)
  have hc := SquareComm.pasteNat_conjSquare K.toPseudofunctor
    (K.ωSquareAt (K.χApp (H.obj A) (H.obj B)) (𝟙 (K.obj (H.obj C))) (𝟙 (K.obj (H.obj D))))
    (H.ωSquareAt (H.χApp A B) (𝟙 (H.obj C)) (𝟙 (H.obj D))) (Iso.refl _)
    (K.tensorEndIso (Iso.refl _) (K.unitEnd (H.obj C) (H.obj D))) (Iso.refl _)
    (H.tensorEndIso (Iso.refl _) (H.unitEnd C D))
  have h := ((SquareComm.inv _ _ hc).comp hω).comp (conjSquare_squareComm _ (Iso.refl _)
    ((SymBicatComp.compMonoidal H K).tensorEndIso (Iso.refl _)
      ((SymBicatComp.compMonoidal H K).unitEnd C D)))
  refine (congrArg₂ (SquareComm _ _) ?_ ?_).mp h
  · rw [pentagonEndLeft, compEndLeft_eq]
    exact core_refl_end _ _
  · exact core_inv_comp _ (compTensorEnd_congr (core_refl_congr _ _ _) ((Category.comp_id _).trans
      (H.unitEnd_compTensorEnd K C D)))

/-- The fourth pentagon square of a composite. -/
theorem compPentagonFourth (A B C D : M) :
    SquareComm (pasteNat (K.pentagonFourth (H.obj A) (H.obj B) (H.obj C) (H.obj D))
        (K.mapSquare (H.pentagonFourth A B C D)))
      ((SymBicatComp.compMonoidal H K).pentagonFourth A B C D)
      (H.pentagonEndMiddle K A B C D).hom (H.pentagonEndRight K A B C D).hom := by
  have hω := compωSquareAt H K (H.idEndIso K A) (H.idEndIso K B)
    (X₃ := K.χApp (H.obj C) (H.obj D)) (Y₃ := H.χApp C D)
    (Z₃ := (SymBicatComp.compMonoidal H K).χApp C D) (Iso.refl _)
  have hc := SquareComm.pasteNat_conjSquare K.toPseudofunctor
    (K.ωSquareAt (𝟙 (K.obj (H.obj A))) (𝟙 (K.obj (H.obj B))) (K.χApp (H.obj C) (H.obj D)))
    (H.ωSquareAt (𝟙 (H.obj A)) (𝟙 (H.obj B)) (H.χApp C D))
    (K.tensorEndIso (K.unitEnd (H.obj A) (H.obj B)) (Iso.refl _)) (Iso.refl _)
    (H.tensorEndIso (H.unitEnd A B) (Iso.refl _)) (Iso.refl _)
  have h := ((SquareComm.inv _ _ hc).comp hω).comp (conjSquare_squareComm _
    ((SymBicatComp.compMonoidal H K).tensorEndIso
      ((SymBicatComp.compMonoidal H K).unitEnd A B) (Iso.refl _)) (Iso.refl _))
  refine (congrArg₂ (SquareComm _ _) ?_ ?_).mp h
  · exact core_inv_comp _ (compTensorEnd_congr ((Category.comp_id _).trans
      (H.unitEnd_compTensorEnd K A B)) (core_refl_congr _ _ _))
  · rw [pentagonEndRight, compEndRight_eq]
    exact core_refl_end _ _

end

/-- The image of a 2-cell from three 1-cells to two, for a composite of homomorphisms. -/
theorem map₂_conj₃₂_comp {B C D : Type*} [Bicategory B] [Bicategory C] [Bicategory D]
    (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) {a b c d e : B} {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d} {s : a ⟶ e}
    {t : e ⟶ d} (θ : p ≫ q ≫ r ≅ s ≫ t) :
    (((F.comp G).mapComp₃ p q r).symm ≪≫ (F.comp G).map₂Iso θ ≪≫ (F.comp G).mapComp s t).hom =
      (G.mapComp₃ _ _ _).inv ≫ G.map₂ (((F.mapComp₃ p q r).symm ≪≫ F.map₂Iso θ ≪≫
        F.mapComp s t).hom) ≫ (G.mapComp _ _).hom := by
  change (G.map (F.map p) ◁ ((G.mapComp _ _).inv ≫ G.map₂ (F.mapComp q r).inv) ≫
      (G.mapComp _ _).inv ≫ G.map₂ (F.mapComp p _).inv) ≫ G.map₂ (F.map₂ θ.hom) ≫
      G.map₂ (F.mapComp s t).hom ≫ (G.mapComp _ _).hom = _
  simp [Pseudofunctor.mapComp₃, Pseudofunctor.map₂_whisker_left]

/-- A composite of homomorphisms satisfying (HTA1) satisfies (HTA1). -/
theorem compMonoidal_hta1 {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
    {MB'' : MonoidalBicategory M''} (H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit)
    (K : MonoidalHomomorphismData MB'.tensorUnit MB''.tensorUnit) (hH : H.HTA1 MB MB')
    (hK : K.HTA1 MB' MB'') : (SymBicatComp.compMonoidal H K).HTA1 MB MB'' := by
  rw [hta1_iff]
  intro A B C D
  have hH' := (hta1_iff H).1 hH A B C D
  have hK' := (hta1_iff K).1 hK (H.obj A) (H.obj B) (H.obj C) (H.obj D)
  have hM := (K.toPseudofunctor.mapSquare_sqVPaste₃ _ _ _).comp
    ((K.toPseudofunctor.mapSquare_legsComm hH').comp
      (LegsComm.inv (K.mapComp _ _).symm (K.mapComp _ _).symm
        (K.toPseudofunctor.mapSquare_sqVPaste _ _)))
  have hP : LegsComm _ _ _ _ := SymBicatComp.core_pasteNat_natural _ _ _ hK' hM
  rw [pasteNat_sqVPaste, pasteNat_sqVPaste, pasteNat_sqVPaste] at hP
  have hA := (H.compPentagonFirst K A B C D).sqVPaste
    ((H.compPentagonMiddle K A B C D).sqVPaste (H.compPentagonLast K A B C D))
  have hB := (H.compPentagonSecond K A B C D).sqVPaste (H.compPentagonFourth K A B C D)
  have h := hP.congr_ends _ _ hA hB
  exact (map₂_conj₃₂_comp H.toPseudofunctor K.toPseudofunctor _).symm ▸ h

end CategoryTheory.Bicategory.MonoidalHomomorphismData
