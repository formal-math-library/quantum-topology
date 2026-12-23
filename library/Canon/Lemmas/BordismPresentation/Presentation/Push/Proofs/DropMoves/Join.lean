/-
Two births joined are one birth.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.DropMoves
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.TensorAdjunction
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Snake
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadIdentities

/-!
# Two births joined

A cap at the head followed by a birth disappears by `μ`, as the cup is adjoint to the cap.  So the
join of the two newest colours keeps births, given that the two units agree on a new cup.

## Main results

* `Push.Forest.bornCell_capMu`: a cap followed by a birth dies.
* `Push.keepsBirths_join`: the join keeps births.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (tensorHom tensorHom₂ tensorId tensorIso compTensorLeft
  compTensorRight)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B]

/-- A cell born through an equivalence, followed by the dying cell of the adjunction. -/
theorem conjugate_zigzag {a n m : B} (ℓ : a ≌ n) {f : a ⟶ m} {g : m ⟶ a} (x : 𝟙 a ⟶ f ≫ g)
    (y : g ≫ f ⟶ 𝟙 m) (h : rightZigzag x y = (ρ_ g).hom ≫ (λ_ g).inv) :
    (ρ_ (g ≫ ℓ.hom)).inv ≫
        (g ≫ ℓ.hom) ◁ (ℓ.counit.inv ⊗≫ ℓ.inv ◁ x ▷ ℓ.hom ⊗≫
          𝟙 ((ℓ.inv ≫ f) ≫ g ≫ ℓ.hom)) ≫ (α_ _ _ _).inv ≫
        (𝟙 ((g ≫ ℓ.hom) ≫ ℓ.inv ≫ f) ⊗≫ g ◁ ℓ.unit.inv ▷ f ⊗≫ y) ▷ (g ≫ ℓ.hom) ≫
          (λ_ (g ≫ ℓ.hom)).hom = 𝟙 _ := by
  simp only [rightZigzag] at h
  calc
    _ = 𝟙 (g ≫ ℓ.hom) ⊗≫
          g ◁ (ℓ.hom ◁ (ℓ.counit.inv ⊗≫ ℓ.inv ◁ x ▷ ℓ.hom ⊗≫ 𝟙 (ℓ.inv ≫ (f ≫ g) ≫ ℓ.hom))) ⊗≫
            g ◁ ℓ.unit.inv ▷ ((f ≫ g) ≫ ℓ.hom) ⊗≫ y ▷ (g ≫ ℓ.hom) ⊗≫ 𝟙 (g ≫ ℓ.hom) := by
      bicategory
    _ = 𝟙 (g ≫ ℓ.hom) ⊗≫ g ◁ x ▷ ℓ.hom ⊗≫
          g ◁ (ℓ.unit.hom ≫ ℓ.unit.inv) ▷ ((f ≫ g) ≫ ℓ.hom) ⊗≫ y ▷ (g ≫ ℓ.hom) ⊗≫
            𝟙 (g ≫ ℓ.hom) := by
      rw [whiskerLeft_conjugateUnit]; bicategory
    _ = 𝟙 (g ≫ ℓ.hom) ⊗≫ (g ◁ x ⊗≫ y ▷ g) ▷ ℓ.hom ⊗≫ 𝟙 (g ≫ ℓ.hom) := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [h]; bicategory

/-- Two born cells joined are the first, given the cubes of their squares. -/
theorem born_join {X Y Y₂ I : B} {U' : Y ⟶ Y₂} {C' : Y₂ ⟶ Y} {C : Y ⟶ X} {U : X ⟶ Y}
    {TC : Y₂ ⟶ Y} {TU : Y ⟶ Y₂} {P : Y₂ ⟶ Y} (Dr : X ⟶ I) (rr : TU ≫ P ≅ 𝟙 Y)
    (ll : U' ≫ P ≅ 𝟙 Y) (nC : BicatSquare C' C TC C) (mC : BicatSquare U' U C TC)
    (mU : BicatSquare U U' U TU) (b' : 𝟙 Y ⟶ U' ≫ C') (b : 𝟙 X ⟶ U ≫ C) (μX : C ≫ U ⟶ 𝟙 Y)
    (θ : TC ≫ TU ⟶ 𝟙 Y₂)
    (hb : C ◁ b ≫ (BicatSquare.paste mC nC).hom = (BicatSquare.id C).hom ≫ b' ▷ C)
    (hμ : C ◁ mU.hom ≫ (α_ C U TU).inv ≫ mC.hom ▷ TU ≫ (α_ U' TC TU).hom ≫ U' ◁ θ =
      (α_ C U U').inv ≫ μX ▷ U' ≫ (λ_ U').hom ≫ (ρ_ U').inv)
    (hu : U ◁ rr.hom = (α_ _ _ _).inv ≫ mU.inv ▷ P ≫ (α_ _ _ _).hom ≫ U ◁ ll.hom)
    (hz : (ρ_ C).inv ≫ C ◁ b ≫ (α_ _ _ _).inv ≫ μX ▷ C ≫ (λ_ C).hom = 𝟙 C)
    (d : C' ≫ C ≫ Dr ⟶ P ≫ C ≫ Dr)
    (hd : d = 𝟙 (C' ≫ C ≫ Dr) ⊗≫ nC.inv ▷ Dr ⊗≫ TC ◁ rr.inv ▷ (C ≫ Dr) ⊗≫
      θ ▷ (P ≫ C ≫ Dr) ⊗≫ 𝟙 (P ≫ C ≫ Dr)) :
    ((λ_ (C ≫ Dr)).inv ≫ b' ▷ (C ≫ Dr) ≫ (α_ _ _ _).hom) ≫ U' ◁ d ≫
        (α_ _ _ _).inv ≫ ll.hom ▷ (C ≫ Dr) ≫ (λ_ _).hom = 𝟙 (C ≫ Dr) := by
  simp only [BicatSquare.paste, BicatSquare.id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at hb
  subst hd
  have hu' : U ◁ rr.inv = U ◁ ll.inv ≫ (α_ _ _ _).inv ≫ mU.hom ▷ P ≫ (α_ _ _ _).hom := by
    rw [← cancel_mono (U ◁ rr.hom)]
    nth_rw 2 [hu]
    simp
  have hb' : b' ▷ C ⊗≫ U' ◁ nC.inv ⊗≫ 𝟙 ((U' ≫ TC) ≫ C) =
      𝟙 (𝟙 Y ≫ C) ⊗≫ C ◁ b ⊗≫ mC.hom ▷ C ⊗≫ 𝟙 ((U' ≫ TC) ≫ C) := by
    calc
      _ = 𝟙 (𝟙 Y ≫ C) ⊗≫ (((ρ_ C).hom ≫ (λ_ C).inv) ≫ b' ▷ C) ⊗≫ U' ◁ nC.inv ⊗≫
            𝟙 ((U' ≫ TC) ≫ C) := by bicategory
      _ = 𝟙 (𝟙 Y ≫ C) ⊗≫ C ◁ b ⊗≫ mC.hom ▷ C ⊗≫ U' ◁ (nC.hom ≫ nC.inv) ⊗≫
            𝟙 ((U' ≫ TC) ≫ C) := by
        rw [← hb]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  calc
    _ = 𝟙 (C ≫ Dr) ⊗≫ (b' ▷ C ⊗≫ U' ◁ nC.inv ⊗≫ 𝟙 ((U' ≫ TC) ≫ C)) ▷ Dr ⊗≫
          U' ◁ TC ◁ rr.inv ▷ (C ≫ Dr) ⊗≫ U' ◁ θ ▷ (P ≫ C ≫ Dr) ⊗≫
            ll.hom ▷ (C ≫ Dr) ⊗≫ 𝟙 (C ≫ Dr) := by bicategory
    _ = 𝟙 (C ≫ Dr) ⊗≫ C ◁ b ▷ Dr ⊗≫
          (mC.hom ▷ 𝟙 Y ≫ (U' ≫ TC) ◁ rr.inv) ▷ (C ≫ Dr) ⊗≫ U' ◁ θ ▷ (P ≫ C ≫ Dr) ⊗≫
            ll.hom ▷ (C ≫ Dr) ⊗≫ 𝟙 (C ≫ Dr) := by
      rw [hb']; bicategory
    _ = 𝟙 (C ≫ Dr) ⊗≫ C ◁ b ▷ Dr ⊗≫ C ◁ (U ◁ rr.inv) ▷ (C ≫ Dr) ⊗≫
          mC.hom ▷ (TU ≫ P) ▷ (C ≫ Dr) ⊗≫ U' ◁ θ ▷ (P ≫ C ≫ Dr) ⊗≫
            ll.hom ▷ (C ≫ Dr) ⊗≫ 𝟙 (C ≫ Dr) := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 (C ≫ Dr) ⊗≫ C ◁ b ▷ Dr ⊗≫ C ◁ U ◁ ll.inv ▷ (C ≫ Dr) ⊗≫
          (C ◁ mU.hom ≫ (α_ C U TU).inv ≫ mC.hom ▷ TU ≫ (α_ U' TC TU).hom ≫ U' ◁ θ) ▷
            (P ≫ C ≫ Dr) ⊗≫ ll.hom ▷ (C ≫ Dr) ⊗≫ 𝟙 (C ≫ Dr) := by
      rw [hu']; bicategory
    _ = 𝟙 (C ≫ Dr) ⊗≫ C ◁ b ▷ Dr ⊗≫ ((C ≫ U) ◁ ll.inv ≫ μX ▷ (U' ≫ P)) ▷ (C ≫ Dr) ⊗≫
          ll.hom ▷ (C ≫ Dr) ⊗≫ 𝟙 (C ≫ Dr) := by
      rw [hμ]; bicategory
    _ = 𝟙 (C ≫ Dr) ⊗≫ C ◁ b ▷ Dr ⊗≫ μX ▷ (C ≫ Dr) ⊗≫ (ll.inv ≫ ll.hom) ▷ (C ≫ Dr) ⊗≫
          𝟙 (C ≫ Dr) := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 (C ≫ Dr) ⊗≫ ((ρ_ C).inv ≫ C ◁ b ≫ (α_ _ _ _).inv ≫ μX ▷ C ≫ (λ_ C).hom) ▷ Dr ⊗≫
          𝟙 (C ≫ Dr) := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [hz]; bicategory

/-- A cell changed by one that changes nothing is itself. -/
theorem births_absorb {Z X₁ X₂ I : B} {A : Z ⟶ X₁} {U' : X₁ ⟶ X₂} {P : X₂ ⟶ X₁} {E : X₁ ⟶ I}
    {E₂ : X₂ ⟶ I} {O : Z ⟶ I} (w : O ⟶ A ≫ E) (u : E ⟶ U' ≫ E₂)
    (d : E₂ ⟶ P ≫ E) (ll : U' ≫ P ≅ 𝟙 X₁)
    (h : u ≫ U' ◁ d ≫ (α_ _ _ _).inv ≫ ll.hom ▷ E ≫ (λ_ E).hom = 𝟙 E) :
    (w ≫ A ◁ u ≫ (α_ _ _ _).inv) ≫ (A ≫ U') ◁ d ≫ (α_ _ _ _).inv ≫
      (α_ _ _ _ ≪≫ whiskerLeftIso A ll ≪≫ ρ_ A).hom ▷ E = w := by
  dsimp [whiskerLeftIso]
  calc
    _ = w ⊗≫ A ◁ (u ≫ U' ◁ d ≫ (α_ _ _ _).inv ≫ ll.hom ▷ E ≫ (λ_ E).hom) ⊗≫ 𝟙 (A ≫ E) := by
      bicategory
    _ = _ := by rw [h]; bicategory

end Cells

namespace Forest

open Canon Canon.SymmetricMonoidalBicategoryData

variable {M : Type*} [Bicategory M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : (unit : M) ⟶ a} {e : a ⟶ unit}

/-- A cap followed by a cup dying at the head. -/
def capMu (μ : e ≫ i ⟶ 𝟙 a) (c : M) : capHead e c ≫ cupHead i c ⟶ 𝟙 (tensorObj a c) :=
  (capCup i e c).hom ≫ tensorHom₂ μ (𝟙 (𝟙 c)) ≫ (tensorId a c).hom

/-- A cap followed by a birth dies. -/
theorem bornCell_capMu (adj : Bicategory.Adjunction i e) (c : M) :
    (ρ_ (capHead e c)).inv ≫ capHead e c ◁ bornCell adj.unit c ≫ (α_ _ _ _).inv ≫
      capMu adj.counit c ▷ capHead e c ≫ (λ_ _).hom = 𝟙 _ := by
  let x : 𝟙 (tensorObj (unit : M) c) ⟶ tensorHom i (𝟙 c) ≫ tensorHom e (𝟙 c) :=
    (tensorId unit c).inv ≫ tensorHom₂ adj.unit (𝟙 (𝟙 c)) ≫ (compTensorRight i e c).inv
  let y : tensorHom e (𝟙 c) ≫ tensorHom i (𝟙 c) ⟶ 𝟙 (tensorObj a c) :=
    (compTensorRight e i c).hom ≫ tensorHom₂ adj.counit (𝟙 (𝟙 c)) ≫ (tensorId a c).hom
  have hx : (tensor.mapAdjunction (adj.prod (Bicategory.Adjunction.id c))).unit = x := by
    change _ = (tensor.mapId (unit, c)).inv ≫ tensorHom₂ adj.unit (𝟙 (𝟙 c)) ≫
      tensorHom₂ (𝟙 (i ≫ e)) (λ_ (𝟙 c)).inv ≫
        (tensor.mapComp (Prod.mkHom i (𝟙 c)) (Prod.mkHom e (𝟙 c))).hom
    rw [← Category.assoc (tensorHom₂ adj.unit _), ← Canon.HomFunctor.tensorHom₂_comp,
      Category.comp_id, Category.id_comp, unitors_inv_equal]
    rfl
  have hy : (tensor.mapAdjunction (adj.prod (Bicategory.Adjunction.id c))).counit = y := by
    change _ = ((tensor.mapComp (Prod.mkHom e (𝟙 c)) (Prod.mkHom i (𝟙 c))).inv ≫
      tensorHom₂ (𝟙 (e ≫ i)) (λ_ (𝟙 c)).hom) ≫ tensorHom₂ adj.counit (𝟙 (𝟙 c)) ≫ _
    rw [Category.assoc, ← Category.assoc (tensorHom₂ (𝟙 (e ≫ i)) _),
      ← Canon.HomFunctor.tensorHom₂_comp, Category.comp_id, Category.id_comp, unitors_equal]
    rfl
  have h := (tensor.mapAdjunction (adj.prod (Bicategory.Adjunction.id c))).right_triangle
  rw [hx, hy] at h
  have key := conjugate_zigzag (leftUnitor c) x y h
  have hb : bornCell adj.unit c =
      (leftUnitor c).counit.inv ⊗≫ (leftUnitor c).inv ◁ x ▷ (leftUnitor c).hom ⊗≫
        𝟙 (cupHead i c ≫ capHead e c) := by
    simp only [bornCell, closedUnit, cupCap, x, Iso.trans_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv, Iso.symm_inv]
    bicategory
  have hm : capMu adj.counit c = 𝟙 (capHead e c ≫ cupHead i c) ⊗≫
      tensorHom e (𝟙 c) ◁ (leftUnitor c).unit.inv ▷ tensorHom i (𝟙 c) ⊗≫ y := by
    simp only [capMu, capCup, y, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.symm_hom]
    bicategory
  rw [hb, hm]
  exact key

/-- A cup passed by a dying cap and cup. -/
theorem capMu_cup (μ : e ≫ i ⟶ 𝟙 a) (c : M) :
    capHead e c ◁ (cupHeadNat i (cupHead i c)).hom ≫ (α_ _ _ _).inv ≫
        (cupHeadNat i (capHead e c)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          cupHead i (tensorObj a c) ◁ ((compTensorLeft a (capHead e c) (cupHead i c)).hom ≫
            tensorHom₂ (𝟙 (𝟙 a)) (capMu μ c) ≫ (tensorId a (tensorObj a c)).hom) =
      (α_ _ _ _).inv ≫ capMu μ c ▷ cupHead i (tensorObj a c) ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  have h := cupHeadNat_natural (i := i) (capMu μ c)
  rw [cupHeadNat_comp, cupHeadNat_id] at h
  simp only [BicatSquare.IsNatural, BicatSquare.changeSides, BicatSquare.comp,
    BicatSquare.idSides, Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, id_whiskerRight, Category.id_comp, Category.assoc] at h
  simp only [← cancel_epi (α_ (capHead e c) (cupHead i c) (cupHead i (tensorObj a c))).hom,
    compTensorLeft, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeft_comp, Category.assoc,
    Iso.hom_inv_id_assoc] at h ⊢
  rw [← reassoc_of% h, whiskerLeft_inv_hom, Category.comp_id]

variable (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom)
  (r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv)

/-- A birth followed by a dying cap and cup in front of pants changes nothing. -/
theorem bornCell_joinPadded (adj : Bicategory.Adjunction i e) (hu : UnitsAgree l r) (q : ℕ) :
    ((λ_ _).inv ≫ bornCell adj.unit (slots a (q + 1)) ▷ dropAll e (q + 1) ≫ (α_ _ _ _).hom) ≫
        cupHead i (slots a (q + 1)) ◁ ((joinPadded e r q).hom ≫
          tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ adj.counit (𝟙 _)) ▷ _ ≫
            (tensorIso (Iso.refl _) (tensorId _ _) ≪≫ tensorId _ _).hom ▷ _ ≫ (λ_ _).hom) ≫
        (α_ _ _ _).inv ≫ (pantsLeftUnit l (slots a q)).hom ▷ dropAll e (q + 1) ≫ (λ_ _).hom =
      𝟙 _ := by
  refine born_join (dropAll e q) (pantsRightUnit r (slots a q)) (pantsLeftUnit l (slots a q))
    (capHeadNat e (capHead e (slots a q))) (cupHeadNat i (capHead e (slots a q)))
    (cupHeadNat i (cupHead i (slots a q))) (bornCell adj.unit (slots a (q + 1)))
    (bornCell adj.unit (slots a q)) (capMu adj.counit (slots a q))
    ((compTensorLeft a (capHead e (slots a q)) (cupHead i (slots a q))).hom ≫
      tensorHom₂ (𝟙 (𝟙 a)) (capMu adj.counit (slots a q)) ≫
        (tensorId a (slots a (q + 1))).hom)
    (bornCell_natural adj.unit (capHead e (slots a q))) (capMu_cup adj.counit (slots a q))
    (hu q) (bornCell_capMu adj (slots a q)) _ ?_
  have ht : tensorHom₂ (𝟙 (𝟙 a)) (capMu adj.counit (slots a q)) =
      tensorHom₂ (𝟙 (𝟙 a)) (capCup i e (slots a q)).hom ≫
        tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ adj.counit (𝟙 _)) ≫
          tensorHom₂ (𝟙 (𝟙 a)) (tensorId a (slots a q)).hom := by
    simp only [capMu, ← Canon.HomFunctor.tensorHom₂_comp, Category.comp_id]
  rw [ht]
  simp only [joinPadded, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  bicategory

end Forest

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The join of the two newest colours keeps births, given that the units agree on a new cup. -/
theorem keepsBirths_join (hB : D.BiadjointLaw)
    (hu : Forest.UnitsAgree D.leftUnit D.rightUnit) (q : ℕ) :
    (DropMove.ofMove (Forest.ColourMap.join D.assoc D.braid q) (Forest.addJoin D.leftUnit q)
      ((Forest.joinPadded D.counit D.rightUnit q).hom ≫
        tensorHom₂ (𝟙 (𝟙 D.obj)) (tensorHom₂ D.mu (𝟙 _)) ▷ _ ≫ (joinUnit D q).hom ▷ _ ≫
          (λ_ _).hom)).KeepsBirths := by
  exact births_absorb _ _ _ _
    (Forest.bornCell_joinPadded D.leftUnit D.rightUnit (MappingClass.unitAdjunction D hB) hu q)

end BordismPresentation.Push
