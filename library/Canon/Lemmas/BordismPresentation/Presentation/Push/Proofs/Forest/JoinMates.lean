/-
Joins and splittings at the head as mates of the left unit.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.SplitNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.DropMoves.Join

/-!
# Joins as mates

The cup is adjoint to the cap on both sides.  So a cell from two caps to pants and a cap which a
birth followed by the left unit undoes is the mate of the left unit, and likewise backward with a
death.  Thus the join and the splitting are cells between the cap of the newest slot and the pants.

## Main definitions

* `Push.Forest.mergeHead`, `Push.Forest.splitHead`.

## Main results

* `Push.Forest.capSplit_dyingCell`, `Push.Forest.dyingCell_joinSplit`.
* `Push.Forest.joinSplit_eq`, `Push.Forest.joinMerge_eq`.
* `Push.Forest.capMu_natural`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

section Cells

variable {B : Type*} [Bicategory B]

/-- A cell split through an equivalence, followed by the dying cell of the adjunction. -/
theorem conjugate_zigzag_dying {a n m : B} (ℓ : a ≌ n) {f : a ⟶ m} {g : m ⟶ a}
    (x : 𝟙 m ⟶ g ≫ f) (y : f ≫ g ⟶ 𝟙 a)
    (h : leftZigzag x y = (λ_ g).hom ≫ (ρ_ g).inv) :
    (λ_ (g ≫ ℓ.hom)).inv ≫
        (x ⊗≫ g ◁ ℓ.unit.hom ▷ f ⊗≫ 𝟙 ((g ≫ ℓ.hom) ≫ ℓ.inv ≫ f)) ▷ (g ≫ ℓ.hom) ≫
        (α_ _ _ _).hom ≫
          (g ≫ ℓ.hom) ◁ (𝟙 ((ℓ.inv ≫ f) ≫ g ≫ ℓ.hom) ⊗≫ ℓ.inv ◁ y ▷ ℓ.hom ⊗≫ ℓ.counit.hom) ≫
            (ρ_ (g ≫ ℓ.hom)).hom = 𝟙 _ := by
  simp only [leftZigzag] at h
  calc
    _ = 𝟙 (g ≫ ℓ.hom) ⊗≫ x ▷ g ▷ ℓ.hom ⊗≫ g ◁ ℓ.unit.hom ▷ ((f ≫ g) ≫ ℓ.hom) ⊗≫
          g ◁ (ℓ.hom ◁ (𝟙 (ℓ.inv ≫ (f ≫ g) ≫ ℓ.hom) ⊗≫ ℓ.inv ◁ y ▷ ℓ.hom ⊗≫ ℓ.counit.hom)) ⊗≫
            𝟙 (g ≫ ℓ.hom) := by
      bicategory
    _ = 𝟙 (g ≫ ℓ.hom) ⊗≫ x ▷ g ▷ ℓ.hom ⊗≫
          g ◁ (ℓ.unit.hom ≫ ℓ.unit.inv) ▷ ((f ≫ g) ≫ ℓ.hom) ⊗≫ g ◁ y ▷ ℓ.hom ⊗≫
            𝟙 (g ≫ ℓ.hom) := by
      rw [whiskerLeft_conjugateCounit]; bicategory
    _ = 𝟙 (g ≫ ℓ.hom) ⊗≫ (x ▷ g ⊗≫ g ◁ y) ▷ ℓ.hom ⊗≫ 𝟙 (g ≫ ℓ.hom) := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [h]; bicategory

variable {X Y Y₂ I : B} {U' : Y ⟶ Y₂} {C' : Y₂ ⟶ Y} {C : Y ⟶ X} {U : X ⟶ Y} {TC : Y₂ ⟶ Y}
  {TU : Y ⟶ Y₂} {P : Y₂ ⟶ Y}

/-- A split of the older slot dies to the left unit, given the cubes of its squares. -/
theorem dying_split (rr : TU ≫ P ≅ 𝟙 Y) (ll : U' ≫ P ≅ 𝟙 Y) (nC : BicatSquare C' C TC C)
    (mC : BicatSquare U' U C TC) (mU : BicatSquare U U' U TU) (y' : U' ≫ C' ⟶ 𝟙 Y)
    (y : U ≫ C ⟶ 𝟙 X) (xX : 𝟙 Y ⟶ C ≫ U) (θ : 𝟙 Y₂ ⟶ TC ≫ TU)
    (hy : C ◁ y ≫ (BicatSquare.id C).hom = (BicatSquare.paste mC nC).hom ≫ y' ▷ C)
    (hx : U' ◁ θ ≫ (α_ _ _ _).inv ≫ mC.inv ▷ TU ≫ (α_ _ _ _).hom ≫ C ◁ mU.inv =
      (ρ_ U').hom ≫ (λ_ U').inv ≫ xX ▷ U' ≫ (α_ _ _ _).hom)
    (hu : U ◁ rr.hom = (α_ _ _ _).inv ≫ mU.inv ▷ P ≫ (α_ _ _ _).hom ≫ U ◁ ll.hom)
    (hz : (λ_ C).inv ≫ xX ▷ C ≫ (α_ _ _ _).hom ≫ C ◁ y ≫ (ρ_ C).hom = 𝟙 C) :
    U' ◁ Forest.splitCell θ rr nC ≫ (α_ _ _ _).inv ≫ y' ▷ C ≫ (λ_ C).hom =
      (α_ _ _ _).inv ≫ ll.hom ▷ C ≫ (λ_ C).hom := by
  simp only [BicatSquare.paste, BicatSquare.id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc] at hy
  have hy' : U' ◁ nC.hom ⊗≫ y' ▷ C =
      𝟙 (U' ≫ TC ≫ C) ⊗≫ mC.inv ▷ C ⊗≫ C ◁ y ⊗≫ 𝟙 (𝟙 Y ≫ C) := by
    symm
    calc
      _ = 𝟙 (U' ≫ TC ≫ C) ⊗≫ mC.inv ▷ C ⊗≫
            (C ◁ y ≫ (ρ_ C).hom ≫ (λ_ C).inv) ⊗≫ 𝟙 (𝟙 Y ≫ C) := by bicategory
      _ = 𝟙 (U' ≫ TC ≫ C) ⊗≫ (mC.inv ≫ mC.hom) ▷ C ⊗≫ U' ◁ nC.hom ⊗≫ y' ▷ C := by
        rw [hy]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  dsimp only [Forest.splitCell]
  calc
    _ = 𝟙 _ ⊗≫ U' ◁ θ ▷ (P ≫ C) ⊗≫ U' ◁ TC ◁ rr.hom ▷ C ⊗≫
          (U' ◁ nC.hom ⊗≫ y' ▷ C) ⊗≫ 𝟙 C := by bicategory
    _ = 𝟙 _ ⊗≫ U' ◁ θ ▷ (P ≫ C) ⊗≫
          ((U' ≫ TC) ◁ rr.hom ▷ C ≫ mC.inv ▷ (𝟙 Y ≫ C)) ⊗≫ C ◁ y ⊗≫ 𝟙 C := by
      rw [hy']; bicategory
    _ = 𝟙 _ ⊗≫ U' ◁ θ ▷ (P ≫ C) ⊗≫ mC.inv ▷ (TU ≫ P) ▷ C ⊗≫
          C ◁ (U ◁ rr.hom) ▷ C ⊗≫ C ◁ y ⊗≫ 𝟙 C := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (U' ◁ θ ≫ (α_ _ _ _).inv ≫ mC.inv ▷ TU ≫ (α_ _ _ _).hom ≫ C ◁ mU.inv) ▷
            (P ≫ C) ⊗≫ C ◁ U ◁ ll.hom ▷ C ⊗≫ C ◁ y ⊗≫ 𝟙 C := by
      rw [hu]; bicategory
    _ = 𝟙 _ ⊗≫ (xX ▷ (U' ≫ P) ≫ (C ≫ U) ◁ ll.hom) ▷ C ⊗≫ C ◁ y ⊗≫ 𝟙 C := by
      rw [hx]; bicategory
    _ = 𝟙 _ ⊗≫ ll.hom ▷ C ⊗≫
          ((λ_ C).inv ≫ xX ▷ C ≫ (α_ _ _ _).hom ≫ C ◁ y ≫ (ρ_ C).hom) ⊗≫ 𝟙 C := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hz]; bicategory

/-- The mate forward of a unit. -/
abbrev mateForward (ll : U' ≫ P ≅ 𝟙 Y) (μ : C' ≫ U' ⟶ 𝟙 Y₂) : C' ⟶ P :=
  𝟙 C' ⊗≫ C' ◁ ll.inv ⊗≫ μ ▷ P ⊗≫ 𝟙 P

/-- The mate backward of a unit. -/
abbrev mateBackward (ll : U' ≫ P ≅ 𝟙 Y) (μ : 𝟙 Y₂ ⟶ C' ≫ U') : P ⟶ C' :=
  𝟙 P ⊗≫ μ ▷ P ⊗≫ C' ◁ ll.hom ⊗≫ 𝟙 C'

/-- A cell forward undone by a birth and a unit is the mate of the unit. -/
theorem merge_mate {Z : B} {e : Y ⟶ Z} (ll : U' ≫ P ≅ 𝟙 Y) (b : 𝟙 Y ⟶ U' ≫ C')
    (μ : C' ≫ U' ⟶ 𝟙 Y₂)
    (hz : (ρ_ C').inv ≫ C' ◁ b ≫ (α_ _ _ _).inv ≫ μ ▷ C' ≫ (λ_ C').hom = 𝟙 C')
    (d : C' ≫ e ⟶ P ≫ e)
    (hd : ((λ_ e).inv ≫ b ▷ e ≫ (α_ _ _ _).hom) ≫ U' ◁ d ≫ (α_ _ _ _).inv ≫ ll.hom ▷ e ≫
      (λ_ e).hom = 𝟙 e) :
    d = mateForward ll μ ▷ e := by
  dsimp only [mateForward]
  calc
    d = 𝟙 _ ⊗≫ ((ρ_ C').inv ≫ C' ◁ b ≫ (α_ _ _ _).inv ≫ μ ▷ C' ≫ (λ_ C').hom) ▷ e ⊗≫ d := by
      rw [hz]; bicategory
    _ = 𝟙 _ ⊗≫ C' ◁ b ▷ e ⊗≫ (μ ▷ (C' ≫ e) ≫ 𝟙 Y₂ ◁ d) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ C' ◁ (((λ_ e).inv ≫ b ▷ e ≫ (α_ _ _ _).hom) ≫ U' ◁ d ≫ (α_ _ _ _).inv) ⊗≫
          C' ◁ (ll.hom ≫ ll.inv) ▷ e ⊗≫ μ ▷ (P ≫ e) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ C' ◁ (((λ_ e).inv ≫ b ▷ e ≫ (α_ _ _ _).hom) ≫ U' ◁ d ≫ (α_ _ _ _).inv ≫
            ll.hom ▷ e ≫ (λ_ e).hom) ⊗≫ C' ◁ ll.inv ▷ e ⊗≫ μ ▷ (P ≫ e) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [hd]; bicategory

/-- A cell backward which dies to a unit is the mate of the unit. -/
theorem split_mate {Z : B} {e : Y ⟶ Z} (ll : U' ≫ P ≅ 𝟙 Y) (y : U' ≫ C' ⟶ 𝟙 Y)
    (μ : 𝟙 Y₂ ⟶ C' ≫ U')
    (hz : (λ_ C').inv ≫ μ ▷ C' ≫ (α_ _ _ _).hom ≫ C' ◁ y ≫ (ρ_ C').hom = 𝟙 C')
    (d : P ≫ e ⟶ C' ≫ e)
    (hd : U' ◁ d ≫ (α_ _ _ _).inv ≫ y ▷ e ≫ (λ_ e).hom =
      (α_ _ _ _).inv ≫ ll.hom ▷ e ≫ (λ_ e).hom) :
    d = mateBackward ll μ ▷ e := by
  dsimp only [mateBackward]
  calc
    d = d ⊗≫ ((λ_ C').inv ≫ μ ▷ C' ≫ (α_ _ _ _).hom ≫ C' ◁ y ≫ (ρ_ C').hom) ▷ e := by
      rw [hz]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 Y₂ ◁ d ≫ μ ▷ (C' ≫ e)) ⊗≫ C' ◁ y ▷ e ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ μ ▷ (P ≫ e) ⊗≫
          C' ◁ (U' ◁ d ≫ (α_ _ _ _).inv ≫ y ▷ e ≫ (λ_ e).hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [hd]; bicategory

end Cells

namespace Forest

open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : (unit : M) ⟶ a} {e : a ⟶ unit}

/-- A cap followed by a cup dying at the head is natural in what follows. -/
theorem capMu_natural (μ : e ≫ i ⟶ 𝟙 a) {c c' : M} (h : c ⟶ c') :
    tensorHom (𝟙 a) h ◁ capMu μ c' ≫ (BicatSquare.id (tensorHom (𝟙 a) h)).hom =
      (BicatSquare.paste (capHeadNat e h) (cupHeadNat i h)).hom ≫
        capMu μ c ▷ tensorHom (𝟙 a) h := by
  have hη : IsNatural (BicatSquare.idSides (e ≫ i)).symm (BicatSquare.idSides (𝟙 a)).symm
      μ μ := by
    rw [isNatural_symm_iff]
    simp [idSides]
  have ht := hη.tensor (isNatural_refl (BicatSquare.id h).symm)
  rw [← BicatSquare.tensor_symm, ← BicatSquare.tensor_symm, isNatural_symm_iff] at ht
  have h₁ := isCompatible_elbowId (b := a) h
  have h₂ := isCompatible_capCup (i := i) (e := e) h
  simp only [IsCompatible] at h₁ h₂
  simp only [capMu, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [h₁, reassoc_of% ht, reassoc_of% h₂]

/-- A split followed by a death disappears. -/
theorem capSplit_dyingCell (adj : Bicategory.Adjunction e i) (c : M) :
    (λ_ (capHead e c)).inv ≫ capSplit adj.unit c ▷ capHead e c ≫ (α_ _ _ _).hom ≫
      capHead e c ◁ dyingCell adj.counit c ≫ (ρ_ _).hom = 𝟙 _ := by
  let x : 𝟙 (tensorObj a c) ⟶ tensorHom e (𝟙 c) ≫ tensorHom i (𝟙 c) :=
    (tensorId a c).inv ≫ tensorHom₂ adj.unit (𝟙 (𝟙 c)) ≫ (compTensorRight e i c).inv
  let y : tensorHom i (𝟙 c) ≫ tensorHom e (𝟙 c) ⟶ 𝟙 (tensorObj (unit : M) c) :=
    (compTensorRight i e c).hom ≫ tensorHom₂ adj.counit (𝟙 (𝟙 c)) ≫ (tensorId unit c).hom
  have hx : (tensor.mapAdjunction (adj.prod (Bicategory.Adjunction.id c))).unit = x := by
    change _ = (tensor.mapId (a, c)).inv ≫ tensorHom₂ adj.unit (𝟙 (𝟙 c)) ≫
      tensorHom₂ (𝟙 (e ≫ i)) (λ_ (𝟙 c)).inv ≫
        (tensor.mapComp (Prod.mkHom e (𝟙 c)) (Prod.mkHom i (𝟙 c))).hom
    rw [← Category.assoc (tensorHom₂ adj.unit _), ← Canon.HomFunctor.tensorHom₂_comp,
      Category.comp_id, Category.id_comp, unitors_inv_equal]
    rfl
  have hy : (tensor.mapAdjunction (adj.prod (Bicategory.Adjunction.id c))).counit = y := by
    change _ = ((tensor.mapComp (Prod.mkHom i (𝟙 c)) (Prod.mkHom e (𝟙 c))).inv ≫
      tensorHom₂ (𝟙 (i ≫ e)) (λ_ (𝟙 c)).hom) ≫ tensorHom₂ adj.counit (𝟙 (𝟙 c)) ≫ _
    rw [Category.assoc, ← Category.assoc (tensorHom₂ (𝟙 (i ≫ e)) _),
      ← Canon.HomFunctor.tensorHom₂_comp, Category.comp_id, Category.id_comp, unitors_equal]
    rfl
  have h := (tensor.mapAdjunction (adj.prod (Bicategory.Adjunction.id c))).left_triangle
  rw [hx, hy] at h
  have key := conjugate_zigzag_dying (leftUnitor c) x y h
  have hd : dyingCell adj.counit c =
      𝟙 (cupHead i c ≫ capHead e c) ⊗≫ (leftUnitor c).inv ◁ y ▷ (leftUnitor c).hom ⊗≫
        (leftUnitor c).counit.hom := by
    simp only [dyingCell, closedUnit, cupCap, y, Iso.trans_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.symm_hom]
    bicategory
  have hs : capSplit adj.unit c = x ⊗≫
      tensorHom e (𝟙 c) ◁ (leftUnitor c).unit.hom ▷ tensorHom i (𝟙 c) ⊗≫
        𝟙 (capHead e c ≫ cupHead i c) := by
    simp only [capSplit, capCup, x, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      Iso.symm_inv]
    bicategory
  rw [hd, hs]
  exact key

/-- A cup passed by a split. -/
theorem capSplit_cup (μ' : 𝟙 a ⟶ e ≫ i) (c : M) :
    cupHead i (tensorObj a c) ◁ splitBehind μ' c ≫ (α_ _ _ _).inv ≫
        (cupHeadNat i (capHead e c)).inv ▷ _ ≫ (α_ _ _ _).hom ≫
          capHead e c ◁ (cupHeadNat i (cupHead i c)).inv =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ capSplit μ' c ▷ cupHead i (tensorObj a c) ≫
        (α_ _ _ _).hom := by
  have h := cupHeadNat_natural (i := i) (capSplit μ' c)
  rw [cupHeadNat_comp, cupHeadNat_id] at h
  simp only [BicatSquare.IsNatural, BicatSquare.changeSides, BicatSquare.comp,
    BicatSquare.idSides, Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, id_whiskerRight, Category.id_comp, Category.assoc] at h
  rw [← cancel_mono (capHead e c ◁ (cupHeadNat i (cupHead i c)).hom ≫ (α_ _ _ _).inv ≫
    (cupHeadNat i (capHead e c)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      cupHead i (tensorObj a c) ◁ (compTensorLeft a (capHead e c) (cupHead i c)).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc,
    inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whiskerLeft_comp, splitBehind]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Bicategory.whiskerLeft_comp]
  simp only [compTensorLeft, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeft_comp] at h ⊢
  rw [h]
  simp

variable (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom)
  (r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv)

/-- The mate of the left unit forward. -/
def mergeHead (μ : e ≫ i ⟶ 𝟙 a) (c : M) : capHead e (tensorObj a c) ⟶ pantsHead m c :=
  mateForward (pantsLeftUnit l c) (capMu μ (tensorObj a c))

/-- The mate of the left unit backward. -/
def splitHead (μ' : 𝟙 a ⟶ e ≫ i) (c : M) : pantsHead m c ⟶ capHead e (tensorObj a c) :=
  mateBackward (pantsLeftUnit l c) (capSplit μ' (tensorObj a c))

variable {l r} (hu : UnitsAgree l r)
include hu

/-- A split of the older slot dies to the left unit. -/
theorem dyingCell_joinSplit (adj : Bicategory.Adjunction e i) (q : ℕ) :
    cupHead i (slots a (q + 1)) ◁ joinSplit r adj.unit (slots a q) ≫ (α_ _ _ _).inv ≫
        dyingCell adj.counit (slots a (q + 1)) ▷ capHead e (slots a q) ≫ (λ_ _).hom =
      (α_ _ _ _).inv ≫ (pantsLeftUnit l (slots a q)).hom ▷ capHead e (slots a q) ≫
        (λ_ _).hom :=
  dying_split (pantsRightUnit r (slots a q)) (pantsLeftUnit l (slots a q))
    (capHeadNat e (capHead e (slots a q))) (cupHeadNat i (capHead e (slots a q)))
    (cupHeadNat i (cupHead i (slots a q))) (dyingCell adj.counit (slots a (q + 1)))
    (dyingCell adj.counit (slots a q)) (capSplit adj.unit (slots a q))
    (splitBehind adj.unit (slots a q))
    (dyingCell_natural adj.counit (capHead e (slots a q))) (capSplit_cup adj.unit (slots a q))
    (hu q) (capSplit_dyingCell adj (slots a q))

/-- The split of the older slot is the mate of the left unit. -/
theorem joinSplit_eq (adj : Bicategory.Adjunction e i) (q : ℕ) :
    joinSplit r adj.unit (slots a q) =
      splitHead l adj.unit (slots a q) ▷ capHead e (slots a q) :=
  split_mate _ _ _ (capSplit_dyingCell adj (slots a (q + 1))) _ (dyingCell_joinSplit hu adj q)

/-- The cell forward of a join is the mate of the left unit. -/
theorem joinMerge_eq (adj : Bicategory.Adjunction i e) (q : ℕ) :
    (joinPadded e r q).hom ≫
        tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ adj.counit (𝟙 _)) ▷ _ ≫
          (tensorIso (Iso.refl _) (tensorId _ _) ≪≫ tensorId _ _).hom ▷ _ ≫ (λ_ _).hom =
      mergeHead l adj.counit (slots a q) ▷ dropAll e (q + 1) :=
  merge_mate _ _ _ (bornCell_capMu adj (slots a (q + 1))) _
    (bornCell_joinPadded l r adj hu q)

end Forest

end BordismPresentation.Push
