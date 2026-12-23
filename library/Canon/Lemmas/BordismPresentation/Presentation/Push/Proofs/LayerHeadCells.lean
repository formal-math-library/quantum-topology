/-
The exchanges of the layers are the squares of the heads.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.LayerHeads
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairHeads
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.LayerSlides

/-!
# The exchanges of layers at the head

Pants, cups, caps and pairs are the multiplication, the unit, the counit and the pair at the head
of the nested product, so their exchanges with a path are the squares by which these commute with
what follows them.

## Main results

* `Push.exchange_pants_head` and its analogues for cups, caps and pairs.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorObj tensorHom tensorIso tensorId
  associator coevHeadNat coevSquare tensorIso_refl associatorNat associatorInvNat leftUnitor
  leftUnitorNat associatorReadingIso elbowExchangeSquare compTensorLeft
  tensorComp)
open Canon.SymmetricMonoidalComputad (Word PathReading LayerReading)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The interchange with the second factor is the exchange square of an elbow, undone. -/
theorem elbowExchangeSquare_eq {p q c c' : N.carrier} (f : p ⟶ q) (h : c ⟶ c') :
    Canon.SymmetricMonoidalBicategoryData.elbowExchangeSquare f h =
      (Canon.SymmetricMonoidalBicategoryData.interchange f h).symm := by
  ext
  simp

/-- An inserted inverse of a 1-cell isomorphic to an equivalence is the inserted inverse of the
equivalence. -/
theorem isCompatible_insertedInverse {B : Type u₁} [Bicategory.{w, v} B] {a b m n : B} (α : a ≌ b)
    {r : a ⟶ b} {r' : b ⟶ a} (U : 𝟙 a ≅ r ≫ r') (i : r ≅ α.hom) (j : r' ≅ α.inv)
    (hU : U.hom ≫ i.hom ▷ r' ≫ α.hom ◁ j.hom = α.unit.hom) (F : a ⟶ m) {l l' : m ⟶ n}
    (k : l ≅ l') :
    BicatSquare.IsCompatible
      ((λ_ (F ≫ l)).symm ≪≫ whiskerRightIso U _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (ρ_ _).symm :
        BicatSquare r l F ((r' ≫ F ≫ l) ≫ 𝟙 n))
      (BicatSquare.changeSides (Iso.refl _)
        (whiskerLeftIso _ (whiskerLeftIso _ k.symm) ≪≫ whiskerRightIso j.symm _ ≪≫ (ρ_ _).symm)
        (BicatSquare.equivalenceSquare α F l'))
      i k := by
  simp only [BicatSquare.IsCompatible, BicatSquare.equivalenceSquare, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_inv, id_whiskerRight,
    Category.id_comp, ← hU]
  calc _ = 𝟙 _ ⊗≫ (𝟙 a ◁ (F ◁ k.hom) ≫
          (U.hom ≫ i.hom ▷ r' ≫ α.hom ◁ j.hom) ▷ (F ≫ l')) ⊗≫
        α.hom ◁ α.inv ◁ F ◁ k.inv ⊗≫ α.hom ◁ j.inv ▷ (F ≫ l) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (U.hom ≫ i.hom ▷ r' ≫ α.hom ◁ j.hom) ▷ (F ≫ l) ⊗≫
        α.hom ◁ α.inv ◁ F ◁ (k.hom ≫ k.inv) ⊗≫ α.hom ◁ j.inv ▷ (F ≫ l) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (U.hom ≫ i.hom ▷ r' ≫ α.hom ◁ (j.hom ≫ j.inv)) ▷ (F ≫ l) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]; bicategory

/-- Pasting with the identity square and moving the middle side changes nothing but unitors. -/
theorem paste_changeSides_id {B : Type u₁} [Bicategory.{w, v} B] {a a' b b' c c' : B}
    {f : a ⟶ a'} {g g' : b ⟶ b'} {k : c ⟶ c'} {r : a ⟶ b} {r' : a' ⟶ b'} {s : b ⟶ c}
    {s' : b' ⟶ c'} (A : BicatSquare r r' f g) (T : g ≅ g') (I : BicatSquare s s' g' k) :
    (BicatSquare.paste A
        (BicatSquare.paste (BicatSquare.changeSides T.symm (Iso.refl _) I) (BicatSquare.id k))).inv
      =
      (whiskerLeftIso r (ρ_ s)).hom ▷ k ≫
        (BicatSquare.paste (BicatSquare.changeSides (Iso.refl _) T A) I).inv ≫
          f ◁ (whiskerLeftIso r' (ρ_ s')).inv := by
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_hom,
    id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  bicategory

/-- A cell carried along comparisons of its four sides, with the comparisons of the first and
last side cancelled. -/
theorem comparisons_comp {B : Type u₁} [Bicategory.{w, v} B] {a b c a' : B} {H H₁ P : a ⟶ b}
    {H' H₁' P' : a' ⟶ c} {g g₁ : b ⟶ c} {k k₁ : a ⟶ a'} (r : H₁ ≅ H) (A : P ≅ H)
    (r' : H₁' ≅ H') (A' : P' ≅ H') (e : g₁ ≅ g) (E : k₁ ≅ k) (Z : H ≫ g ≅ k ≫ H') :
    (whiskerRightIso (r ≪≫ A.symm) g ≪≫ whiskerLeftIso P e.symm).hom ≫
        (whiskerRightIso A g₁ ≪≫ whiskerLeftIso H e ≪≫ Z ≪≫ whiskerRightIso E.symm H' ≪≫
          whiskerLeftIso k₁ A'.symm).hom =
      r.hom ▷ g ≫ Z.hom ≫ k ◁ r'.inv ≫
        (whiskerRightIso E.symm H₁' ≪≫ whiskerLeftIso k₁ (r' ≪≫ A'.symm)).hom := by
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp]
  rw [reassoc_of% (whisker_exchange A.hom e.inv), reassoc_of% (whisker_exchange E.inv r'.inv)]
  simp

/-- A cell behind comparisons of its first side, these cancelled. -/
theorem comparisons_left {B : Type u₁} [Bicategory.{w, v} B] {a b c : B} {H H₁ P : a ⟶ b}
    {g g₁ : b ⟶ c} {X : a ⟶ c} (r : H₁ ≅ H) (A : P ≅ H) (e : g₁ ≅ g) (W : H ≫ g ≅ X) :
    (whiskerRightIso (r ≪≫ A.symm) g ≪≫ whiskerLeftIso P e.symm).hom ≫
        (whiskerRightIso A g₁ ≪≫ whiskerLeftIso H e ≪≫ W).hom =
      r.hom ▷ g ≫ W.hom := by
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc, comp_whiskerRight]
  rw [reassoc_of% (whisker_exchange A.hom e.inv)]
  simp

/-- An inserted inverse of an identity exchanges with squares by their pasting. -/
theorem isNatural_insertedIdentity {B : Type u₁} [Bicategory.{w, v} B] {a a' m m' n n' : B}
    {F : a ⟶ m} {F' : a' ⟶ m'} {l : m ⟶ n} {l' : m' ⟶ n'} {X : a ⟶ a'} {G : m ⟶ m'} {Q : n ⟶ n'}
    (M : BicatSquare F F' X G) (L : BicatSquare l l' G Q) :
    BicatSquare.IsNatural
      (BicatSquare.comp ((λ_ (F ≫ l)).symm ≪≫ whiskerRightIso (λ_ (𝟙 a)).symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (ρ_ _).symm : BicatSquare (𝟙 a) l F ((𝟙 a ≫ F ≫ l) ≫ 𝟙 n)) L)
      (BicatSquare.comp (BicatSquare.id X)
        ((λ_ (F' ≫ l')).symm ≪≫ whiskerRightIso (λ_ (𝟙 a')).symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (ρ_ _).symm : BicatSquare (𝟙 a') l' F' ((𝟙 a' ≫ F' ≫ l') ≫ 𝟙 n')))
      M.inv ((ρ_ _ ≪≫ λ_ _).hom ▷ Q ≫ (BicatSquare.paste M L).inv ≫
        X ◁ (ρ_ _ ≪≫ λ_ _).inv) := by
  simp only [BicatSquare.IsNatural, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  symm
  calc _ = 𝟙 _ ⊗≫ F ◁ (L.hom ≫ L.inv) ⊗≫ M.inv ▷ l' ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The square of pants is, along the bracketing of their two letters, the inserted inverse of
the associator. -/
theorem isCompatible_pantsSquare (L : List PUnit.{u + 1}) :
    BicatSquare.IsCompatible ((pantsReading D).square L)
      (BicatSquare.changeSides (Iso.refl _)
        (whiskerLeftIso _ (ρ_ _) ≪≫ (pantsLayerIso D L).symm ≪≫ (ρ_ _).symm)
        (BicatSquare.equivalenceSquare (associator D.obj D.obj (nest (letterValue D) L))
          (tensorHom D.mul (𝟙 (nest (letterValue D) L)))
          (𝟙 (nest (letterValue D) (letter :: L)))))
      (associatorReadingIso D.obj D.obj (nest (letterValue D) L)) (Iso.refl _) := by
  have e := isCompatible_insertedInverse (associator D.obj D.obj (nest (letterValue D) L))
    ((Word.tensor circle circle).readingInverse (letterValue D) L).unit
    (associatorReadingIso D.obj D.obj (nest (letterValue D) L))
    (λ_ _ ≪≫ whiskerRightIso (tensorId _ _) _ ≪≫ λ_ _) (readingInverse_pair_unit D L)
    (tensorHom D.mul (𝟙 (nest (letterValue D) L)))
    (Iso.refl (𝟙 (nest (letterValue D) (letter :: L))))
  refine (congrArg (fun z => BicatSquare.IsCompatible _ (BicatSquare.changeSides _ z _) _ _) ?_).mp
    e
  simp only [pantsLayerIso]
  have cancel : ∀ {b b' : N.carrier} {g g₁ g₂ g₃ : b ⟶ b'} (R : g ≅ g₁) (X : g₂ ≅ g)
      (Y : g₂ ≅ g₃), R ≪≫ (X ≪≫ R).symm ≪≫ Y = X.symm ≪≫ Y := fun _ _ _ => by ext; simp
  refine (Iso.ext ?_).trans (cancel _ _ _).symm
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_inv, Bicategory.whiskerLeft_id, Category.id_comp]

/-- The pants at the head pass what follows them by the bracketing of their factors and the
exchange square of the multiplication. -/
theorem pantsHeadNat_eq {a c c' : N.carrier} (m : tensorObj a a ⟶ a) (h : c ⟶ c') :
    Forest.pantsHeadNat m h =
      BicatSquare.paste
        (BicatSquare.changeSides (Iso.refl _) (tensorIso (tensorId a a) (Iso.refl h))
          (associatorInvNat (𝟙 a) (𝟙 a) h))
        (elbowExchangeSquare m h) := by
  have e : elbowExchangeSquare m h =
      BicatSquare.changeSides (tensorIso (tensorId a a) (Iso.refl h)) (Iso.refl _)
        (BicatSquare.tensor
          (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm : BicatSquare m m _ (𝟙 a))
          (BicatSquare.id h)) := by
    simp only [elbowExchangeSquare]
    rw [show BicatSquare.idSides m = BicatSquare.changeSides (tensorId a a) (Iso.refl _)
      (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm) by ext; simp]
    rw [← BicatSquare.changeSides_refl (BicatSquare.id h), BicatSquare.tensor_changeSides,
      BicatSquare.changeSides_refl (BicatSquare.id h)]
    congr 1
    ext; exact Canon.HomFunctor.tensorHom₂_id _ _
  rw [e, BicatSquare.paste_changeSides, BicatSquare.changeSides_refl, Forest.pantsHeadNat]

variable {L L' : List PUnit.{u + 1}} (q : Layers RibbonLayer L L')

/-- The exchange of pants is the square of the pants at the head, undone. -/
theorem exchange_pants_head :
    LayerReading.exchange ((pantsReading D).square L) ((pantsReading D).square L') q =
      whiskerRightIso (ρ_ _ ≪≫ pantsLayerIso D L) _ ≪≫
        whiskerLeftIso _ (q.evalLift (letterValue D) (fun g => layerValue D g) letter) ≪≫
        (Forest.pantsHeadNat D.mul (q.eval (letterValue D) fun g => layerValue D g)).symm ≪≫
        whiskerRightIso ((q.lift letter).evalLift (letterValue D) (fun g => layerValue D g)
            letter ≪≫
          tensorIso (Iso.refl _) (q.evalLift (letterValue D) (fun g => layerValue D g) letter)).symm
          _ ≪≫
        whiskerLeftIso _ ((pantsLayerIso D L').symm ≪≫ (ρ_ _).symm) := by
  refine Iso.ext (BicatSquare.IsNatural.eq_transport
    ((Word.tensor circle circle).readingInverse (letterValue D) L) ?_).symm
  refine BicatSquare.IsNatural.congr
    ((isCompatible_pantsSquare D L).comp (BicatSquare.isCompatible_refl _)).symm
    ((Word.isCompatible_slide_pair letter letter q).comp (isCompatible_pantsSquare D L')).symm ?_
  dsimp only [Word.slide]
  rw [BicatSquare.comp_changeSides, BicatSquare.comp_changeSides]
  refine (BicatSquare.isNatural_equivalenceSquare
    (associatorNat (𝟙 D.obj) (𝟙 D.obj) (q.eval (letterValue D) fun g => layerValue D g))
    (BicatSquare.changeSides (tensorIso (tensorId D.obj D.obj) (Iso.refl _)).symm (Iso.refl _)
      (elbowExchangeSquare D.mul (q.eval (letterValue D) fun g => layerValue D g)))
    (BicatSquare.id _)).changeSides ?_ ?_
  · rw [elbowExchangeSquare_eq]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Iso.refl_inv,
      Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id, Category.assoc]
    erw [inv_hom_whiskerRight]
    simp only [Category.comp_id]
    rfl
  · rw [paste_changeSides_id]
    rw [pantsHeadNat_eq]
    generalize pantsLayerIso D L = PL, pantsLayerIso D L' = PR
    refine (comparisons_comp _ (ρ_ _ ≪≫ PL) (whiskerLeftIso _ (ρ_ _)) (ρ_ _ ≪≫ PR) _ _ _).trans ?_
    simp only [Category.assoc]
    rfl

/-- The square of a cup is the inserted inverse of the left unitor. -/
theorem isCompatible_cupSquare (L : List PUnit.{u + 1}) :
    BicatSquare.IsCompatible ((cupReading D).square L)
      (BicatSquare.changeSides (Iso.refl _)
        (whiskerLeftIso _ (ρ_ _) ≪≫ (cupLayerIso D L).symm ≪≫ (ρ_ _).symm)
        (BicatSquare.equivalenceSquare (leftUnitor (nest (letterValue D) L))
          (tensorHom D.unit (𝟙 (nest (letterValue D) L)))
          (𝟙 (nest (letterValue D) (letter :: L)))))
      (Iso.refl _) (Iso.refl _) := by
  have hU : ∀ {a b : N.carrier} (α : a ≌ b),
      α.unit.hom ≫ (Iso.refl α.hom).hom ▷ α.inv ≫ α.hom ◁ (Iso.refl α.inv).hom = α.unit.hom :=
    fun _ => by simp
  have e := isCompatible_insertedInverse (leftUnitor (nest (letterValue D) L))
    (leftUnitor (nest (letterValue D) L)).unit (Iso.refl _) (Iso.refl _) (hU _)
    (tensorHom D.unit (𝟙 (nest (letterValue D) L)))
    (Iso.refl (𝟙 (nest (letterValue D) (letter :: L))))
  refine (congrArg (fun z => BicatSquare.IsCompatible _ (BicatSquare.changeSides _ z _) _ _) ?_).mp
    e
  simp only [cupLayerIso]
  refine (Iso.ext ?_).trans (Iso.self_symm_id_assoc _ _).symm
  simp

/-- The exchange of a cup is the square of the cup at the head, undone. -/
theorem exchange_cup_head :
    LayerReading.exchange ((cupReading D).square L) ((cupReading D).square L') q =
      whiskerRightIso (ρ_ _ ≪≫ cupLayerIso D L) _ ≪≫
        whiskerLeftIso _ (q.evalLift (letterValue D) (fun g => layerValue D g) letter) ≪≫
        (Forest.cupHeadNat D.unit (q.eval (letterValue D) fun g => layerValue D g)).symm ≪≫
        whiskerLeftIso _ ((cupLayerIso D L').symm ≪≫ (ρ_ _).symm) := by
  refine Iso.ext (BicatSquare.IsNatural.eq_transport
    ((Word.unit : Word PUnit.{u + 1}).readingInverse (letterValue D) L) ?_).symm
  refine BicatSquare.IsNatural.congr
    ((isCompatible_cupSquare D L).comp (BicatSquare.isCompatible_refl _)).symm
    ((BicatSquare.isCompatible_refl _).comp (isCompatible_cupSquare D L')).symm ?_
  dsimp only [Word.slide]
  rw [BicatSquare.comp_changeSides, BicatSquare.comp_changeSides_right]
  refine (BicatSquare.isNatural_equivalenceSquare
    (leftUnitorNat (q.eval (letterValue D) fun g => layerValue D g))
    (elbowExchangeSquare D.unit (q.eval (letterValue D) fun g => layerValue D g))
    (BicatSquare.id _)).changeSides ?_ ?_
  · rw [elbowExchangeSquare_eq]
    simp
    rfl
  · simp only [Forest.cupHeadNat]
    generalize cupLayerIso D L = PL, cupLayerIso D L' = PR
    refine (comparisons_left (whiskerLeftIso _ (ρ_ _)) (ρ_ _ ≪≫ PL) _ _).trans ?_
    have h := paste_changeSides_id
      (leftUnitorNat (q.eval (letterValue D) fun g => layerValue D g)).mate (Iso.refl _)
      (elbowExchangeSquare D.unit (q.eval (letterValue D) fun g => layerValue D g))
    rw [Iso.refl_symm, BicatSquare.changeSides_refl, BicatSquare.changeSides_refl] at h
    erw [h]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
      Bicategory.whiskerLeft_comp, Category.assoc]
    refine congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) rfl ?_)
    refine Eq.trans ?_ (whiskerLeft_inv_hom_assoc (q.eval (letterValue D) fun g => layerValue D g)
      (whiskerLeftIso (leftUnitor (nest (letterValue D) L')).inv
        (ρ_ (tensorHom D.unit (𝟙 (nest (letterValue D) L'))))) _).symm
    exact (Bicategory.whiskerLeft_comp _ _ _).symm

/-- The exchange of a cap is the square of the cap at the head, undone. -/
theorem exchange_cap_head :
    LayerReading.exchange ((capReading D).square L) ((capReading D).square L') q =
      whiskerRightIso (ρ_ _ ≪≫ capLayerIso D L) _ ≪≫
        (Forest.capHeadNat D.counit (q.eval (letterValue D) fun g => layerValue D g)).symm ≪≫
        whiskerRightIso (q.evalLift (letterValue D) (fun g => layerValue D g) letter).symm _ ≪≫
        whiskerLeftIso _ ((capLayerIso D L').symm ≪≫ (ρ_ _).symm) := by
  refine Iso.ext (BicatSquare.IsNatural.eq_transport
    (circle.readingInverse (letterValue D) L) ?_).symm
  dsimp only [Word.slide]
  rw [BicatSquare.comp_changeSides_left]
  refine (isNatural_insertedIdentity
    (elbowExchangeSquare D.counit (q.eval (letterValue D) fun g => layerValue D g))
    (leftUnitorNat (q.eval (letterValue D) fun g => layerValue D g))).changeSides_right ?_ ?_
  · rw [elbowExchangeSquare_eq]
    simp
    rfl
  · simp only [Forest.capHeadNat, capLayerIso, Iso.trans_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.symm_hom]
    exact ((Category.assoc _ _ _).trans (congrArg (fun z => _ ≫ z) ((Category.assoc _ _ _).trans
      (congrArg (fun z => _ ≫ z) (whisker_exchange _ _))))).symm

/-- The square of a pair is, along the bracketing of their two letters, the inserted inverse of
the left unitor. -/
theorem isCompatible_pairSquare (L : List PUnit.{u + 1}) :
    BicatSquare.IsCompatible ((pairReading D).square L)
      (BicatSquare.changeSides (Iso.refl _) ((pairLayerIso D L).symm ≪≫ (ρ_ _).symm)
        (BicatSquare.equivalenceSquare (leftUnitor (nest (letterValue D) L))
          (tensorHom (D.unit ≫ D.comul) (𝟙 (nest (letterValue D) L)))
          (associator D.obj D.obj (nest (letterValue D) L)).hom))
      (Iso.refl _) (associatorReadingIso D.obj D.obj (nest (letterValue D) L)) := by
  have e := isCompatible_insertedInverse (leftUnitor (nest (letterValue D) L))
    (leftUnitor (nest (letterValue D) L)).unit (Iso.refl _) (Iso.refl _) (by simp)
    (tensorHom (D.unit ≫ D.comul) (𝟙 (nest (letterValue D) L)))
    (associatorReadingIso D.obj D.obj (nest (letterValue D) L))
  refine (congrArg (fun z => BicatSquare.IsCompatible _ (BicatSquare.changeSides _ z _) _ _) ?_).mp
    e
  ext
  simp only [pairLayerIso, Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, whiskerRightIso_hom,
    whiskerLeftIso_hom, id_whiskerRight, Category.id_comp]
  rfl

/-- The exchange of a pair is the square of the pair at the head, undone. -/
theorem exchange_pair_head :
    LayerReading.exchange ((pairReading D).square L) ((pairReading D).square L') q =
      whiskerRightIso (ρ_ _ ≪≫ pairLayerIso D L) _ ≪≫
        whiskerLeftIso _ ((q.lift letter).evalLift (letterValue D) (fun g => layerValue D g)
            letter ≪≫
          tensorIso (Iso.refl _) (q.evalLift (letterValue D) (fun g => layerValue D g) letter)) ≪≫
        (coevHeadNat (D.unit ≫ D.comul) (q.eval (letterValue D) fun g => layerValue D g)).symm ≪≫
        whiskerLeftIso _ ((pairLayerIso D L').symm ≪≫ (ρ_ _).symm) := by
  refine Iso.ext (BicatSquare.IsNatural.eq_transport
    ((Word.unit : Word PUnit.{u + 1}).readingInverse (letterValue D) L) ?_).symm
  refine BicatSquare.IsNatural.congr
    ((isCompatible_pairSquare D L).comp (Word.isCompatible_slide_pair letter letter q)).symm
    ((BicatSquare.isCompatible_refl _).comp (isCompatible_pairSquare D L')).symm ?_
  dsimp only [Word.slide]
  rw [BicatSquare.comp_changeSides, BicatSquare.comp_changeSides_right]
  refine (BicatSquare.isNatural_equivalenceSquare
    (leftUnitorNat (q.eval (letterValue D) fun g => layerValue D g))
    (BicatSquare.tensor (coevSquare (D.unit ≫ D.comul))
      (BicatSquare.id (q.eval (letterValue D) fun g => layerValue D g)))
    (associatorNat (𝟙 D.obj) (𝟙 D.obj)
      (q.eval (letterValue D) fun g => layerValue D g))).changeSides ?_ ?_
  · rw [Canon.SymmetricMonoidalBicategoryData.coevSquare_eq, ← BicatSquare.changeSides_refl
        (BicatSquare.id (q.eval (letterValue D) fun g => layerValue D g)),
      BicatSquare.tensor_changeSides, BicatSquare.tensor_idSides_id, tensorIso_refl]
    simp [whiskerLeftIso, whiskerRightIso]
  · generalize pairLayerIso D L = PL, pairLayerIso D L' = PR
    change _ = (coevHeadNat (D.unit ≫ D.comul)
      (q.eval (letterValue D) fun g => layerValue D g)).inv ≫ _
    refine (congrArg (fun z => (whiskerRightIso z _ ≪≫ _).hom ≫ _) (Iso.refl_trans _).symm).trans ?_
    refine (comparisons_left (Iso.refl _) (ρ_ _ ≪≫ PL) _ _).trans ?_
    simp only [Iso.refl_hom, id_whiskerRight]
    exact Category.id_comp _

end BordismPresentation.Push
