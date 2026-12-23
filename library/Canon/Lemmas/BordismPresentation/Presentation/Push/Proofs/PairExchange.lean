/-
Two pairs put in by layers in either order.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadSquares
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairPassSquare
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps

/-!
# Two pairs in either order

A pair layer at the head followed by a second one at the head is, by the interchange, the second
one followed by the first behind its two letters.  On the scanned states this interchange is the
push which reorders the two pairs.  So a planar loop in front of both layers scans along either
order to a planar loop, and the reordering carries one to the other.

## Main definitions

* `Push.reorderRun`, `Push.reorderCell`: two pairs change places in runs and between tails.
* `Push.tailCell`, `Push.scanCell`: cells of tails, and cells in front of a layer, on states.

## Main results

* `Push.pairCell_interchange`: the interchange of two pairs is the passage of one by the other.
* `Push.pairLayers_scan`, `Push.reorder_pairLayers`: a cell in front of both layers passes the
  reordering.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest coevHead coevHeadNat compTensorLeft tensorIso
  tensorHom Layer)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section

open Canon.SymmetricMonoidalBicategoryData (tensorObj)

/-- A letter in front of a carried cell is its square with a letter in front. -/
theorem liftCellMap_eq_stepSquare {M : Type*} [Bicategory M]
    [Canon.SymmetricMonoidalBicategory M] {a : M} {m : tensorObj a a ⟶ a}
    {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a} {q r : ℕ} {L L' : List PUnit.{u + 1}}
    {x : Fin q} {x' : Fin r} {cs : NestColouring q L'} {cs' : NestColouring r L}
    {f : nest (Forest.letterObj a) L ⟶ nest (Forest.letterObj a) L'}
    {F : Forest.slots a r ⟶ Forest.slots a q}
    (e : Forest.Carries (Forest.act m r x') (Forest.act m q x) F)
    (s : f ≫ Forest.openForest m i q cs ≅ Forest.openForest m i r cs' ≫ F) :
    Forest.liftCellMap x e s = Forest.stepSquare s e := by
  simp only [Forest.liftCellMap, Forest.stepSquare, tensor_id_square]

end

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q r : ℕ}

/-- A carried cell read along an isomorphic 1-cell, with a letter in front. -/
theorem liftCellMap_whiskerRight {L L' : List PUnit.{u + 1}} {x : Fin q} {x' : Fin r}
    {cs : NestColouring q L'} {cs' : NestColouring r L}
    {f f' : nest (letterValue D) L ⟶ nest (letterValue D) L'} (η : f ≅ f')
    {F : Forest.slots D.obj r ⟶ Forest.slots D.obj q}
    (e : Forest.Carries (Forest.act D.mul r x') (Forest.act D.mul q x) F)
    (s : f' ≫ Forest.openForest D.mul D.unit q cs ≅ Forest.openForest D.mul D.unit r cs' ≫ F) :
    Forest.liftCellMap x e (whiskerRightIso η _ ≪≫ s) =
      whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj)) η) _ ≪≫ Forest.liftCellMap x e s := by
  have h := Canon.HomFunctor.compTensorLeft_natural_left D.obj η.hom
    (Forest.openForest D.mul D.unit q cs)
  refine Iso.ext ?_
  simp only [Forest.liftCellMap]
  generalize compTensorLeft D.obj f' (Forest.openForest D.mul D.unit q cs) = C' at h ⊢
  generalize compTensorLeft D.obj f (Forest.openForest D.mul D.unit q cs) = C at h ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, comp_whiskerRight]
  have h' : Canon.SymmetricMonoidalBicategoryData.tensorHom₂ (𝟙 (𝟙 D.obj)) η.hom ▷
        tensorHom (𝟙 D.obj) (Forest.openForest D.mul D.unit q cs) ≫
      C'.hom ≫ Canon.SymmetricMonoidalBicategoryData.tensorHom₂ (𝟙 (𝟙 D.obj)) s.hom =
      C.hom ≫ Canon.SymmetricMonoidalBicategoryData.tensorHom₂ (𝟙 (𝟙 D.obj))
        (η.hom ▷ Forest.openForest D.mul D.unit q cs ≫ s.hom) := by
    rw [reassoc_of% h, ← Canon.HomFunctor.tensorHom₂_comp, Category.id_comp]
  have h'' := congrArg (fun t => (α_ (tensorHom (𝟙 D.obj) f)
    (tensorHom (𝟙 D.obj) (Forest.openForest D.mul D.unit q cs)) (Forest.act D.mul q x)).inv ≫
      t ▷ Forest.act D.mul q x) h'
  simp only [comp_whiskerRight, associator_inv_naturality_left_assoc] at h'' ⊢
  exact (reassoc_of% h'') _ |>.symm

/-- A cell in front of two pairs of layers which differ by an isomorphism passes, scanned along
either pair, the passage of the two pairs in front of what follows. -/
theorem interchange_conj {B : Type*} [Bicategory B] {W W₁ W₁' W₂ Q U : B} {g₁ : W ⟶ W₁}
    {g₂ : W₁ ⟶ W₂} {g₁' : W ⟶ W₁'} {g₂' : W₁' ⟶ W₂} {O : W ⟶ Q} {O₁ : W₁ ⟶ Q} {O₁' : W₁' ⟶ Q}
    {O₂ : W₂ ⟶ Q} {E F P : Q ⟶ Q} {d : Q ⟶ U} (S₁ : g₁ ≫ O₁ ≅ O ≫ E) (S₂ : g₂ ≫ O₂ ≅ O₁ ≫ F)
    (S₁' : g₁' ≫ O₁' ≅ O ≫ F) (S₂' : g₂' ≫ O₂ ≅ O₁' ≫ E) (ι : g₁ ≫ g₂ ≅ g₁' ≫ g₂')
    (π : E ≫ F ≅ F ≫ E)
    (e : ι.hom ▷ O₂ ≫
        (α_ _ _ _ ≪≫ whiskerLeftIso _ S₂' ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso S₁' _ ≪≫
          α_ _ _ _).hom =
      (α_ _ _ _ ≪≫ whiskerLeftIso _ S₂ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso S₁ _ ≪≫
          α_ _ _ _).hom ≫ O ◁ π.hom)
    (z : O₂ ≫ P ≫ d ⟶ O₂ ≫ P ≫ d) :
    let T₁ := (α_ g₁ O₁ ((F ≫ P) ≫ d)).symm ≪≫ whiskerRightIso S₁ _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso O (α_ E (F ≫ P) d).symm
    let T₂ := (α_ g₂ O₂ (P ≫ d)).symm ≪≫ whiskerRightIso S₂ _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso O₁ (α_ F P d).symm
    let T₁' := (α_ g₁' O₁' ((E ≫ P) ≫ d)).symm ≪≫ whiskerRightIso S₁' _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso O (α_ F (E ≫ P) d).symm
    let T₂' := (α_ g₂' O₂ (P ≫ d)).symm ≪≫ whiskerRightIso S₂' _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso O₁' (α_ E P d).symm
    let κ : (E ≫ F ≫ P) ≫ d ⟶ (F ≫ E ≫ P) ≫ d :=
      ((α_ E F P).inv ≫ π.hom ▷ P ≫ (α_ F E P).hom) ▷ d
    (T₁.inv ≫ g₁ ◁ (T₂.inv ≫ g₂ ◁ z ≫ T₂.hom) ≫ T₁.hom) ≫ O ◁ κ =
      O ◁ κ ≫ (T₁'.inv ≫ g₁' ◁ (T₂'.inv ≫ g₂' ◁ z ≫ T₂'.hom) ≫ T₁'.hom) := by
  intro T₁ T₂ T₁' T₂' κ
  let C := α_ g₁ g₂ O₂ ≪≫ whiskerLeftIso _ S₂ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso S₁ F ≪≫
    α_ O E F
  let C' := α_ g₁' g₂' O₂ ≪≫ whiskerLeftIso _ S₂' ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso S₁' E ≪≫
    α_ O F E
  change ι.hom ▷ O₂ ≫ C'.hom = C.hom ≫ O ◁ π.hom at e
  have e' : O ◁ π.hom ≫ C'.inv = C.inv ≫ ι.hom ▷ O₂ := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← e, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hT : T₁.inv ≫ g₁ ◁ (T₂.inv ≫ g₂ ◁ z ≫ T₂.hom) ≫ T₁.hom =
      𝟙 _ ⊗≫ C.inv ▷ (P ≫ d) ⊗≫ (g₁ ≫ g₂) ◁ z ⊗≫ C.hom ▷ (P ≫ d) ⊗≫ 𝟙 _ := by
    dsimp [T₁, T₂, C, whiskerLeftIso, whiskerRightIso]
    bicategory
  have hT' : T₁'.inv ≫ g₁' ◁ (T₂'.inv ≫ g₂' ◁ z ≫ T₂'.hom) ≫ T₁'.hom =
      𝟙 _ ⊗≫ C'.inv ▷ (P ≫ d) ⊗≫ (g₁' ≫ g₂') ◁ z ⊗≫ C'.hom ▷ (P ≫ d) ⊗≫ 𝟙 _ := by
    dsimp [T₁', T₂', C', whiskerLeftIso, whiskerRightIso]
    bicategory
  rw [hT, hT']
  clear_value C C'
  symm
  calc
    _ = 𝟙 _ ⊗≫ (O ◁ π.hom ≫ C'.inv) ▷ (P ≫ d) ⊗≫ (g₁' ≫ g₂') ◁ z ⊗≫ C'.hom ▷ (P ≫ d) ⊗≫
        𝟙 _ := by
      dsimp [κ]; bicategory
    _ = 𝟙 _ ⊗≫ C.inv ▷ (P ≫ d) ⊗≫ (ι.hom ▷ (O₂ ≫ P ≫ d) ≫ (g₁' ≫ g₂') ◁ z) ⊗≫
        C'.hom ▷ (P ≫ d) ⊗≫ 𝟙 _ := by
      rw [e']; bicategory
    _ = 𝟙 _ ⊗≫ C.inv ▷ (P ≫ d) ⊗≫ (g₁ ≫ g₂) ◁ z ⊗≫ (ι.hom ▷ O₂ ≫ C'.hom) ▷ (P ≫ d) ⊗≫
        𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [e]; dsimp [κ]; bicategory

variable {D}

/-- A 2-cell between tails, on the values of states with one colouring. -/
abbrev tailCell {L : List PUnit.{u + 1}} (cs : NestColouring q L) {ps ps' : List (Fin q × Fin q)}
    (κ : tail D ps ⟶ tail D ps') :
    (⟨q, cs, ps⟩ : State L).value D ⟶ (⟨q, cs, ps'⟩ : State L).value D :=
  Forest.openForest D.mul D.unit q cs ◁ κ

variable (D)

/-- The two newest pairs of a run change places by the passage of one by the other. -/
def reorderRun (a b c d : Fin q) (ps : List (Fin q × Fin q)) :
    pairsRun D ((a, b) :: (c, d) :: ps) ≅ pairsRun D ((c, d) :: (a, b) :: ps) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso ((ColourMap.pair D a b).pairNat c d) _ ≪≫ α_ _ _ _

/-- The two newest pairs change places. -/
def reorderCell (a b c d : Fin q) (ps : List (Fin q × Fin q)) :
    tail D ((a, b) :: (c, d) :: ps) ⟶ tail D ((c, d) :: (a, b) :: ps) :=
  (reorderRun D a b c d ps).hom ▷ _

/-- A cell in front of a layer, read in the scanned state. -/
abbrev scanCell {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L') (t : State L')
    (z : t.value D ⟶ t.value D) : (scanState f t).value D ⟶ (scanState f t).value D :=
  (stateCell D f t).inv ≫ f.eval (letterValue D) (fun g => layerValue D g) ◁ z ≫
    (stateCell D f t).hom

/-- Two pairs put in at the head, one after the other. -/
def twoPairsFront {L : List PUnit.{u + 1}} (a b c d : Fin q) (cs : NestColouring q L) :
    (coevHead (D.unit ≫ D.comul) (nest (letterValue D) L) ≫
        coevHead (D.unit ≫ D.comul) (nest (letterValue D) (PUnit.unit :: PUnit.unit :: L))) ≫
      Forest.openForest D.mul D.unit q
        (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (c, d, a, b, cs) ≅
    Forest.openForest D.mul D.unit q cs ≫ Forest.pairAct D.mul (D.unit ≫ D.comul) a b ≫
      Forest.pairAct D.mul (D.unit ≫ D.comul) c d :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _ (Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) c d
      (L := PUnit.unit :: PUnit.unit :: L) (a, b, cs)) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) a b cs) _ ≪≫
    α_ _ _ _

/-- A pair behind two letters. -/
def pairBehind {L : List PUnit.{u + 1}} (a b c d : Fin q) (cs : NestColouring q L) :
    tensorHom (𝟙 D.obj) (tensorHom (𝟙 D.obj)
        (coevHead (D.unit ≫ D.comul) (nest (letterValue D) L))) ≫
      Forest.openForest D.mul D.unit q
        (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (c, d, a, b, cs) ≅
    Forest.openForest D.mul D.unit q (L := PUnit.unit :: PUnit.unit :: L) (c, d, cs) ≫
      Forest.pairAct D.mul (D.unit ≫ D.comul) a b :=
  Forest.liftCellMap c (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) a b c)
    (m := D.mul) (i := D.unit) (q' := q)
    (L := PUnit.unit :: L) (L' := PUnit.unit :: PUnit.unit :: PUnit.unit :: L)
    (cs := (d, a, b, cs)) (cs' := (d, cs))
    (f := tensorHom (𝟙 D.obj) (coevHead (D.unit ≫ D.comul) (nest (letterValue D) L)))
    (Forest.liftCellMap d (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) a b d)
      (m := D.mul) (i := D.unit) (q' := q) (L := L) (L' := PUnit.unit :: PUnit.unit :: L)
      (cs := (a, b, cs)) (cs' := cs)
      (f := coevHead (D.unit ≫ D.comul) (nest (letterValue D) L))
      (Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) a b cs))

/-- A pair put in at the head and a second one behind its two letters. -/
def twoPairsBehind {L : List PUnit.{u + 1}} (a b c d : Fin q) (cs : NestColouring q L) :
    (coevHead (D.unit ≫ D.comul) (nest (letterValue D) L) ≫
        tensorHom (𝟙 D.obj) (tensorHom (𝟙 D.obj)
          (coevHead (D.unit ≫ D.comul) (nest (letterValue D) L)))) ≫
      Forest.openForest D.mul D.unit q
        (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (c, d, a, b, cs) ≅
    Forest.openForest D.mul D.unit q cs ≫ Forest.pairAct D.mul (D.unit ≫ D.comul) c d ≫
      Forest.pairAct D.mul (D.unit ≫ D.comul) a b :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _ (pairBehind D a b c d cs) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) c d cs) _ ≪≫
    α_ _ _ _

/-- **The interchange of two pairs is the passage of one pair by the other.** -/
theorem pairCell_interchange {L : List PUnit.{u + 1}} (a b c d : Fin q) (cs : NestColouring q L) :
    (coevHeadNat (D.unit ≫ D.comul) (coevHead (D.unit ≫ D.comul) (nest (letterValue D) L))).hom ▷
          Forest.openForest D.mul D.unit q
            (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (c, d, a, b, cs) ≫
        (twoPairsBehind D a b c d cs).hom =
      (twoPairsFront D a b c d cs).hom ≫
        Forest.openForest D.mul D.unit q cs ◁
          (pairPass D (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) a b c)
            (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) a b d)).hom := by
  rw [pairPass_eq]
  simp only [twoPairsBehind, twoPairsFront, pairBehind]
  rw [liftCellMap_eq_stepSquare, liftCellMap_eq_stepSquare]
  have hc := Forest.isCompatible_pairCell (i := D.unit) (L := L)
    (L' := PUnit.unit :: PUnit.unit :: L)
    (f := coevHead (D.unit ≫ D.comul) (nest (letterValue D) L))
    (H := Forest.pairAct D.mul (D.unit ≫ D.comul) a b) (cs := cs)
    (cs' := ((a, b, cs) : NestColouring q (PUnit.unit :: PUnit.unit :: L)))
    (s := Forest.pairCell (D.unit ≫ D.comul) a b cs) (D.unit ≫ D.comul)
    (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) a b c)
    (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) a b d)
  simp only [BicatSquare.IsCompatible] at hc
  generalize Forest.pairSquare (D.unit ≫ D.comul)
    (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) a b c)
    (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) a b d) = π at hc ⊢
  generalize Forest.stepSquare _ (Forest.pairCarries D.mul D.assoc D.braid
    (D.unit ≫ D.comul) a b c) = S at hc ⊢
  simp only [BicatSquare.paste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc] at hc ⊢
  have h := congrArg (fun x => (α_ _ _ _).hom ≫ x ≫ (α_ _ _ _).hom) hc
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc] at h
  exact h.symm

/-- An interchange read along isomorphic 1-cells. -/
theorem interchange_eq {B : Type*} [Bicategory B] {W W₁ W₂ Q : B} {g₁ h₁ : W ⟶ W₁}
    {g₂ h₂ g₂' h₂' : W₁ ⟶ W₂} {O : W ⟶ Q} {O₁ O₁' : W₁ ⟶ Q} {O₂ : W₂ ⟶ Q} {E F : Q ⟶ Q}
    (η₁ : g₁ ≅ h₁) (η₂ : g₂ ≅ h₂) (η₂' : g₂' ≅ h₂') (I : h₁ ≫ h₂ ≅ h₁ ≫ h₂')
    (S : h₂' ≫ O₂ ≅ O₁' ≫ E) (Sc : h₁ ≫ O₁' ≅ O ≫ F) (Sn : h₂ ≫ O₂ ≅ O₁ ≫ F)
    (Sa : h₁ ≫ O₁ ≅ O ≫ E) (π : E ≫ F ⟶ F ≫ E)
    (h : I.hom ▷ O₂ ≫ (α_ _ _ _).hom ≫ h₁ ◁ S.hom ≫ (α_ _ _ _).inv ≫ Sc.hom ▷ E ≫
        (α_ _ _ _).hom =
      ((α_ _ _ _).hom ≫ h₁ ◁ Sn.hom ≫ (α_ _ _ _).inv ≫ Sa.hom ▷ F ≫ (α_ _ _ _).hom) ≫
        O ◁ π) :
    (whiskerRightIso η₁ g₂ ≪≫ whiskerLeftIso h₁ η₂ ≪≫ I ≪≫
          (whiskerRightIso η₁ g₂' ≪≫ whiskerLeftIso h₁ η₂').symm).hom ▷ O₂ ≫
        (α_ _ _ _ ≪≫ whiskerLeftIso g₁ (whiskerRightIso η₂' O₂ ≪≫ S) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerRightIso η₁ O₁' ≪≫ Sc) E ≪≫ α_ _ _ _).hom =
      (α_ _ _ _ ≪≫ whiskerLeftIso g₁ (whiskerRightIso η₂ O₂ ≪≫ Sn) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerRightIso η₁ O₁ ≪≫ Sa) F ≪≫ α_ _ _ _).hom ≫ O ◁ π := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ η₁.hom ▷ (g₂ ≫ O₂) ⊗≫ h₁ ◁ η₂.hom ▷ O₂ ⊗≫ I.hom ▷ O₂ ⊗≫ h₁ ◁ η₂'.inv ▷ O₂ ⊗≫
        η₁.inv ▷ (g₂' ≫ O₂) ⊗≫ (g₁ ◁ (η₂'.hom ▷ O₂ ≫ S.hom) ≫ η₁.hom ▷ (O₁' ≫ E)) ⊗≫
        Sc.hom ▷ E ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ η₁.hom ▷ (g₂ ≫ O₂) ⊗≫ h₁ ◁ η₂.hom ▷ O₂ ⊗≫ I.hom ▷ O₂ ⊗≫ h₁ ◁ η₂'.inv ▷ O₂ ⊗≫
        (η₁.inv ≫ η₁.hom) ▷ (g₂' ≫ O₂) ⊗≫ h₁ ◁ η₂'.hom ▷ O₂ ⊗≫ h₁ ◁ S.hom ⊗≫ Sc.hom ▷ E ⊗≫
        𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ η₁.hom ▷ (g₂ ≫ O₂) ⊗≫ h₁ ◁ η₂.hom ▷ O₂ ⊗≫ I.hom ▷ O₂ ⊗≫
        h₁ ◁ (η₂'.inv ≫ η₂'.hom) ▷ O₂ ⊗≫ h₁ ◁ S.hom ⊗≫ Sc.hom ▷ E ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ η₁.hom ▷ (g₂ ≫ O₂) ⊗≫ h₁ ◁ η₂.hom ▷ O₂ ⊗≫
        (I.hom ▷ O₂ ≫ (α_ _ _ _).hom ≫ h₁ ◁ S.hom ≫ (α_ _ _ _).inv ≫ Sc.hom ▷ E ≫
          (α_ _ _ _).hom) := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (η₁.hom ▷ (g₂ ≫ O₂) ≫ h₁ ◁ (η₂.hom ▷ O₂ ≫ Sn.hom)) ⊗≫ Sa.hom ▷ F ⊗≫
        O ◁ π := by
      rw [h]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The interchange of two pair layers, read in the layers. -/
def pairLayersIso (L : List PUnit.{u + 1}) :
    layerValue D (.pair L) ≫ layerValue D (.pair (PUnit.unit :: PUnit.unit :: L)) ≅
      layerValue D (.pair L) ≫ tensorHom (𝟙 D.obj) (tensorHom (𝟙 D.obj) (layerValue D (.pair L))) :=
  whiskerRightIso (pairLayerIso D L) _ ≪≫
    whiskerLeftIso _ (pairLayerIso D (PUnit.unit :: PUnit.unit :: L)) ≪≫
    coevHeadNat (D.unit ≫ D.comul) (coevHead (D.unit ≫ D.comul) (nest (letterValue D) L)) ≪≫
    (whiskerRightIso (pairLayerIso D L) _ ≪≫ whiskerLeftIso _
      (tensorIso (Iso.refl (𝟙 D.obj))
        (tensorIso (Iso.refl (𝟙 D.obj)) (pairLayerIso D L)))).symm

/-- **The two scans of two pair layers differ by the passage of one pair by the other.** -/
theorem pairLayers_scan {L : List PUnit.{u + 1}} (a b c d : Fin q) (cs : NestColouring q L) :
    let O₄ := Forest.openForest D.mul D.unit q
      (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (c, d, a, b, cs)
    (pairLayersIso D L).hom ▷ O₄ ≫
        (α_ _ _ _ ≪≫ whiskerLeftIso _
            (scanActCell D (.cons PUnit.unit (.cons PUnit.unit (.of (.pair L))))
              ((c, d, a, b, cs) :
                NestColouring q (PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L))) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightIso (pairLayerIso D L) _ ≪≫
            Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) c d cs) _ ≪≫
          α_ _ _ _).hom =
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerRightIso (pairLayerIso D _) O₄ ≪≫
            Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) c d
              (L := PUnit.unit :: PUnit.unit :: L) (a, b, cs)) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightIso (pairLayerIso D L) _ ≪≫
            Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) a b cs) _ ≪≫
          α_ _ _ _).hom ≫
        Forest.openForest D.mul D.unit q cs ◁ ((ColourMap.pair D a b).pairNat c d).hom := by
  intro O₄
  have hS : scanActCell D (.cons PUnit.unit (.cons PUnit.unit (.of (.pair L))))
      ((c, d, a, b, cs) :
        NestColouring q (PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L)) =
      whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj))
        (tensorIso (Iso.refl (𝟙 D.obj)) (pairLayerIso D L))) O₄ ≪≫ pairBehind D a b c d cs :=
    (congrArg _ (liftCellMap_whiskerRight D _ _ _)).trans (liftCellMap_whiskerRight D _ _ _)
  rw [hS]
  have h := pairCell_interchange D a b c d cs
  change _ = _ ≫ Forest.openForest D.mul D.unit q cs ◁
    (pairPass D (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) a b c)
      (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) a b d)).hom
  simp only [twoPairsFront, twoPairsBehind, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at h
  generalize (pairPass D (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) a b c)
    (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) a b d)).hom = π at h ⊢
  simp only [pairLayersIso, O₄]
  generalize (coevHeadNat (D.unit ≫ D.comul)
    (coevHead (D.unit ≫ D.comul) (nest (letterValue D) L))) = I at h ⊢
  generalize pairBehind D a b c d cs = S at h ⊢
  generalize Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) c d cs = Sc at h ⊢
  generalize Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) a b cs = Sa at h ⊢
  generalize Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) c d
    (L := PUnit.unit :: PUnit.unit :: L) ((a, b, cs) :
      NestColouring q (PUnit.unit :: PUnit.unit :: L)) = Sn at h ⊢
  generalize tensorIso (Iso.refl (𝟙 D.obj))
    (tensorIso (Iso.refl (𝟙 D.obj)) (pairLayerIso D L)) = ℓ
  generalize pairLayerIso D (PUnit.unit :: PUnit.unit :: L) = eN
  generalize pairLayerIso D L = eA
  exact interchange_eq eA eN ℓ I S Sc Sn Sa π h

/-- **A planar loop in front of two pair layers, scanned along either order, passes the
reordering.** -/
theorem reorder_pairLayers {L : List PUnit.{u + 1}} (a b c d : Fin q) (cs : NestColouring q L)
    (ps : List (Fin q × Fin q))
    (z : (⟨q, (c, d, a, b, cs), ps⟩ :
        State (PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L)).value D ⟶
      (⟨q, (c, d, a, b, cs), ps⟩ :
        State (PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L)).value D) :
    scanCell D (.of (.pair L)) ⟨q, (a, b, cs), (c, d) :: ps⟩
          (scanCell D (.of (.pair (PUnit.unit :: PUnit.unit :: L))) ⟨q, (c, d, a, b, cs), ps⟩ z) ≫
        tailCell cs (reorderCell D a b c d ps) =
      tailCell cs (reorderCell D a b c d ps) ≫
        scanCell D (.of (.pair L)) ⟨q, (c, d, cs), (a, b) :: ps⟩
          (scanCell D (.cons PUnit.unit (.cons PUnit.unit (.of (.pair L))))
            ⟨q, (c, d, a, b, cs), ps⟩ z) := by
  let O₄ := Forest.openForest D.mul D.unit q
    (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (c, d, a, b, cs)
  exact interchange_conj
    (whiskerRightIso (pairLayerIso D L) _ ≪≫
      Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) a b cs)
    (whiskerRightIso (pairLayerIso D _) O₄ ≪≫ Forest.pairCell (i := D.unit) (m := D.mul)
      (D.unit ≫ D.comul) c d (L := PUnit.unit :: PUnit.unit :: L) (a, b, cs))
    (whiskerRightIso (pairLayerIso D L) _ ≪≫
      Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) c d cs)
    (scanActCell D (.cons PUnit.unit (.cons PUnit.unit (.of (.pair L))))
      ((c, d, a, b, cs) :
        NestColouring q (PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L)))
    (pairLayersIso D L) ((ColourMap.pair D a b).pairNat c d) (pairLayers_scan D a b c d cs) z

end BordismPresentation.Push
