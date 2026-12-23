/-
A loop of the cup of a pair at the merged pair and at the path of a torus.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.TorusFrame
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.PairSlot
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.TripleLantern

/-!
# A merged pair

A pair of one colour whose two letters are merged in front of a forest is the cup of the pair and
pants, so an automorphism of that cup is the one it gives on the slots.  The same holds behind a
passing letter which the loop respects, and at the two merges and the lifted pair of a torus.

## Main results

* `Push.mapHom_mergedPair`: a loop of the cup at a merged pair.
* `Push.mapHom_torusLoop`: a loop of the cup at the move of a torus.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

open MappingClass

section Abstract

variable {B : Type*} [Bicategory B]

/-- A pair and pants in front of a forest, followed by the cup of their composite in the slots. -/
theorem mergedPair_cells {x x₂ x₁ y y₂ y₁ : B} {Kx : x ⟶ x₂} {Mx : x₂ ⟶ x₁} {T : x₂ ⟶ y₂}
    {W : y₂ ⟶ y₁} {U : x₂ ⟶ y₁} {f₁ : x₁ ⟶ y₁} {p : y₁ ⟶ y} {My : y₂ ⟶ y₁} {Ky : y ⟶ y₂}
    {f : x ⟶ y} {Cx : x ⟶ x₁} {Cy : y ⟶ y₁} (C : T ≫ W ≅ U) (μ : W ≫ p ≅ My ≫ p)
    (N₁ : f ≫ Ky ≅ Kx ≫ T) (N₂ : T ≫ My ≅ Mx ≫ f₁) (N₃ : f ≫ Cy ≅ Cx ≫ f₁)
    (cx : Kx ≫ Mx ≅ Cx) (cy : Ky ≫ My ≅ Cy)
    (h : BicatSquare.IsCompatible (BicatSquare.paste N₁ N₂) N₃ cx cy) :
    (α_ Kx Mx (f₁ ≫ p) ≪≫
        whiskerLeftIso Kx ((α_ _ _ _).symm ≪≫ whiskerRightIso N₂.symm p ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso T μ.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso C p) ≪≫
        (whiskerLeftIso Kx (whiskerRightIso C.symm p ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso N₁.symm (W ≫ p) ≪≫ α_ _ _ _)) =
      whiskerRightIso cx (f₁ ≫ p) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso N₃.symm p ≪≫ α_ _ _ _ ≪≫
        (whiskerLeftIso f (whiskerLeftIso Ky μ ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso cy p)).symm := by
  refine Iso.ext ?_
  simp only [BicatSquare.IsCompatible, BicatSquare.paste, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom] at h
  have h' : cx.hom ▷ f₁ ≫ N₃.inv =
      𝟙 ((Kx ≫ Mx) ≫ f₁) ⊗≫ Kx ◁ N₂.inv ⊗≫ N₁.inv ▷ My ⊗≫ f ◁ cy.hom := by
    rw [Iso.comp_inv_eq]
    symm
    calc _ = 𝟙 _ ⊗≫ Kx ◁ N₂.inv ⊗≫ N₁.inv ▷ My ⊗≫ (f ◁ cy.hom ≫ N₃.hom) := by bicategory
      _ = 𝟙 _ ⊗≫ Kx ◁ N₂.inv ⊗≫ (N₁.inv ≫ N₁.hom) ▷ My ⊗≫ Kx ◁ N₂.hom ⊗≫ cx.hom ▷ f₁ := by
        rw [h]; bicategory
      _ = 𝟙 _ ⊗≫ Kx ◁ (N₂.inv ≫ N₂.hom) ⊗≫ cx.hom ▷ f₁ := by rw [Iso.inv_hom_id]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv]
  calc _ = 𝟙 _ ⊗≫ Kx ◁ N₂.inv ▷ p ⊗≫ Kx ◁ T ◁ μ.inv ⊗≫ Kx ◁ (C.hom ≫ C.inv) ▷ p ⊗≫
        N₁.inv ▷ (W ≫ p) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ Kx ◁ N₂.inv ▷ p ⊗≫ ((Kx ≫ T) ◁ μ.inv ≫ N₁.inv ▷ (W ≫ p)) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ Kx ◁ N₂.inv ▷ p ⊗≫ N₁.inv ▷ (My ≫ p) ⊗≫ f ◁ Ky ◁ μ.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 ((Kx ≫ Mx) ≫ f₁) ⊗≫ Kx ◁ N₂.inv ⊗≫ N₁.inv ▷ My ⊗≫ f ◁ cy.hom) ▷ p ⊗≫
        f ◁ cy.inv ▷ p ⊗≫ f ◁ Ky ◁ μ.inv ⊗≫ 𝟙 _ := by
      symm
      calc _ = 𝟙 _ ⊗≫ Kx ◁ N₂.inv ▷ p ⊗≫ N₁.inv ▷ (My ≫ p) ⊗≫ f ◁ (cy.hom ≫ cy.inv) ▷ p ⊗≫
            f ◁ Ky ◁ μ.inv ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [← h']; bicategory

/-- An automorphism of the cup of a pair, in front of a forest, is one in the slots. -/
theorem carryHom_mergedPair {x x₁ y y₁ : B} {f : x ⟶ y} {Cx : x ⟶ x₁} {Cy : y ⟶ y₁}
    {f₁ : x₁ ⟶ y₁} {p : y₁ ⟶ y} {P : x ⟶ x₁} {E : y ⟶ y} (N₃ : f ≫ Cy ≅ Cx ≫ f₁)
    (cx : P ≅ Cx) (lp : E ≅ Cy ≫ p) (zx : Aut Cx) (zy : Aut Cy)
    (hn : zx.hom ▷ f₁ ≫ N₃.inv = N₃.inv ≫ f ◁ zy.hom) :
    carryHom (whiskerRightIso cx (f₁ ≫ p) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso N₃.symm p ≪≫
        α_ _ _ _ ≪≫ (whiskerLeftIso f lp).symm)
      (afterHom P (f₁ ≫ p) (carryHom cx.symm zx)) =
      beforeHom f E (carryHom lp.symm (afterHom Cy p zy)) := by
  have e : carryHom N₃.symm (afterHom Cx f₁ zx) = beforeHom f Cy zy := Iso.ext (by
    simp only [carryHom_hom, afterHom_hom, beforeHom_hom, Iso.symm_hom, Iso.symm_inv]
    rw [hn, Iso.hom_inv_id_assoc])
  have e₀ : carryHom cx (carryHom cx.symm zx) = zx := carryHom_symm_carryHom cx.symm zx
  simp only [carryHom_trans]
  rw [carryHom_whiskerRight_afterHom, e₀, carryHom_assoc_symm_first,
    carryHom_whiskerRight_afterHom, e, carryHom_assoc_middle]
  exact carryHom_whiskerLeft_beforeHom f lp.symm _

end Abstract

variable {M : Type u₁} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a}

/-- **A loop at the cup of a merged pair of one colour is the loop of the pair in the slots.** -/
theorem mapHom_mergedPair
    (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
    (k : Canon.SymmetricMonoidalBicategoryData.unit ⟶ tensorObj a a) {q : ℕ} (c : Fin q)
    {L : List PUnit.{u + 1}} (cs : NestColouring q L) (ξ : Aut (k ≫ m)) :
    ((Move.merge (Forest.openForest m i q cs) (Forest.merge m α q c)).comp
        ⟨coevHead k (nest (Forest.letterObj a) L),
          Forest.pairCell (i := i) k c c cs⟩).mapHom
        (carryHom (Forest.coevPants m k (nest (Forest.letterObj a) L)).symm
          (cupLoop (k ≫ m) (nest (Forest.letterObj a) L) ξ)) =
      beforeHom (Forest.openForest m i q cs) (Forest.pairAct m k c c) (slotLoop α k c ξ) := by
  let f := Forest.openForest m i q cs
  have h := Forest.coevPants_natural m k f
  have e : ((Move.merge f (Forest.merge m α q c)).comp
      ⟨coevHead k (nest (Forest.letterObj a) L),
        Forest.pairCell (i := i) k c c cs⟩).iso = _ :=
    mergedPair_cells (compTensorLeft a (tensorHom (𝟙 a) f) (Forest.act m q c))
      (Forest.merge m α q c) (coevHeadNat k f) (Forest.pantsHeadNat m f)
      (Forest.cupHeadNat (k ≫ m) f) (Forest.coevPants m k _) (Forest.coevPants m k _) h
  show carryHom ((Move.merge f (Forest.merge m α q c)).comp
      ⟨coevHead k (nest (Forest.letterObj a) L),
        Forest.pairCell (i := i) k c c cs⟩).iso (afterHom _ _ _) = _
  rw [e]
  exact carryHom_mergedPair _ _ _ _ _ (Forest.cupHeadNat_cell ξ.hom f)

/-- Moves differing by an agreement differ by it after a further move. -/
theorem comp_iso_left {B : Type*} [Bicategory B] {Y Y' Y'' X : B} {f : Y ⟶ X} {f' : Y' ⟶ X}
    {f'' : Y'' ⟶ X} {μ μ' : Move f f'} (θ : μ'.map ≅ μ.map)
    (h : μ'.iso = whiskerRightIso θ f ≪≫ μ.iso) (ν : Move f' f'') :
    (μ'.comp ν).iso = whiskerRightIso (whiskerLeftIso ν.map θ) f ≪≫ (μ.comp ν).iso := by
  ext
  simp [Move.comp, h]

/-- Three moves either way round. -/
theorem comp_assoc_iso {B : Type*} [Bicategory B] {Y Y' Y'' Z X : B} {f : Y ⟶ X} {f' : Y' ⟶ X}
    {f'' : Y'' ⟶ X} {g : Z ⟶ X} (μ : Move f f') (ν : Move f' f'') (ρ : Move f'' g) :
    (μ.comp (ν.comp ρ)).iso =
      whiskerRightIso (α_ ρ.map ν.map μ.map) f ≪≫ ((μ.comp ν).comp ρ).iso := by
  ext
  simp [Move.comp]

section Rows

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

/-- What a move behind the passing letter is on an automorphism of its 1-cell. -/
theorem mapHom_pairPast {L L' : List PUnit.{u + 1}}
    (μ : Move (row D.mul D.unit (0 : Fin (q + 1)) L')
      (row D.mul D.unit (0 : Fin (q + 1)) L ≫ newestPair (D := D) q)) (z : Aut μ.map) :
    (pairPast D q μ).mapHom (tensorIso (Iso.refl (𝟙 D.obj)) z) =
      letterPast D q L (μ.mapHom z) := by
  let x : Aut (μ.lift (p := Forest.act D.mul (q + 1) 0)).map := tensorIso (Iso.refl (𝟙 D.obj)) z
  have e : (pairPast D q μ).iso = (μ.lift (p := Forest.act D.mul (q + 1) 0)).iso ≪≫
      Forest.consCarries (row D.mul D.unit (0 : Fin (q + 1)) L)
        (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0) := by
    ext
    simp [pairPast, Forest.liftCellMap, Forest.consCarries, Move.lift, comp_whiskerRight]
  show carryHom (pairPast D q μ).iso (afterHom _ _ x) = _
  rw [e]
  refine (carryHom_trans _ _ _).trans ?_
  exact congrArg _ (Move.mapHom_lift μ z)

/-- A merge behind the letter of a lifted pair is the lifted merged pair. -/
theorem mapHom_liftMerge (L : List PUnit.{u + 1})
    (z : Aut ((mergeMove D (q := q) L).comp (pairFront D q L)).map) :
    ((mergeMove D (q := q) L).lift.comp (pairPast D q (pairFront D q L))).mapHom
        (carryHom (compTensorLeft D.obj _ _).symm (tensorIso (Iso.refl (𝟙 D.obj)) z)) =
      letterPast D q L (((mergeMove D (q := q) L).comp (pairFront D q L)).mapHom z) := by
  refine Eq.trans ?_ (mapHom_pairPast _ z)
  refine (Move.mapHom_agrees (μ := pairPast D q ((mergeMove D (q := q) L).comp (pairFront D q L)))
    (ν := (mergeMove D (q := q) L).lift.comp (pairPast D q (pairFront D q L)))
    (compTensorLeft D.obj (pairFront D q L).map (mergeMove D (q := q) L).map).symm ?_ _).symm
  have e := Move.lift_comp_iso (p := Forest.act D.mul (q + 1) 0) (mergeMove D (q := q) L)
    (pairFront D q L)
  ext
  have e' := congrArg Iso.hom e
  simp only [pairPast, pairFront, Move.comp, Move.lift, Forest.liftCellMap,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    comp_whiskerRight, Category.assoc] at e' ⊢
  rw [reassoc_of% e']

/-- **A loop of the cup of the pair at the path of a torus is the loop of the pair in the
slots.** -/
theorem mapHom_torusLoop (L : List PUnit.{u + 1})
    (ha : IsMergeAssociative D (Forest.merge D.mul D.assoc (q + 1) 0)
      (row D.mul D.unit (0 : Fin (q + 1)) L))
    (ξ : Aut ((D.unit ≫ D.comul) ≫ D.mul))
    (hR : Forest.Respects (slotLoop D.assoc (D.unit ≫ D.comul) (0 : Fin (q + 1)) ξ)
      (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0)
      (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0)) :
    (torusMove D q L).mapHom
        (carryHom
          (α_ (pairPast D q (pairFront D q L)).map
              (tensorHom (𝟙 D.obj) (Forest.pantsHead D.mul (nest (letterValue D) L))) _ ≪≫
            whiskerLeftIso _ (Forest.pantsAssoc D.assoc (nest (letterValue D) L)))
          (afterHom _ (Forest.pantsHead D.mul (nest (letterValue D) L))
            (carryHom (compTensorLeft D.obj _ _).symm
              (tensorIso (Iso.refl (𝟙 D.obj))
                (carryHom (Forest.coevPants D.mul (D.unit ≫ D.comul) _).symm
                  (cupLoop ((D.unit ≫ D.comul) ≫ D.mul) (nest (letterValue D) L) ξ)))))) =
      beforeHom (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L)) (newestPair (D := D) q)
        (slotLoop D.assoc (D.unit ≫ D.comul) (0 : Fin (q + 1)) ξ) := by
  let ν := (mergeMove D (q := q) L).lift (p := Forest.act D.mul (q + 1) 0)
  let Λ := pairPast D q (pairFront D q L)
  let θ := Forest.pantsAssoc D.assoc (nest (letterValue D) L)
  have ha' : ((mergeMove D (q := q) L).comp ν).iso = whiskerRightIso θ _ ≪≫
      ((mergeMove D (q := q) L).comp (mergeMove D (letter :: L))).iso := ha
  rw [carryHom_trans]
  refine (Move.mapHom_agrees (μ := ((mergeMove D L).comp ν).comp Λ) (ν := torusMove D q L)
    (whiskerLeftIso _ θ) (comp_iso_left (μ' := (mergeMove D (q := q) L).comp ν)
      (μ := (mergeMove D L).comp (mergeMove D (letter :: L))) θ ha' Λ) _).symm.trans ?_
  refine (Move.mapHom_agrees (μ := (mergeMove D L).comp (ν.comp Λ))
    (ν := ((mergeMove D L).comp ν).comp Λ) (α_ Λ.map ν.map (mergeMove D (q := q) L).map)
    (comp_assoc_iso (mergeMove D (q := q) L) ν Λ) _).symm.trans ?_
  refine (Move.mapHom_comp_first _ _ _).trans ((mapHom_liftMerge L _).trans ?_)
  refine (congrArg _ (mapHom_mergedPair D.assoc (D.unit ≫ D.comul) 0 (constNest 0 L) ξ)).trans ?_
  exact letterPast_beforeHom L hR

end Rows

end BordismPresentation.Push
