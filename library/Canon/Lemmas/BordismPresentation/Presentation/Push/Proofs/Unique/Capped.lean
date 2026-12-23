/-
Caps in front of a forest, born and joined into its colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.DropMoves.Join
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadMaps

/-!
# Capped forests

Caps on all letters go to the value of a colouring: all colours are born and each capped letter is
joined to its colour by `μ`.  Maps which keep births carry these cells to those of the images.  At
the colouring of distinct colours the cell is invertible, so there such maps with one function
push alike.

## Main definitions

* `Push.capped`: the cell from caps on all letters to the value of a colouring.
* `Push.distinct`: the colouring of distinct colours.

## Main results

* `Push.capped_push`: maps which keep births carry capped forests to capped forests.
* `Push.DropMove.push_distinct_eq`: at distinct colours such maps are determined by their function.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {W W' Q R X X' I : B}

/-- A push without pairs at a letter forgotten by a cup is the push without it. -/
theorem capped_step {Cap : W' ⟶ W} {U : W ⟶ W'} {O : W' ⟶ Q} {O₀ : W ⟶ Q} {O' : W' ⟶ R}
    {O₀' : W ⟶ R} {F : Q ⟶ R} (u : U ≫ O ≅ O₀) (u' : U ≫ O' ≅ O₀') (P : O ≫ F ≅ O')
    (P₀ : O₀ ≫ F ≅ O₀')
    (hu : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.idSides U)
        (show BicatSquare O O' (𝟙 W') F from λ_ O' ≪≫ P.symm))
      (show BicatSquare O₀ O₀' (𝟙 W) F from λ_ O₀' ≪≫ P₀.symm) u u')
    {t : Q ⟶ I} {t' : R ⟶ I} (τ : t ⟶ F ≫ t') (μ : Cap ≫ U ⟶ 𝟙 W') {Z : W ⟶ I}
    (x : Z ⟶ O₀ ≫ t) :
    (Cap ◁ x ≫ Cap ◁ (u.inv ▷ t ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ μ ▷ (O ≫ t) ≫
        (λ_ _).hom) ≫ O ◁ τ ≫ (α_ _ _ _).inv ≫ P.hom ▷ t' =
      Cap ◁ (x ≫ O₀ ◁ τ ≫ (α_ _ _ _).inv ≫ P₀.hom ▷ t') ≫
        Cap ◁ (u'.inv ▷ t' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ μ ▷ (O' ≫ t') ≫ (λ_ _).hom := by
  simp only [BicatSquare.IsCompatible, BicatSquare.paste, BicatSquare.idSides, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hu
  have h : u.inv ▷ F ⊗≫ U ◁ P.hom = 𝟙 (O₀ ≫ F) ⊗≫ P₀.hom ⊗≫ u'.inv := by
    calc
      _ = u.inv ▷ F ⊗≫ U ◁ P.hom ⊗≫ 𝟙 (𝟙 W ≫ U ≫ O') ⊗≫ 𝟙 W ◁ (u'.hom ≫ u'.inv) ⊗≫
            𝟙 (U ≫ O') := by
        rw [Iso.hom_inv_id]; bicategory
      _ = u.inv ▷ F ⊗≫ U ◁ P.hom ⊗≫
            (𝟙 W ◁ u'.hom ≫ (λ_ O₀').hom ≫ P₀.inv) ⊗≫ P₀.hom ⊗≫ u'.inv := by
        calc
          _ = u.inv ▷ F ⊗≫ U ◁ P.hom ⊗≫ 𝟙 W ◁ u'.hom ⊗≫ u'.inv := by bicategory
          _ = u.inv ▷ F ⊗≫ U ◁ P.hom ⊗≫ 𝟙 W ◁ u'.hom ⊗≫ (P₀.inv ≫ P₀.hom) ⊗≫ u'.inv := by
            rw [Iso.inv_hom_id]; bicategory
          _ = _ := by bicategory
      _ = u.inv ▷ F ⊗≫ U ◁ (P.hom ≫ P.inv) ⊗≫ u.hom ▷ F ⊗≫ P₀.hom ⊗≫ u'.inv := by
        rw [hu]; bicategory
      _ = 𝟙 (O₀ ≫ F) ⊗≫ (u.inv ≫ u.hom) ▷ F ⊗≫ P₀.hom ⊗≫ u'.inv := by
        rw [Iso.hom_inv_id]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  calc
    _ = 𝟙 (Cap ≫ Z) ⊗≫ Cap ◁ x ⊗≫ Cap ◁ u.inv ▷ t ⊗≫
          (μ ▷ (O ≫ t) ≫ 𝟙 W' ◁ (O ◁ τ ≫ (α_ _ _ _).inv ≫ P.hom ▷ t')) ⊗≫ 𝟙 (O' ≫ t') := by
      bicategory
    _ = 𝟙 (Cap ≫ Z) ⊗≫ Cap ◁ x ⊗≫ Cap ◁ (u.inv ▷ t ≫ (U ≫ O) ◁ τ) ⊗≫
          Cap ◁ U ◁ P.hom ▷ t' ⊗≫ μ ▷ (O' ≫ t') ⊗≫ 𝟙 (O' ≫ t') := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 (Cap ≫ Z) ⊗≫ Cap ◁ x ⊗≫ Cap ◁ O₀ ◁ τ ⊗≫
          Cap ◁ (u.inv ▷ F ⊗≫ U ◁ P.hom) ▷ t' ⊗≫ μ ▷ (O' ≫ t') ⊗≫ 𝟙 (O' ≫ t') := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [h]; bicategory

/-- A birth pushed into a capped letter of a new colour is the cap carried into it. -/
theorem capped_born {Cap : W' ⟶ W} {U : W ⟶ W'} {O : W ⟶ X} {On : W' ⟶ X'} {O₀ : W ⟶ X'}
    {Uq : X ⟶ X'} {Cq : X' ⟶ X} (u : U ≫ On ≅ O₀) (P : O ≫ Uq ≅ O₀) (k : Cap ≫ O ≅ On ≫ Cq)
    (b : 𝟙 W ⟶ U ≫ Cap) (bq : 𝟙 X ⟶ Uq ≫ Cq) (μ : Cap ≫ U ⟶ 𝟙 W')
    (σ : BicatSquare (U ≫ Cap) (Uq ≫ Cq) O O)
    (hk : α_ _ _ _ ≪≫ whiskerLeftIso U k ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso u Cq =
      σ.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso P Cq)
    (hn : O ◁ bq ≫ σ.hom = (BicatSquare.id O).hom ≫ b ▷ O)
    (hz : (ρ_ Cap).inv ≫ Cap ◁ b ≫ (α_ _ _ _).inv ≫ μ ▷ Cap ≫ (λ_ Cap).hom = 𝟙 Cap)
    (Dr : X ⟶ I) :
    Cap ◁ (O ◁ (𝟙 X ◁ ((λ_ Dr).inv ≫ bq ▷ Dr ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
          (ρ_ Uq ≪≫ (λ_ Uq).symm).inv ▷ (Cq ≫ Dr) ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
            P.hom ▷ (𝟙 X' ≫ Cq ≫ Dr)) ≫
        Cap ◁ (u.inv ▷ (𝟙 X' ≫ Cq ≫ Dr) ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
          μ ▷ (On ≫ 𝟙 X' ≫ Cq ≫ Dr) ≫ (λ_ _).hom =
      ((α_ Cap O (𝟙 X ≫ Dr)).symm ≪≫ whiskerRightIso k (𝟙 X ≫ Dr) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso On (whiskerLeftIso Cq (λ_ Dr) ≪≫ (λ_ _).symm)).hom := by
  have hk' : σ.hom ≫ (α_ U Cap O).hom ≫ U ◁ k.hom ≫ (α_ U On Cq).inv =
      (α_ O Uq Cq).inv ≫ P.hom ▷ Cq ≫ u.inv ▷ Cq := by
    have e := congrArg Iso.hom hk
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at e
    calc
      _ = σ.hom ≫ ((α_ U Cap O).hom ≫ U ◁ k.hom ≫ (α_ U On Cq).inv ≫ u.hom ▷ Cq) ≫
            u.inv ▷ Cq := by simp
      _ = _ := by rw [e]; simp
  simp only [BicatSquare.id, Iso.trans_hom, Iso.symm_hom] at hn
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 (Cap ≫ O ≫ 𝟙 X ≫ Dr) ⊗≫
          Cap ◁ (O ◁ bq ≫ ((α_ O Uq Cq).inv ≫ P.hom ▷ Cq ≫ u.inv ▷ Cq)) ▷ Dr ⊗≫
            μ ▷ (On ≫ Cq ≫ Dr) ⊗≫ 𝟙 (On ≫ 𝟙 X' ≫ Cq ≫ Dr) := by bicategory
    _ = 𝟙 (Cap ≫ O ≫ 𝟙 X ≫ Dr) ⊗≫ Cap ◁ b ▷ (O ≫ Dr) ⊗≫
          ((Cap ≫ U) ◁ (k.hom ▷ Dr) ≫ μ ▷ ((On ≫ Cq) ≫ Dr)) ⊗≫
            𝟙 (On ≫ 𝟙 X' ≫ Cq ≫ Dr) := by
      rw [← hk', reassoc_of% hn]; bicategory
    _ = 𝟙 (Cap ≫ O ≫ 𝟙 X ≫ Dr) ⊗≫
          ((ρ_ Cap).inv ≫ Cap ◁ b ≫ (α_ _ _ _).inv ≫ μ ▷ Cap ≫ (λ_ Cap).hom) ▷ (O ≫ Dr) ⊗≫
            k.hom ▷ Dr ⊗≫ 𝟙 (On ≫ 𝟙 X' ≫ Cq ≫ Dr) := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [hz]; bicategory

end Cells

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q r : ℕ}

/-- All letters capped. -/
def capAll : (L : List PUnit.{u + 1}) → (nest (letterValue D) L ⟶ N.monoidal.tensorUnit.unit)
  | [] => 𝟙 _
  | _ :: L => Forest.capHead D.counit (nest (letterValue D) L) ≫ capAll L

/-- All colours born and each capped letter joined to its colour. -/
def capped : {L : List PUnit.{u + 1}} → (c : NestColouring q L) →
    (capAll D L ⟶ (⟨q, c, []⟩ : State L).value D)
  | [], _ => births D q ≫ Forest.addAll D.unit q ◁ (λ_ _).inv
  | _ :: L, c => Forest.capHead D.counit (nest (letterValue D) L) ◁ capped c.2 ≫
      Forest.capHead D.counit (nest (letterValue D) L) ◁
        ((Forest.unitCell D.leftUnit c.1 c.2).inv ▷ tail D [] ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫
        Forest.capMu (i := D.unit) D.mu (nest (letterValue D) L) ▷ _ ≫ (λ_ _).hom

/-- The colouring of distinct colours. -/
def distinct : (q : ℕ) → NestColouring q (List.replicate q (PUnit.unit : PUnit.{u + 1}))
  | 0 => PUnit.unit
  | q + 1 => ((0 : Fin (q + 1)), (distinct q).map Fin.succ)

variable {D}

/-- A push without pairs as a cell on tails and the cell of the open forest. -/
theorem DropMove.push_nil (T : DropMove D q r) {L : List PUnit.{u + 1}} (c : NestColouring q L) :
    T.push c [] = Forest.openForest D.mul D.unit q c ◁
        (𝟙 _ ◁ T.drop ≫ (α_ _ _ _).inv ≫ (ρ_ T.map.hom ≪≫ (λ_ T.map.hom).symm).inv ▷ _ ≫
          (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫ (Forest.mapCell T.map T.cups c).hom ▷ tail D [] := by
  dsimp [DropMove.push, ColourMap.pushCell, ColourMap.pushIso, ColourMap.pairsNat,
    ColourMap.mapState, State.value, tail, pairsRun, whiskerLeftIso, whiskerRightIso]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rfl

/-- Maps which keep births carry capped forests to capped forests. -/
theorem capped_push (T : DropMove D q r) (hT : T.KeepsBirths)
    (hN : T.map.IsNatural D.assoc D.leftUnit) :
    ∀ {L : List PUnit.{u + 1}} (c : NestColouring q L),
      capped D c ≫ T.push c [] = capped D (c.map T.map.toFun)
  | [], _ => by
    rw [DropMove.push_nil]
    simp only [capped, Forest.mapCell]
    rw [← hT]
    dsimp [tail, pairsRun]
    bicategory
  | _ :: L, c => by
    have ih := capped_push T hT hN c.2
    rw [DropMove.push_nil] at ih ⊢
    refine (capped_step (Forest.unitCell D.leftUnit c.1 c.2)
      (Forest.unitCell D.leftUnit (T.map.toFun c.1) (c.2.map T.map.toFun))
      (Forest.mapCell T.map T.cups (L := PUnit.unit :: L) c) (Forest.mapCell T.map T.cups c.2)
      (Forest.isCompatible_mapSquare_unit D.leftUnit T.cups (hN.absorb c.1) c.2) _
      (Forest.capMu (i := D.unit) D.mu _) (capped D c.2)).trans ?_
    exact congrArg (fun y => Forest.capHead D.counit _ ◁ y ≫ _) ih

/-- At distinct colours the capped forest is invertible. -/
theorem isIso_capped_distinct (hB : D.BiadjointLaw)
    (hu : Forest.UnitsAgree D.leftUnit D.rightUnit)
    (ha : ∀ q, (Forest.ColourMap.add D.mul D.unit q).IsNatural D.assoc D.leftUnit) :
    ∀ q, IsIso (capped.{w, v, u₁, u} D (distinct q))
  | 0 => by
    simp only [distinct, capped, births]
    exact IsIso.comp_isIso' (Iso.isIso_inv _)
      ((whiskerLeftIso (Forest.addAll D.unit 0) (λ_ (Forest.dropAll D.counit 0))).isIso_inv)
  | q + 1 => by
    have := isIso_capped_distinct hB hu ha q
    let M : DropMove D q (q + 1) := DropMove.ofMove (Forest.ColourMap.add D.mul D.unit q)
      (Iso.refl _) ((λ_ _).inv ≫ Forest.bornCell D.nu (Forest.slots D.obj q) ▷ _ ≫
        (α_ _ _ _).hom)
    have hM : M.KeepsBirths := by
      have h := keepsBirths_birth D q
      simp only [DropMove.KeepsBirths, DropMove.ofMove] at h ⊢
      erw [birth_hom] at h
      exact h
    let Cap := Forest.capHead D.counit
      (nest (letterValue D) (List.replicate q (PUnit.unit : PUnit.{u + 1})))
    have e : capped D (distinct (q + 1)) = Cap ◁ capped D (distinct q) ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso
            (Forest.capCell D.counit D.rightUnit (distinct q)) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (whiskerLeftIso _ (λ_ (Forest.dropAll D.counit q)) ≪≫
            (λ_ _).symm)).hom := by
      have key := capped_born (Forest.unitCell D.leftUnit (0 : Fin (q + 1))
          ((distinct q).map Fin.succ))
        (Forest.mapCell (Forest.ColourMap.add D.mul D.unit q) (Iso.refl _) (distinct q))
        (Forest.capCell D.counit D.rightUnit (distinct q)) (Forest.bornCell D.nu _)
        (Forest.bornCell D.nu _) (Forest.capMu (i := D.unit) D.mu _) _
        (Forest.cupCap_openForest D.leftUnit D.rightUnit hu (distinct q))
        (Forest.bornCell_natural D.nu _)
        (Forest.bornCell_capMu (MappingClass.unitAdjunction D hB) _) (Forest.dropAll D.counit q)
      have h := capped_push M hM (ha q) (distinct q)
      rw [DropMove.push_nil] at h
      refine (congrArg (fun y => Cap ◁ y ≫ _) h.symm).trans ?_
      exact (congrArg (fun y => y ≫ _) (Bicategory.whiskerLeft_comp _ _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) key))
    rw [e]
    exact IsIso.comp_isIso' ((whiskerLeftIso Cap (asIso (capped D (distinct q)))).isIso_hom)
      (Iso.isIso_hom _)

/-- At distinct colours maps which keep births are determined by their functions. -/
theorem DropMove.push_distinct_eq (hB : D.BiadjointLaw)
    (hu : Forest.UnitsAgree D.leftUnit D.rightUnit)
    (ha : ∀ q, (Forest.ColourMap.add D.mul D.unit q).IsNatural D.assoc D.leftUnit)
    {f : Fin q → Fin r} {F G : Forest.slots D.obj q ⟶ Forest.slots D.obj r}
    {cF : ∀ c, Forest.Carries (Forest.act D.mul q c) (Forest.act D.mul r (f c)) F}
    {cG : ∀ c, Forest.Carries (Forest.act D.mul q c) (Forest.act D.mul r (f c)) G}
    {hF : Forest.addAll D.unit q ≫ F ≅ Forest.addAll D.unit r}
    {hG : Forest.addAll D.unit q ≫ G ≅ Forest.addAll D.unit r}
    {dF : Forest.dropAll D.counit q ⟶ F ≫ Forest.dropAll D.counit r}
    {dG : Forest.dropAll D.counit q ⟶ G ≫ Forest.dropAll D.counit r}
    (bF : (⟨⟨f, F, cF⟩, hF, dF⟩ : DropMove D q r).KeepsBirths)
    (bG : (⟨⟨f, G, cG⟩, hG, dG⟩ : DropMove D q r).KeepsBirths)
    (nF : (⟨f, F, cF⟩ : ColourMap D q r).IsNatural D.assoc D.leftUnit)
    (nG : (⟨f, G, cG⟩ : ColourMap D q r).IsNatural D.assoc D.leftUnit) :
    (⟨⟨f, F, cF⟩, hF, dF⟩ : DropMove D q r).push (distinct.{u} q) [] =
      (⟨⟨f, G, cG⟩, hG, dG⟩ : DropMove D q r).push (distinct.{u} q) [] := by
  have := isIso_capped_distinct.{w, v, u₁, u} hB hu ha q
  rw [← cancel_epi (capped D (distinct q))]
  exact (capped_push _ bF nF _).trans (capped_push _ bG nG _).symm

end BordismPresentation.Push
