/-
Cells of runs as merged cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Forward
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.PairRuns
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Loop

/-!
# Cells of runs as merged cells

A pair inserted in a merged state passes the pairs of the newest colour.  If it has that colour
it is a handle inserted at the start of the component, and otherwise it is the pair inserted
behind the component.  So cells of runs of pairs of single colours are merged cells.

## Main results

* `Push.passLoops_insert`, `Push.componentState_runCell`.
* `Push.isMergedCell_loopInsertRun`, `Push.IsRunCell.isMergedCell`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {o : B}

/-- A cell read behind a component in a regrouped state. -/
theorem behind_regrouped {U V U' V' S X Y P Q : o ⟶ o} (A : U ≅ U') (A' : V ≅ V') (E : U' ≅ S ≫ X)
    (E' : V' ≅ S ≫ Y) (M : X ≅ P) (M' : Y ≅ Q) {z : U ⟶ V} {y : U' ⟶ V'} {w : X ⟶ Y}
    (h₁ : z ≫ A'.hom = A.hom ≫ y) (h₂ : y ≫ E'.hom = E.hom ≫ S ◁ w) :
    (A ≪≫ E ≪≫ whiskerLeftIso S M).inv ≫ z ≫ (A' ≪≫ E' ≪≫ whiskerLeftIso S M').hom =
      S ◁ (M.inv ≫ w ≫ M'.hom) := by
  simp [reassoc_of% h₁, reassoc_of% h₂]

/-- A cell read on a component in a regrouped state. -/
theorem front_regrouped {U V U' V' S T X P : o ⟶ o} (A : U ≅ U') (A' : V ≅ V') (E : U' ≅ S ≫ X)
    (E' : V' ≅ T ≫ X) (M : X ≅ P) {z : U ⟶ V} {y : U' ⟶ V'} {x : S ⟶ T}
    (h₁ : z ≫ A'.hom = A.hom ≫ y) (h₂ : y ≫ E'.hom = E.hom ≫ x ▷ X) :
    (A ≪≫ E ≪≫ whiskerLeftIso S M).inv ≫ z ≫ (A' ≪≫ E' ≪≫ whiskerLeftIso T M).hom = x ▷ P := by
  simp [reassoc_of% h₁, reassoc_of% h₂, ← whisker_exchange]

end Cells

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

/-- A cell of runs which the cap carries acts behind a component. -/
theorem componentState_runCell (h : D.RigidityLaw) (g : ℕ) {ps ps' : List (Fin q × Fin q)}
    (f : pairsRun D ps ⟶ pairsRun D ps')
    (f₁ : pairsRun D (ps.map fun x => (x.1.succ, x.2.succ)) ⟶
      pairsRun D (ps'.map fun x => (x.1.succ, x.2.succ)))
    (hf : _ ◁ f ≫ (capPairs D ps').hom = (capPairs D ps).hom ≫ f₁ ▷ _) :
    runCell.{w, v, u₁, u} ((pairsRunAppend D (loops q g) _).hom ≫ pairsRun D (loops q g) ◁ f₁ ≫
          (pairsRunAppend D (loops q g) _).inv) ≫
        (componentState D h g (⟨q, PUnit.unit, ps'⟩ : State.{u} [])).hom =
      (componentState D h g (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom ≫
        MappingClass.surface D g ◁ runCell f := by
  have key : ∀ {B : Type u₁} [Bicategory.{w, v} B] {Q Q₁ U : B} {O₀ : U ⟶ Q} {Y : Q ⟶ Q₁}
      {S : U ⟶ U} {Z P₁ P₁' : Q₁ ⟶ Q₁} {X : Q₁ ⟶ Q} {P P' : Q ⟶ Q}
      {d : Q ⟶ U} {M M' : Q₁ ⟶ Q₁} (f₁ : P₁ ⟶ P₁') (f : P ⟶ P') (c : X ≫ P ≅ P₁ ≫ X)
      (c' : X ≫ P' ≅ P₁' ≫ X) (ap : M ≅ Z ≫ P₁) (ap' : M' ≅ Z ≫ P₁')
      (scan : O₀ ≫ Y ≫ Z ≫ X ≅ S ≫ O₀), X ◁ f ≫ c'.hom = c.hom ≫ f₁ ▷ X →
      (O₀ ≫ Y) ◁ (ap.hom ≫ Z ◁ f₁ ≫ ap'.inv) ▷ (X ≫ d) ≫
        (α_ O₀ Y _).hom ≫ O₀ ◁ (Y ◁ (ap'.hom ▷ (X ≫ d) ≫ (α_ Z P₁' _).hom ≫
          Z ◁ ((α_ P₁' X d).inv ≫ c'.inv ▷ d ≫ (α_ X P' d).hom) ≫ (α_ Z X _).inv) ≫
          (α_ Y (Z ≫ X) _).inv) ≫ (α_ O₀ _ _).inv ≫ scan.hom ▷ (P' ≫ d) ≫ (α_ S O₀ _).hom =
      ((α_ O₀ Y _).hom ≫ O₀ ◁ (Y ◁ (ap.hom ▷ (X ≫ d) ≫ (α_ Z P₁ _).hom ≫
          Z ◁ ((α_ P₁ X d).inv ≫ c.inv ▷ d ≫ (α_ X P d).hom) ≫ (α_ Z X _).inv) ≫
          (α_ Y (Z ≫ X) _).inv) ≫ (α_ O₀ _ _).inv ≫ scan.hom ▷ (P ≫ d) ≫ (α_ S O₀ _).hom) ≫
        S ◁ O₀ ◁ f ▷ d := by
    intro B _ Q Q₁ U O₀ Y S Z P₁ P₁' X P P' d M M' f₁ f c c' ap ap' scan hc
    have hc' : f₁ ▷ X ≫ c'.inv = c.inv ≫ X ◁ f := by
      rw [Iso.comp_inv_eq, Category.assoc, hc, Iso.inv_hom_id_assoc]
    calc
      _ = 𝟙 _ ⊗≫ O₀ ◁ Y ◁ ap.hom ▷ (X ≫ d) ⊗≫ O₀ ◁ Y ◁ Z ◁ f₁ ▷ (X ≫ d) ⊗≫
            O₀ ◁ Y ◁ (ap'.inv ≫ ap'.hom) ▷ (X ≫ d) ⊗≫ O₀ ◁ Y ◁ Z ◁ c'.inv ▷ d ⊗≫
            scan.hom ▷ (P' ≫ d) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ O₀ ◁ Y ◁ ap.hom ▷ (X ≫ d) ⊗≫ O₀ ◁ Y ◁ Z ◁ (f₁ ▷ X ≫ c'.inv) ▷ d ⊗≫
            scan.hom ▷ (P' ≫ d) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ O₀ ◁ Y ◁ ap.hom ▷ (X ≫ d) ⊗≫ O₀ ◁ Y ◁ Z ◁ c.inv ▷ d ⊗≫
            ((O₀ ≫ Y ≫ Z ≫ X) ◁ f ▷ d ≫ scan.hom ▷ (P' ≫ d)) ⊗≫ 𝟙 _ := by
        rw [hc']; bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  simp only [componentState]
  exact key f₁ f (capPairs D ps) (capPairs D ps') (pairsRunAppend D _ _) (pairsRunAppend D _ _)
    (componentScan D h q g) hf

/-- A pair of an older colour is inserted and removed past the pairs of the newest colour. -/
theorem passLoops_insert (hN : IsHeadNatural D)
    (hinv : ∀ {k : ℕ} (c d : Fin k), c ≠ d →
      (ColourMap.pair D c c).pairNat d d ≪≫ (ColourMap.pair D d d).pairNat c c = Iso.refl _)
    (c : Fin q) : ∀ g : ℕ,
    Forest.pairInsert D.assoc D.leftUnit (D.unit ≫ D.comul) (loopOpening D) c.succ ▷
          pairsRun D (loops q g) ≫ (passLoops D c.succ g).hom =
        (λ_ _).hom ≫ (ρ_ _).inv ≫ pairsRun D (loops q g) ◁
          Forest.pairInsert D.assoc D.leftUnit (D.unit ≫ D.comul) (loopOpening D) c.succ ∧
      (passLoops D c.succ g).hom ≫ pairsRun D (loops q g) ◁
          Forest.pairRemove D.assoc D.leftUnit (D.unit ≫ D.comul) (loopClosing D) c.succ =
        Forest.pairRemove D.assoc D.leftUnit (D.unit ≫ D.comul) (loopClosing D) c.succ ▷ _ ≫
          (λ_ _).hom ≫ (ρ_ _).inv := by
  intro g
  induction g with
  | zero =>
    dsimp only [passLoops, loops, List.replicate_zero, pairsRun]
    constructor <;> simp [unitors_equal, unitors_inv_equal]
  | succ g ih =>
    let e := (Effect.pair (0 : Fin (q + 1)) 0).carries D c.succ
    have hx := Forest.pairInsert_natural (k := D.unit ≫ D.comul) e (hN.merge _ c.succ)
      (hN.absorb _ c.succ) (loopOpening D)
    have hy := Forest.pairRemove_natural (k := D.unit ≫ D.comul) e (hN.merge _ c.succ)
      (hN.absorb _ c.succ) (loopClosing D)
    rw [← pairPass_eq] at hx hy
    have hi := congrArg Iso.hom (hinv (0 : Fin (q + 1)) c.succ (Fin.succ_ne_zero c).symm)
    simp only [Iso.refl_hom] at hi
    have key : ∀ {B : Type u₁} [Bicategory.{w, v} B] {Q : B} {P P₀ Z : Q ⟶ Q} (x : 𝟙 Q ⟶ P)
        (y : P ⟶ 𝟙 Q) (π : P₀ ≫ P ≅ P ≫ P₀) (R : P ≫ P₀ ≅ P₀ ≫ P) (σ : P ≫ Z ≅ Z ≫ P),
        P₀ ◁ x ≫ π.hom = (BicatSquare.id P₀).hom ≫ x ▷ P₀ →
        P₀ ◁ y ≫ (BicatSquare.id P₀).hom = π.hom ≫ y ▷ P₀ → π.hom ≫ R.hom = 𝟙 _ →
        x ▷ Z ≫ σ.hom = (λ_ _).hom ≫ (ρ_ _).inv ≫ Z ◁ x →
        σ.hom ≫ Z ◁ y = y ▷ Z ≫ (λ_ _).hom ≫ (ρ_ _).inv →
        x ▷ (P₀ ≫ Z) ≫ ((α_ P P₀ Z).symm ≪≫ whiskerRightIso R Z ≪≫ α_ P₀ P Z ≪≫
              whiskerLeftIso P₀ σ ≪≫ (α_ P₀ Z P).symm).hom =
            (λ_ _).hom ≫ (ρ_ _).inv ≫ (P₀ ≫ Z) ◁ x ∧
          ((α_ P P₀ Z).symm ≪≫ whiskerRightIso R Z ≪≫ α_ P₀ P Z ≪≫
              whiskerLeftIso P₀ σ ≪≫ (α_ P₀ Z P).symm).hom ≫ (P₀ ≫ Z) ◁ y =
            y ▷ (P₀ ≫ Z) ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
      intro B _ Q P P₀ Z x y π R σ hx hy hi ih₁ ih₂
      simp only [BicatSquare.id, Iso.trans_hom, Iso.symm_hom] at hx hy
      have rx : x ▷ P₀ ≫ R.hom = (λ_ P₀).hom ≫ (ρ_ P₀).inv ≫ P₀ ◁ x := by
        have h := congrArg (· ≫ R.hom) hx
        simp only [Category.assoc, hi, Category.comp_id] at h
        rw [h]
        simp
      have ry : R.hom ≫ P₀ ◁ y = y ▷ P₀ ≫ (λ_ P₀).hom ≫ (ρ_ P₀).inv := by
        have hR : R.hom = π.inv := by
          rw [← cancel_epi π.hom, hi, Iso.hom_inv_id]
        rw [hR, Iso.inv_comp_eq, ← reassoc_of% hy]
        simp
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
      constructor
      · calc
          _ = 𝟙 _ ⊗≫ (x ▷ P₀ ≫ R.hom) ▷ Z ⊗≫ P₀ ◁ σ.hom ⊗≫ 𝟙 _ := by bicategory
          _ = 𝟙 _ ⊗≫ P₀ ◁ (x ▷ Z ≫ σ.hom) ⊗≫ 𝟙 _ := by rw [rx]; bicategory
          _ = _ := by rw [ih₁]; bicategory
      · calc
          _ = 𝟙 _ ⊗≫ R.hom ▷ Z ⊗≫ P₀ ◁ (σ.hom ≫ Z ◁ y) ⊗≫ 𝟙 _ := by bicategory
          _ = 𝟙 _ ⊗≫ (R.hom ≫ P₀ ◁ y) ▷ Z ⊗≫ 𝟙 _ := by rw [ih₂]; bicategory
          _ = _ := by rw [ry]; bicategory
    exact key _ _ _ _ (passLoops D c.succ g) hx hy hi ih.1 ih.2

variable {hR : D.IsRibbon} {h : D.RigidityLaw}
  (hinv : ∀ {k : ℕ} (c d : Fin k), c ≠ d →
    (ColourMap.pair D c c).pairNat d d ≪≫ (ColourMap.pair D d d).pairNat c c = Iso.refl _)
  (hN : IsHeadNatural D)
  (hP : ∀ q, Forest.HeadPentagon D.assoc (Forest.slots D.obj q))
  (ht : ∀ q, (Forest.ColourMap.transpose D.mul q).IsNatural D.assoc D.leftUnit)
  (hT : ∀ q, Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q))
include hinv hN hP ht hT

/-- **A pair inserted in or removed from a merged state by a loop is a merged cell.** -/
theorem isMergedCell_loopInsertRun : ∀ {q : ℕ} (c : Fin q) (l : List (Fin q)),
    IsMergedCell D h (IsStandardCell D hR) (⟨q, PUnit.unit, loopsOf l⟩ : State.{u} [])
        ⟨q, PUnit.unit, loopsOf (c :: l)⟩ (runCell (loopInsertRun D c (loopsOf l))) ∧
      IsMergedCell D h (IsStandardCell D hR) (⟨q, PUnit.unit, loopsOf (c :: l)⟩ : State.{u} [])
        ⟨q, PUnit.unit, loopsOf l⟩ (runCell (loopRemoveRun D c (loopsOf l)))
  | 0, c, _ => c.elim0
  | q + 1, c, l => by
    induction c using Fin.cases with
    | zero =>
      have key : ∀ {B : Type u₁} [Bicategory.{w, v} B] {Q : B} {P L Z : Q ⟶ Q} (x : 𝟙 Q ⟶ P)
          (y : P ⟶ 𝟙 Q) (σ : L ≅ Z),
          ((λ_ L).inv ≫ x ▷ L) ≫ P ◁ σ.hom = σ.hom ≫ (λ_ Z).inv ≫ x ▷ Z ∧
            (y ▷ L ≫ (λ_ L).hom) ≫ σ.hom = P ◁ σ.hom ≫ y ▷ Z ≫ (λ_ Z).hom := by
        intro B _ Q P L Z x y σ
        constructor
        · rw [Category.assoc, ← whisker_exchange, ← leftUnitor_inv_naturality_assoc]
        · rw [Category.assoc, ← leftUnitor_naturality, whisker_exchange_assoc]
      obtain ⟨k₁, k₂⟩ := key
        (Forest.pairInsert D.assoc D.leftUnit (D.unit ≫ D.comul) (loopOpening D) 0)
        (Forest.pairRemove D.assoc D.leftUnit (D.unit ≫ D.comul) (loopClosing D) 0)
        (splitLoops D l ≪≫ (pairsRunAppend D _ _).symm)
      have hc : (splitLoops D ((0 : Fin (q + 1)) :: l) ≪≫ (pairsRunAppend D _ _).symm).hom =
          _ ◁ (splitLoops D l ≪≫ (pairsRunAppend D _ _).symm).hom := by
        change ((whiskerLeftIso _ (splitLoops D l) ≪≫ (α_ _ _ _).symm) ≪≫
          (whiskerLeftIso _ (pairsRunAppend D _ _) ≪≫ (α_ _ _ _).symm).symm).hom = _
        simp
      have h₁ := componentState_loop_pushAt h hR hN hP ht hT (newestCount l)
        (⟨q, PUnit.unit, loopsOf (olders l)⟩ : State.{u} [])
      have h₂ := componentState_loop_pullAt h hR hN hP ht hT (newestCount l)
        (⟨q, PUnit.unit, loopsOf (olders l)⟩ : State.{u} [])
      constructor
      · rw [isMergedCell_iff]
        refine (congrArg (IsComposite D (IsStandardCell D hR)
            (hs := newestCount l :: handleCounts q (olders l))
            (hs' := (newestCount l + 1) :: handleCounts q (olders l)))
          (front_regrouped (splitState D l) (splitState D ((0 : Fin (q + 1)) :: l)) _ _
            (mergedIso D h q (olders l)) ?_ h₁)).mpr (.single (.genus _ _))
        erw [(loop_push_pull D _ _).1]
        refine (runCell_comp.{w, v, u₁, u} _ _).symm.trans
          ((congrArg runCell ?_).trans (runCell_comp.{w, v, u₁, u} _ _))
        rw [hc]
        exact k₁
      · rw [isMergedCell_iff]
        refine (congrArg (IsComposite D (IsStandardCell D hR)
            (hs := (newestCount l + 1) :: handleCounts q (olders l))
            (hs' := newestCount l :: handleCounts q (olders l)))
          (front_regrouped (splitState D ((0 : Fin (q + 1)) :: l)) (splitState D l) _ _
            (mergedIso D h q (olders l)) ?_ h₂)).mpr (.single (.lower _ _))
        erw [(loop_push_pull D _ _).2]
        refine (runCell_comp.{w, v, u₁, u} _ _).symm.trans
          ((congrArg runCell ?_).trans (runCell_comp.{w, v, u₁, u} _ _))
        rw [hc]
        exact k₂
    | succ c =>
      obtain ⟨ih₁, ih₂⟩ := isMergedCell_loopInsertRun (q := q) c (olders l)
      rw [isMergedCell_iff] at ih₁ ih₂
      obtain ⟨p₁, p₂⟩ := passLoops_insert hN hinv c (newestCount l)
      have hx := Forest.pairInsert_natural (k := D.unit ≫ D.comul) (Effect.colour.carries D c)
        (hN.merge _ c) (hN.absorb _ c) (loopOpening D)
      have hy := Forest.pairRemove_natural (k := D.unit ≫ D.comul) (Effect.colour.carries D c)
        (hN.merge _ c) (hN.absorb _ c) (loopClosing D)
      rw [← pairPass_eq] at hx hy
      obtain ⟨e₁, e₂⟩ := insert_cap_eq _ _ _ _ _ (capPairs D (loopsOf (olders l))) hx hy
      have h₁ := componentState_runCell.{w, v, u₁, u} h (newestCount l)
        (ps' := loopsOf (c :: olders l)) (loopInsertRun D c (loopsOf (olders l))) _ e₁
      have h₂ := componentState_runCell.{w, v, u₁, u} h (newestCount l)
        (ps := loopsOf (c :: olders l)) (loopRemoveRun D c (loopsOf (olders l))) _ e₂
      have key : ∀ {B : Type u₁} [Bicategory.{w, v} B] {Q : B} {P Z L S M M' : Q ⟶ Q} (x : 𝟙 Q ⟶ P)
          (y : P ⟶ 𝟙 Q) (σ : L ≅ Z ≫ S) (pl : P ≫ Z ≅ Z ≫ P) (ap : M ≅ Z ≫ S)
          (ap' : M' ≅ Z ≫ P ≫ S),
          x ▷ Z ≫ pl.hom = (λ_ _).hom ≫ (ρ_ _).inv ≫ Z ◁ x →
          pl.hom ≫ Z ◁ y = y ▷ Z ≫ (λ_ _).hom ≫ (ρ_ _).inv →
          ((λ_ L).inv ≫ x ▷ L) ≫ (whiskerLeftIso P σ ≪≫ (α_ _ _ _).symm ≪≫
                whiskerRightIso pl S ≪≫ α_ Z P S).hom ≫ ap'.inv =
              (σ.hom ≫ ap.inv) ≫ ap.hom ≫ Z ◁ ((λ_ S).inv ≫ x ▷ S) ≫ ap'.inv ∧
            (y ▷ L ≫ (λ_ L).hom) ≫ σ.hom ≫ ap.inv =
              ((whiskerLeftIso P σ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso pl S ≪≫
                  α_ Z P S).hom ≫ ap'.inv) ≫
                ap'.hom ≫ Z ◁ (y ▷ S ≫ (λ_ S).hom) ≫ ap.inv := by
        intro B _ Q P Z L S M M' x y σ pl ap ap' hp hp'
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          Category.assoc, Iso.inv_hom_id_assoc]
        constructor
        · calc
            _ = 𝟙 _ ⊗≫ (x ▷ L ≫ P ◁ σ.hom) ⊗≫ pl.hom ▷ S ⊗≫ ap'.inv := by bicategory
            _ = 𝟙 _ ⊗≫ σ.hom ⊗≫ (x ▷ Z ≫ pl.hom) ▷ S ⊗≫ ap'.inv := by
              rw [← whisker_exchange]; bicategory
            _ = _ := by rw [hp]; bicategory
        · calc
            _ = 𝟙 _ ⊗≫ (y ▷ L ≫ 𝟙 Q ◁ σ.hom) ⊗≫ ap.inv := by bicategory
            _ = 𝟙 _ ⊗≫ P ◁ σ.hom ⊗≫ (y ▷ Z ≫ (λ_ Z).hom ≫ (ρ_ Z).inv) ▷ S ⊗≫ ap.inv := by
              rw [← whisker_exchange]; bicategory
            _ = _ := by rw [← hp']; bicategory
      obtain ⟨k₁, k₂⟩ := key _ _ (splitLoops D l) _
        (pairsRunAppend D (loops q (newestCount l)) (olderLoops (olders l)))
        (pairsRunAppend D (loops q (newestCount l)) (olderLoops (c :: olders l))) p₁ p₂
      constructor
      · rw [isMergedCell_iff]
        refine (congrArg (IsComposite D (IsStandardCell D hR)
            (hs := newestCount l :: handleCounts q (olders l))
            (hs' := newestCount l :: handleCounts q (c :: olders l)))
          (behind_regrouped (splitState D l) (splitState D (c.succ :: l)) _ _
            (mergedIso D h q (olders l)) (mergedIso D h q (c :: olders l)) ?_ h₁)).mpr
          (ih₁.behind _)
        exact (runCell_comp.{w, v, u₁, u} _ _).symm.trans
          ((congrArg runCell k₁).trans (runCell_comp.{w, v, u₁, u} _ _))
      · rw [isMergedCell_iff]
        refine (congrArg (IsComposite D (IsStandardCell D hR)
            (hs := newestCount l :: handleCounts q (c :: olders l))
            (hs' := newestCount l :: handleCounts q (olders l)))
          (behind_regrouped (splitState D (c.succ :: l)) (splitState D l) _ _
            (mergedIso D h q (c :: olders l)) (mergedIso D h q (olders l)) ?_ h₂)).mpr
          (ih₂.behind _)
        exact (runCell_comp.{w, v, u₁, u} _ _).symm.trans
          ((congrArg runCell k₂).trans (runCell_comp.{w, v, u₁, u} _ _))

variable
  (hnat : ∀ {k : ℕ} (x : Fin k), (ColourMap.pair D x x).IsNatural D.assoc D.leftUnit)
  (hsame : HasLoopSwapCells.{w, v, u₁, u} D hR h)
include hnat hsame

/-- **Cells of runs of pairs of single colours are merged cells.** -/
theorem IsRunCell.isMergedCell {l l' : List (Fin q)}
    {f : pairsRun D (loopsOf l) ⟶ pairsRun D (loopsOf l')} (hf : IsRunCell D l l' f) :
    IsMergedCell D h (IsStandardCell D hR) (⟨q, PUnit.unit, loopsOf l⟩ : State.{u} [])
      ⟨q, PUnit.unit, loopsOf l'⟩ (runCell f) := by
  induction hf with
  | swap hκ => exact (hκ.isMergedCell hR h hnat hinv hsame).1
  | swapBack hκ => exact (hκ.isMergedCell hR h hnat hinv hsame).2
  | insert c l => exact (isMergedCell_loopInsertRun hinv hN hP ht hT c l).1
  | remove c l => exact (isMergedCell_loopInsertRun hinv hN hP ht hT c l).2
  | comp _ _ ih ih' =>
    rw [runCell_comp]
    exact ih.comp ih'

end BordismPresentation.Push
