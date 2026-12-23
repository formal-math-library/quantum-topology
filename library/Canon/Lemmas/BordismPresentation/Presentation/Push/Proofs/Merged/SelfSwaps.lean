/-
Two neighbouring pairs of one colour exchanged in a merged state.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Swaps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Standard.Front

/-!
# Exchanged pairs of one colour

An exchange of two neighbouring pairs of one colour, regrouped by the newest colour, is an
exchange among the pairs of that colour or an exchange of older pairs.  So it is a composite of
standard cells once the exchanges among the pairs of a component in front of a merged state are.

## Main definitions

* `Push.SelfSwap`, `Push.LoopSwap`: the exchanges, in a list of colours and among pairs of the
  newest colour.
* `Push.HasLoopSwapCells`: those of a component are composites of standard cells.

## Main results

* `Push.IsComposite.behind`: composites of standard cells behind a further component.
* `Push.SelfSwap.isMergedCell`: such exchanges are merged cells.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q : ℕ}

/-- The exchanges of two neighbouring pairs of one colour in a list of colours. -/
inductive SelfSwap : ∀ l : List (Fin q), (pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l)) → Prop
  /-- The two newest change places. -/
  | head (c : Fin q) (l : List (Fin q)) : SelfSwap (c :: c :: l) (swapRun D c c (loopsOf l))
  /-- A further pair in front. -/
  | cons (x : Fin q) {l : List (Fin q)} {κ : pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l)} :
      SelfSwap l κ → SelfSwap (x :: l) (whiskerLeftIso _ κ)

/-- The exchanges of two neighbouring pairs among those of the newest colour. -/
inductive LoopSwap : ∀ g : ℕ, (pairsRun D (loops q g) ≅ pairsRun D (loops q g)) → Prop
  /-- The two newest change places. -/
  | head (g : ℕ) : LoopSwap (g + 2) (swapRun D 0 0 (loops q g))
  /-- A further pair in front. -/
  | cons {g : ℕ} {lam : pairsRun D (loops q g) ≅ pairsRun D (loops q g)} :
      LoopSwap g lam → LoopSwap (g + 1) (whiskerLeftIso _ lam)

variable {D}

section Cells

variable {B : Type*} [Bicategory B] {a : B}

/-- Two pairs of the newest colour exchanged in front of a regrouping. -/
theorem newest_newest_eq {P L Z S : a ⟶ a} (R : P ≫ P ≅ P ≫ P) (σ : L ≅ Z ≫ S) :
    ((α_ P P L).symm ≪≫ whiskerRightIso R L ≪≫ α_ _ _ _) ≪≫
        (whiskerLeftIso P (whiskerLeftIso P σ ≪≫ (α_ _ _ _).symm) ≪≫ (α_ P (P ≫ Z) S).symm) =
      (whiskerLeftIso P (whiskerLeftIso P σ ≪≫ (α_ _ _ _).symm) ≪≫ (α_ P (P ≫ Z) S).symm) ≪≫
        whiskerRightIso ((α_ P P Z).symm ≪≫ whiskerRightIso R Z ≪≫ α_ _ _ _) S := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (R.hom ▷ L ≫ (P ≫ P) ◁ σ.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A regrouping with an exchange of the newest colour, behind a pair of that colour. -/
theorem newest_cons_left_eq {P L Z S : a ⟶ a} {σ : L ≅ Z ≫ S} {κ : L ≅ L} {lam : Z ≅ Z}
    (h : κ ≪≫ σ = σ ≪≫ whiskerRightIso lam S) :
    whiskerLeftIso P κ ≪≫ (whiskerLeftIso P σ ≪≫ (α_ P Z S).symm) =
      (whiskerLeftIso P σ ≪≫ (α_ P Z S).symm) ≪≫ whiskerRightIso (whiskerLeftIso P lam) S := by
  have h' := congrArg (fun i => P ◁ Iso.hom i) h
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    whiskerLeft_comp, Category.assoc] at h' ⊢
  rw [reassoc_of% h']
  simp

/-- A regrouping with an exchange of the newest colour, behind a pair which passes it. -/
theorem older_cons_left_eq {P L Z S : a ⟶ a} {σ : L ≅ Z ≫ S} {κ : L ≅ L} {lam : Z ≅ Z}
    (pl : P ≫ Z ≅ Z ≫ P)
    (hl : BicatSquare.IsCompatible (pl : BicatSquare Z Z P P) (pl : BicatSquare Z Z P P) lam lam)
    (h : κ ≪≫ σ = σ ≪≫ whiskerRightIso lam S) :
    whiskerLeftIso P κ ≪≫
        (whiskerLeftIso P σ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso pl _ ≪≫ α_ Z P S) =
      (whiskerLeftIso P σ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso pl _ ≪≫ α_ Z P S) ≪≫
        whiskerRightIso lam (P ≫ S) := by
  have h' := congrArg (fun i => P ◁ Iso.hom i) h
  simp only [BicatSquare.IsCompatible] at hl
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp] at h' ⊢
  rw [reassoc_of% h']
  calc
    _ = 𝟙 _ ⊗≫ P ◁ σ.hom ⊗≫ (P ◁ lam.hom ≫ pl.hom) ▷ S ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hl]; bicategory

/-- An automorphism in front of a value, read through it. -/
theorem front_value_eq {X A C : a ⟶ a} (f : X ≅ X) (σ : X ≅ A) (m : A ≅ A) (γ : A ≅ C) (φ : C ≅ C)
    (h₁ : f ≪≫ σ = σ ≪≫ m) (h₂ : m.hom ≫ γ.hom = γ.hom ≫ φ.hom) :
    f.hom ≫ (σ ≪≫ γ).hom = (σ ≪≫ γ).hom ≫ φ.hom := by
  have h₁' := congrArg Iso.hom h₁
  simp only [Iso.trans_hom] at h₁' ⊢
  rw [reassoc_of% h₁', h₂, Category.assoc]

/-- An automorphism behind the first factor, read through a value. -/
theorem older_value_eq {X A V C S : a ⟶ a} (f : X ≅ X) (σ : X ≅ A) (γ : A ≅ S ≫ V) (k : V ≅ V)
    (μ : V ≅ C) (h : f ≪≫ σ ≪≫ γ = (σ ≪≫ γ) ≪≫ whiskerLeftIso S k) :
    f.hom ≫ (σ ≪≫ γ ≪≫ whiskerLeftIso S μ).hom =
      (σ ≪≫ γ ≪≫ whiskerLeftIso S μ).hom ≫ (whiskerLeftIso S (μ.symm ≪≫ k ≪≫ μ)).hom := by
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc] at h'
  simp [reassoc_of% h']

end Cells

/-- Cells between pairs compose on values. -/
theorem pairsCell_trans {ps ps' ps'' : List (Fin q × Fin q)} (κ : pairsRun D ps ≅ pairsRun D ps')
    (κ' : pairsRun D ps' ≅ pairsRun D ps'') :
    pairsCell.{w, v, u₁, u} (κ ≪≫ κ') = pairsCell κ ≪≫ pairsCell κ' := by
  ext
  simp
  rfl

variable (hnat : ∀ {k : ℕ} (x : Fin k), (ColourMap.pair D x x).IsNatural D.assoc D.leftUnit)
include hnat

/-- An exchange among the pairs of the newest colour passes an older pair. -/
theorem LoopSwap.isCompatible_passLoops (c : Fin q) {g : ℕ}
    {lam : pairsRun D (loops q g) ≅ pairsRun D (loops q g)} (hl : LoopSwap D g lam) :
    BicatSquare.IsCompatible
      (passLoops D c.succ g : BicatSquare (pairsRun D (loops q g)) (pairsRun D (loops q g)) _ _)
      (passLoops D c.succ g : BicatSquare (pairsRun D (loops q g)) (pairsRun D (loops q g)) _ _)
      lam lam := by
  induction hl with
  | head g =>
    have cube := ColourMap.isCompatible_pairNat (ColourMap.pair D c.succ c.succ) (hnat c.succ)
      (0 : Fin (q + 1)) 0 0 0 (fun e => e) (fun e => e) (fun e => e) (fun e => e)
    exact (BicatSquare.isCompatible_paste_assoc _ _ _).symm.trans
      ((cube.pasteRight _).trans (BicatSquare.isCompatible_paste_assoc _ _ _))
  | cons _ ih => exact ih.pasteLeft _

/-- **An exchange within one colour, regrouped by the newest colour.** -/
theorem SelfSwap.split {l : List (Fin (q + 1))}
    {κ : pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l)} (hκ : SelfSwap D l κ) :
    (∃ lam, LoopSwap D (newestCount l) lam ∧
        κ ≪≫ splitLoops D l = splitLoops D l ≪≫ whiskerRightIso lam _) ∨
      ∃ (κ₀ : pairsRun D (loopsOf (olders l)) ≅ pairsRun D (loopsOf (olders l)))
        (κ' : pairsRun D (olderLoops (olders l)) ≅ pairsRun D (olderLoops (olders l))),
        SelfSwap D (olders l) κ₀ ∧
        BicatSquare.IsCompatible (capPairs D (loopsOf (olders l)))
          (capPairs D (loopsOf (olders l))) κ' κ₀ ∧
        κ ≪≫ splitLoops D l = splitLoops D l ≪≫ whiskerLeftIso _ κ' := by
  induction hκ with
  | head c l =>
    induction c using Fin.cases with
    | zero => exact .inl ⟨_, .head (newestCount l), newest_newest_eq _ (splitLoops D l)⟩
    | succ c =>
      refine .inr ⟨swapRun D c c _, swapRun D c.succ c.succ _, .head c (olders l),
        isCompatible_capPairs_swapRun c c (olders l), ?_⟩
      exact older_older_eq _ (passLoops D c.succ (newestCount l))
        (passLoops D c.succ (newestCount l)) (splitLoops D l) (passLoops_natural hnat c c _)
  | @cons x l κ _ ih =>
    rcases ih with ⟨lam, hl, e⟩ | ⟨κ₀, κ', hκ₀, hcap, e⟩
    · induction x using Fin.cases with
      | zero => exact .inl ⟨_, hl.cons, newest_cons_left_eq e⟩
      | succ x =>
        exact .inl ⟨lam, hl, older_cons_left_eq _ (hl.isCompatible_passLoops hnat x) e⟩
    · induction x using Fin.cases with
      | zero =>
        refine .inr ⟨κ₀, κ', hκ₀, hcap,
          (newest_cons_eq (σ := splitLoops D l) (σ' := splitLoops D l) (κ := κ) (κ' := κ')
            (z := Iso.refl _) (e.trans (by ext; simp))).trans
              (congrArg (_ ≪≫ ·) (Iso.ext ?_))⟩
        simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
          Bicategory.whiskerLeft_id, id_whiskerRight]
        exact Category.comp_id _
      | succ x =>
        exact .inr ⟨_, _, hκ₀.cons x, hcap.pasteLeft _,
          older_cons_eq (passLoops D x.succ (newestCount l)) e⟩

omit hnat

variable {hR : D.IsRibbon}

/-- A composite of standard cells behind a further component is one. -/
theorem IsComposite.behind (g : ℕ) {hs hs' : List ℕ}
    {z : StandardHandle.closed D hs ⟶ StandardHandle.closed D hs'}
    (hz : IsComposite D (IsStandardCell D hR) z) :
    IsComposite D (IsStandardCell D hR) (hs := g :: hs) (hs' := g :: hs')
      (MappingClass.surface D g ◁ z) := by
  induction hz with
  | id =>
    rw [Bicategory.whiskerLeft_id]
    exact .id _
  | append _ hc ih =>
    rw [Bicategory.whiskerLeft_comp]
    exact ih.append (.behind g hc)

variable (D hR) in
/-- The exchanges among the pairs of a component in front of a merged state are, read through its
value, composites of standard cells. -/
def HasLoopSwapCells (h : D.RigidityLaw) : Prop :=
  ∀ {q g : ℕ} {lam : pairsRun D (loops q g) ≅ pairsRun D (loops q g)}, LoopSwap D g lam →
    ∀ k : List (Fin q), ∃ φ : StandardHandle.closed D (g :: handleCounts q k) ≅
        StandardHandle.closed D (g :: handleCounts q k),
      (pairsCell.{w, v, u₁, u}
          (ps' := loops q g ++ (loopsOf k).map fun x => (x.1.succ, x.2.succ))
          (pairsRunAppend D (loops q g) ((loopsOf k).map fun x => (x.1.succ, x.2.succ)) ≪≫
            whiskerRightIso lam _ ≪≫ (pairsRunAppend D _ _).symm)).hom ≫
          (componentState D h g ⟨q, PUnit.unit, loopsOf k⟩ ≪≫
            whiskerLeftIso (MappingClass.surface D g) (mergedIso D h q k)).hom =
        (componentState D h g ⟨q, PUnit.unit, loopsOf k⟩ ≪≫
            whiskerLeftIso (MappingClass.surface D g) (mergedIso D h q k)).hom ≫ φ.hom ∧
      IsComposite D (IsStandardCell D hR) φ.hom ∧ IsComposite D (IsStandardCell D hR) φ.inv

include hnat in
/-- **An exchange within one colour is a merged cell**, with its inverse, once those among the
pairs of a component are composites of standard cells. -/
theorem SelfSwap.isMergedCell (h : D.RigidityLaw)
    (hsame : HasLoopSwapCells.{w, v, u₁, u} D hR h) :
    ∀ {k : ℕ} {l : List (Fin k)} {κ : pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l)},
      SelfSwap D l κ →
      IsMergedCell D h (IsStandardCell D hR) ⟨k, PUnit.unit, loopsOf l⟩ ⟨k, PUnit.unit, loopsOf l⟩
          (pairsCell.{w, v, u₁, u} κ).hom ∧
        IsMergedCell D h (IsStandardCell D hR) ⟨k, PUnit.unit, loopsOf l⟩ ⟨k, PUnit.unit, loopsOf l⟩
          (pairsCell.{w, v, u₁, u} κ).inv
  | 0, l, _, hκ => by
    cases hκ with
    | head c => exact c.elim0
    | cons x => exact x.elim0
  | k + 1, l, κ, hκ => by
    obtain ⟨φ, e, hφ, hφ'⟩ : ∃ φ : StandardHandle.closed D (handleCounts (k + 1) l) ≅
        StandardHandle.closed D (handleCounts (k + 1) l),
        (pairsCell.{w, v, u₁, u} κ).hom ≫ (mergedIso D h (k + 1) l).hom =
          (mergedIso D h (k + 1) l).hom ≫ φ.hom ∧
        IsComposite D (IsStandardCell D hR) φ.hom ∧ IsComposite D (IsStandardCell D hR) φ.inv := by
      rcases hκ.split hnat with ⟨lam, hl, e⟩ | ⟨κ₀, κ', hκ₀, hcap, e⟩
      · obtain ⟨φ, ex, hφ, hφ'⟩ := hsame hl (olders l)
        refine ⟨φ, ?_, hφ, hφ'⟩
        have he := congrArg (fun i => pairsCell.{w, v, u₁, u}
          (i ≪≫ (pairsRunAppend D _ _).symm)) e
        exact front_value_eq (pairsCell κ) (splitState D l)
          (pairsCell.{w, v, u₁, u} (pairsRunAppend D _ _ ≪≫ whiskerRightIso lam _ ≪≫
            (pairsRunAppend D _ _).symm))
          (componentState D h (newestCount l) ⟨k, PUnit.unit, loopsOf (olders l)⟩ ≪≫
            whiskerLeftIso _ (mergedIso D h k (olders l))) φ
          (by
            rw [splitState, ← pairsCell_trans, ← pairsCell_trans]
            refine Eq.trans ?_ (Eq.trans he (congrArg pairsCell ?_))
            · exact congrArg pairsCell (Iso.trans_assoc _ _ _).symm
            · ext
              simp) ex
      · obtain ⟨hm, hm'⟩ := SelfSwap.isMergedCell h hsame hκ₀
        rw [isMergedCell_iff] at hm hm'
        refine ⟨whiskerLeftIso _ ((mergedIso D h k (olders l)).symm ≪≫ pairsCell κ₀ ≪≫
          mergedIso D h k (olders l)), ?_, hm.behind _, ?_⟩
        · have hn := componentState_natural h rfl (splitLoops D l) (splitLoops D l) κ κ₀ κ' hcap
            (e.trans (by ext; simp))
          exact older_value_eq (pairsCell κ) (splitState D l)
            (componentState D h (newestCount l) ⟨k, PUnit.unit, loopsOf (olders l)⟩)
            (pairsCell κ₀) (mergedIso D h k (olders l))
            (hn.trans (congrArg (_ ≪≫ ·) (by ext; simp)))
        · have e' : ((mergedIso D h k (olders l)).symm ≪≫ pairsCell.{w, v, u₁, u} κ₀ ≪≫
              mergedIso D h k (olders l)).inv = (mergedIso D h k (olders l)).inv ≫
                (pairsCell κ₀).inv ≫ (mergedIso D h k (olders l)).hom := Category.assoc _ _ _
          rw [whiskerLeftIso_inv, e']
          exact hm'.behind _
    refine ⟨isMergedCell_iff.2 ?_, isMergedCell_iff.2 ?_⟩
    · rw [e, Iso.inv_hom_id_assoc]
      exact hφ
    · have e₂ : (pairsCell.{w, v, u₁, u} κ).inv ≫ (mergedIso D h (k + 1) l).hom =
          (mergedIso D h (k + 1) l).hom ≫ φ.inv := by
        rw [Iso.inv_comp_eq, reassoc_of% e, Iso.hom_inv_id, Category.comp_id]
      rw [e₂, Iso.inv_hom_id_assoc]
      exact hφ'

end BordismPresentation.Push
