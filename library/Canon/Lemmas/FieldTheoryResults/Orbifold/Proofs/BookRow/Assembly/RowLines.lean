/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.RowOpen
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RowBlock
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RestLoop
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SweepStrands
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.WindowNested

/-!
# The lines of a row behind the gaps

The turned flips at the gaps bring the sweep to the strands of the segments, one after the other,
before the segments go with their weights onto the product of the pipes.  A region of the sweep
with the slot behind it goes to the region and the segment behind it.

## Main definitions

* `FieldTheoryResults.Orbifold.segmentsLines`, `gapsLines`: the flips at the gaps of a sweep.
* `FieldTheoryResults.Orbifold.segmentsMap`: the segments with their weights onto the product of the pipes.
* `FieldTheoryResults.Orbifold.restWord`: the word of a region as a block at rest.
* `FieldTheoryResults.Orbifold.turnedFlip`: the turned flips at the gaps of a block.

## Main results

* `FieldTheoryResults.Orbifold.segmentsClose_eq`, `gapsClose_eq`: the closed segments in two steps.
* `FieldTheoryResults.Orbifold.gapsLines_split`: the flips split after a region and a slot.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous
open MonObj ComonObj
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject (pairProj pairIncl)
open DefectTQFT.BookCells (couponFront)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Words

variable {C : Type u} (X : C)

/-- A region begins with a gap and a slot. -/
theorem regionWord_succ {g : ℕ} (sl : Fin (g + 1) → C) :
    regionWord X sl =
      gapWord X ++ (slotWord X (sl 0) ++ regionWord X fun k => sl k.succ) := by
  simp [regionWord, List.finRange_succ, List.flatMap_map]

/-- A sweep begins with a region and the slot behind it. -/
theorem gapsWord_region : ∀ {g m n : ℕ} (h : m + (g + 1) = n) (sl : Fin n → C),
    gapsWord X sl = regionWord X (fun k : Fin g => sl ⟨k, by omega⟩) ++
      (slotWord X (sl ⟨0 + g, by omega⟩) ++
        gapsWord X fun j : Fin m => sl ⟨j + (g + 1), by omega⟩)
  | 0, m, n, h, sl => by
    subst h
    simp [gapsWord, gapsTail, regionWord]
    rfl
  | g + 1, m, n, h, sl => by
    subst h
    have ih := gapsWord_region (g := g) (m := m) rfl fun s => sl s.succ
    rw [regionWord_succ]
    simp only [gapsWord, gapsTail, List.append_assoc] at ih ⊢
    rw [ih]
    rfl

end Words

section Shift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T Q S N N' M R : C}

/-- The strands of a region, of the slot behind it and of what is behind that, bracketed by
segments. -/
def regionTailShift (e : N' ≅ N ⊗ (T ⊗ ((T ⊗ S) ⊗ Q)) ⊗ Q) :
    (Q ⊗ (N ⊗ T)) ⊗ (T ⊗ (S ⊗ (Q ⊗ (Q ⊗ (M ⊗ R))))) ≅ Q ⊗ ((N' ⊗ M) ⊗ R) :=
  (⊗𝟙 : (Q ⊗ (N ⊗ T)) ⊗ (T ⊗ (S ⊗ (Q ⊗ (Q ⊗ (M ⊗ R))))) ≅
      Q ⊗ (((N ⊗ (T ⊗ ((T ⊗ S) ⊗ Q)) ⊗ Q) ⊗ M) ⊗ R)) ≪≫
    whiskerLeftIso Q (whiskerRightIso (whiskerRightIso e.symm M) R)

/-- The brackets of one more gap and slot of a block. -/
def restShift (T U S B : C) :
    T ⊗ (U ⊗ (T ⊗ (S ⊗ (U ⊗ B)))) ≅ (T ⊗ U) ⊗ (((T ⊗ S) ⊗ U) ⊗ B) :=
  ⊗𝟙

end Shift

attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **The turned flips at the gaps of a sweep after the first gap.** -/
def segmentsLines : ∀ {n : ℕ} (sl : Fin n → C),
    D.T ⊗ listObj sweepObj (gapsTail D.T sl) ⟶
      slotsObj (fun s => pipeStrands D ((sl s)ᘁ : C)) ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C))
  | 0, _ => (λ_ _).inv
  | _ + 1, sl =>
    D.T ◁ D.T ◁ ((sl 0)ᘁ : C) ◁ (D.Tᘁ : C) ◁
        (couponFront (leftTurn θ D.T (sideVertex D)) _ ≫
          (D.Tᘁ : C) ◁ segmentsLines fun s => sl s.succ) ≫
      (strandsIso D ((sl 0)ᘁ : C) _).hom ≫ (α_ _ _ _).inv

/-- **The turned flips at the gaps of a sweep.** -/
def gapsLines {n : ℕ} (sl : Fin n → C) :
    listObj sweepObj (gapsWord D.T sl) ⟶
      (D.Tᘁ : C) ⊗ (slotsObj (fun s => pipeStrands D ((sl s)ᘁ : C)) ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C))) :=
  couponFront (leftTurn θ D.T (sideVertex D)) _ ≫ (D.Tᘁ : C) ◁ segmentsLines D sl

/-- The flips after the first gap are those at the gaps behind the first slot. -/
theorem segmentsLines_succ {n : ℕ} (sl : Fin (n + 1) → C) :
    segmentsLines D sl =
      D.T ◁ D.T ◁ ((sl 0)ᘁ : C) ◁ (D.Tᘁ : C) ◁ gapsLines D (fun s => sl s.succ) ≫
        (strandsIso D ((sl 0)ᘁ : C) _).hom ≫ (α_ _ _ _).inv :=
  rfl

/-- **The turned flips of the gaps of a block** bring it to the strands of a region. -/
def turnedFlip : ∀ {n : ℕ} (S : Fin n → C),
    restBlock D S ⟶ regionStrands D (slotsObj fun s => pipeStrands D (S s))
  | 0, _ => leftTurn θ D.T (sideVertex D) ≫ (D.Tᘁ : C) ◁ (λ_ D.T).inv
  | _ + 1, S => (leftTurn θ D.T (sideVertex D) ⊗ₘ
      (innerPipe D (S 0) ◁ turnedFlip fun s => S s.succ)) ≫
        (flipShift D.T (D.Tᘁ : C) (innerPipe D (S 0)) _).hom

/-- **The word of a region as the block at rest.** -/
def restWord : ∀ {g : ℕ} (sl : Fin g → C),
    listObj sweepObj (regionWord D.T sl) ≅ restBlock D fun s => ((sl s)ᘁ : C)
  | 0, sl => castIso sweepObj (show regionWord D.T sl = gapWord D.T by simp [regionWord]) ≪≫
      whiskerLeftIso D.T (ρ_ (D.Tᘁ : C))
  | _ + 1, sl => castIso sweepObj (regionWord_succ D.T sl) ≪≫
      whiskerLeftIso D.T (whiskerLeftIso (D.Tᘁ : C) (whiskerLeftIso D.T (whiskerLeftIso
        ((sl 0)ᘁ : C) (whiskerLeftIso (D.Tᘁ : C) (restWord fun s => sl s.succ))))) ≪≫
      restShift D.T (D.Tᘁ : C) ((sl 0)ᘁ : C) _

/-- **The flips at the gaps split after a region and the slot behind it.** -/
theorem gapsLines_split : ∀ {g m n : ℕ} (h : m + (g + 1) = n) (sl : Fin n → C),
    (castIso sweepObj (gapsWord_region D.T h sl).symm).hom ≫ gapsLines D sl =
      (appIso sweepObj (regionWord D.T fun k : Fin g => sl ⟨k, by omega⟩) _).hom ≫
        (((restWord D fun k : Fin g => sl ⟨k, by omega⟩).hom ≫ turnedFlip D _) ⊗ₘ
          (D.T ◁ ((sl ⟨0 + g, by omega⟩)ᘁ : C) ◁ (D.Tᘁ : C) ◁
            gapsLines D fun j : Fin m => sl ⟨j + (g + 1), by omega⟩)) ≫
        (regionTailShift
          (slotsSplit g 1 (Nat.add_comm 1 g)
              (fun s : Fin (g + 1) => pipeStrands D ((sl ⟨s, by omega⟩)ᘁ : C)) ≪≫
            whiskerLeftIso _ (ρ_ _))).hom ≫
        (D.Tᘁ : C) ◁ ((slotsSplit (g + 1) m h
          fun s => pipeStrands D ((sl s)ᘁ : C)).inv ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C)))
  | 0, m, n, h, sl => by
    subst h
    have key : ∀ {T Q S P M R : C} (L : T ⊗ Q ⟶ Q ⊗ T) (G : P ⟶ Q ⊗ (M ⊗ R)),
        (α_ T Q _).inv ≫ L ▷ _ ≫ (α_ Q T (T ⊗ (S ⊗ (Q ⊗ P)))).hom ≫
            Q ◁ (T ◁ T ◁ S ◁ Q ◁ G ≫
              (whiskerLeftIso T ((α_ T S _).symm ≪≫ (α_ (T ⊗ S) Q _).symm) ≪≫
                (α_ T ((T ⊗ S) ⊗ Q) _).symm ≪≫ (α_ _ Q (M ⊗ R)).symm).hom ≫ (α_ _ _ _).inv) =
          (T ◁ (Q ◁ (λ_ _).inv ≫ (α_ Q _ _).inv) ≫ (α_ T (Q ⊗ 𝟙_ C) _).inv) ≫
            ((T ◁ (ρ_ Q).hom ≫ L ≫ Q ◁ (λ_ T).inv) ⊗ₘ (T ◁ S ◁ Q ◁ G)) ≫
            (regionTailShift ((λ_ _).symm ≪≫ whiskerLeftIso (𝟙_ C) (ρ_ _))).hom ≫
            Q ◁ (((α_ _ _ _).hom ≫ ((T ⊗ ((T ⊗ S) ⊗ Q)) ⊗ Q) ◁ (λ_ M).hom) ▷ R) := by
      intro T Q S P M R L G
      simp only [regionTailShift, MonoidalCategory.tensorHom_def, Iso.trans_hom, Iso.symm_hom,
        Iso.symm_inv, Iso.trans_inv,
        whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv]
      monoidal
    refine (Category.id_comp _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_))
    refine (key (S := ((sl 0)ᘁ : C)) (leftTurn θ D.T (sideVertex D))
      (gapsLines D fun j : Fin m => sl j.succ)).trans ?_
    exact congrArg (fun x => _ ≫ ((x ≫ _) ⊗ₘ _) ≫ _) (Category.id_comp _).symm
  | g + 1, m, n, h, sl => by
    subst h
    have ih := gapsLines_split (g := g) (m := m) rfl fun s => sl s.succ
    have words : ∀ {x y z s q : SweepLetter C} {w v W post : List (SweepLetter C)}
        (hv : v = x :: y :: z :: s :: q :: w) (hW : W = w ++ post)
        (e : x :: y :: z :: s :: q :: W = v ++ post) {Z : C} (g : listObj sweepObj W ⟶ Z)
        (h : listObj sweepObj w ⊗ listObj sweepObj post ⟶ Z),
        (castIso sweepObj hW.symm).hom ≫ g = (appIso sweepObj w post).hom ≫ h →
        (castIso sweepObj e.symm).hom ≫
            sweepObj x ◁ sweepObj y ◁ sweepObj z ◁ sweepObj s ◁ sweepObj q ◁ g =
          (appIso sweepObj v post).hom ≫ (castIso sweepObj hv).hom ▷ _ ≫
            (⊗𝟙 : (sweepObj x ⊗ (sweepObj y ⊗ (sweepObj z ⊗ (sweepObj s ⊗ (sweepObj q ⊗
              listObj sweepObj w))))) ⊗ listObj sweepObj post ≅ sweepObj x ⊗ (sweepObj y ⊗
              (sweepObj z ⊗ (sweepObj s ⊗ (sweepObj q ⊗ (listObj sweepObj w ⊗
                listObj sweepObj post)))))).hom ≫
              sweepObj x ◁ sweepObj y ◁ sweepObj z ◁ sweepObj s ◁ sweepObj q ◁ h := by
      intro x y z s q w v W post hv hW e Z g h hg
      subst hv hW
      simp only [castIso_refl, Iso.refl_hom, Category.id_comp] at hg ⊢
      subst hg
      simp only [appIso_cons, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
      monoidal
    have key : ∀ {T Q S L B P N N' U S₁ M Z R : C} (f : T ⊗ Q ⟶ Q ⊗ T) (b : L ≅ B)
        (A : B ⟶ Q ⊗ (N ⊗ T)) (K : P ⟶ T ⊗ (S₁ ⊗ (Q ⊗ (Q ⊗ (M ⊗ R)))))
        (s₁ : N' ≅ N ⊗ U) (r : U ≅ (T ⊗ ((T ⊗ S₁) ⊗ Q)) ⊗ Q) (sp : Z ≅ N' ⊗ M),
        (⊗𝟙 : (T ⊗ (Q ⊗ (T ⊗ (S ⊗ (Q ⊗ L))))) ⊗ P ≅
              T ⊗ (Q ⊗ (T ⊗ (S ⊗ (Q ⊗ (L ⊗ P)))))).hom ≫
            T ◁ Q ◁ T ◁ S ◁ Q ◁ (((b.hom ≫ A) ⊗ₘ K) ≫
              (regionTailShift (s₁ ≪≫ whiskerLeftIso N r)).hom ≫ Q ◁ (sp.inv ▷ R)) ≫
            (α_ T Q _).inv ≫ f ▷ _ ≫ (α_ Q T _).hom ≫
              Q ◁ ((whiskerLeftIso T ((α_ T S _).symm ≪≫ (α_ (T ⊗ S) Q _).symm) ≪≫
                (α_ T ((T ⊗ S) ⊗ Q) _).symm ≪≫ (α_ _ Q (Z ⊗ R)).symm).hom ≫ (α_ _ _ _).inv) =
          (((T ◁ Q ◁ T ◁ S ◁ Q ◁ b.hom ≫ (restShift T Q S B).hom) ≫
              (f ⊗ₘ ((T ⊗ S) ⊗ Q) ◁ A) ≫ (flipShift T Q ((T ⊗ S) ⊗ Q) N).hom) ⊗ₘ K) ≫
            (regionTailShift ((whiskerLeftIso ((T ⊗ ((T ⊗ S) ⊗ Q)) ⊗ Q) s₁ ≪≫ (α_ _ _ _).symm) ≪≫
              whiskerLeftIso _ r)).hom ≫
            Q ◁ (((α_ _ _ _).hom ≫ ((T ⊗ ((T ⊗ S) ⊗ Q)) ⊗ Q) ◁ sp.inv) ▷ R) := by
      intro T Q S L B P N N' U S₁ M Z R f b A K s₁ r sp
      have exch : ∀ {X Y : C} (v : X ⟶ Y),
          T ◁ Q ◁ v ≫ (α_ T Q Y).inv ≫ f ▷ Y ≫ (α_ Q T Y).hom =
            (α_ T Q X).inv ≫ f ▷ X ≫ (α_ Q T X).hom ≫ Q ◁ T ◁ v := fun v => by
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          associator_naturality_right]
      have first : (T ⊗ Q) ◁ ((T ⊗ S) ⊗ Q) ◁ b.hom ≫ (f ⊗ₘ ((T ⊗ S) ⊗ Q) ◁ A) =
          f ⊗ₘ ((T ⊗ S) ⊗ Q) ◁ (b.hom ≫ A) := by
        rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
          whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp,
          MonoidalCategory.whiskerLeft_comp]
      have pass : T ◁ Q ◁ T ◁ S ◁ Q ◁ b.hom ≫ (restShift T Q S B).hom =
          (restShift T Q S L).hom ≫ (T ⊗ Q) ◁ ((T ⊗ S) ⊗ Q) ◁ b.hom := by
        simp only [restShift]
        monoidal
      rw [reassoc_of% exch, pass, Category.assoc, reassoc_of% first]
      simp only [regionTailShift, restShift, flipShift, MonoidalCategory.tensorHom_def,
        Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv,
        Iso.symm_inv, whiskerLeftIso_inv]
      monoidal
    have w := words (regionWord_succ D.T fun k : Fin (g + 1) => sl ⟨k, by omega⟩)
      (gapsWord_region D.T (g := g) (m := m) rfl fun s => sl s.succ)
      (gapsWord_region D.T (g := g + 1) (m := m) rfl sl) _ _ ih
    have front : ∀ {T Q S P Y Z : C} (f : T ⊗ Q ⟶ Q ⊗ T) (v : P ⟶ Y)
        (si : T ⊗ (T ⊗ (S ⊗ (Q ⊗ Y))) ⟶ Z),
        couponFront f (T ⊗ (S ⊗ (Q ⊗ P))) ≫ Q ◁ (T ◁ T ◁ S ◁ Q ◁ v ≫ si) =
          T ◁ Q ◁ T ◁ S ◁ Q ◁ v ≫ (α_ T Q _).inv ≫ f ▷ _ ≫ (α_ Q T _).hom ≫ Q ◁ si := by
      intro T Q S P Y Z f v si
      simp only [couponFront, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc]
    change (castIso sweepObj (gapsWord_region D.T (g := g + 1) (m := m) rfl sl).symm).hom ≫
      couponFront (leftTurn θ D.T (sideVertex D)) _ ≫ (D.Tᘁ : C) ◁
        (D.T ◁ D.T ◁ ((sl 0)ᘁ : C) ◁ (D.Tᘁ : C) ◁ gapsLines D (fun s => sl s.succ) ≫
          (strandsIso D ((sl 0)ᘁ : C) _).hom ≫ (α_ _ _ _).inv) = _
    refine ((congrArg (_ ≫ ·) (front _ _ _)).trans ((reassoc_of% w) _)).trans ?_
    refine congrArg (_ ≫ ·) ?_
    refine (congrArg (_ ≫ ·) (key (leftTurn θ D.T (sideVertex D)) _ _ _ _ _ _)).trans ?_
    have join : ∀ {U U' V P' P'' Y Z : C} (c : U ⟶ U') (x : U' ⟶ V) (x₂ : V ⟶ Y)
        (K : P' ⟶ P'') (r : Y ⊗ P'' ⟶ Z),
        c ▷ P' ≫ ((x ≫ x₂) ⊗ₘ K) ≫ r = (((c ≫ x) ≫ x₂) ⊗ₘ K) ≫ r := fun c x x₂ K r => by
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc]
    refine (join _ _ _ _ _).trans ?_
    have e : slotsSplit (g + 1) 1 (Nat.add_comm 1 (g + 1))
        (fun s : Fin (g + 2) => pipeStrands D ((sl ⟨s, by omega⟩)ᘁ : C)) =
        whiskerLeftIso _ (slotsSplit g 1 (Nat.add_comm 1 g) _) ≪≫ (α_ _ _ _).symm :=
      Iso.ext (slotsSplit_succ _ _)
    rw [e]
    rfl

variable [IsIdempotentComplete C] {n : ℕ}

/-- **The segments with their weights onto the product of the pipes.** -/
def segmentsMap (S : Fin n → C) :
    slotsObj (fun s => pipeStrands D (S s)) ⟶ (slotsObj fun s => pipeObject D (S s)).X :=
  slotsMap (fun s => segmentMap D (S s)) ≫ slotsProj _

/-- The contraction at the right end passes the projection of a product. -/
theorem whisker_endRight (Q P : D.CrossingObject) :
    Q.X ◁ endRight D P ≫ (α_ Q.X P.X _).inv ≫ pairProj Q P ▷ _ =
      (α_ Q.X P.X _).inv ≫ pairProj Q P ▷ _ ≫ endRight D (Q ⊗ P) := by
  have hn := contraction_natural (g := 𝟙 (D.T ⊗ (D.T ⊗ 𝟙_ C)))
    (l := actFirstLeft D.bimodule.actLeft (D.T ⊗ 𝟙_ C))
    (l' := actFirstLeft D.bimodule.actLeft (D.T ⊗ 𝟙_ C))
    (CrossingObject.pairProj_right Q P) (by simp)
  simp only [tensorHom_id] at hn
  simp only [endRight]
  erw [hn, contraction_actSecondRight]
  simp

/-- **The closed segments are the flips, the maps of the segments and the right end.** -/
theorem segmentsClose_eq : ∀ {n : ℕ} (sl : Fin n → C),
    segmentsClose D sl = segmentsLines D sl ≫
      segmentsMap D (fun s => ((sl s)ᘁ : C)) ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C)) ≫ endRight D _
  | 0, sl => by
    let R : C := D.T ⊗ (D.T ⊗ 𝟙_ C)
    let l := actFirstLeft D.bimodule.actLeft (D.T ⊗ 𝟙_ C)
    change coLeft (A := D.A) l = (λ_ R).inv ≫ (𝟙 _ ≫ η[D.A]) ▷ R ≫ contraction μ[D.A] l
    rw [Category.id_comp, ← coLeft_contraction μ[D.A] l, ← whisker_exchange_assoc]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
    monoidal
  | n + 1, sl => by
    let S : C := (sl 0)ᘁ
    let P := slotsObj fun s : Fin n => pipeObject D ((sl s.succ)ᘁ : C)
    let R : C := D.T ⊗ (D.T ⊗ 𝟙_ C)
    let Q := pipeObject D S
    let M := segmentsMap D fun s : Fin n => ((sl s.succ)ᘁ : C)
    have head : ∀ {V : C}
        (L : V ⟶ slotsObj (fun s : Fin n => pipeStrands D ((sl s.succ)ᘁ : C)) ⊗ R),
        glueStrands D (segmentMap D S) (L ≫ M ▷ R ≫ endRight D P) =
          D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ L ≫ (strandsIso D S _).hom ≫
            (α_ _ _ _).inv ≫ ((segmentMap D S ⊗ₘ M) ≫ pairProj Q P) ▷ R ≫
              endRight D (Q ⊗ P) := by
      intro V L
      rw [← whisker_glueStrands]
      simp only [glueStrands]
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      calc
        _ = (segmentMap D S ⊗ₘ M ▷ R) ≫ Q.X ◁ endRight D P ≫ (α_ Q.X P.X R).inv ≫
            pairProj Q P ▷ R := by
          rw [← id_tensorHom Q.X, tensorHom_comp_tensorHom_assoc, Category.comp_id]
        _ = _ := by
          have assoc : ∀ {Z : C} (r : (Q.X ⊗ P.X) ⊗ R ⟶ Z),
              (segmentMap D S ⊗ₘ M ▷ R) ≫ (α_ Q.X P.X R).inv ≫ r =
                (α_ _ _ _).inv ≫ (segmentMap D S ⊗ₘ M) ▷ R ≫ r := fun r => by
            rw [← tensorHom_id, ← tensorHom_id, associator_inv_naturality_assoc]
          erw [whisker_endRight, assoc, comp_whiskerRight_assoc]
    have ih := segmentsClose_eq fun s : Fin n => sl s.succ
    have e : segmentsMap D (fun s => ((sl s)ᘁ : C)) = (segmentMap D S ⊗ₘ M) ≫ pairProj Q P := by
      have gen : ∀ {X Y Y' Z : C} (π : X ⟶ Q.X) (m : Y ⟶ Y') (p : Y' ⟶ P.X) (r : Q.X ⊗ P.X ⟶ Z),
          (π ⊗ₘ m) ≫ Q.X ◁ p ≫ r = (π ⊗ₘ (m ≫ p)) ≫ r := fun π m p r => by
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      exact gen _ _ _ _
    change D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront (leftTurn θ D.T (sideVertex D)) _ ≫
        glueStrands D (segmentMap D S) (segmentsClose D fun s => sl s.succ) =
      (D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ (couponFront (leftTurn θ D.T (sideVertex D)) _ ≫
          (D.Tᘁ : C) ◁ segmentsLines D fun s => sl s.succ) ≫ (strandsIso D S _).hom ≫
            (α_ _ _ _).inv) ≫ _
    rw [ih, e]
    refine (congrArg (_ ≫ ·) (head _)).trans ?_
    simp only [Category.assoc]
    have merge : ∀ {U U' U'' Z : C} (f : U ⟶ U') (f' : U' ⟶ U'')
        (r : D.T ⊗ (D.T ⊗ (S ⊗ ((D.Tᘁ : C) ⊗ U''))) ⟶ Z),
        D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ f ≫ D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ f' ≫ r =
          D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ (f ≫ f') ≫ r := fun f f' r => by simp
    exact merge _ _ _

/-- **The closed gaps in two steps.** -/
theorem gapsClose_eq (sl : Fin n → C) :
    gapsClose D sl = gapsLines D sl ≫ (D.Tᘁ : C) ◁
      (segmentsMap D (fun s => ((sl s)ᘁ : C)) ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C)) ≫ endRight D _) := by
  rw [gapsClose, segmentsClose_eq]
  exact (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
    (Category.assoc (couponFront (leftTurn θ D.T (sideVertex D)) _)
      ((D.Tᘁ : C) ◁ segmentsLines D sl) _).symm

end FieldTheoryResults.Orbifold

end
