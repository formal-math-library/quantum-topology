/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.LetterSweep

/-!
# A letter with the left slit below in the order of the sweep

The parts of the sweep beside a window do not see the exchange of its two slots.  So the layered
reordering also carries the operator of a letter with the left slit below to the programme of its
window between the same front and back.

## Main definitions

* `FieldTheoryResults.Orbifold.windowProgrammeBarOf`: the programme of the window.
* `FieldTheoryResults.Orbifold.letterSweepBar`: it between the other letters.

## Main results

* `FieldTheoryResults.Orbifold.letterOpBelow_sweepMap`: the letter in the order of the sweep.
-/

open CategoryTheory MonoidalCategory Autonomous
open Braid.BraidGroup (adjSwap)
open RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.BookPicture (Strand startRow letterRow rowObj rowLabels spreadIso signedIso
  windowIso letterPicture)
open DefectTQFT.BookCells (saddleProgramme flipProgramme)
open TangleB.RibbonCat

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u}

/-- The sweep beside a window does not see its two slots. -/
theorem windowBeside_adjSwap (X : C) : ∀ {n : ℕ} (i : Fin (n - 1)) (sl : Fin n → C),
    windowFront X i (sl ∘ adjSwap n i) = windowFront X i sl ∧
      windowBack X i (sl ∘ adjSwap n i) = windowBack X i sl
  | 0, i, _ => i.elim0
  | 1, i, _ => i.elim0
  | n + 2, ⟨0, h⟩, sl => ⟨rfl, congrArg (gapsTail X) (funext fun s => congrArg sl
      (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))⟩
  | n + 2, ⟨i + 1, hi⟩, sl => by
    have e₀ : adjSwap (n + 2) ⟨i + 1, hi⟩ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have e : (fun s => (sl ∘ adjSwap (n + 2) ⟨i + 1, hi⟩) s.succ) =
        (fun s => sl s.succ) ∘ adjSwap (n + 1) ⟨i, by omega⟩ :=
      funext fun s => congrArg sl (adjSwap_succ_apply i (by omega) s)
    obtain ⟨h₁, h₂⟩ := windowBeside_adjSwap X (n := n + 1) ⟨i, by omega⟩ fun s => sl s.succ
    simp only [windowFront, windowBack, Function.comp_apply, e₀]
    rw [← h₁, ← h₂, ← e]
    exact ⟨rfl, rfl⟩

variable (X : C) {n : ℕ}

/-- The slots of a window named from the other side. -/
theorem windowLetter_below (i : Fin (n - 1)) (sl : Fin n → C) :
    windowLetter X (i, false) sl = windowLetter X (i, true) (sl ∘ adjSwap n i) := by
  funext s
  rcases s with _ | c | _ | _ <;> try rfl
  cases c <;> simp [windowLetter, slotSlit, adjSwap]

/-- The window of a letter with the left slit below stands in the sweep before it. -/
theorem gapsWord_windowStartBelow (i : Fin (n - 1)) (sl : Fin n → C) :
    gapsWord X sl = windowFront X i sl ++
      (BookPicture.windowStart.map (windowLetter X (i, false) sl) ++ windowBack X i sl) := by
  have h := gapsWord_windowStart X i (sl ∘ adjSwap n i)
  rw [(windowBeside_adjSwap X i sl).1, (windowBeside_adjSwap X i sl).2,
    ← windowLetter_below] at h
  rwa [Function.comp_assoc, show ⇑(adjSwap n i) ∘ ⇑(adjSwap n i) = id from
    funext fun s => Equiv.swap_apply_self _ _ _, Function.comp_id] at h

/-- It stands in the sweep after it. -/
theorem gapsWord_windowEndBelow (i : Fin (n - 1)) (sl : Fin n → C) :
    gapsWord X (sl ∘ adjSwap n i) = windowFront X i sl ++
      (BookPicture.windowEnd.map (windowLetter X (i, false) sl) ++ windowBack X i sl) := by
  have h := gapsWord_windowEnd X i (sl ∘ adjSwap n i)
  rwa [(windowBeside_adjSwap X i sl).1, (windowBeside_adjSwap X i sl).2,
    ← windowLetter_below] at h

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  (θ : 𝟭 C ≅ 𝟭 C)

/-- The programme of the window of a letter with the left slit below, with the turned coupons. -/
def windowProgrammeBarOf (i : Fin (n - 1)) (sl : Fin n → C) (f : Fin 9 → (X ⊗ X ⟶ X ⊗ X))
    (R : List (SweepLetter C)) :
    listObj sweepObj (BookPicture.windowEnd.map (windowLetter X (i, false) sl) ++ R) ⟶
      listObj sweepObj (BookPicture.windowStart.map (windowLetter X (i, false) sl) ++ R) :=
  let o : Strand → C := fun s => sweepObj (windowLetter X (i, false) sl s)
  flipProgramme (A₂ := o (.old 2)) (Aᵢ := o (.slot false)) (A₇ := o (.old 7))
      (Aⱼ := o (.slot true)) (NeutralBraiding.ofBraided C)
      (leftTurn θ X (f 2)) (leftTurn θ X (f 3)) (rightTurn θ X (f 4)) (halfTurn θ X (f 5))
      (rightTurn θ X (f 6)) (f 7) (rightTurn θ X (f 8)) trivial trivial trivial trivial
      (listObj sweepObj R) ≫
    saddleProgramme (A₀ := o (.old 0)) (A₁ := o (.old 1)) (A₂ := o (.old 2))
      (Aᵢ := o (.slot false)) (A₇ := o (.old 7)) (Aⱼ := o (.slot true)) (A₈ := o (.old 8))
      (A₉ := o (.old 9)) (NeutralBraiding.ofBraided C)
      (crossTurn θ X (f 0)) (saddleTurn θ X (f 1)) trivial trivial trivial trivial
      (listObj sweepObj R)

/-- **The programme of a window between the other letters of the sweep.** -/
def letterSweepBar (i : Fin (n - 1)) (sl : Fin n → C) (f : Fin 9 → (X ⊗ X ⟶ X ⊗ X)) :
    listObj sweepObj (sweepWord X (sl ∘ adjSwap n i)) ⟶ listObj sweepObj (sweepWord X sl) :=
  (castIso sweepObj (congrArg ((0, (X, false)) :: ·) (gapsWord_windowEndBelow X i sl))).hom ≫
    listWhiskerLeft sweepObj ((0, (X, false)) :: windowFront X i sl)
      (windowProgrammeBarOf X θ i sl f (windowBack X i sl)) ≫
    (castIso sweepObj
      (congrArg ((0, (X, false)) :: ·) (gapsWord_windowStartBelow X i sl)).symm).hom

/-- **The operator of a letter with the left slit below is the programme of its window in the order
of the sweep.** -/
theorem letterOpBelow_sweepMap (i : Fin (n - 1)) (sl : Fin n → C)
    (f : Fin 9 → (X ⊗ X ⟶ X ⊗ X)) :
    letterOp θ X (i, false) sl f ≫ sweepMap X sl =
      sweepMap X (sl ∘ adjSwap n i) ≫ letterSweepBar X θ i sl f := by
  let a : Fin (n - 1) × Bool := (i, false)
  let lab := windowLetter X a sl
  let pre : List (SweepLetter C) := (0, (X, false)) :: windowFront X i sl
  let post := windowBack X i sl
  have hE : ∀ s, (letterFactors X a sl s).map signedObj =
      (rowLabels sweepDepth pre post lab s).map sweepObj := by
    rintro (⟨b, r⟩ | c | j | ⟨m, c⟩)
    · show ((restStrands i b r).map (pageFactor X sl)).map signedObj = _
      rw [map_restStrands_segment X a sl b r, List.map_map]
      rfl
    all_goals rfl
  let w := fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom
  have step : ∀ {p q p' q' : Strand} {x y x' y' : C × Bool}
      (hr : ∀ s ∈ [p, q, p', q'], ∀ blk r, s ≠ .rest blk r) (hp : letterFactors X a sl p = [x])
      (hq : letterFactors X a sl q = [y]) (hp' : letterFactors X a sl p' = [x'])
      (hq' : letterFactors X a sl q' = [y'])
      (g : signedObj x ⊗ signedObj y ⟶ signedObj x' ⊗ signedObj y')
      (pp : signedObj x = rowObj sweepObj sweepDepth pre post lab p)
      (pq : signedObj y = rowObj sweepObj sweepDepth pre post lab q)
      (pp' : signedObj x' = rowObj sweepObj sweepDepth pre post lab p')
      (pq' : signedObj y' = rowObj sweepObj sweepDepth pre post lab q')
      (g' : rowObj sweepObj sweepDepth pre post lab p ⊗ rowObj sweepObj sweepDepth pre post lab q ⟶
        rowObj sweepObj sweepDepth pre post lab p' ⊗ rowObj sweepObj sweepDepth pre post lab q'),
      (eqToHom pp ⊗ₘ eqToHom pq) ≫ g' ≫ (eqToHom pp'.symm ⊗ₘ eqToHom pq'.symm) = g →
      (w p ⊗ₘ w q) ≫ g' = blockPair signedObj hp hq hp' hq' g ≫ (w p' ⊗ₘ w q') := by
    intro p q p' q' x y x' y' hr hp hq hp' hq' g pp pq pp' pq' g' e
    simp only [w]
    rw [BookPicture.windowIso_windowPair sweepObj sweepDepth pre post lab hE,
      BookPicture.windowPair_eq_blockPair sweepObj sweepDepth pre post lab hE hr hp hq hp' hq'
        pp pq pp' pq', e]
  have unit : ∀ {A B A' B' : C} (g : A ⊗ B ⟶ A' ⊗ B'),
      (eqToHom (rfl : A = A) ⊗ₘ eqToHom (rfl : B = B)) ≫ g ≫
        (eqToHom (rfl : A' = A') ⊗ₘ eqToHom (rfl : B' = B')) = g := fun g => by simp
  have h : mapList _ w (letterRow 8) ≫
      letterPicture (rowObj sweepObj sweepDepth pre post lab)
        (crossTurn θ X (f 0)) (saddleTurn θ X (f 1)) (leftTurn θ X (f 2))
        (leftTurn θ X (f 3)) (rightTurn θ X (f 4)) (halfTurn θ X (f 5)) (rightTurn θ X (f 6))
        (f 7) (rightTurn θ X (f 8)) =
      letterPictureOf θ X a sl f ≫ mapList _ w startRow := by
    unfold letterPictureOf DefectTQFT.BookPicture.letterPicture
    refine DefectTQFT.BookPicture.comp_square
      (Autonomous.pairAct_naturality w ?_ (BookPicture.pairAt 2 (letterRow 8))) ?_
    rotate_left
    refine DefectTQFT.BookPicture.comp_square (Autonomous.braidTo_naturality w _) ?_
    refine DefectTQFT.BookPicture.comp_square
      (Autonomous.pairAct_naturality w ?_ (BookPicture.pairAt 1 (letterRow 7))) ?_
    rotate_left
    refine DefectTQFT.BookPicture.comp_square (Autonomous.braidTo_naturality w _) ?_
    refine DefectTQFT.BookPicture.comp_square
      (Autonomous.pairAct_naturality w ?_ (BookPicture.pairAt 14 (letterRow 6))) ?_
    rotate_left
    refine DefectTQFT.BookPicture.comp_square (Autonomous.braidTo_naturality w _) ?_
    refine DefectTQFT.BookPicture.comp_square
      (Autonomous.pairAct_naturality w ?_ (BookPicture.pairAt 15 (letterRow 5))) ?_
    rotate_left
    refine DefectTQFT.BookPicture.comp_square (Autonomous.braidTo_naturality w _) ?_
    refine DefectTQFT.BookPicture.comp_square
      (Autonomous.pairAct_naturality w ?_ (BookPicture.pairAt 8 (letterRow 4))) ?_
    rotate_left
    refine DefectTQFT.BookPicture.comp_square (Autonomous.braidTo_naturality w _) ?_
    refine DefectTQFT.BookPicture.comp_square
      (Autonomous.pairAct_naturality w ?_ (BookPicture.pairAt 3 (letterRow 3))) ?_
    rotate_left
    refine DefectTQFT.BookPicture.comp_square (Autonomous.braidTo_naturality w _) ?_
    refine DefectTQFT.BookPicture.comp_square
      (Autonomous.pairAct_naturality w ?_ (BookPicture.pairAt 13 (letterRow 2))) ?_
    rotate_left
    refine DefectTQFT.BookPicture.comp_square (Autonomous.braidTo_naturality w _) ?_
    refine DefectTQFT.BookPicture.comp_square
      (Autonomous.pairAct_naturality w ?_ (BookPicture.pairAt 13 (letterRow 1))) ?_
    rotate_left
    refine DefectTQFT.BookPicture.comp_square (Autonomous.braidTo_naturality w _) ?_
    refine Autonomous.pairAct_naturality w ?_ (BookPicture.pairAt 3 (letterRow 0))
    · exact step (p := .new 0 false) (q := .new 0 true) (p' := .old 4) (q' := .old 6)
        (by simp)
        rfl rfl rfl rfl (crossTurn θ X (f 0)) rfl rfl rfl rfl (crossTurn θ X (f 0))
        (unit (crossTurn θ X (f 0)))
    · exact step (p := .new 8 false) (q := .new 8 true) (p' := .new 7 false) (q' := .new 4 true)
        (by simp)
        rfl rfl rfl rfl (rightTurn θ X (f 8)) rfl rfl rfl rfl (rightTurn θ X (f 8))
        (unit (rightTurn θ X (f 8)))
    · exact step (p := .new 7 true) (q := .new 7 false) (p' := .old 0) (q' := .new 2 true)
        (by simp)
        rfl rfl rfl rfl (f 7) rfl rfl rfl rfl (f 7)
        (unit (f 7))
    · exact step (p := .new 6 true) (q := .new 6 false) (p' := .new 4 false) (q' := .new 5 false)
        (by simp)
        rfl rfl rfl rfl (rightTurn θ X (f 6)) rfl rfl rfl rfl (rightTurn θ X (f 6))
        (unit (rightTurn θ X (f 6)))
    · exact step (p := .new 5 false) (q := .new 5 true) (p' := .new 3 true) (q' := .old 9)
        (by simp)
        rfl rfl rfl rfl (halfTurn θ X (f 5)) rfl rfl rfl rfl (halfTurn θ X (f 5))
        (unit (halfTurn θ X (f 5)))
    · exact step (p := .new 4 true) (q := .new 4 false) (p' := .new 0 false) (q' := .new 1 false)
        (by simp)
        rfl rfl rfl rfl (rightTurn θ X (f 4)) rfl rfl rfl rfl (rightTurn θ X (f 4))
        (unit (rightTurn θ X (f 4)))
    · exact step (p := .new 3 false) (q := .new 3 true) (p' := .new 0 true) (q' := .old 8)
        (by simp)
        rfl rfl rfl rfl (leftTurn θ X (f 3)) rfl rfl rfl rfl (leftTurn θ X (f 3))
        (unit (leftTurn θ X (f 3)))
    · exact step (p := .new 2 true) (q := .new 2 false) (p' := .old 1) (q' := .new 1 true)
        (by simp)
        rfl rfl rfl rfl (leftTurn θ X (f 2)) rfl rfl rfl rfl (leftTurn θ X (f 2))
        (unit (leftTurn θ X (f 2)))
    · exact step (p := .new 1 true) (q := .new 1 false) (p' := .old 3) (q' := .old 5)
        (by simp)
        rfl rfl rfl rfl (saddleTurn θ X (f 1)) rfl rfl rfl rfl (saddleTurn θ X (f 1))
        (unit (saddleTurn θ X (f 1)))
  have hS : flatMap' (rowLabels sweepDepth pre post lab) startRow =
      sweepBlocks (pre ++ (BookPicture.windowStart.map lab ++ post)) := by
    simp [flatMap', startRow, BookPicture.strands, rowLabels, BookPicture.segment,
      BookPicture.windowStart, lab, windowLetter, pre, sweepBlocks, sweepDepth]
  have hF : flatMap' (rowLabels sweepDepth pre post lab) (letterRow 8) =
      sweepBlocks (pre ++ (BookPicture.windowEnd.map lab ++ post)) := by
    simp [flatMap', letterRow, BookPicture.strands, rowLabels, BookPicture.segment,
      BookPicture.windowEnd, lab, windowLetter, pre, sweepBlocks, sweepDepth]
  have wS : sweepWord X sl = pre ++ (BookPicture.windowStart.map lab ++ post) :=
    congrArg ((0, (X, false)) :: ·) (gapsWord_windowStartBelow X i sl)
  have wF : sweepWord X (sl ∘ adjSwap n i) = pre ++ (BookPicture.windowEnd.map lab ++ post) :=
    congrArg ((0, (X, false)) :: ·) (gapsWord_windowEndBelow X i sl)
  have pS := (LayerPath.of_eq (d := sweepDepth) hS).trans (layerPath_sweepBlocks _)
  have pF := (LayerPath.of_eq (d := sweepDepth) hF).trans (layerPath_sweepBlocks _)
  have picture := BookPicture.letterPicture_layerMap sweepObj lab (fun x _ => x.1.isLt)
    (fun x _ => x.1.isLt) (fun s _ => sweepDepth_windowLetter X a sl s) pS pF
    (crossTurn θ X (f 0)) (saddleTurn θ X (f 1)) (leftTurn θ X (f 2)) (leftTurn θ X (f 3))
    (rightTurn θ X (f 4)) (halfTurn θ X (f 5)) (rightTurn θ X (f 6)) (f 7) (rightTurn θ X (f 8))
  show ((castIso signedObj (flatMap_letterFactors_end (X := X) a sl).symm).hom ≫
    factorMap signedObj (letterFactors X a sl) (letterPictureOf θ X a sl f) ≫
      (castIso signedObj (flatMap_letterFactors_start (X := X) a sl)).hom) ≫ _ = _
  refine (congrArg (fun t => ((castIso signedObj (flatMap_letterFactors_end (X := X) a sl).symm).hom
    ≫ t ≫ (castIso signedObj (flatMap_letterFactors_start (X := X) a sl)).hom) ≫ _)
    (BookPicture.factorMap_window sweepObj sweepDepth pre post lab hE h)).trans ?_
  have eS := hS.trans (congrArg sweepBlocks wS.symm)
  have eF := hF.trans (congrArg sweepBlocks wF.symm)
  have cS := signedIso_cast sweepObj (flatMap_letterFactors_start (X := X) a sl)
    (BookPicture.map_flatMap' sweepObj hE startRow) (signedObj_rowWord X sl) eS
  have cF := signedIso_cast sweepObj (flatMap_letterFactors_end (X := X) a sl)
    (BookPicture.map_flatMap' sweepObj hE (letterRow 8))
    (signedObj_rowWord X (sl ∘ adjSwap n i)) eF
  have kS : (castIso sweepObj eS).hom ≫
      layerMap sweepObj (layerPath_sweepBlocks (sweepWord X sl)) =
      layerMap sweepObj pS ≫ (castIso sweepObj wS.symm).hom := by
    rw [← layerMap_of_eq sweepObj (h := LayerPath.of_eq eS) eS,
      ← layerMap_of_eq sweepObj (h := LayerPath.of_eq wS.symm) wS.symm,
      layerMap_trans sweepObj _ _ (pS.trans (LayerPath.of_eq wS.symm)),
      layerMap_trans sweepObj _ _ (pS.trans (LayerPath.of_eq wS.symm))]
  have kF : layerMap sweepObj pF = (castIso sweepObj eF).hom ≫
      layerMap sweepObj (layerPath_sweepBlocks (sweepWord X (sl ∘ adjSwap n i))) ≫
        (castIso sweepObj wF).hom := by
    rw [← layerMap_of_eq sweepObj (h := LayerPath.of_eq eF) eF,
      ← layerMap_of_eq sweepObj (h := LayerPath.of_eq wF) wF,
      layerMap_trans sweepObj _ _ ((layerPath_sweepBlocks _).trans (LayerPath.of_eq wF)),
      layerMap_trans sweepObj _ _ pF]
  have chain : ∀ {U U' V V' M M' N N' S S' P P' : C} (c : U ≅ U') (w : U ≅ M) (w' : U' ⟶ M')
      (sp : N ≅ M) (pic : N ⟶ N') (sp₀ : N' ⟶ P) (c₀ : P ⟶ V) (v : V ⟶ V') (e : M ⟶ M')
      (L : M' ⟶ S) (pF : M ⟶ S') (k : S ⟶ S') (W : S' ⟶ P') (k' : P' ⟶ V') (pS : P ⟶ P'),
      w.inv ≫ c.hom ≫ w' = e → c₀ ≫ v = pS ≫ k' → pic ≫ sp₀ ≫ pS = sp.hom ≫ pF ≫ W →
      pF = e ≫ L ≫ k →
      c.inv ≫ w.hom ≫ sp.inv ≫ (pic ≫ sp₀) ≫ c₀ ≫ v = w' ≫ L ≫ k ≫ W ≫ k' := by
    intro U U' V V' M M' N N' S S' P P' c w w' sp pic sp₀ c₀ v e L pF k W k' pS h₁ h₂ h₃ h₄
    rw [h₂, Category.assoc, reassoc_of% h₃, Iso.inv_hom_id_assoc, h₄, ← h₁]
    simp
  simp only [sweepMap, letterSweepBar, Category.assoc]
  refine (congrArg (fun t => _ ≫ _ ≫ _ ≫ _ ≫ t) ((reassoc_of% cS)
    (layerMap sweepObj (layerPath_sweepBlocks (sweepWord X sl))))).trans ?_
  exact chain (castIso signedObj (flatMap_letterFactors_end (X := X) a sl))
    (signedIso sweepObj (BookPicture.map_flatMap' sweepObj hE (letterRow 8))) _
    (spreadIso sweepObj sweepDepth pre post lab (letterRow 8)) _ _ _ _ _ _ _ _ _ _ _
    cF kS picture kF

end FieldTheoryResults.Orbifold

end
