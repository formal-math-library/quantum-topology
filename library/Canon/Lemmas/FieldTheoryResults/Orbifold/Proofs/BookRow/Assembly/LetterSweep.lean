/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.SweepRow
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.SignedRows

/-!
# A letter in the order of the sweep

The layered reordering of the row at rest to the order of the sweep carries the operator of a
letter with the left slit above to the programme of its window between the front and the back of
the sweep.

## Main definitions

* `FieldTheoryResults.Orbifold.sweepMap`: the reordering.
* `FieldTheoryResults.Orbifold.letterSweep`: the programme of a window between the other letters.

## Main results

* `FieldTheoryResults.Orbifold.letterOp_sweepMap`: the letter in the order of the sweep.
-/

open CategoryTheory MonoidalCategory Autonomous
open Braid.BraidGroup (adjSwap)
open RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.BookPicture (Strand startRow letterRow rowObj rowLabels spreadIso signedIso
  windowIso windowPair letterPictureBack)
open DefectTQFT.BookCells (saddleProgrammeBack flipProgrammeBack)
open TangleB.RibbonCat

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (X : C) {n : ℕ}

/-- The object of a letter with its block. -/
abbrev sweepObj (x : SweepLetter C) : C :=
  signedObj x.2

/-- The blocks of the sweep one after the other. -/
abbrev sweepBlocks (l : List (SweepLetter C)) : List (SweepLetter C) :=
  l.filter (fun x => sweepDepth x == 0) ++ (l.filter (fun x => sweepDepth x == 1) ++
    l.filter (fun x => sweepDepth x == 2))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] in
/-- The blocks are joined with the sweep. -/
theorem layerPath_sweepBlocks (l : List (SweepLetter C)) :
    LayerPath sweepDepth (sweepBlocks l) l := by
  simpa [BookPicture.segment] using BookPicture.layerPath_segments (d := sweepDepth) (pre := l)
    (post := []) false fun x _ => x.1.isLt

omit [BraidedCategory C] in
/-- The row at rest has the objects of the blocks of the sweep. -/
theorem signedObj_rowWord (sl : Fin n → C) :
    (rowWord X sl).map signedObj = (sweepBlocks (sweepWord X sl)).map sweepObj := by
  rw [map_rowWord_sweep, List.map_map]
  rfl

/-- **The row at rest brought to the order of the sweep.** -/
def sweepMap (sl : Fin n → C) :
    listObj signedObj (rowWord X sl) ⟶ listObj sweepObj (sweepWord X sl) :=
  (signedIso sweepObj (signedObj_rowWord X sl)).hom ≫
    layerMap sweepObj (layerPath_sweepBlocks (sweepWord X sl))

/-- The programme of the window of a letter with the left slit above, with the turned coupons. -/
def windowProgrammeOf (i : Fin (n - 1)) (sl : Fin n → C) (f : Fin 9 → (X ⊗ X ⟶ X ⊗ X))
    (R : List (SweepLetter C)) :
    listObj sweepObj (BookPicture.windowStart.map (windowLetter X (i, true) sl) ++ R) ⟶
      listObj sweepObj (BookPicture.windowEnd.map (windowLetter X (i, true) sl) ++ R) :=
  let o : Strand → C := fun s => sweepObj (windowLetter X (i, true) sl s)
  saddleProgrammeBack (A₀ := o (.old 0)) (A₁ := o (.old 1)) (A₂ := o (.old 2))
      (Aᵢ := o (.slot false)) (A₇ := o (.old 7)) (Aⱼ := o (.slot true)) (A₈ := o (.old 8))
      (A₉ := o (.old 9)) (NeutralBraiding.ofBraided C)
      (crossTurnBack θ X (f 0)) (saddleTurnBack θ X (f 1)) trivial trivial trivial trivial
      (listObj sweepObj R) ≫
    flipProgrammeBack (A₀ := o (.old 0)) (A₁ := o (.old 1)) (A₂ := o (.old 2))
      (Aᵢ := o (.slot false)) (A₇ := o (.old 7)) (Aⱼ := o (.slot true)) (A₈ := o (.old 8))
      (A₉ := o (.old 9)) (NeutralBraiding.ofBraided C)
      (rightTurn θ X (f 2)) (rightTurn θ X (f 3)) (leftTurn θ X (f 4)) (halfTurn θ X (f 5))
      (leftTurn θ X (f 6)) (f 7) (leftTurn θ X (f 8)) trivial trivial trivial trivial
      (listObj sweepObj R)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] in
/-- The sweep after a letter at its window. -/
theorem sweepWord_windowStart (i : Fin (n - 1)) (sl : Fin n → C) :
    sweepWord X (sl ∘ adjSwap n i) = ((0, (X, false)) :: windowFront X i sl) ++
      (BookPicture.windowStart.map (windowLetter X (i, true) sl) ++ windowBack X i sl) := by
  rw [sweepWord, gapsWord_windowStart]; rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] in
/-- The sweep before a letter at its window. -/
theorem sweepWord_windowEnd (i : Fin (n - 1)) (sl : Fin n → C) :
    sweepWord X sl = ((0, (X, false)) :: windowFront X i sl) ++
      (BookPicture.windowEnd.map (windowLetter X (i, true) sl) ++ windowBack X i sl) := by
  rw [sweepWord, gapsWord_windowEnd]; rfl

/-- **The programme of a window between the other letters of the sweep.** -/
def letterSweep (i : Fin (n - 1)) (sl : Fin n → C) (f : Fin 9 → (X ⊗ X ⟶ X ⊗ X)) :
    listObj sweepObj (sweepWord X (sl ∘ adjSwap n i)) ⟶ listObj sweepObj (sweepWord X sl) :=
  (castIso sweepObj (sweepWord_windowStart X i sl)).hom ≫
    listWhiskerLeft sweepObj ((0, (X, false)) :: windowFront X i sl)
      (windowProgrammeOf θ X i sl f (windowBack X i sl)) ≫
    (castIso sweepObj (sweepWord_windowEnd X i sl).symm).hom

omit [BraidedCategory C] in
/-- Between one row of letters the transports of its two lists of objects agree. -/
theorem signedIso_cast {M : Type*} (o : M → C) {u v : List (C × Bool)} (e : u = v)
    {l m : List M} (hu : u.map signedObj = l.map o) (hv : v.map signedObj = m.map o) (q : l = m) :
    (signedIso o hu).inv ≫ (castIso signedObj e).hom ≫ (signedIso o hv).hom =
      (castIso o q).hom := by
  subst e q
  simp

/-- **The operator of a letter is the programme of its window in the order of the sweep.** -/
theorem letterOp_sweepMap (i : Fin (n - 1)) (sl : Fin n → C) (f : Fin 9 → (X ⊗ X ⟶ X ⊗ X)) :
    letterOp θ X (i, true) sl f ≫ sweepMap X sl =
      sweepMap X (sl ∘ adjSwap n i) ≫ letterSweep θ X i sl f := by
  let a : Fin (n - 1) × Bool := (i, true)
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
      ((windowIso sweepObj sweepDepth pre post lab hE p).hom ⊗ₘ
          (windowIso sweepObj sweepDepth pre post lab hE q).hom) ≫ g' =
        blockPair signedObj hp hq hp' hq' g ≫
          ((windowIso sweepObj sweepDepth pre post lab hE p').hom ⊗ₘ
            (windowIso sweepObj sweepDepth pre post lab hE q').hom) := by
    intro p q p' q' x y x' y' hr hp hq hp' hq' g pp pq pp' pq' g' e
    rw [BookPicture.windowIso_windowPair sweepObj sweepDepth pre post lab hE,
      BookPicture.windowPair_eq_blockPair sweepObj sweepDepth pre post lab hE hr hp hq hp' hq'
        pp pq pp' pq', e]
  have unit : ∀ {A B A' B' : C} (g : A ⊗ B ⟶ A' ⊗ B'),
      (eqToHom (rfl : A = A) ⊗ₘ eqToHom (rfl : B = B)) ≫ g ≫
        (eqToHom (rfl : A' = A') ⊗ₘ eqToHom (rfl : B' = B')) = g := fun g => by simp
  have h : mapList _ (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) startRow ≫
      letterPictureBack (rowObj sweepObj sweepDepth pre post lab)
        (crossTurnBack θ X (f 0)) (saddleTurnBack θ X (f 1)) (rightTurn θ X (f 2))
        (rightTurn θ X (f 3)) (leftTurn θ X (f 4)) (halfTurn θ X (f 5)) (leftTurn θ X (f 6)) (f 7)
        (leftTurn θ X (f 8)) =
      letterPictureBackOf θ X a sl f ≫
        mapList _ (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) (letterRow 8) := by
    unfold letterPictureBack letterPictureBackOf DefectTQFT.BookPicture.letterPictureBack
    refine DefectTQFT.BookPicture.comp_square (Autonomous.pairAct_naturality (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) ?_ (BookPicture.pairAt 3 (letterRow 0))) ?_
    rotate_left
    refine DefectTQFT.BookPicture.comp_square (Autonomous.braidTo_naturality
      (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) _) ?_
    refine DefectTQFT.BookPicture.comp_square (Autonomous.pairAct_naturality (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) ?_ (BookPicture.pairAt 13 (letterRow 1))) ?_
    rotate_left
    refine DefectTQFT.BookPicture.comp_square (Autonomous.braidTo_naturality
      (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) _) ?_
    refine DefectTQFT.BookPicture.comp_square (Autonomous.pairAct_naturality (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) ?_ (BookPicture.pairAt 13 (letterRow 2))) ?_
    rotate_left
    refine DefectTQFT.BookPicture.comp_square (Autonomous.braidTo_naturality
      (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) _) ?_
    refine DefectTQFT.BookPicture.comp_square (Autonomous.pairAct_naturality (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) ?_ (BookPicture.pairAt 3 (letterRow 3))) ?_
    rotate_left
    refine DefectTQFT.BookPicture.comp_square (Autonomous.braidTo_naturality
      (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) _) ?_
    refine DefectTQFT.BookPicture.comp_square (Autonomous.pairAct_naturality (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) ?_ (BookPicture.pairAt 8 (letterRow 4))) ?_
    rotate_left
    refine DefectTQFT.BookPicture.comp_square (Autonomous.braidTo_naturality
      (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) _) ?_
    refine DefectTQFT.BookPicture.comp_square (Autonomous.pairAct_naturality (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) ?_ (BookPicture.pairAt 15 (letterRow 5))) ?_
    rotate_left
    refine DefectTQFT.BookPicture.comp_square (Autonomous.braidTo_naturality
      (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) _) ?_
    refine DefectTQFT.BookPicture.comp_square (Autonomous.pairAct_naturality (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) ?_ (BookPicture.pairAt 14 (letterRow 6))) ?_
    rotate_left
    refine DefectTQFT.BookPicture.comp_square (Autonomous.braidTo_naturality
      (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) _) ?_
    refine DefectTQFT.BookPicture.comp_square (Autonomous.pairAct_naturality (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) ?_ (BookPicture.pairAt 1 (letterRow 7))) ?_
    rotate_left
    refine DefectTQFT.BookPicture.comp_square (Autonomous.braidTo_naturality
      (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) _) ?_
    refine Autonomous.pairAct_naturality (fun s => (windowIso sweepObj sweepDepth pre post lab hE s).hom) ?_ (BookPicture.pairAt 2 (letterRow 8))
    · exact step (p := .new 7 false) (q := .new 4 true) (p' := .new 8 false) (q' := .new 8 true) (by simp)
        rfl rfl rfl rfl (leftTurn θ X (f 8)) rfl rfl rfl rfl (leftTurn θ X (f 8)) (unit (leftTurn θ X (f 8)))
    · exact step (p := .old 4) (q := .old 6) (p' := .new 0 false) (q' := .new 0 true) (by simp)
        rfl rfl rfl rfl (crossTurnBack θ X (f 0)) rfl rfl rfl rfl (crossTurnBack θ X (f 0)) (unit (crossTurnBack θ X (f 0)))
    · exact step (p := .old 3) (q := .old 5) (p' := .new 1 true) (q' := .new 1 false) (by simp)
        rfl rfl rfl rfl (saddleTurnBack θ X (f 1)) rfl rfl rfl rfl (saddleTurnBack θ X (f 1)) (unit (saddleTurnBack θ X (f 1)))
    · exact step (p := .old 1) (q := .new 1 true) (p' := .new 2 true) (q' := .new 2 false) (by simp)
        rfl rfl rfl rfl (rightTurn θ X (f 2)) rfl rfl rfl rfl (rightTurn θ X (f 2)) (unit (rightTurn θ X (f 2)))
    · exact step (p := .new 0 true) (q := .old 8) (p' := .new 3 false) (q' := .new 3 true) (by simp)
        rfl rfl rfl rfl (rightTurn θ X (f 3)) rfl rfl rfl rfl (rightTurn θ X (f 3)) (unit (rightTurn θ X (f 3)))
    · exact step (p := .new 0 false) (q := .new 1 false) (p' := .new 4 true) (q' := .new 4 false) (by simp)
        rfl rfl rfl rfl (leftTurn θ X (f 4)) rfl rfl rfl rfl (leftTurn θ X (f 4)) (unit (leftTurn θ X (f 4)))
    · exact step (p := .new 3 true) (q := .old 9) (p' := .new 5 false) (q' := .new 5 true) (by simp)
        rfl rfl rfl rfl (halfTurn θ X (f 5)) rfl rfl rfl rfl (halfTurn θ X (f 5)) (unit (halfTurn θ X (f 5)))
    · exact step (p := .new 4 false) (q := .new 5 false) (p' := .new 6 true) (q' := .new 6 false) (by simp)
        rfl rfl rfl rfl (leftTurn θ X (f 6)) rfl rfl rfl rfl (leftTurn θ X (f 6)) (unit (leftTurn θ X (f 6)))
    · exact step (p := .old 0) (q := .new 2 true) (p' := .new 7 true) (q' := .new 7 false) (by simp)
        rfl rfl rfl rfl (f 7) rfl rfl rfl rfl (f 7) (unit (f 7))
  have hS : flatMap' (rowLabels sweepDepth pre post lab) startRow =
      sweepBlocks (pre ++ (BookPicture.windowStart.map lab ++ post)) := by
    simp [flatMap', startRow, BookPicture.strands, rowLabels, BookPicture.segment,
      BookPicture.windowStart, lab, windowLetter, pre, sweepBlocks, sweepDepth]
  have hF : flatMap' (rowLabels sweepDepth pre post lab) (letterRow 8) =
      sweepBlocks (pre ++ (BookPicture.windowEnd.map lab ++ post)) := by
    simp [flatMap', letterRow, BookPicture.strands, rowLabels, BookPicture.segment,
      BookPicture.windowEnd, lab, windowLetter, pre, sweepBlocks, sweepDepth]
  have pS := (LayerPath.of_eq (d := sweepDepth) hS).trans (layerPath_sweepBlocks _)
  have pF := (LayerPath.of_eq (d := sweepDepth) hF).trans (layerPath_sweepBlocks _)
  have picture := BookPicture.letterPictureBack_layerMap sweepObj lab (fun x _ => x.1.isLt)
    (fun x _ => x.1.isLt) (fun s _ => sweepDepth_windowLetter X a sl s) pS pF
    (crossTurnBack θ X (f 0)) (saddleTurnBack θ X (f 1)) (rightTurn θ X (f 2))
    (rightTurn θ X (f 3)) (leftTurn θ X (f 4)) (halfTurn θ X (f 5)) (leftTurn θ X (f 6)) (f 7)
    (leftTurn θ X (f 8))
  show ((castIso signedObj (flatMap_letterFactors_end (X := X) a sl).symm).hom ≫
    factorMap signedObj (letterFactors X a sl) (letterPictureBackOf θ X a sl f) ≫
      (castIso signedObj (flatMap_letterFactors_start (X := X) a sl)).hom) ≫ _ = _
  refine (congrArg (fun t => ((castIso signedObj (flatMap_letterFactors_end (X := X) a sl).symm).hom
    ≫ t ≫ (castIso signedObj (flatMap_letterFactors_start (X := X) a sl)).hom) ≫ _)
    (BookPicture.factorMap_window sweepObj sweepDepth pre post lab hE h)).trans ?_
  have eF := hF.trans (congrArg sweepBlocks (sweepWord_windowEnd X i sl).symm)
  have eS := hS.trans (congrArg sweepBlocks (sweepWord_windowStart X i sl).symm)
  have cF := signedIso_cast sweepObj (flatMap_letterFactors_start (X := X) a sl)
    (BookPicture.map_flatMap' sweepObj hE (letterRow 8)) (signedObj_rowWord X sl) eF
  have cS := signedIso_cast sweepObj (flatMap_letterFactors_end (X := X) a sl)
    (BookPicture.map_flatMap' sweepObj hE startRow) (signedObj_rowWord X (sl ∘ adjSwap n i)) eS
  have kF : (castIso sweepObj eF).hom ≫
      layerMap sweepObj (layerPath_sweepBlocks (sweepWord X sl)) =
      layerMap sweepObj pF ≫ (castIso sweepObj (sweepWord_windowEnd X i sl).symm).hom := by
    rw [← layerMap_of_eq sweepObj (h := LayerPath.of_eq eF) eF,
      ← layerMap_of_eq sweepObj (h := LayerPath.of_eq (sweepWord_windowEnd X i sl).symm)
        (sweepWord_windowEnd X i sl).symm,
      layerMap_trans sweepObj _ _ (pF.trans (LayerPath.of_eq (sweepWord_windowEnd X i sl).symm)),
      layerMap_trans sweepObj _ _ (pF.trans (LayerPath.of_eq (sweepWord_windowEnd X i sl).symm))]
  have kS : layerMap sweepObj pS = (castIso sweepObj eS).hom ≫
      layerMap sweepObj (layerPath_sweepBlocks (sweepWord X (sl ∘ adjSwap n i))) ≫
        (castIso sweepObj (sweepWord_windowStart X i sl)).hom := by
    rw [← layerMap_of_eq sweepObj (h := LayerPath.of_eq eS) eS,
      ← layerMap_of_eq sweepObj (h := LayerPath.of_eq (sweepWord_windowStart X i sl))
        (sweepWord_windowStart X i sl),
      layerMap_trans sweepObj _ _
        ((layerPath_sweepBlocks _).trans (LayerPath.of_eq (sweepWord_windowStart X i sl))),
      layerMap_trans sweepObj _ _ pS]
  have chain : ∀ {U U' V V' M M' N N' S S' P P' : C} (c : U ≅ U') (w : U ≅ M) (w' : U' ⟶ M')
      (sp : N ≅ M) (pic : N ⟶ N') (sp₀ : N' ⟶ P) (c₀ : P ⟶ V) (v : V ⟶ V') (e : M ⟶ M')
      (L : M' ⟶ S) (pS : M ⟶ S') (k : S ⟶ S') (W : S' ⟶ P') (k' : P' ⟶ V') (pF : P ⟶ P'),
      w.inv ≫ c.hom ≫ w' = e → c₀ ≫ v = pF ≫ k' → pic ≫ sp₀ ≫ pF = sp.hom ≫ pS ≫ W →
      pS = e ≫ L ≫ k →
      c.inv ≫ w.hom ≫ sp.inv ≫ (pic ≫ sp₀) ≫ c₀ ≫ v = w' ≫ L ≫ k ≫ W ≫ k' := by
    intro U U' V V' M M' N N' S S' P P' c w w' sp pic sp₀ c₀ v e L pS k W k' pF h₁ h₂ h₃ h₄
    rw [h₂, Category.assoc, reassoc_of% h₃, Iso.inv_hom_id_assoc, h₄, ← h₁]
    simp
  simp only [sweepMap, letterSweep, Category.assoc]
  refine (congrArg (fun t => _ ≫ _ ≫ _ ≫ _ ≫ t) ((reassoc_of% cF)
    (layerMap sweepObj (layerPath_sweepBlocks (sweepWord X sl))))).trans ?_
  exact chain (castIso signedObj (flatMap_letterFactors_end (X := X) a sl))
    (signedIso sweepObj (BookPicture.map_flatMap' sweepObj hE startRow)) _
    (spreadIso sweepObj sweepDepth pre post lab startRow) _ _ _ _ _ _ _ _ _ _ _ cS kF picture kS

end FieldTheoryResults.Orbifold

end
