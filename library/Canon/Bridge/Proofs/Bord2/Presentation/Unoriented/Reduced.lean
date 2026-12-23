/-
All relations of the unoriented presentation from those of the reduced set.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Unoriented.FlipRevCongr
import Canon.Bridge.Proofs.Bord2.Presentation.Unoriented.SaddleInjective
import Canon.Bridge.Proofs.Bord2.Presentation.Unoriented.TwistedCusps
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Completion.Completions
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Completion.PreCoherence
import Canon.Other.Proofs.Lemmas.TQFT.Extended.UnorientedCells

/-!
# The unoriented generators with one cusp flip

An interpretation of the unoriented computad is reduced when the Morse cells cancel, the cusps
and the symmetry cells are inverse, the latter square to the syllepsis and fix the cap, the two
permuted swallowtails are trivial and the reversed cusp flip holds. Then all relations of
`Canon.Bord2.Unoriented.presentation` hold: the elbows with the cusps moved by the twists extend
to coherent oriented cell data, whose saddle is the given one by the reversed flip, and the same
flip shows that turning fixes it.

## Main definitions

* `Canon.Bord2.Unoriented.IsReduced`: the equations on the values of the generators.

## Main results

* `Canon.Bord2.Unoriented.IsReduced.relation_eval`: all relations hold.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free
open Twisted

universe w v t

variable {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {J : computad.Interpretation M}

/-- The equations on the values of the generators from which all relations follow. -/
structure IsReduced (J : computad.Interpretation M) : Prop where
  /-- A cup and a saddle cancel on the coevaluation. -/
  cupSaddle : (cellsOf J).cupSaddle = 𝟙 _
  /-- A cup and a saddle cancel on the evaluation. -/
  cupSaddleEv : (cellsOf J).cupSaddleEv = 𝟙 _
  /-- A saddle and a cap cancel on the coevaluation. -/
  saddleCap : (cellsOf J).saddleCap = 𝟙 _
  /-- A saddle and a cap cancel on the evaluation. -/
  saddleCapEv : (cellsOf J).saddleCapEv = 𝟙 _
  /-- A zigzag cancelled, then created. -/
  cusp_hom_inv : (cellsOf J).cuspFst.hom ≫ (cellsOf J).cuspFst.inv = 𝟙 _
  /-- A zigzag created, then cancelled. -/
  cusp_inv_hom : (cellsOf J).cuspFst.inv ≫ (cellsOf J).cuspFst.hom = 𝟙 _
  /-- The symmetry cells of the evaluation are inverse. -/
  evTwist_untwist : J.hom₂ Cell.evTwist ≫ J.hom₂ Cell.evUntwist = 𝟙 _
  /-- The symmetry cells of the evaluation are inverse. -/
  evUntwist_twist : J.hom₂ Cell.evUntwist ≫ J.hom₂ Cell.evTwist = 𝟙 _
  /-- The symmetry cells of the coevaluation are inverse. -/
  coevTwist_untwist : J.hom₂ Cell.coevTwist ≫ J.hom₂ Cell.coevUntwist = 𝟙 _
  /-- The symmetry cells of the coevaluation are inverse. -/
  coevUntwist_twist : J.hom₂ Cell.coevUntwist ≫ J.hom₂ Cell.coevTwist = 𝟙 _
  /-- Two symmetry cells of the evaluation make the syllepsis. -/
  evTwistTwice : J.hom₂ Cell.evTwist ≫ braiding (J.obj ()) (J.obj ()) ◁ J.hom₂ Cell.evTwist =
    (evBraidTwice (J.hom Elbow.ev)).hom
  /-- Two symmetry cells of the coevaluation make the syllepsis. -/
  coevTwistTwice :
    J.hom₂ Cell.coevTwist ≫ J.hom₂ Cell.coevTwist ▷ braiding (J.obj ()) (J.obj ()) =
      (coevBraidTwice (J.hom Elbow.coev)).hom
  /-- The cap does not see which elbow was twisted. -/
  symmetryCap : J.hom Elbow.coev ◁ J.hom₂ Cell.evUntwist ≫ J.hom₂ Cell.cap =
    (α_ (J.hom Elbow.coev) (braiding (J.obj ()) (J.obj ())) (J.hom Elbow.ev)).inv ≫
      J.hom₂ Cell.coevUntwist ▷ J.hom Elbow.ev ≫ J.hom₂ Cell.cap
  /-- The permuted swallowtail on the coevaluation. -/
  swallowtailRev : (cellsOf J).swallowtailRev = 𝟙 _
  /-- The permuted swallowtail on the evaluation. -/
  swallowtailEvRev : (cellsOf J).swallowtailEvRev = 𝟙 _
  /-- The cusp flip from the fold on the right to the fold on the left. -/
  flipRev : (cellsOf J).flipCuspSaddleRev = (cellsOf J).flipSaddleCuspRev

namespace IsReduced

variable (h : IsReduced J)

/-- The twist of the evaluation as an isomorphism. -/
abbrev evTurn : J.hom Elbow.ev ≅ braiding (J.obj ()) (J.obj ()) ≫ J.hom Elbow.ev :=
  ⟨J.hom₂ Cell.evTwist, J.hom₂ Cell.evUntwist, h.evTwist_untwist, h.evUntwist_twist⟩

/-- The twist of the coevaluation as an isomorphism. -/
abbrev coevTurn : J.hom Elbow.coev ≅ J.hom Elbow.coev ≫ braiding (J.obj ()) (J.obj ()) :=
  ⟨J.hom₂ Cell.coevTwist, J.hom₂ Cell.coevUntwist, h.coevTwist_untwist, h.coevUntwist_twist⟩

/-- The cusps as an isomorphism. -/
abbrev cuspIso : zigzagFst (J.hom Elbow.ev) (J.hom Elbow.coev) ≅ 𝟙 (J.obj ()) :=
  ⟨(cellsOf J).cuspFst.hom, (cellsOf J).cuspFst.inv, h.cusp_hom_inv, h.cusp_inv_hom⟩

/-- The twist of the evaluation squares to the syllepsis. -/
theorem evTurn_twice : h.evTurn ≪≫ whiskerLeftIso (braiding (J.obj ()) (J.obj ())) h.evTurn =
    evBraidTwice (J.hom Elbow.ev) :=
  Iso.ext h.evTwistTwice

/-- The twist of the coevaluation squares to the syllepsis. -/
theorem coevTurn_twice : h.coevTurn ≪≫ whiskerRightIso h.coevTurn (braiding (J.obj ()) (J.obj ())) =
    coevBraidTwice (J.hom Elbow.coev) :=
  Iso.ext h.coevTwistTwice

/-- The reflected cusps are the cusp moved along the twists and the flip of the zigzag. -/
theorem reflectedOf_eq :
    (reflectedOf J).hom = (reflectedCusp h.evTurn h.coevTurn h.cuspIso).hom ∧
      (reflectedOf J).inv = (reflectedCusp h.evTurn h.coevTurn h.cuspIso).inv := by
  constructor
  · exact (congrArg₂ (fun X Y => X ≫ Y ≫ (zigzagFlip (J.hom Elbow.ev) (J.hom Elbow.coev)).hom ≫
        J.hom₂ Cell.cuspDeath)
      (zigzagSndCongr_refl_hom (Iso.refl (J.hom Elbow.ev)) h.coevTurn).1
      (zigzagSndCongr_refl_hom h.evTurn
        (Iso.refl (J.hom Elbow.coev ≫ braiding (J.obj ()) (J.obj ())))).2).symm
  · have e₁ := (zigzagSndCongr_refl_hom (Iso.refl (J.hom Elbow.ev)) h.coevTurn.symm).1
    have e₂ := (zigzagSndCongr_refl_hom h.evTurn.symm
      (Iso.refl (J.hom Elbow.coev ≫ braiding (J.obj ()) (J.obj ())))).2
    rw [show zigzagSndCongr (Iso.refl (J.hom Elbow.ev)) h.coevTurn.symm =
      (zigzagSndCongr (Iso.refl (J.hom Elbow.ev)) h.coevTurn).symm from
      zigzagSndCongr_symm (Iso.refl _) _] at e₁
    rw [show zigzagSndCongr h.evTurn.symm
        (Iso.refl (J.hom Elbow.coev ≫ braiding (J.obj ()) (J.obj ()))) =
      (zigzagSndCongr h.evTurn _).symm from zigzagSndCongr_symm _ (Iso.refl _)] at e₂
    simp only [reflectedCusp, minusCusp, Iso.trans_inv, Category.assoc]
    exact (congrArg₂ (fun X Y => J.hom₂ Cell.cuspBirth ≫
        (zigzagFlip (J.hom Elbow.ev) (J.hom Elbow.coev)).inv ≫ Y ≫ X) e₁ e₂).symm

include h in
/-- The reflected cusps are inverse. -/
theorem reflected_inv_hom : (cellsOf J).cuspSnd.inv ≫ (cellsOf J).cuspSnd.hom = 𝟙 _ :=
  (congrArg₂ (· ≫ ·) h.reflectedOf_eq.2 h.reflectedOf_eq.1).trans (Iso.inv_hom_id _)

include h in
/-- The reflected cusps are inverse. -/
theorem reflected_hom_inv : (cellsOf J).cuspSnd.hom ≫ (cellsOf J).cuspSnd.inv = 𝟙 _ :=
  (congrArg₂ (· ≫ ·) h.reflectedOf_eq.1 h.reflectedOf_eq.2).trans (Iso.hom_inv_id _)

include h in
/-- The swallowtail on the coevaluation. -/
theorem swallowtail : (cellsOf J).swallowtail = 𝟙 _ := by
  have e := (cellsOf J).swallowtailRev_comp_swallowtail h.cusp_hom_inv h.reflected_inv_hom
  rwa [h.swallowtailRev, Category.id_comp] at e

include h in
/-- The swallowtail on the evaluation. -/
theorem swallowtailEv : (cellsOf J).swallowtailEv = 𝟙 _ := by
  have e := (cellsOf J).swallowtailEvRev_comp_swallowtailEv h.cusp_hom_inv h.reflected_inv_hom
  rwa [h.swallowtailEvRev, Category.id_comp] at e

/-- Oriented cell data on the elbows of the point, with a given saddle and cup. -/
abbrev cellData (θ : J.hom Elbow.ev ≫ J.hom Elbow.coev ⟶ 𝟙 _)
    (cup : 𝟙 unit ⟶ J.hom Elbow.coev ≫ J.hom Elbow.ev) : Oriented.CellData M where
  plus := J.obj ()
  minus := J.obj ()
  ev := J.hom Elbow.ev
  coev := J.hom Elbow.coev
  saddle := ⟨θ, J.hom₂ Cell.saddle'⟩
  cup := cup
  cap := J.hom₂ Cell.cap
  cuspPlus := ⟨(plusCusp h.coevTurn h.cuspIso).hom, (plusCusp h.coevTurn h.cuspIso).inv⟩
  cuspMinus := ⟨(minusCusp h.evTurn h.cuspIso).hom, (minusCusp h.evTurn h.cuspIso).inv⟩

/-- With the saddle from an adjunction and the flip at the positive point, these are coherent. -/
theorem isCoherent_cellData (adj : J.hom Elbow.coev ⊣ J.hom Elbow.ev)
    (hflip : (h.cellData adj.counit adj.unit).elbowCells.flipCuspSaddle =
      (h.cellData adj.counit adj.unit).elbowCells.flipSaddleCusp) :
    (h.cellData adj.counit adj.unit).IsCoherent := by
  refine Oriented.CellData.IsPrecoherent.isCoherent Oriented.Pre.cuspCoherence ?_
  let D := h.cellData adj.counit adj.unit
  have sw : D.elbowCells.swallowtail = 𝟙 _ := by
    exact swallowtail_turn h.coevTurn h.cuspIso (minusCusp h.evTurn h.cuspIso).hom
      h.reflectedOf_eq.1 h.swallowtail
  exact {
    cupSaddle := by
      calc _ = (λ_ _).inv ≫ leftZigzag adj.unit adj.counit ≫ (ρ_ _).hom := by
            dsimp [leftZigzag]; bicategory
        _ = _ := by rw [adj.left_triangle]; simp
    cupSaddleEv := by
      calc _ = (ρ_ _).inv ≫ rightZigzag adj.unit adj.counit ≫ (λ_ _).hom := by
            dsimp [rightZigzag]; bicategory
        _ = _ := by rw [adj.right_triangle]; simp
    saddleCap := h.saddleCap
    saddleCapEv := h.saddleCapEv
    swallowtail := sw
    swallowtailRev := by
      have e := D.elbowCells.swallowtailRev_comp_swallowtail
        (plusCusp h.coevTurn h.cuspIso).hom_inv_id (minusCusp h.evTurn h.cuspIso).inv_hom_id
      rwa [sw, Category.comp_id] at e
    cuspFlipPlus := hflip
    cuspPlus_hom_inv := (plusCusp h.coevTurn h.cuspIso).hom_inv_id
    cuspPlus_inv_hom := (plusCusp h.coevTurn h.cuspIso).inv_hom_id
    cuspMinus_hom_inv := (minusCusp h.evTurn h.cuspIso).hom_inv_id
    cuspMinus_inv_hom := (minusCusp h.evTurn h.cuspIso).inv_hom_id }

/-- The turned cosaddle moved back is the cosaddle. -/
theorem cosaddle_turn (θ : J.hom Elbow.ev ≫ J.hom Elbow.coev ⟶ 𝟙 _) :
    (saddleTurn ⟨θ, J.hom₂ Cell.saddle'⟩).inv ≫
      h.evTurn.inv ▷ (J.hom Elbow.coev ≫ braiding (J.obj ()) (J.obj ())) ≫
        J.hom Elbow.ev ◁ h.coevTurn.inv = J.hom₂ Cell.saddle' :=
  cosaddle_invariant h.evTurn_twice θ _ (J.hom₂ Cell.cap) h.saddleCapEv h.saddleCap
    h.symmetryCap

/-- The negative cusps moved to the turned elbows and back are the cusps. -/
theorem cusp_turned (θ : J.hom Elbow.ev ≫ J.hom Elbow.coev ⟶ 𝟙 _)
    (cup : 𝟙 unit ⟶ J.hom Elbow.coev ≫ J.hom Elbow.ev) :
    (cellsOf J).cuspFst.inv = (h.cellData θ cup).turnedCells.cuspFst.inv ≫
      (zigzagFstCongr h.evTurn.symm (Iso.refl (J.hom Elbow.coev))).hom := by
  have e := congrArg Iso.inv (turnedFlip_minusCusp h.evTurn h.cuspIso h.evTurn_twice)
  rw [show zigzagFstCongr h.evTurn.symm (Iso.refl (J.hom Elbow.coev)) =
    (zigzagFstCongr h.evTurn (Iso.refl (J.hom Elbow.coev))).symm from
    zigzagFstCongr_symm _ (Iso.refl _)]
  calc _ = ((zigzagFstCongr h.evTurn (Iso.refl (J.hom Elbow.coev))).symm ≪≫ h.cuspIso).inv ≫
        (zigzagFstCongr h.evTurn (Iso.refl (J.hom Elbow.coev))).symm.hom := by
        simp only [Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
    _ = _ := by
        rw [← e]
        simp only [CellPair.inv, Iso.trans_inv, Iso.refl_hom, Category.id_comp, Category.assoc]

include h in
/-- The saddle of coherent cell data on the elbows is the saddle. -/
theorem counit_eq_saddle (adj : J.hom Elbow.coev ⊣ J.hom Elbow.ev)
    (hD : (h.cellData adj.counit adj.unit).IsCoherent) : adj.counit = J.hom₂ Cell.saddle := by
  refine (cellsOf J).eq_saddle'_of_flipCuspSaddleRev_eq h.cupSaddle h.cupSaddleEv
    h.cusp_hom_inv h.cusp_inv_hom ⟨reflectedCusp h.evTurn h.coevTurn h.cuspIso⟩ adj.counit ?_
  refine Eq.trans ?_ h.flipRev.symm
  refine ElbowCells.flipRev_of_congr (h.cellData adj.counit adj.unit).turnedCells
    ((cellsOf J).withSaddle' adj.counit) h.evTurn.symm h.coevTurn.symm (Iso.refl _) (Iso.refl _)
    (h.cosaddle_turn adj.counit).symm ?_ (h.cusp_turned adj.counit adj.unit) ?_
    hD.cuspFlipMinusRev
  · simp
  · rw [show zigzagSndCongr (Iso.refl (J.hom Elbow.ev)) h.coevTurn.symm =
      (zigzagSndCongr (Iso.refl (J.hom Elbow.ev)) h.coevTurn).symm from
      zigzagSndCongr_symm (Iso.refl _) _]
    exact h.reflectedOf_eq.1

/-- The cusps moved to the turned elbows and back are the reflected cusps. -/
theorem reflected_turned (θ : J.hom Elbow.ev ≫ J.hom Elbow.coev ⟶ 𝟙 _)
    (cup : 𝟙 unit ⟶ J.hom Elbow.coev ≫ J.hom Elbow.ev) :
    (cellsOf J).cuspFst'.hom = (zigzagSndCongr h.evTurn.symm (Iso.refl (J.hom Elbow.coev))).inv ≫
        (h.cellData θ cup).elbowCells.cuspFst'.hom ∧
      (cellsOf J).cuspFst'.inv = (h.cellData θ cup).elbowCells.cuspFst'.inv ≫
        (zigzagSndCongr h.evTurn.symm (Iso.refl (J.hom Elbow.coev))).hom := by
  have e := reflectedCusp_eq h.evTurn h.coevTurn h.cuspIso h.coevTurn_twice
  rw [show zigzagSndCongr h.evTurn.symm (Iso.refl (J.hom Elbow.coev)) =
    (zigzagSndCongr h.evTurn (Iso.refl (J.hom Elbow.coev))).symm from
    zigzagSndCongr_symm _ (Iso.refl _)]
  refine ⟨(h.reflectedOf_eq.1.trans (congrArg Iso.hom e)).trans ?_,
    (h.reflectedOf_eq.2.trans (congrArg Iso.inv e)).trans ?_⟩
  · simp only [CellPair.hom, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Iso.refl_inv,
      Category.comp_id, Category.assoc]
  · simp only [CellPair.inv, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Iso.refl_hom,
      Category.id_comp, Category.assoc]

include h in
/-- The flip from the fold on the left, and turning fixes the saddle. -/
theorem flip_and_saddle_turn :
    (cellsOf J).flipCuspSaddle = (cellsOf J).flipSaddleCusp ∧
      (h.evTurn.hom ▷ J.hom Elbow.coev ≫
          (braiding (J.obj ()) (J.obj ()) ≫ J.hom Elbow.ev) ◁ h.coevTurn.hom) ≫
        (saddleTurn ⟨J.hom₂ Cell.saddle, J.hom₂ Cell.saddle'⟩).hom = J.hom₂ Cell.saddle := by
  let e := J.hom Elbow.ev
  let c := J.hom Elbow.coev
  let adjR : e ⊣ c :=
    { unit := J.hom₂ Cell.saddle'
      counit := J.hom₂ Cell.cap
      left_triangle := by
        calc _ = (λ_ e).hom ≫ (cellsOf J).saddleCapEv ≫ (ρ_ e).inv := by
              dsimp [leftZigzag, e, c]; bicategory
          _ = _ := by rw [h.saddleCapEv, Category.id_comp]
      right_triangle := by
        calc _ = (ρ_ c).hom ≫ (cellsOf J).saddleCap ≫ (λ_ c).inv := by
              dsimp [rightZigzag, e, c]; bicategory
          _ = _ := by rw [h.saddleCap, Category.id_comp] }
  let adjL : c ⊣ e :=
    { unit := J.hom₂ Cell.cup
      counit := J.hom₂ Cell.saddle
      left_triangle := by
        calc _ = (λ_ c).hom ≫ (cellsOf J).cupSaddle ≫ (ρ_ c).inv := by
              dsimp [leftZigzag, e, c]; bicategory
          _ = _ := by rw [h.cupSaddle, Category.id_comp]
      right_triangle := by
        calc _ = (ρ_ e).hom ≫ (cellsOf J).cupSaddleEv ≫ (λ_ e).inv := by
              dsimp [rightZigzag, e, c]; bicategory
          _ = _ := by rw [h.cupSaddleEv, Category.id_comp] }
  obtain ⟨adj, hflip⟩ := Oriented.exists_cuspFlip (plusCusp h.coevTurn h.cuspIso) adjR adjL
  have hD := h.isCoherent_cellData adj (hflip _)
  have hs := h.counit_eq_saddle adj hD
  have hsymm : zigzagFstCongr (Iso.refl e) h.coevTurn.symm =
      (zigzagFstCongr (Iso.refl e) h.coevTurn).symm := zigzagFstCongr_symm (Iso.refl _) _
  have hP : (cellsOf J).cuspFst.hom = (zigzagFstCongr (Iso.refl e) h.coevTurn.symm).inv ≫
      (plusCusp h.coevTurn h.cuspIso).hom := by
    rw [hsymm]
    exact (Iso.hom_inv_id_assoc (zigzagFstCongr (Iso.refl e) h.coevTurn) h.cuspIso.hom).symm
  have hP' : (cellsOf J).cuspFst.inv = (plusCusp h.coevTurn h.cuspIso).inv ≫
      (zigzagFstCongr (Iso.refl e) h.coevTurn.symm).hom := by
    rw [hsymm]
    simp only [plusCusp, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Category.assoc]
    exact ((congrArg _ (Iso.hom_inv_id (zigzagFstCongr (Iso.refl e) h.coevTurn))).trans
      (Category.comp_id h.cuspIso.inv)).symm
  constructor
  · refine ElbowCells.flip_of_congr (h.cellData adj.counit adj.unit).elbowCells (cellsOf J)
      (Iso.refl _) (Iso.refl _) h.evTurn.symm h.coevTurn.symm ?_
      (h.cosaddle_turn adj.counit).symm hP (h.reflected_turned adj.counit adj.unit).2
      hD.cuspFlipPlus
    simp [hs]
  · refine (cellsOf J).eq_saddle'_of_flipCuspSaddleRev_eq h.cupSaddle h.cupSaddleEv
      h.cusp_hom_inv h.cusp_inv_hom ⟨reflectedCusp h.evTurn h.coevTurn h.cuspIso⟩ _ ?_
    refine Eq.trans ?_ h.flipRev.symm
    refine ElbowCells.flipRev_of_congr (h.cellData adj.counit adj.unit).elbowCells
      ((cellsOf J).withSaddle' _) (Iso.refl _) (Iso.refl _) h.evTurn.symm h.coevTurn.symm ?_ ?_
      hP' (h.reflected_turned adj.counit adj.unit).1 hD.cuspFlipPlusRev
    · simp
    · rw [← hs]
      rfl

include h in
/-- The cup does not see which elbow was twisted. -/
theorem symmetryCup : J.hom₂ Cell.cup ≫ J.hom Elbow.coev ◁ J.hom₂ Cell.evTwist =
    J.hom₂ Cell.cup ≫ J.hom₂ Cell.coevTwist ▷ J.hom Elbow.ev ≫
      (α_ (J.hom Elbow.coev) (braiding (J.obj ()) (J.obj ())) (J.hom Elbow.ev)).hom :=
  symmetryCup_of_invariant h.coevTurn_twice _ _ _ h.cupSaddle h.cupSaddleEv
    h.flip_and_saddle_turn.2

include h in
/-- All cusp flips hold. -/
theorem cuspFlip {x y : M} {k l : x ⟶ y} {η θ : k ⟶ l} (hf : (cellsOf J).CuspFlip η θ) :
    η = θ :=
  (cellsOf J).cuspFlip_eq_of_folds
    (fun hm => by
      cases hm
      · exact h.cupSaddle
      · exact h.cupSaddleEv
      · exact h.saddleCap
      · exact h.saddleCapEv
      · exact h.cupSaddle
      · exact h.cupSaddleEv
      · exact h.saddleCap
      · exact h.saddleCapEv)
    h.cusp_hom_inv h.reflected_inv_hom h.reflected_hom_inv h.cusp_inv_hom
    h.flip_and_saddle_turn.1 h.flipRev h.flip_and_saddle_turn.1 h.flipRev hf

set_option maxHeartbeats 4000000 in
-- The values of the relations are long pastings that have to be unfolded.
include h in
/-- In a reduced interpretation every relation holds. -/
theorem relation_eval {x y : Gen} {f g : x ⟶ y} {η θ : f ⟶ g} (hr : Relation η θ) :
    evalCell (freeModel J) η = evalCell (freeModel J) θ := by
  cases hr with
  | morse hm =>
    cases hm
    · exact h.cupSaddle
    · exact h.cupSaddleEv
    · exact h.saddleCap
    · exact h.saddleCapEv
    · exact h.cupSaddle
    · exact h.cupSaddleEv
    · exact h.saddleCap
    · exact h.saddleCapEv
  | cuspInversion => exact h.cusp_hom_inv
  | cuspInversion' => exact h.cusp_inv_hom
  | swallowtail => exact (eval_swallowtail J).trans h.swallowtail
  | swallowtailEv => exact (eval_swallowtailEv J).trans h.swallowtailEv
  | cuspFlip hf =>
    cases hf
    · exact (eval_flipCuspSaddle J).trans
        ((h.cuspFlip .flip).trans (eval_flipSaddleCusp J).symm)
    · exact (eval_flipCuspSaddleRev J).trans
        ((h.cuspFlip .flipRev).trans (eval_flipSaddleCuspRev J).symm)
    · exact (eval_flipCuspSaddle J).trans
        ((h.cuspFlip .flip).trans (eval_flipSaddleCusp J).symm)
    · exact (eval_flipCuspSaddleRev J).trans
        ((h.cuspFlip .flipRev).trans (eval_flipSaddleCuspRev J).symm)
    · exact (eval_flipCoevCuspSaddle J).trans
        ((h.cuspFlip .flipCoev).trans (eval_flipCoevSaddleCusp J).symm)
    · exact (eval_flipCoevCuspSaddleRev J).trans
        ((h.cuspFlip .flipCoevRev).trans (eval_flipCoevSaddleCuspRev J).symm)
    · exact (eval_flipCoevCuspSaddle J).trans
        ((h.cuspFlip .flipCoev).trans (eval_flipCoevSaddleCusp J).symm)
    · exact (eval_flipCoevCuspSaddleRev J).trans
        ((h.cuspFlip .flipCoevRev).trans (eval_flipCoevSaddleCuspRev J).symm)
  | evTwistUntwist => exact h.evTwist_untwist
  | evUntwistTwist => exact h.evUntwist_twist
  | coevTwistUntwist => exact h.coevTwist_untwist
  | coevUntwistTwist => exact h.coevUntwist_twist
  | evTwistTwice => exact h.evTwistTwice
  | coevTwistTwice => exact h.coevTwistTwice
  | symmetryCap => exact h.symmetryCap
  | symmetryCup => exact h.symmetryCup

end IsReduced

end Canon.Bord2.Unoriented
