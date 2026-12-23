/-
The readings of the second Reidemeister move in a hole and their chain maps.
-/
import Canon.Bridge.Proofs.BarNatan.BigonStates
import Canon.Bridge.Proofs.BarNatan.BirthStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence

/-!
# The second Reidemeister move in a hole

The chain map of a second move of records is, read on the codes, the map of the second move
between renumbered codes: at the straight smoothing the product, at the smoothing with the small
circle the disks, with the sign of moving the bigon last.

## Main results

* `BarNatan.MovieStep.exists_reading_r2`, `exists_reading_r2Inv`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Canon.LinkHomology

open CategoryTheory _root_.Canon.BarNatan

variable {D D₁ D₂ : LinkDiagram}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (h₁ : (VirtualTangleDiagram.ofLinkDiagram D₁).IsPlanar)
  (h₂ : (VirtualTangleDiagram.ofLinkDiagram D₂).IsPlanar)

/-- Renaming cylinders in front of a surface, the identity after it. -/
theorem relabelEntry_comp_pointSurface_comp_identity (M : D.Relabelling D₁)
    (B : Finset (Fin D.numCrossings)) (B₂ : Finset (Fin D₂.numCrossings))
    (R : MarkedPoint D₁.toUnorientedDiagram → MarkedPoint D₂.toUnorientedDiagram → Prop) :
    MovieStep.relabelEntry ℤ hD h₁ M B (B.image M.crossing) ≫
        pointSurface ℤ h₁ h₂ (B.image M.crossing) B₂ R ≫
          MovieStep.relabelEntry ℤ h₂ h₂ (identityRelabelling D₂) B₂ B₂ =
      ((-1 : ℤ) ^ inversionsOn M.crossing B) •
        pointSurface ℤ hD h₂ B B₂ fun p q => R (M.point p) q := by
  have key : ∀ (T : Finset (Fin D₂.numCrossings)), T = B₂.image (identityRelabelling D₂).crossing →
      pointSurface ℤ h₁ h₂ (B.image M.crossing) B₂ R ≫
          MovieStep.relabelEntry ℤ h₂ h₂ (identityRelabelling D₂) B₂ T =
        pointSurface ℤ h₁ h₂ (B.image M.crossing) T R := by
    rintro T rfl
    rw [MovieStep.relabelEntry_image,
      inversionsOn_of_strictMono (e := (identityRelabelling D₂).crossing) strictMono_id, pow_zero,
      one_smul, pointSurface_comp_relabel ℤ h₁ h₂ h₂]
    refine congrArg₂ (fun R' H => pointSurface ℤ h₁ h₂ _ _ R' H) ?_ (Finset.image_empty _)
    funext p q
    refine propext ⟨?_, fun h => ⟨q, h, ?_⟩⟩
    · rintro ⟨q₀, h, rfl⟩
      rcases q₀ with x | k <;> exact h
    · rcases q with x | k <;> rfl
  rw [key B₂ Finset.image_id.symm, MovieStep.relabelEntry_image, Linear.smul_comp,
    relabel_comp_pointSurface]

/-- The identity in front of a surface, renaming cylinders after it. -/
theorem identity_comp_pointSurface_comp_relabelEntry (M : D₁.Relabelling D₂)
    (B : Finset (Fin D.numCrossings)) (B₁ : Finset (Fin D₁.numCrossings))
    (B₂ : Finset (Fin D₂.numCrossings)) (h : B₂ = B₁.image M.crossing)
    (R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D₁.toUnorientedDiagram → Prop) :
    MovieStep.relabelEntry ℤ hD hD (identityRelabelling D) B B ≫
        pointSurface ℤ hD h₁ B B₁ R ≫ MovieStep.relabelEntry ℤ h₁ h₂ M B₁ B₂ =
      ((-1 : ℤ) ^ inversionsOn M.crossing B₁) •
        pointSurface ℤ hD h₂ B B₂ fun p q => ∃ q₀, R p q₀ ∧ q = M.point q₀ := by
  subst h
  have key : ∀ (T : Finset (Fin D.numCrossings)), T = B.image (identityRelabelling D).crossing →
      ∀ R' : MarkedPoint D.toUnorientedDiagram → MarkedPoint D₂.toUnorientedDiagram → Prop,
      MovieStep.relabelEntry ℤ hD hD (identityRelabelling D) B T ≫
          pointSurface ℤ hD h₂ T (B₁.image M.crossing) R' =
        pointSurface ℤ hD h₂ B (B₁.image M.crossing) R' := by
    rintro T rfl R'
    rw [MovieStep.relabelEntry_image,
      inversionsOn_of_strictMono (e := (identityRelabelling D).crossing) strictMono_id, pow_zero,
      one_smul, relabel_comp_pointSurface]
    congr 1
    funext p q
    rcases p with x | k <;> rfl
  rw [MovieStep.relabelEntry_image, Linear.comp_smul, Linear.comp_smul, pointSurface_comp_relabel,
    Finset.image_empty, key B Finset.image_id.symm]

end Canon.LinkHomology

namespace BarNatan

open CategoryTheory

namespace OrientedPlanarArcCode

open OrientedTangleDiagram (codeEntry codeEntry_zero codeEntry_zsmul)
open Canon.LinkHomology (pointSurface identityRelabelling markedCircle mapPoint)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf)

section Head

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀}
  (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (a : (D.composite (withActive L T) J ν hJ).State)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)

/-- A multiple in the hole comes out as a multiple of the induced entry. -/
theorem actEntry_zsmul_head (n : ℤ)
    (g : Cob3l.of (L.smoothing (pieceState (withActive L T) a 0)) ⟶
      Cob3l.of (L'.smoothing (pieceState (withActive L' T) a' 0)))
    (h : f (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0) = n • g) :
    D.actEntry f T J ν hJ J' ν' hJ' a a' =
      ((-1 : ℤ) ^ ((L.numNegative + L'.numNegative) *
          ∑ j : Fin d, cubeHeight (pieceState (withActive L T) a j.succ)) * n) •
        (Cob3l.homMk (Cobordism.ofRel (D.SameCurve (withActive L T) J ν hJ a)) ≫
          D.toPlanarArcCode.toArcDiagram.coblMap D.toPlanarArcCode.isRegions.1
            (X := fun j => Cob3l.of
              ((withActive L T j).smoothing (pieceState (withActive L T) a j)))
            (Y := fun j => Cob3l.of
              ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j)))
            (Fin.cases
              (motive := fun j =>
                Cob3l.of ((withActive L T j).smoothing (pieceState (withActive L T) a j)) ⟶
                  Cob3l.of ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j)))
              g (fun j => cubeDelta (fun u => Cob3l.of ((T j).smoothing u))
                (pieceState (withActive L T) a j.succ)
                (pieceState (withActive L' T) a' j.succ))) ≫
          Cob3l.homMk
            (Cobordism.ofRel (Function.swap (D.SameCurve (withActive L' T) J' ν' hJ' a')))) := by
  classical
  unfold actEntry
  rw [mul_smul]
  refine congrArg (_ • ·) (Eq.trans ?_ ((congrArg (_ ≫ ·) (Preadditive.zsmul_comp _ _ n)).trans
    (Preadditive.comp_zsmul _ _ n)))
  refine congrArg (fun x => _ ≫ x ≫ _) ?_
  have hF := D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp D.toPlanarArcCode.isRegions.1
  let X : ∀ j, Cob3l (withActiveString s₀ ss j).length := fun j => Cob3l.of
    ((withActive L T j).smoothing (pieceState (withActive L T) a j))
  let Y : ∀ j, Cob3l (withActiveString s₀ ss j).length := fun j => Cob3l.of
    ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j))
  let F : ∀ j, X j ⟶ Y j := Fin.cases (motive := fun j => X j ⟶ Y j) g
    (fun j => cubeDelta (fun u => Cob3l.of ((T j).smoothing u))
      (pieceState (withActive L T) a j.succ) (pieceState (withActive L' T) a' j.succ))
  have e := hF.map_update_zsmul (X := X) (Y := Y) F 0 n g
  rw [show Function.update F 0 g = F from Function.update_eq_self 0 F] at e
  refine Eq.trans (congrArg _ (funext fun j => ?_)) e
  cases j using Fin.cases with
  | zero => exact h.trans (Function.update_self (f := F) 0 (n • g)).symm
  | succ j => exact (Function.update_of_ne (Fin.succ_ne_zero j) (n • g) F).symm

end Head

variable {d : ℕ} {ss : Fin d → List Bool} {a c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (OrientedTangleDiagram.parallel a c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.parallel a c) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.parallel a c) T))
  (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.parallel a c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (OrientedTangleDiagram.bigon a c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.bigon a c) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.bigon a c) T))
  (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.bigon a c) T) J')
  (hX : (D.bigonComposite T J' ν' hJ').linkTangle.IsPlanar)
  (hY : (D.flatComposite T J ν hJ).linkTangle.IsPlanar)
  (s : (D.bigonComposite T J' ν' hJ').State) (t : (D.flatComposite T J ν hJ).State)

/-- The links at the straight smoothing. -/
def straightLink (p : Canon.LinkHomology.MarkedPoint
      (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram)
    (q : Canon.LinkHomology.MarkedPoint (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram) :
    Prop :=
  p = D.keptPoint T J ν hJ J' ν' hJ' q

/-- The links at the smoothing with the small circle: off it, the circles of the straight
smoothing. -/
def smallLink (p : Canon.LinkHomology.MarkedPoint
      (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram)
    (q : Canon.LinkHomology.MarkedPoint (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram) :
    Prop :=
  D.IsOuter T J ν hJ J' ν' hJ' p ∧
    closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet
        (D.straightState T J ν hJ J' ν' hJ' t)) p =
      closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet
        (D.straightState T J ν hJ J' ν' hJ' t)) (D.keptPoint T J ν hJ J' ν' hJ' q)

/-- The number of crossings with `1` outside the hole is the number of reversed pairs. -/
theorem sum_cubeHeight_eq_inversionsOn (k : Fin 2)
    (h : (∀ j : Fin d, pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s j.succ =
        pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t j.succ) ∧
      pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0 =
        (fun i => decide (i = k) : Fin 2 → Bool)) :
    ∑ j : Fin d, cubeHeight (pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s j.succ) =
      Canon.LinkHomology.inversionsOn (D.bigonLast T J ν hJ J' ν' hJ')
        ((D.bigonComposite T J' ν' hJ').stateSet s) := by
  rw [(D.stateSet_eq_insert_iff T J ν hJ J' ν' hJ' s t k).2 h, inversionsOn_bigonLast,
    card_stateSet_flatComposite]
  exact Finset.sum_congr rfl fun j _ => congrArg cubeHeight (h.1 j)

/-- The links of the data at a smoothing with the small circle. -/
theorem markedCircle_smallLink_iff
    (B₁ : Finset (Fin (D.bigonCode T J ν hJ J' ν' hJ').numCrossings))
    (hA : (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA ∈ B₁)
    (hB : (D.bigonTwoData T J ν hJ J' ν' hJ').crossingB ∉ B₁)
    (p : Canon.LinkHomology.MarkedPoint
      (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram)
    (q : Canon.LinkHomology.MarkedPoint (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram) :
    (markedCircle (mapPoint (D.bigonTwoData T J ν hJ J' ν' hJ').old
          (D.bigonTwoData T J ν hJ J' ν' hJ').freeCircle q)
          (insert (D.bigonTwoData T J ν hJ J' ν' hJ').crossingB
            (((D.flatComposite T J ν hJ).stateSet t).image
              (D.bigonTwoData T J ν hJ J' ν' hJ').old)) =
        markedCircle (D.renumberedPoint T J ν hJ J' ν' hJ' p)
          (insert (D.bigonTwoData T J ν hJ J' ν' hJ').crossingB
            (((D.flatComposite T J ν hJ).stateSet t).image
              (D.bigonTwoData T J ν hJ J' ν' hJ').old)) ∧
      markedCircle (D.renumberedPoint T J ν hJ J' ν' hJ' p) B₁ ≠
        markedCircle (.inl ((D.bigonTwoData T J ν hJ J' ν' hJ').crossingA,
          (D.bigonTwoData T J ν hJ J' ν' hJ').s)) B₁) ↔
      D.smallLink T J ν hJ J' ν' hJ' hX t p q := by
  have hset : insert (D.bigonTwoData T J ν hJ J' ν' hJ').crossingB
      (((D.flatComposite T J ν hJ).stateSet t).image (D.bigonTwoData T J ν hJ J' ν' hJ').old) =
      ((D.bigonComposite T J' ν' hJ').stateSet (D.straightState T J ν hJ J' ν' hJ' t)).image
        (D.bigonLast T J ν hJ J' ν' hJ') :=
    ((D.bigonTwoData T J ν hJ J' ν' hJ').liftState_eq _).symm.trans
      (D.image_stateSet_straightState T J ν hJ J' ν' hJ' t).symm
  rw [hset, D.mapPoint_bigonTwoData T J ν hJ J' ν' hJ' q,
    D.markedCircle_renumberedPoint_iff T J ν hJ J' ν' hJ' hX
      (D.isPlanar_bigonCode T J ν hJ J' ν' hJ' hX) _ _ _, and_comm]
  exact and_congr (not_congr ((D.bigonTwoData T J ν hJ J' ν' hJ').markedCircle_small hA hB))
    eq_comm

/-- The point carried from a place of the arc diagram has the circle of that place. -/
theorem closedCircleOf_keptPoint_inl (b₁ : (D.bigonComposite T J' ν' hJ').State)
    (hb₁ : pieceState (withActive (OrientedTangleDiagram.bigon a c) T) b₁ 0 =
      (![false, true] : Fin 2 → Bool))
    (z : ArcEnd (Fin (d + 1)) (fun j => (withActiveString [a, c, !c, !a] ss j).length) 0) :
    closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet b₁)
        (D.keptPoint T J ν hJ J' ν' hJ'
          (D.placePoint (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ (Sum.inl z))) =
      closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet b₁)
        (D.placePoint (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ' (Sum.inl z)) :=
  D.closedCircleOf_keptPoint T J ν hJ J' ν' hJ' hX b₁ hb₁ (Sum.inl z)

/-- The removal of the bigon, read on the renumbered code, has the entries of the step. -/
theorem codeEntry_actEntry_r2 :
    Canon.LinkHomology.MovieStep.relabelEntry ℤ (D := (D.bigonComposite T J' ν' hJ').linkCode) hX
        (D.isPlanar_bigonCode T J ν hJ J' ν' hJ' hX)
        (D.bigonReading T J ν hJ J' ν' hJ').pre ((D.bigonComposite T J' ν' hJ').stateSet s)
        (((D.bigonComposite T J' ν' hJ').stateSet s).image (D.bigonLast T J ν hJ J' ν' hJ')) ≫
      (D.bigonTwoData T J ν hJ J' ν' hJ').retractEntry ℤ hY
          (D.isPlanar_bigonCode T J ν hJ J' ν' hJ' hX)
          (((D.bigonComposite T J' ν' hJ').stateSet s).image (D.bigonLast T J ν hJ J' ν' hJ'))
          ((D.flatComposite T J ν hJ).stateSet t) ≫
        Canon.LinkHomology.MovieStep.relabelEntry ℤ (D := (D.flatComposite T J ν hJ).linkCode) hY hY
          (identityRelabelling _) ((D.flatComposite T J ν hJ).stateSet t)
          ((D.flatComposite T J ν hJ).stateSet t) =
      codeEntry hX hY
        (D.actEntry (LocalStep.r2 a c).entry T J' ν' hJ' J ν hJ s t) := by
  classical
  by_cases hag : ∀ j : Fin d, pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s j.succ =
      pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t j.succ
  swap
  · obtain ⟨j, hj⟩ := not_forall.1 hag
    rw [D.actEntry_eq_zero_of_ne _ T J' ν' hJ' J ν hJ s t hj, codeEntry_zero]
    refine (congrArg (fun X => _ ≫ X ≫ _) ((if_neg fun h => hag
      ((D.image_stateSet_straight_iff T J ν hJ J' ν' hJ' s t).1 h).1).trans (if_neg fun h => hag
        ((D.image_stateSet_small_iff T J ν hJ J' ν' hJ' s t).1 h).1))).trans ?_
    rw [Limits.zero_comp, Limits.comp_zero]
  have hcoef := D.actEntry_zsmul_head (LocalStep.r2 a c).entry T J' ν' hJ' J ν hJ s t _
    (Cob3l.homMk (Cobordism.disks
      ((OrientedTangleDiagram.bigon a c).smoothing
        (pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0))
      ((OrientedTangleDiagram.parallel a c).smoothing
        (pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t 0))))
    (bigonEntry_eq (pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0)
      (pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t 0))
  rw [hcoef, codeEntry_zsmul]
  have hn : (OrientedTangleDiagram.bigon a c).numNegative +
      (OrientedTangleDiagram.parallel a c).numNegative = 1 := by
    cases a <;> cases c <;> rfl
  rw [hn, one_mul]
  have hk : ∀ k : Fin 2, (fun i => decide (i = k) : Fin 2 → Bool) =
      if k = 1 then ![false, true] else ![true, false] := by decide
  by_cases h1 : pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0 =
      (![false, true] : Fin 2 → Bool)
  · have himg := (D.image_stateSet_straight_iff T J ν hJ J' ν' hJ' s t).2 ⟨hag, h1⟩
    refine (congrArg (fun X => _ ≫ X ≫ _) (if_pos himg)).trans ?_
    rw [if_pos h1, mul_one,
      D.sum_cubeHeight_eq_inversionsOn T J ν hJ J' ν' hJ' s t 1 ⟨hag, h1.trans (hk 1).symm⟩,
      D.codeEntry_bigonDisks T J ν hJ J' ν' hJ' hX hY s t h1
        (himg.trans ((D.bigonTwoData T J ν hJ J' ν' hJ').liftState_eq _).symm) s (.inl h1) hag
        (D.straightLink T J ν hJ J' ν' hJ')
        (fun p q e => by subst e; exact ⟨D.isOuter_keptPoint T J ν hJ J' ν' hJ' q, rfl⟩)
            (fun q => rfl)
        (fun z => ⟨_, _, rfl, D.closedCircleOf_keptPoint_inl T J ν hJ J' ν' hJ' hX s h1 z, rfl⟩)]
    refine (Canon.LinkHomology.relabelEntry_comp_pointSurface_comp_identity hX _ hY
      (D.bigonReading T J ν hJ J' ν' hJ').pre _ _ _).trans ?_
    refine congrArg (_ • ·) (congrArg (fun R => pointSurface ℤ hX hY _ _ R) ?_)
    funext p q
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · exact ((Canon.LinkHomology.slotMatch_point (D.bigonReading T J ν hJ J' ν' hJ').pre ▸
        (D.bigonReading T J ν hJ J' ν' hJ').pre.slotMatch.point.injective)
        (h.trans (D.mapPoint_bigonTwoData T J ν hJ J' ν' hJ' q)))
    · exact (congrArg _ h).trans (D.mapPoint_bigonTwoData T J ν hJ J' ν' hJ' q).symm
  by_cases h0 : pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0 =
      (![true, false] : Fin 2 → Bool)
  · have himg := (D.image_stateSet_small_iff T J ν hJ J' ν' hJ' s t).2 ⟨hag, h0⟩
    have hA : (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA ∈
        ((D.bigonComposite T J' ν' hJ').stateSet s).image (D.bigonLast T J ν hJ J' ν' hJ') := by
      rw [himg]; exact Finset.mem_insert_self _ _
    have hB : (D.bigonTwoData T J ν hJ J' ν' hJ').crossingB ∉
        ((D.bigonComposite T J' ν' hJ').stateSet s).image (D.bigonLast T J ν hJ J' ν' hJ') := by
      rw [himg, Finset.mem_insert, Finset.mem_image]
      rintro (h | ⟨y, -, h⟩)
      · exact (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA_ne_crossingB h.symm
      · exact (D.bigonTwoData T J ν hJ J' ν' hJ').old_ne_crossingB y h
    refine (congrArg (fun X => _ ≫ X ≫ _) ((if_neg fun h => h1
      ((D.image_stateSet_straight_iff T J ν hJ J' ν' hJ' s t).1 h).2).trans (if_pos himg))).trans ?_
    rw [if_neg h1, if_pos h0,
      Preadditive.neg_comp, Preadditive.comp_neg, mul_neg, mul_one, neg_smul,
      D.sum_cubeHeight_eq_inversionsOn T J ν hJ J' ν' hJ' s t 0 ⟨hag, h0.trans (hk 0).symm⟩,
      D.codeEntry_bigonDisks T J ν hJ J' ν' hJ' hX hY (D.straightState T J ν hJ J' ν' hJ' t) t
        (D.pieceState_straightState T J ν hJ J' ν' hJ' t)
        (D.image_stateSet_straightState T J ν hJ J' ν' hJ' t) s (.inr h0) hag
        (D.smallLink T J ν hJ J' ν' hJ' hX t) (fun p q e => e)
        (fun q => ⟨D.isOuter_keptPoint T J ν hJ J' ν' hJ' q, rfl⟩)
        (fun z => ⟨_, _, ⟨D.isOuter_placePoint T J ν hJ J' ν' hJ' (Sum.inl z),
          (D.closedCircleOf_keptPoint_inl T J ν hJ J' ν' hJ' hX _
            (D.pieceState_straightState T J ν hJ J' ν' hJ' t) z).symm⟩, rfl, rfl⟩)]
    refine congrArg Neg.neg
      ((Canon.LinkHomology.relabelEntry_comp_pointSurface_comp_identity hX _ hY
        (D.bigonReading T J ν hJ J' ν' hJ').pre _ _ _).trans ?_)
    refine congrArg (_ • ·) (congrArg (fun R => pointSurface ℤ hX hY _ _ R) ?_)
    funext p q
    exact propext (D.markedCircle_smallLink_iff T J ν hJ J' ν' hJ' hX t _ hA hB p q)
  refine (congrArg (fun X => _ ≫ X ≫ _) ((if_neg fun h => h1
    ((D.image_stateSet_straight_iff T J ν hJ J' ν' hJ' s t).1 h).2).trans (if_neg fun h => h0
      ((D.image_stateSet_small_iff T J ν hJ J' ν' hJ' s t).1 h).2))).trans ?_
  rw [if_neg h1, if_neg h0, mul_zero, zero_smul, Limits.zero_comp, Limits.comp_zero]

/-- The creation of the bigon, read on the renumbered code, has the entries of the step. -/
theorem codeEntry_actEntry_r2Inv :
    Canon.LinkHomology.MovieStep.relabelEntry ℤ (D := (D.flatComposite T J ν hJ).linkCode) hY hY
        (identityRelabelling _) ((D.flatComposite T J ν hJ).stateSet t)
        ((D.flatComposite T J ν hJ).stateSet t) ≫
      (D.bigonTwoData T J ν hJ J' ν' hJ').formalEntry ℤ hY
          (D.isPlanar_bigonCode T J ν hJ J' ν' hJ' hX)
          ((D.flatComposite T J ν hJ).stateSet t)
          (((D.bigonComposite T J' ν' hJ').stateSet s).image (D.bigonLast T J ν hJ J' ν' hJ')) ≫
        Canon.LinkHomology.MovieStep.relabelEntry ℤ
          (D' := (D.bigonComposite T J' ν' hJ').linkCode)
          (D.isPlanar_bigonCode T J ν hJ J' ν' hJ' hX) hX
          (D.bigonReadingInv T J ν hJ J' ν' hJ').post
          (((D.bigonComposite T J' ν' hJ').stateSet s).image (D.bigonLast T J ν hJ J' ν' hJ'))
          ((D.bigonComposite T J' ν' hJ').stateSet s) =
      codeEntry hY hX
        (D.actEntry (LocalStep.r2Inv a c).entry T J ν hJ J' ν' hJ' t s) := by
  classical
  by_cases hag : ∀ j : Fin d, pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s j.succ =
      pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t j.succ
  swap
  · obtain ⟨j, hj⟩ := not_forall.1 hag
    rw [D.actEntry_eq_zero_of_ne _ T J ν hJ J' ν' hJ' t s (Ne.symm hj), codeEntry_zero]
    refine (congrArg (fun X => _ ≫ X ≫ _) ((if_neg fun h => hag
      ((D.image_stateSet_straight_iff T J ν hJ J' ν' hJ' s t).1 h).1).trans (if_neg fun h => hag
        ((D.image_stateSet_small_iff T J ν hJ J' ν' hJ' s t).1 h).1))).trans ?_
    rw [Limits.zero_comp, Limits.comp_zero]
  have hcoef := D.actEntry_zsmul_head (LocalStep.r2Inv a c).entry T J ν hJ J' ν' hJ' t s _
    (Cob3l.homMk (Cobordism.disks
      ((OrientedTangleDiagram.parallel a c).smoothing
        (pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t 0))
      ((OrientedTangleDiagram.bigon a c).smoothing
        (pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0))))
    (bigonEntryInv_eq (pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t 0)
      (pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0))
  rw [hcoef, codeEntry_zsmul]
  have hn : (OrientedTangleDiagram.parallel a c).numNegative +
      (OrientedTangleDiagram.bigon a c).numNegative = 1 := by
    cases a <;> cases c <;> rfl
  have hsum : ∀ k : Fin 2, pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0 =
      (fun i => decide (i = k) : Fin 2 → Bool) →
      ∑ j : Fin d, cubeHeight
          (pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t j.succ) =
        Canon.LinkHomology.inversionsOn (D.bigonLast T J ν hJ J' ν' hJ').symm
          (((D.bigonComposite T J' ν' hJ').stateSet s).image
            (D.bigonLast T J ν hJ J' ν' hJ')) := fun k h => by
    rw [Canon.LinkHomology.inversionsOn_symm_image,
      ← D.sum_cubeHeight_eq_inversionsOn T J ν hJ J' ν' hJ' s t k ⟨hag, h⟩]
    exact Finset.sum_congr rfl fun j _ => congrArg cubeHeight (hag j).symm
  have himage : (D.bigonComposite T J' ν' hJ').stateSet s =
      (((D.bigonComposite T J' ν' hJ').stateSet s).image (D.bigonLast T J ν hJ J' ν' hJ')).image
        (D.bigonLast T J ν hJ J' ν' hJ').symm := by
    simp [Finset.image_image, Function.comp_def]
  have hpost : ∀ p, (D.bigonReadingInv T J ν hJ J' ν' hJ').post.point
      (D.renumberedPoint T J ν hJ J' ν' hJ' p) = p := by
    rintro (⟨e, u⟩ | e)
    · exact congrArg Sum.inl (Prod.ext (Equiv.symm_apply_apply _ e) rfl)
    · rfl
  have hpre : ∀ p, D.renumberedPoint T J ν hJ J' ν' hJ'
      ((D.bigonReadingInv T J ν hJ J' ν' hJ').post.point p) = p := by
    rintro (⟨e, u⟩ | e)
    · exact congrArg Sum.inl (Prod.ext (Equiv.apply_symm_apply _ e) rfl)
    · rfl
  rw [hn, one_mul]
  by_cases h1 : pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0 =
      (![false, true] : Fin 2 → Bool)
  · have himg := (D.image_stateSet_straight_iff T J ν hJ J' ν' hJ' s t).2 ⟨hag, h1⟩
    refine (congrArg (fun X => _ ≫ X ≫ _) (if_pos himg)).trans ?_
    rw [if_pos (Or.inl h1), mul_one, hsum 1 (h1.trans (show (![false, true] : Fin 2 → Bool) =
        fun i => decide (i = 1) by decide)),
      D.codeEntry_bigonDisksInv T J ν hJ J' ν' hJ' hX hY s t h1
        (himg.trans ((D.bigonTwoData T J ν hJ J' ν' hJ').liftState_eq _).symm) s (.inl h1) hag
        (D.straightLink T J ν hJ J' ν' hJ')
        (fun p q e => by subst e; exact ⟨D.isOuter_keptPoint T J ν hJ J' ν' hJ' q, rfl⟩)
        (fun q => rfl)
        (fun z => ⟨_, _, rfl, D.closedCircleOf_keptPoint_inl T J ν hJ J' ν' hJ' hX s h1 z, rfl⟩)]
    refine (Canon.LinkHomology.identity_comp_pointSurface_comp_relabelEntry hY _ hX
      (D.bigonReadingInv T J ν hJ J' ν' hJ').post _ _ _ himage _).trans ?_
    refine congrArg (_ • ·) (congrArg (fun R => pointSurface ℤ hY hX _ _ R) ?_)
    funext q p
    refine propext ⟨?_, fun h => ⟨_, rfl, ?_⟩⟩
    · rintro ⟨q₀, rfl, rfl⟩
      exact (congrArg _ (D.mapPoint_bigonTwoData T J ν hJ J' ν' hJ' q)).trans (hpost _)
    · exact h.trans ((congrArg _ (D.mapPoint_bigonTwoData T J ν hJ J' ν' hJ' q)).trans
        (hpost _)).symm
  by_cases h0 : pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0 =
      (![true, false] : Fin 2 → Bool)
  · have himg := (D.image_stateSet_small_iff T J ν hJ J' ν' hJ' s t).2 ⟨hag, h0⟩
    have hA : (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA ∈
        ((D.bigonComposite T J' ν' hJ').stateSet s).image (D.bigonLast T J ν hJ J' ν' hJ') := by
      rw [himg]; exact Finset.mem_insert_self _ _
    have hB : (D.bigonTwoData T J ν hJ J' ν' hJ').crossingB ∉
        ((D.bigonComposite T J' ν' hJ').stateSet s).image (D.bigonLast T J ν hJ J' ν' hJ') := by
      rw [himg, Finset.mem_insert, Finset.mem_image]
      rintro (h | ⟨y, -, h⟩)
      · exact (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA_ne_crossingB h.symm
      · exact (D.bigonTwoData T J ν hJ J' ν' hJ').old_ne_crossingB y h
    refine (congrArg (fun X => _ ≫ X ≫ _) ((if_neg fun h => h1
      ((D.image_stateSet_straight_iff T J ν hJ J' ν' hJ' s t).1 h).2).trans (if_pos himg))).trans ?_
    rw [if_pos (Or.inr h0), mul_one, hsum 0 (h0.trans (show (![true, false] : Fin 2 → Bool) =
        fun i => decide (i = 0) by decide)),
      D.codeEntry_bigonDisksInv T J ν hJ J' ν' hJ' hX hY (D.straightState T J ν hJ J' ν' hJ' t) t
        (D.pieceState_straightState T J ν hJ J' ν' hJ' t)
        (D.image_stateSet_straightState T J ν hJ J' ν' hJ' t) s (.inr h0) hag
        (D.smallLink T J ν hJ J' ν' hJ' hX t) (fun p q e => e)
        (fun q => ⟨D.isOuter_keptPoint T J ν hJ J' ν' hJ' q, rfl⟩)
        (fun z => ⟨_, _, ⟨D.isOuter_placePoint T J ν hJ J' ν' hJ' (Sum.inl z),
          (D.closedCircleOf_keptPoint_inl T J ν hJ J' ν' hJ' hX _
            (D.pieceState_straightState T J ν hJ J' ν' hJ' t) z).symm⟩, rfl, rfl⟩)]
    refine (Canon.LinkHomology.identity_comp_pointSurface_comp_relabelEntry hY _ hX
      (D.bigonReadingInv T J ν hJ J' ν' hJ').post _ _ _ himage _).trans ?_
    refine congrArg (_ • ·) (congrArg (fun R => pointSurface ℤ hY hX _ _ R) ?_)
    funext q p
    refine propext ((exists_congr fun q₀ => and_comm).trans (Iff.trans ?_
      (D.markedCircle_smallLink_iff T J ν hJ J' ν' hJ' hX t _ hA hB p q)))
    refine ⟨?_, fun h => ⟨_, (hpost p).symm, h⟩⟩
    rintro ⟨q₀, rfl, h⟩
    rwa [hpre]
  refine (congrArg (fun X => _ ≫ X ≫ _) ((if_neg fun h => h1
    ((D.image_stateSet_straight_iff T J ν hJ J' ν' hJ' s t).1 h).2).trans (if_neg fun h => h0
      ((D.image_stateSet_small_iff T J ν hJ J' ν' hJ' s t).1 h).2))).trans ?_
  rw [if_neg (not_or.2 ⟨h1, h0⟩), mul_zero, zero_smul, Limits.zero_comp, Limits.comp_zero]

end OrientedPlanarArcCode

namespace MovieStep

open Canon.BarNatan (toKobUpToSign)
open OrientedTangleDiagram (codeMap chainEntry_codeMap)
open Canon.LinkHomology (DressedStep layerState)

variable {d : ℕ} {ss : Fin d → List Bool} {a c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (OrientedTangleDiagram.parallel a c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.parallel a c) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.parallel a c) T))
  (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.parallel a c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (OrientedTangleDiagram.bigon a c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.bigon a c) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.bigon a c) T))
  (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.bigon a c) T) J')

/-- The formal map of the reading `bigonReading` is that of the step. -/
theorem isKobMap_bigonReading (hX : (D.bigonComposite T J' ν' hJ').linkTangle.IsPlanar)
    (hY : (D.flatComposite T J ν hJ).linkTangle.IsPlanar)
    (so : LinearOrder (D.bigonComposite T J' ν' hJ').State)
    (so' : LinearOrder (D.flatComposite T J ν hJ).State) :
    (D.bigonReading T J ν hJ J' ν' hJ').IsKobMap hX hY ((toKobUpToSign ℤ).map
      (codeMap hX hY so so'
        ((MovieStep.act D (LocalStep.r2 a c) T J' ν' hJ' J ν hJ).map so so'))) := by
  classical
  have hS := D.isPlanar_bigonCode T J ν hJ J' ν' hJ' hX
  let μ := D.bigonReading T J ν hJ J' ν' hJ'
  obtain ⟨χ, hχ, -⟩ := ((D.bigonTwoData T J ν hJ J' ν' hJ').exists_isFormalMoveMap ℤ hY hS).2
  refine DressedStep.isKobMap_of_entries μ (h₁ := hS) (h₂ := hY) hχ
    (E := fun B₁ B₂ => (D.bigonTwoData T J ν hJ J' ν' hJ').retractEntry ℤ hY hS B₁ B₂)
    (fun r B' B => hχ r B' B) fun r B B₁ B₂ B' h₁ h₂ => ?_
  refine (chainEntry_codeMap hX hY _ _
    (E := fun S S' => Canon.LinkHomology.MovieStep.relabelEntry ℤ hX hS μ.pre S
        (S.image μ.pre.crossing) ≫
      (D.bigonTwoData T J ν hJ J' ν' hJ').retractEntry ℤ hY hS (S.image μ.pre.crossing) S' ≫
        Canon.LinkHomology.MovieStep.relabelEntry ℤ hY hY
          (Canon.LinkHomology.identityRelabelling _) S' S')
    (fun s t => D.codeEntry_actEntry_r2 T J ν hJ J' ν' hJ' hX hY s t) r B B').trans ?_
  obtain rfl : B₂ = layerState B' := (h₂.trans Finset.image_id).symm
  subst h₁
  rfl

/-- The removal of a bigon is read as the move between renumbered codes, its points off the
bigon. -/
theorem exists_reading_r2 (hX : (D.bigonComposite T J' ν' hJ').linkTangle.IsPlanar)
    (hY : (D.flatComposite T J ν hJ).linkTangle.IsPlanar)
    (so : LinearOrder (D.bigonComposite T J' ν' hJ').State)
    (so' : LinearOrder (D.flatComposite T J ν hJ).State) :
    ∃ μ : DressedStep (D.bigonComposite T J' ν' hJ').linkCode
        (D.flatComposite T J ν hJ).linkCode,
      μ.Underlies (MovieStep.act D (LocalStep.r2 a c) T J' ν' hJ' J ν hJ).toKnot ∧
        μ.HasOuterPoints ∧ μ.Compat (D.bigonComposite T J' ν' hJ').leftColour
          (D.flatComposite T J ν hJ).leftColour ∧
        μ.IsKobMap hX hY ((toKobUpToSign ℤ).map
          (codeMap hX hY so so'
            ((MovieStep.act D (LocalStep.r2 a c) T J' ν' hJ' J ν hJ).map so so'))) :=
  ⟨_, D.underlies_bigonReading T J ν hJ J' ν' hJ', D.hasOuterPoints_bigonReading T J ν hJ J' ν' hJ',
    D.compat_bigonReading T J ν hJ J' ν' hJ' hX,
    isKobMap_bigonReading D T J ν hJ J' ν' hJ' hX hY so so'⟩

/-- The formal map of the reading `bigonReadingInv` is that of the step. -/
theorem isKobMap_bigonReadingInv (hY : (D.flatComposite T J ν hJ).linkTangle.IsPlanar)
    (hX : (D.bigonComposite T J' ν' hJ').linkTangle.IsPlanar)
    (so : LinearOrder (D.flatComposite T J ν hJ).State)
    (so' : LinearOrder (D.bigonComposite T J' ν' hJ').State) :
    (D.bigonReadingInv T J ν hJ J' ν' hJ').IsKobMap hY hX ((toKobUpToSign ℤ).map
      (codeMap hY hX so so'
        ((MovieStep.act D (LocalStep.r2Inv a c) T J ν hJ J' ν' hJ').map so so'))) := by
  classical
  have hS := D.isPlanar_bigonCode T J ν hJ J' ν' hJ' hX
  let μ := D.bigonReadingInv T J ν hJ J' ν' hJ'
  obtain ⟨χ, hχ, -⟩ := ((D.bigonTwoData T J ν hJ J' ν' hJ').exists_isFormalMoveMap ℤ hY hS).1
  refine DressedStep.isKobMap_of_entries μ (h₁ := hY) (h₂ := hS) hχ
    (E := fun B₁ B₂ => (D.bigonTwoData T J ν hJ J' ν' hJ').formalEntry ℤ hY hS B₁ B₂)
    (fun r B B' => hχ r B B') fun r B B₁ B₂ B' h₁ h₂ => ?_
  let σ := D.bigonLast T J ν hJ J' ν' hJ'
  refine (chainEntry_codeMap hY hX _ _
    (E := fun S S' => Canon.LinkHomology.MovieStep.relabelEntry ℤ hY hY
        (Canon.LinkHomology.identityRelabelling _) S S ≫
      (D.bigonTwoData T J ν hJ J' ν' hJ').formalEntry ℤ hY hS S (S'.image σ) ≫
        Canon.LinkHomology.MovieStep.relabelEntry ℤ hS hX μ.post (S'.image σ) S')
    (fun t s => D.codeEntry_actEntry_r2Inv T J ν hJ J' ν' hJ' hX hY s t) r B B').trans ?_
  obtain rfl : B₁ = layerState B := h₁.trans Finset.image_id
  obtain rfl : B₂ = (layerState B').image σ := by
    rw [h₂, Finset.image_image]
    exact (Finset.image_id.symm.trans
      (Finset.image_congr fun x _ => (σ.apply_symm_apply x).symm))
  rfl

/-- The creation of a bigon is read as the move between renumbered codes, its points off the
bigon. -/
theorem exists_reading_r2Inv (hY : (D.flatComposite T J ν hJ).linkTangle.IsPlanar)
    (hX : (D.bigonComposite T J' ν' hJ').linkTangle.IsPlanar)
    (so : LinearOrder (D.flatComposite T J ν hJ).State)
    (so' : LinearOrder (D.bigonComposite T J' ν' hJ').State) :
    ∃ μ : DressedStep (D.flatComposite T J ν hJ).linkCode
        (D.bigonComposite T J' ν' hJ').linkCode,
      μ.Underlies (MovieStep.act D (LocalStep.r2Inv a c) T J ν hJ J' ν' hJ').toKnot ∧
        μ.HasOuterPoints ∧ μ.Compat (D.flatComposite T J ν hJ).leftColour
          (D.bigonComposite T J' ν' hJ').leftColour ∧
        μ.IsKobMap hY hX ((toKobUpToSign ℤ).map
          (codeMap hY hX so so'
            ((MovieStep.act D (LocalStep.r2Inv a c) T J ν hJ J' ν' hJ').map so so'))) :=
  ⟨_, D.underlies_bigonReadingInv T J ν hJ J' ν' hJ',
    D.hasOuterPoints_bigonReadingInv T J ν hJ J' ν' hJ',
    D.compat_bigonReadingInv T J ν hJ J' ν' hJ' hX,
    isKobMap_bigonReadingInv D T J ν hJ J' ν' hJ' hY hX so so'⟩

end MovieStep

end BarNatan
