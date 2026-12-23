/-
The minimal surface of a third move at a normal state is unique.
-/
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.NormalSeams
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleMates

/-!
# Minimal seams at a normal state

At a normal state of a third move at most one other mark can be at the end of a seam from a given
mark that stays on its local strand and keeps the colour, so the minimal surface is the normalised
one.

## Main results

* `Canon.ClarkMorrisonWalker.eq_normalSurface_three`, `eq_normalSurface_mirrorThree`.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram.Triangle.Frame

set_option synthInstance.maxSize 1024 in
-- the nested quantifiers over frames, pairs and marks make a large instance
/-- At a normal state the prescribed seam leads to the only possible partner of a mark. -/
theorem eq_normalSeam_of_joins : ∀ (F : Frame) (i : Fin 7), (Pair.ofMove i).slid = true →
    (Pair.ofMove i).lower 2 = true → ∀ a : Fin 3, a ≠ 2 → F.IsNormalAt (Pair.ofMove i) a →
    ∀ m : Mark, F.IsMark (Pair.ofMove i) m → ∀ m' : Mark, F.Joins (Pair.ofMove i) m m' →
      m' = F.normalSeam (Pair.ofMove i) a m := by
  unfold Frame.Joins
  decide +kernel

/-- At a normal state a mark has one possible partner. -/
theorem eq_mate_of_joins : ∀ (F : Frame) (i : Fin 7), (Pair.ofMove i).slid = true →
    (Pair.ofMove i).lower 2 = true → ∀ a : Fin 3, a ≠ 2 → F.IsNormalAt (Pair.ofMove i) a →
    ∀ m : Mark, F.IsMark (Pair.ofMove i) m →
      ∀ m' : Mark, F.Joins (Pair.ofMove i) m m' → m' = F.mate (Pair.ofMove i) m :=
  fun F i hs h2 a ha hn m hm m' h =>
    (eq_normalSeam_of_joins F i hs h2 a ha hn m hm m' h).trans
      (mate_eq_normalSeam F i a m ha hs h2 hn hm).symm

end Canon.UnorientedVirtualTangleDiagram.Triangle.Frame

namespace Canon.ClarkMorrisonWalker

open LinkHomology UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle
open Sum
open ClarkMorrisonWalker.Triangle (ofThree ofMirrorThree)

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}

/-- A surface with minimal seams has the seams of the frame where the partners are unique. -/
theorem IsFramedPair.eq_stateSurface_mate {B' : Finset (Fin D'.numCrossings)} {F : Frame}
    {i : Fin 7} {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
    {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}
    {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
    {G : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4}
    (hP : IsFramedPair D D' B B' F (Pair.ofMove i) v base v' base' e G)
    (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
    {join : EndPoint D D' → EndPoint D D' → Prop}
    (hjoin : ∀ z z', join z z' ↔ hP.joinedPoints φ false z z') {K : Set (Fin D.numCrossings)}
    (hK : ∀ c, c ∈ K ↔ ∃ k, v k = c)
    (huniq : ∀ m m', F.IsMark (Pair.ofMove i) m → F.Joins (Pair.ofMove i) m m' →
      m' = F.mate (Pair.ofMove i) m)
    {f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
    (hf : IsMinimalSeamSurface e K join B B' f) :
    f = stateSurface (hP.isSeamPairing_liftMate (F.isMarkPairing_mate i)) join := by
  obtain ⟨μ, hμ, rfl, -, hstrand, hkept⟩ := hP.exists_mate_of_isMinimalSeamSurface φ hjoin hK hf
  have h : hP.liftMate hμ = hP.liftMate (F.isMarkPairing_mate i) := by
    funext z
    rcases hP.mark_cases z with ⟨m, rfl⟩ | ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
    · rw [hP.liftMate_liftedMark, hP.liftMate_liftedMark]
      exact congrArg hP.liftedMark (Subtype.ext (huniq m.1 (μ m.1) m.2
        ⟨(hμ m.1 m.2).1, (hμ m.1 m.2).2.1, hstrand m.1 m.2, hkept m.1 m.2⟩))
    · rw [hP.liftMate_inl hμ hm, hP.liftMate_inl _ hm]
    · rw [hP.liftMate_inr hμ hm, hP.liftMate_inr _ hm]
  simp only [h]

/-- **At a normal state of the first configuration the minimal surface is the normalised one.** -/
theorem eq_normalSurface_three (M : ReidemeisterThreeData D D')
    (hB : (ofThree M).IsNormalState B)
    {f : DisorientedSurface (disorientedSmoothing D B)
      (disorientedSmoothing D' (B.image (ofThree M).position))}
    (hf : IsMinimalSeamSurface (ofThree M).position (ofThree M).corners (ofThree M).slideOuter B
      (B.image (ofThree M).position) f) :
    f = (ofThree M).normalSurface hB rfl := by
  obtain ⟨i, hP, e⟩ := exists_normalMate_three M hB
  have hlow : (Pair.ofMove i).lower = M.cornerState B := funext fun k =>
    Bool.eq_iff_iff.2 ((hP.lower.state_eq k).trans (M.cornerState_iff B k).symm)
  have h2 : (Pair.ofMove i).lower 2 = true := by
    have hc : decide (M.crossingC ∈ B) = true := hB.1
    rw [hlow]; simp [ReidemeisterThreeData.cornerState, hc]
  have hn : M.threeFrame.IsNormalAt (Pair.ofMove i) 0 := by
    have hupp : (Pair.ofMove i).upper = M.slidCornerState B := funext fun k =>
      Bool.eq_iff_iff.2 ((hP.upper.state_eq k).trans (M.slidCornerState_iff B k).symm)
    have hd : ∀ k, M.threeFrame.IsDisoriented (Pair.ofMove i) false k ↔
        decide (M.corner k ∈ B) = D.isPositive (M.corner k) := fun k =>
      (hP.lower.isDisorientedAt_iff k).symm
    have hc : decide (M.crossingC ∈ B) = true := hB.1
    obtain ⟨-, hN⟩ := hB
    unfold Frame.IsNormalAt
    split
    · rename_i h
      rw [if_pos (show D.isPositive (ofThree M).c = (ofThree M).isotopyAt from
        ((hd 2).1 h).symm.trans hc)] at hN
      have hA : decide (M.crossingA ∈ B) = false := hN.1
      have hB' : decide (M.crossingB ∈ B) = false := hN.2
      rw [hupp, hlow]
      simp [ReidemeisterThreeData.cornerState, ReidemeisterThreeData.slidCornerState, hc, hA, hB']
    · rename_i h
      rw [if_neg (show ¬(D.isPositive (ofThree M).c = (ofThree M).isotopyAt) from
        fun e => h ((hd 2).2 (hc.trans e.symm)))] at hN
      exact ⟨fun h' => hN.1 ((hd 0).1 h'), fun h' => hN.2 ((hd 1).1 h')⟩
  refine (hP.eq_stateSurface_mate (finCongr M.numFreeCircles_eq) (M.slideOuter_iff hP)
    M.mem_corners_iff (fun m m' hm hj => Frame.eq_mate_of_joins _ i
      (slid_of_lower_two i h2) h2 0 (by decide) hn m hm m' hj) hf).trans ?_
  unfold ClarkMorrisonWalker.Triangle.normalSurface
  simp only [e]

/-- **At a normal state of the second configuration the minimal surface is the normalised one.** -/
theorem eq_normalSurface_mirrorThree (M : ReidemeisterThreeData D.mirror D'.mirror)
    (hB : (ofMirrorThree M).IsNormalState B)
    {f : DisorientedSurface (disorientedSmoothing D B)
      (disorientedSmoothing D' (B.image (ofMirrorThree M).position))}
    (hf : IsMinimalSeamSurface (ofMirrorThree M).position (ofMirrorThree M).corners
      (ofMirrorThree M).slideOuter B (B.image (ofMirrorThree M).position) f) :
    f = (ofMirrorThree M).normalSurface hB rfl := by
  obtain ⟨i, hP, e⟩ := exists_normalMate_mirrorThree M hB
  have hc : decide (M.mirrorCorners₃ 2 ∈ B) = false := hB.1
  have hlow : (Pair.ofMove i).lower = M.mirrorCornerState B := funext fun k =>
    Bool.eq_iff_iff.2 ((hP.lower.state_eq k).trans (M.mirrorCornerState_iff B k).symm)
  have h2 : (Pair.ofMove i).lower 2 = true := by
    rw [hlow]; simp [ReidemeisterThreeData.mirrorCornerState, hc]
  have hn : M.mirrorThreeFrame.IsNormalAt (Pair.ofMove i) 1 := by
    have hupp : (Pair.ofMove i).upper = M.mirrorSlidCornerState B := funext fun k =>
      Bool.eq_iff_iff.2 ((hP.upper.state_eq k).trans (M.mirrorSlidCornerState_iff B k).symm)
    have hd : ∀ k, M.mirrorThreeFrame.IsDisoriented (Pair.ofMove i) false k ↔
        decide (M.mirrorCorners₃ k ∈ B) = D.isPositive (M.mirrorCorners₃ k) := fun k =>
      (hP.lower.isDisorientedAt_iff k).symm
    obtain ⟨-, hN⟩ := hB
    unfold Frame.IsNormalAt
    split
    · rename_i h
      rw [if_pos (show D.isPositive (ofMirrorThree M).c = (ofMirrorThree M).isotopyAt from
        ((hd 2).1 h).symm.trans hc)] at hN
      have hA : decide (M.mirrorCorners₃ 1 ∈ B) = true := hN.1
      have hB' : decide (M.mirrorCorners₃ 0 ∈ B) = true := hN.2
      rw [hupp, hlow]
      simp [ReidemeisterThreeData.mirrorCornerState, ReidemeisterThreeData.mirrorSlidCornerState,
        hc, hA, hB']
    · rename_i h
      rw [if_neg (show ¬(D.isPositive (ofMirrorThree M).c = (ofMirrorThree M).isotopyAt) from
        fun e => h ((hd 2).2 (hc.trans e.symm)))] at hN
      exact ⟨fun h' => hN.2 ((hd 0).1 h'), fun h' => hN.1 ((hd 1).1 h')⟩
  refine (hP.eq_stateSurface_mate (finCongr M.numFreeCircles_eq) (M.mirror_slideOuter_iff hP)
    M.mem_mirror_corners_iff (fun m m' hm hj => Frame.eq_mate_of_joins _ i
      (slid_of_lower_two i h2) h2 1 (by decide) hn m hm m' hj) hf).trans ?_
  unfold ClarkMorrisonWalker.Triangle.normalSurface
  simp only [e]

end Canon.ClarkMorrisonWalker
