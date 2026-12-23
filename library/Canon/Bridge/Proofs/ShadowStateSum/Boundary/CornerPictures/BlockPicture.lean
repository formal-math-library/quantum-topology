/-
The picture of one block of a row from a pair of balls with its figure.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.BlockFigure.Picture
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.BlockPicture.Twisted
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowFigure
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Tori.OfSegments

/-!
# The picture of a block of a row

Two balls with the figure of a block are pictured in the used part of its planar pattern, moved to
its pattern and turned at each finger by the untwisting.  The coordinates over a node are then
those of a planar node, the halves kept or exchanged; along a band the place depends on the place
on the band alone and the angle is that over the place across it, turned by an amount that depends
on the place alone and grows along the band by minus half the turns at its two ends.

## Main results

* `Canon.CraneYetter.continuousOn_movedPlace`: a moved place along an arc is continuous;
* `Canon.ShadowRow.exists_blockPicture`: the picture.
-/

open Set Metric Function Geometry Geometry.SimplicialComplex
open Canon Canon.CraneYetter Canon.GluingSpines
open scoped Real

noncomputable section

namespace Canon.CraneYetter

/-- A function of the place through which a motion carries one tube to another is continuous up to
the bottoms of the cones. -/
theorem continuousOn_movedPlace {B B' : BlockArcs} {j : Fin 10} (T : SphereThree ≃ₜ SphereThree)
    {σ : ℝ → ℝ} {e : ℂ} (he : ‖e‖ = 1) {S : Set ℝ}
    (hle : ∀ s ∈ S, ribbonTube (B'.arc j) (σ s, e) 1 ≤ 383 / 16)
    (hσ : ∀ s ∈ S, T (toSphereThree (ribbonTube (B.arc j) (s, e))) =
      toSphereThree (ribbonTube (B'.arc j) (σ s, e))) : ContinuousOn σ S := by
  let q : ℝ → SphereThree := fun s => toSphereThree (ribbonTube (B'.arc j) (s, e))
  have hcont : ∀ A : BlockArcs, Continuous fun s => toSphereThree (ribbonTube (A.arc j) (s, e)) :=
    fun A => continuous_toSphereThree.comp
      ((contDiff_ribbonTube A j).continuous.comp (continuous_id.prodMk continuous_const))
  have hqi : Injective q := fun s s' h => congrArg Prod.fst
    (B'.ribbonTube_inj j j (s, e) (s', e) (by linarith) (by linarith)
      (toSphereThree_injective h)).2
  have hinv : ContinuousOn (invFun q) (q '' Icc (-(23 / 16)) (39 / 16)) :=
    continuousOn_image_of_isCompact isCompact_Icc (hcont B').continuousOn
      (continuousOn_id.congr fun s _ => leftInverse_invFun hqi s)
  refine ((hinv.comp (T.continuous.comp (hcont B)).continuousOn fun s hs => ?_)).congr
    fun s hs => ?_
  · exact ⟨σ s, B'.mem_Icc_of_tube_le j (hle s hs), (hσ s hs).symm⟩
  · show σ s = invFun q (T (toSphereThree (ribbonTube (B.arc j) (s, e))))
    rw [hσ s hs]
    exact (leftInverse_invFun hqi (σ s)).symm

end Canon.CraneYetter

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]
  (ξ : RowBlock ε F) {Y : Type*} [TopologicalSpace Y] [T2Space Y]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **The picture of a block.** -/
theorem exists_blockPicture (Q : BallPair Y (BlockNode ε F ξ) (BlockBand ε F ξ))
    (hQ : ∀ c, Q.figure c = rowFigure ε F ξ) {face : Fin 5 → Set Y} {rim : Fin 10 → Set Y}
    (hface : ∀ k : BlockNode ε F ξ, ∀ y ∈ Q.support, (y ∈ face k ↔ y ∈ Q.nodePart k))
    (hrim : ∀ j : BlockBand ε F ξ, ∀ y ∈ Q.support, (y ∈ rim j ↔ y ∈ Q.bandPart j))
    {swap : Fin 5 → Bool} {turns : Fin 5 → Fin 4 → ℤ} {g : Fin 5 → ℝ × ℝ → ℝ × ℝ}
    {H H' : Fin 5 → ℝ → ℂ × ℝ → ℂ × ℝ}
    (hU : ∀ k ∈ blockFingers ε F ξ, IsUntwist (fingerTwist ε F ξ k) (planarSlots ε F ξ k)
      (fingerPerm ε F ξ k) (swap k) (turns k) (g k) (H k) (H' k))
    (hturns : ∀ j : BlockBand ε F ξ,
      turns ((planarPattern ε F ξ).endAt j false).1 ((planarPattern ε F ξ).endAt j false).2 +
        turns ((planarPattern ε F ξ).endAt j true).1 ((planarPattern ε F ξ).endAt j true).2 =
        (blockShape ε F ξ).halves j) :
    ∃ (coord : Fin 5 → Y → ℂ × ℝ) (angle : Fin 10 → Y → Circle)
      (U : UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ) Q.support
        face coord rim angle)
      (S : Bool → SphereThree ≃ₜ SphereThree),
      (∀ c, ∀ y ∈ Q.side c, U.picture y = S c (halfLift c (Q.toBall c y))) ∧
      (∀ c, S c SphereThree.northPole = SphereThree.northPole) ∧
      (∀ c (p : E3), 25 ≤ p 1 → S c (toSphereThree p) = toSphereThree p) ∧
      (∀ c (k : BlockNode ε F ξ), ∀ y ∈ Q.side c, ∀ z ∈ closedBall (0 : ℂ) 1,
        Q.toBall c y = (rowFigure ε F ξ).node k z → coord k y =
          usedNodeCoord ((planarSlots ε F ξ k).image (fingerPerm ε F ξ k)) (xor c (swap k))
            (g k (nodeChart (planarSlots ε F ξ k) z))) ∧
      ∀ j : BlockBand ε F ξ, ∃ place β : ℝ → ℝ, ContinuousOn place (Icc 0 1) ∧
        place 0 ≤ 1 / 4 ∧ 3 / 4 ≤ place 1 ∧ Continuous β ∧
        β 1 - β 0 = -((blockShape ε F ξ).halves j : ℝ) / 2 ∧
        ∀ c, ∀ y ∈ Q.side c, ∀ p ∈ bandDomain, Q.toBall c y = (rowFigure ε F ξ).band j p →
          U.picture y = toSphereThree (ribbonTube ((blockPattern ε F ξ).arcs.arc j)
            (place p.1, (angle j y : ℂ))) ∧
          (angle j y : ℂ) = Circle.exp (2 * π * β p.1) *
            ⟨p.2, sideSign c * √(1 - p.2 ^ 2)⟩ := by
  classical
  set K := blockFingers ε F ξ
  set J := blockArcSet ε F ξ with hJdef
  have hJK : ∀ j ∈ J, ∀ e, ((planarPattern ε F ξ).arcs.endAt j e).1 ∈ K :=
    fun j hj => endAt_planarPattern_mem ε F ξ hj
  have hinj := hasPlanarShadows_planarPattern ε F ξ
  -- the pair with the figure of the planar block
  let eB : BlockBand ε F ξ ≃ {j // j ∈ J} :=
    Equiv.subtypeEquivRight fun _ => (mem_blockArcSet ε F ξ).symm
  let Q' : BallPair Y {k // k ∈ K} {j // j ∈ J} :=
    { side := Q.side, toBall := Q.toBall, figure := fun _ => blockFigure hJK hinj
      isCompact_side := Q.isCompact_side, continuousOn_toBall := Q.continuousOn_toBall
      bijOn_toBall := Q.bijOn_toBall, free_eq := rfl
      isClosed_free := isClosed_free_blockFigure hJK hinj, ends_eq := rfl
      band_side := fun _ _ _ _ => rfl
      mem_other_iff := fun b y hy => by
        rw [Q.mem_other_iff b y hy, hQ, rowFigure, RibbonFigure.free_relabel]
      toBall_eq := Q.toBall_eq }
  have hnodeP : ∀ k : {k // k ∈ K}, Q'.nodePart k = Q.nodePart k := fun k => by
    simp only [BallPair.nodePart, hQ]
    rfl
  have hbandP : ∀ j : {j // j ∈ J}, Q'.bandPart j = Q.bandPart (eB.symm j) := fun j => by
    simp only [BallPair.bandPart, hQ]
    rfl
  obtain ⟨fc₀, an₀, hfc, han⟩ := exists_blockCoords hJK hinj Q' fun _ => rfl
  obtain ⟨U₀, T₀, hU₀, hT₀n, hT₀, hband₀⟩ := exists_usedPicture_of_ballPair hJK hinj Q'
    (fun _ => rfl)
    (face := face) (faceCoord := fc₀) (rim := rim) (angle := an₀)
    (fun k y hy => by rw [hnodeP]; exact hface k y hy) hfc
    (fun j y hy => by rw [hbandP]; exact hrim (eB.symm j) y hy) han
  -- moved to the pattern
  obtain ⟨U₁, T₁, hU₁, hT₁n, hT₁, hσ⟩ := (blockShape ε F ξ).exists_usedPicture_twisted
    (fun j hj => (mem_blockArcSet ε F ξ).1 hj) U₀
  -- turned at the fingers
  let H₀ : Fin 5 → ℝ → ℂ × ℝ → ℂ × ℝ := fun k => if k ∈ K then H k else fun _ => id
  let H₀' : Fin 5 → ℝ → ℂ × ℝ → ℂ × ℝ := fun k => if k ∈ K then H' k else fun _ => id
  have hend : ∀ j ∈ J, ∀ e, (blockPattern ε F ξ).arcs.endAt j e =
      (((planarPattern ε F ξ).endAt j e).1, fingerPerm ε F ξ ((planarPattern ε F ξ).endAt j e).1
        ((planarPattern ε F ξ).endAt j e).2) ∧
      ((planarPattern ε F ξ).endAt j e).1 ∈ K ∧
      ((planarPattern ε F ξ).endAt j e).2 ∈
        planarSlots ε F ξ ((planarPattern ε F ξ).endAt j e).1 := fun j hj e => by
    obtain ⟨h1, h2⟩ := endAt_planarPattern ε F ξ ⟨j, (mem_blockArcSet ε F ξ).1 hj⟩ e
    refine ⟨Prod.ext h1 (h2.trans (by rw [h1])), hJK j hj e, ?_⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hj, e, rfl⟩
  have hiso : ∀ k, IsFaceIsotopy (blockPattern ε F ξ).arcs J k (H₀ k) (H₀' k) := by
    intro k
    by_cases hk : k ∈ K
    · simp only [H₀, H₀', if_pos hk]
      obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, h7, hkeep, -, -⟩ := hU k hk
      refine ⟨h1, h2, h3, h4, h5, h6, h7, fun j hj e he t => ?_⟩
      obtain ⟨h8, -, h9⟩ := hend j hj e
      rw [h8] at he ⊢
      dsimp only at he ⊢
      subst he
      exact hkeep _ h9 t
    · simp only [H₀, H₀', if_neg hk]
      exact isFaceIsotopy_id _ _ _
  obtain ⟨angle, U₂, T₂, hU₂, hT₂n, hT₂, hturn⟩ := U₁.exists_turns hiso
  have hfix : ∀ c (p : E3), 25 ≤ p 1 → T₂ (T₁ (T₀ c (toSphereThree p))) = toSphereThree p :=
    fun c p hp => by rw [hT₀ c p hp, hT₁ p (by linarith), hT₂ p (.inr (by linarith))]
  refine ⟨_, angle, U₂, fun c => (T₀ c).trans (T₁.trans T₂),
    fun c y hy => by rw [hU₂, hU₁, hU₀ c y hy]; rfl,
    fun c => by simp [hT₀n, hT₁n, hT₂n], fun c p hp => hfix c p hp,
    fun c k y hy z hz e => ?_, fun j => ?_⟩
  · dsimp only [H₀]
    rw [if_pos (show (k : Fin 5) ∈ K from k.2), hfc c k y hy z hz e]
    exact (hU k k.2).coord c _ ((bijOn_nodeChart _).mapsTo hz)
  have hj : (j : Fin 10) ∈ J := (mem_blockArcSet ε F ξ).2 j.2
  obtain ⟨σ, hσ⟩ := hσ j hj
  -- the rotations at the two ends
  have hrig : ∀ up, ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = 0 ∧
      φ 1 = π * turns ((planarPattern ε F ξ).endAt j up).1 ((planarPattern ε F ξ).endAt j up).2 ∧
      ∀ t, ∀ e : ℂ, ‖e‖ = 1 → slotTurn (H₀ ((blockPattern ε F ξ).arcs.endAt j up).1 t)
        ((blockPattern ε F ξ).arcs.endAt j up).2 false e = Circle.exp (φ t) * e := fun up => by
    obtain ⟨h8, h10, h9⟩ := hend j hj up
    obtain ⟨φ, hc, h0, h1, hr⟩ := (hU _ h10).rigid _ h9
    exact ⟨φ, hc, h0, h1, fun t e he => by
      rw [h8]; simp only [H₀, if_pos h10]; rw [hr t e he, Circle.coe_exp]⟩
  choose φ hφc hφ0 hφ1 hφr using hrig
  let par : ℝ → ℝ := fun a => (rimParam (a, 0)).1
  let place : ℝ → ℝ := fun a => σ (par a)
  have h10 : (0 : ℝ) ≤ 1 := zero_le_one
  let β : ℝ → ℝ := fun a =>
    (φ false (heightTime (45 / 2 - IccExtend h10 ((Icc 0 1).domRestrict place) a)) -
      φ true (heightTime (43 / 2 + IccExtend h10 ((Icc 0 1).domRestrict place) a))) / (2 * π)
  -- a point over the band
  have hU₀band : ∀ c, ∀ y ∈ Q.side c, ∀ p ∈ bandDomain, Q.toBall c y = (rowFigure ε F ξ).band j p →
      y ∈ Q.support ∧ y ∈ rim j ∧
      U₀.picture y = toSphereThree (ribbonTube ((planarPattern ε F ξ).arcs.arc j)
        (par p.1, (an₀ j y : ℂ))) ∧
      (an₀ j y : ℂ) = ⟨p.2, sideSign c * √(1 - p.2 ^ 2)⟩ := fun c y hy p hp e => by
    have ha : (an₀ j y : ℂ) = ⟨p.2, sideSign c * √(1 - p.2 ^ 2)⟩ := han c (eB j) y hy p hp e
    refine ⟨by cases c; exacts [.inr hy, .inl hy], (hrim j y ?_).2
      ⟨c, hy, p, hp, by rw [hQ]; exact e⟩, ?_, ha⟩
    · cases c
      exacts [.inr hy, .inl hy]
    · rw [ha]
      exact hband₀ c (eB j) y hy p hp e
  have hU₁band : ∀ c, ∀ y ∈ Q.side c, ∀ p ∈ bandDomain, Q.toBall c y = (rowFigure ε F ξ).band j p →
      y ∈ Q.support ∧ y ∈ rim j ∧ ribbonTube ((planarPattern ε F ξ).arcs.arc j)
          (par p.1, (an₀ j y : ℂ)) 1 ≤ 383 / 16 ∧
        U₁.picture y = toSphereThree (ribbonTube ((blockPattern ε F ξ).arcs.arc j)
          (place p.1, (an₀ j y : ℂ))) := fun c y hy p hp e => by
    obtain ⟨hys, hr, hpic, -⟩ := hU₀band c y hy p hp e
    obtain ⟨q, -, hle, hq⟩ := (U₀.mem_rim_iff j hj y hys).1 hr
    have hle' : ribbonTube ((planarPattern ε F ξ).arcs.arc j) (par p.1, (an₀ j y : ℂ)) 1 ≤
        383 / 16 := by
      rw [toSphereThree_injective (hpic.symm.trans hq)]
      linarith
    refine ⟨hys, hr, hle', ?_⟩
    rw [hU₁, hpic]
    exact hσ _ _ (Circle.norm_coe _).le hle'
  -- the middle line of the band
  have hmid : ∀ a ∈ Icc (0 : ℝ) 1, ∃ y, y ∈ Q.side true ∧
      Q.toBall true y = (rowFigure ε F ξ).band j (a, 0) ∧
      (an₀ j y : ℂ) = (Complex.I : ℂ) := fun a ha => by
    have hp : ((a, 0) : ℝ × ℝ) ∈ bandDomain := ⟨ha, by norm_num, by norm_num⟩
    obtain ⟨y, hy, e⟩ := (Q.bijOn_toBall true).surjOn
      (sphere_subset_closedBall ((rowFigure ε F ξ).band j (a, 0)).2)
    refine ⟨y, hy, e, ?_⟩
    rw [(hU₀band true y hy _ hp e).2.2.2]
    apply Complex.ext <;> simp [sideSign]
  have hplacec : ContinuousOn place (Icc 0 1) := by
    have hpar : Continuous par := by simp only [par, rimParam]; fun_prop
    refine ContinuousOn.comp (t := par '' Icc 0 1) ?_ hpar.continuousOn (mapsTo_image _ _)
    refine continuousOn_movedPlace (B := (planarPattern ε F ξ).arcs)
      (B' := (blockPattern ε F ξ).arcs) (j := j) T₁ (e := Complex.I) Complex.norm_I
      ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨y, hy, e, hI⟩ := hmid a ha
      obtain ⟨hys, hr, -, hpic⟩ := hU₁band true y hy _ ⟨ha, by norm_num, by norm_num⟩ e
      obtain ⟨q, -, hle, hq⟩ := (U₁.mem_rim_iff j hj y hys).1 hr
      rw [← hI, toSphereThree_injective (hpic.symm.trans hq)]
      linarith
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨y, hy, e, hI⟩ := hmid a ha
      obtain ⟨-, -, hle, -⟩ := hU₁band true y hy _ ⟨ha, by norm_num, by norm_num⟩ e
      rw [← hI]
      exact hσ _ _ (Circle.norm_coe _).le hle
  have hplaceEnd : ∀ up, place (endTime up) = uprightParam up (383 / 16) := fun up => by
    obtain ⟨y, hy, e, -⟩ := hmid (endTime up) (endTime_mem up)
    have hp : ((endTime up, 0) : ℝ × ℝ) ∈ bandDomain := ⟨endTime_mem up, by norm_num, by norm_num⟩
    obtain ⟨hys, hr, -, hpic⟩ := hU₁band true y hy _ hp e
    obtain ⟨z, hz, ez⟩ := (rowFigure ε F ξ).band_end j up 0 ⟨by norm_num, by norm_num⟩
    obtain ⟨up', hup, hs⟩ := U₁.exists_place_eq ((rowFigure ε F ξ).ends j up).2 hj hys hr
      ((hface _ y hys).2 ⟨true, hy, z, sphere_subset_closedBall hz, by rw [e, ← ez, hQ]⟩)
      (Circle.norm_coe _).le hpic
    obtain rfl : up' = up := by
      rw [ends_rowFigure] at hup
      have hne := (blockPattern ε F ξ).finger_ne j
      change ((blockPattern ε F ξ).endAt j up').1 = ((blockPattern ε F ξ).endAt j up).1 at hup
      cases up <;> cases up' <;> first | rfl | exact absurd hup hne | exact absurd hup.symm hne
    exact hs
  have h0 : place 0 = -(23 / 16) := by
    have := hplaceEnd false
    simp only [endTime, cond_false] at this
    rw [this]; norm_num [uprightParam]
  have h1 : place 1 = 39 / 16 := by
    have := hplaceEnd true
    simp only [endTime, cond_true] at this
    rw [this]; norm_num [uprightParam]
  have hext : Continuous (IccExtend h10 ((Icc 0 1).domRestrict place)) :=
    (continuousOn_iff_continuous_domRestrict.1 hplacec).Icc_extend'
  refine ⟨place, β, hplacec, by rw [h0]; norm_num, by rw [h1]; norm_num, ?_, ?_,
    fun c y hy p hp e => ?_⟩
  · exact (((hφc false).comp (continuous_heightTime.comp (continuous_const.sub hext))).sub
      ((hφc true).comp (continuous_heightTime.comp (continuous_const.add hext)))).div_const _
  · have e0 : IccExtend h10 ((Icc 0 1).domRestrict place) 0 = place 0 := by simp
    have e1 : IccExtend h10 ((Icc 0 1).domRestrict place) 1 = place 1 := by simp
    simp only [β, e0, e1, h0, h1]
    rw [show (45 / 2 - -(23 / 16) : ℝ) = 383 / 16 by norm_num,
      show (43 / 2 + 39 / 16 : ℝ) = 383 / 16 by norm_num, heightTime_bottom,
      heightTime_eq_zero (by norm_num), heightTime_eq_zero (by norm_num), hφ0, hφ0, hφ1, hφ1]
    rw [← hturns j]
    push_cast
    field_simp
    ring
  · obtain ⟨hys, hr, -, hpic⟩ := hU₁band c y hy p hp e
    obtain ⟨hang, hpic'⟩ := hturn j hj y ⟨hys, hr⟩ _ hpic
    refine ⟨hpic', ?_⟩
    rw [hang.trans (blockTurn_rigid (φ := φ) hφr (place p.1) (an₀ j y)),
      Circle.coe_mul, (hU₀band c y hy p hp e).2.2.2]
    have hp1 : IccExtend h10 ((Icc 0 1).domRestrict place) p.1 = place p.1 := by
      rw [IccExtend_of_mem _ _ hp.1]; rfl
    simp only [β, hp1]
    congr 3
    field_simp

end Canon.ShadowRow

end
