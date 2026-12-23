/-
The picture of a pair of balls with the figure of a block.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.BlockFigure.Basic
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.OfHalves

/-!
# The picture of a pair of balls with the figure of a block

Two balls that meet in the free part of the figure of a block are pictured in the exterior of its
used cones and tubes: what lies over a node is a face, in the coordinates of the half of the cone
on that side, and what lies over a band is a rim, at the point of the tube with the parameter
along the band and the angle over the place across it.

## Main results

* `Canon.ShadowRow.exists_blockCoords`: coordinates on the faces and angles on the rims;
* `Canon.ShadowRow.exists_usedPicture_of_ballPair`: the picture.
-/

open Set Metric Real

noncomputable section

namespace Canon.ShadowRow

open CraneYetter

variable {B : BlockArcs} {K : Finset (Fin 5)} {J : Finset (Fin 10)}
  (hJK : ∀ j ∈ J, ∀ e, (B.endAt j e).1 ∈ K) (hinj : HasPlanarShadows B J)
  {Y : Type*} [TopologicalSpace Y] (P : BallPair Y {k // k ∈ K} {j // j ∈ J})
  (hP : ∀ b, P.figure b = blockFigure hJK hinj)

include hP

/-- A point on both sides is over the free part, at one place of the sphere. -/
theorem mem_free_of_mem_both {b : Bool} {y : Y} (hy : y ∈ P.side b) (hy' : y ∈ P.side (!b)) :
    P.toBall b y = P.toBall (!b) y ∧
      P.toBall b y ∈ Subtype.val '' (blockFigure hJK hinj).free := by
  refine ⟨?_, hP b ▸ (P.mem_other_iff b y hy).1 hy'⟩
  cases b
  exacts [(P.toBall_eq y ⟨hy', hy⟩).symm, P.toBall_eq y ⟨hy, hy'⟩]

/-- The place of a point on a side over a node or a band is the same seen from each side. -/
theorem toBall_congr {b c : Bool} {y : Y} (hy : y ∈ P.side b) (hy' : y ∈ P.side c) :
    P.toBall b y = P.toBall c y := by
  by_cases h : b = c
  · rw [h]
  · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
    exact (mem_free_of_mem_both hJK hinj P hP hy hy').1

omit hP in
/-- Over the free part of a node the two halves of the cone meet. -/
theorem usedNodeCoord_of_free {k : Fin 5} (hk : k ∈ K) {p : ℝ × ℝ}
    (hp : p ∈ nodePatch (usedSlots B J k)) (hfree : fingerPlace k p ∈ blockFree B K J) (b : Bool) :
    usedNodeCoord (usedSlots B J k) b p = usedNodeCoord (usedSlots B J k) (!b) p := by
  have hx : |p.1| ≤ 3 / 80 := (mem_nodePatch_iff.1 hp).1
  have hcap := hfree.1
  rw [blockCap_of_near hk (by simp [fingerPlace]; linarith)] at hcap
  simp only [fingerPlace, cond_false, add_sub_cancel_left] at hcap
  have h0 : slotHeight (usedSlots B J k) p.1 p.2 = 0 :=
    le_antisymm (hcap ▸ hp.2) (slotHeight_nonneg _ _ _)
  have hhigh := (capHigh_eq_capLow (usedSlots B J k) (x := p.1) (y := p.2) (by rw [hcap, h0])).trans
    hcap
  have e : ∀ c, nodeEnd (usedSlots B J k) c p.1 p.2 = capCentre p.1 p.2 := fun c => by
    cases c <;> simp [nodeEnd, h0, hcap, hhigh]
  simp only [usedNodeCoord, e]

/-- There are coordinates on the faces and angles on the rims. -/
theorem exists_blockCoords : ∃ (faceCoord : Fin 5 → Y → ℂ × ℝ) (angle : Fin 10 → Y → Circle),
    (∀ b (k : {k // k ∈ K}), ∀ y ∈ P.side b, ∀ z ∈ closedBall (0 : ℂ) 1,
      P.toBall b y = (P.figure b).node k z → faceCoord k y =
        usedNodeCoord (usedSlots B J k) b (nodeChart (usedSlots B J k) z)) ∧
    ∀ b (j : {j // j ∈ J}), ∀ y ∈ P.side b, ∀ p ∈ bandDomain,
      P.toBall b y = (P.figure b).band j p →
        (angle j y : ℂ) = ⟨p.2, sideSign b * √(1 - p.2 ^ 2)⟩ := by
  classical
  let rel : Fin 5 → Y → ℂ × ℝ → Prop := fun k y v => ∃ hk : k ∈ K, ∃ b, y ∈ P.side b ∧
    ∃ z ∈ closedBall (0 : ℂ) 1, P.toBall b y = (P.figure b).node ⟨k, hk⟩ z ∧
      v = usedNodeCoord (usedSlots B J k) b (nodeChart (usedSlots B J k) z)
  have hrel : ∀ k y v v', rel k y v → rel k y v' → v = v' := by
    rintro k y _ _ ⟨hk, b, hb, z, hz, e, rfl⟩ ⟨_, c, hc, w, hw, e', rfl⟩
    simp only [hP] at e e'
    have he : ((blockFigure hJK hinj).node ⟨k, hk⟩ z : EuclideanSpace ℝ (Fin 3)) =
        (blockFigure hJK hinj).node ⟨k, hk⟩ w := by
      rw [← e, ← e', toBall_congr hJK hinj P hP hb hc]
    obtain rfl := (blockFigure hJK hinj).injOn_node _ hz hw (Subtype.ext he)
    by_cases hbc : b = c
    · rw [hbc]
    obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
    obtain ⟨-, s, hs, e''⟩ := mem_free_of_mem_both hJK hinj P hP hb hc
    rw [e] at e''
    refine usedNodeCoord_of_free hk ((bijOn_nodeChart _).mapsTo hz) ?_ b
    obtain rfl : s = planeToSphere (fingerPlace k (nodeChart (usedSlots B J k) z)) :=
      Subtype.ext e''
    exact (planeToSphere_mem_free_iff hJK hinj _).1 hs
  let rel' : Fin 10 → Y → Circle → Prop := fun j y v => ∃ hj : j ∈ J, ∃ b, y ∈ P.side b ∧
    ∃ p ∈ bandDomain, P.toBall b y = (P.figure b).band ⟨j, hj⟩ p ∧
      (v : ℂ) = ⟨p.2, sideSign b * √(1 - p.2 ^ 2)⟩
  have hrel' : ∀ j y v v', rel' j y v → rel' j y v' → v = v' := by
    rintro j y v v' ⟨hj, b, hb, p, hp, e, hv⟩ ⟨_, c, hc, q, hq, e', hv'⟩
    simp only [hP] at e e'
    have he : ((blockFigure hJK hinj).band ⟨j, hj⟩ p : EuclideanSpace ℝ (Fin 3)) =
        (blockFigure hJK hinj).band ⟨j, hj⟩ q := by
      rw [← e, ← e', toBall_congr hJK hinj P hP hb hc]
    obtain rfl := (blockFigure hJK hinj).injOn_band _ hp hq (Subtype.ext he)
    refine Subtype.ext (hv.trans (hv'.trans ?_).symm)
    by_cases hbc : b = c
    · rw [hbc]
    obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
    obtain ⟨-, s, hs, e''⟩ := mem_free_of_mem_both hJK hinj P hP hb hc
    rw [e] at e''
    rcases ((blockFigure hJK hinj).band_mem_free_iff hp).1 (Subtype.ext e'' ▸ hs) with h | h <;>
      rw [h] <;> simp
  refine ⟨fun k y => Classical.epsilon (rel k y), fun j y => Classical.epsilon (rel' j y),
    fun b k y hy z hz e => ?_, fun b j y hy p hp e => ?_⟩
  · have h : rel k y _ := ⟨k.2, b, hy, z, hz, e, rfl⟩
    exact hrel k y _ _ (Classical.epsilon_spec ⟨_, h⟩) h
  · have hn : ‖(⟨p.2, sideSign b * √(1 - p.2 ^ 2)⟩ : ℂ)‖ = 1 := by
      have : p.2 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 hp.2)
      rw [Complex.norm_def, sqrt_eq_one, Complex.normSq_apply]
      cases b <;> simp [sideSign] <;> rw [Real.mul_self_sqrt (by linarith)] <;> ring
    obtain ⟨v, hv⟩ : ∃ v : Circle, (v : ℂ) = ⟨p.2, sideSign b * √(1 - p.2 ^ 2)⟩ :=
      ⟨⟨_, mem_sphere_zero_iff_norm.2 hn⟩, rfl⟩
    have h : rel' j y v := ⟨j.2, b, hy, p, hp, e, hv⟩
    show ((Classical.epsilon (rel' j y) : Circle) : ℂ) = _
    rw [hrel' j y _ _ (Classical.epsilon_spec ⟨_, h⟩) h, hv]

/-- **The picture of a pair of balls with the figure of a block.** -/
theorem exists_usedPicture_of_ballPair [T2Space Y] {face : Fin 5 → Set Y}
    {faceCoord : Fin 5 → Y → ℂ × ℝ}
    {rim : Fin 10 → Set Y} {angle : Fin 10 → Y → Circle}
    (hface : ∀ k : {k // k ∈ K}, ∀ y ∈ P.support, (y ∈ face k ↔ y ∈ P.nodePart k))
    (hcoord : ∀ b (k : {k // k ∈ K}), ∀ y ∈ P.side b, ∀ z ∈ closedBall (0 : ℂ) 1,
      P.toBall b y = (P.figure b).node k z → faceCoord k y =
        usedNodeCoord (usedSlots B J k) b (nodeChart (usedSlots B J k) z))
    (hrim : ∀ j : {j // j ∈ J}, ∀ y ∈ P.support, (y ∈ rim j ↔ y ∈ P.bandPart j))
    (hangle : ∀ b (j : {j // j ∈ J}), ∀ y ∈ P.side b, ∀ p ∈ bandDomain,
      P.toBall b y = (P.figure b).band j p →
        (angle j y : ℂ) = ⟨p.2, sideSign b * √(1 - p.2 ^ 2)⟩) :
    ∃ (U : UsedPicture B K J P.support face faceCoord rim angle)
      (T : Bool → SphereThree ≃ₜ SphereThree),
      (∀ b, ∀ y ∈ P.side b, U.picture y = T b (halfLift b (P.toBall b y))) ∧
      (∀ b, T b SphereThree.northPole = SphereThree.northPole) ∧
      (∀ b (p : EuclideanSpace ℝ (Fin 3)), 25 ≤ p 1 → T b (toSphereThree p) = toSphereThree p) ∧
      ∀ b (j : {j // j ∈ J}), ∀ y ∈ P.side b, ∀ p ∈ bandDomain,
        P.toBall b y = (P.figure b).band j p →
          U.picture y = toSphereThree (ribbonTube (B.arc j)
            ((rimParam p).1, ⟨p.2, sideSign b * √(1 - p.2 ^ 2)⟩)) := by
  have hball : ∀ b, ∀ y ∈ P.side b, P.toBall b y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun b y hy => (P.bijOn_toBall b).mapsTo hy
  have hplane : ∀ b, ∀ y ∈ P.side b, ∀ x : ℝ × ℝ,
      halfLift b (P.toBall b y) = toSphereThree (planePoint x) ↔
        P.toBall b y = planeToSphere x := fun b y hy x =>
    ⟨fun h => (bijOn_halfLift b).injOn (hball b y hy) (sphere_subset_closedBall (planeToSphere x).2)
      (h.trans (halfLift_planeToSphere b x).symm),
      fun h => by rw [h]; exact halfLift_planeToSphere b x⟩
  have hnode : ∀ b (k : {k // k ∈ K}), ∀ y ∈ P.side b, (y ∈ face k ↔
      ∃ z ∈ closedBall (0 : ℂ) 1, P.toBall b y = (P.figure b).node k z) := fun b k y hy => by
    rw [hface k y (by cases b; exacts [.inr hy, .inl hy])]
    refine ⟨fun ⟨c, hc, z, hz, e⟩ => ⟨z, hz, ?_⟩, fun h => ⟨b, hy, h⟩⟩
    rw [toBall_congr hJK hinj P hP hy hc, e, hP, hP]
  have hband : ∀ b (j : {j // j ∈ J}), ∀ y ∈ P.side b, (y ∈ rim j ↔
      ∃ p ∈ bandDomain, P.toBall b y = (P.figure b).band j p) := fun b j y hy => by
    rw [hrim j y (by cases b; exacts [.inr hy, .inl hy])]
    refine ⟨fun ⟨c, hc, p, hp, e⟩ => ⟨p, hp, ?_⟩, fun h => ⟨b, hy, h⟩⟩
    rw [toBall_congr hJK hinj P hP hy hc, e, hP, hP]
  obtain ⟨U, T, hU, hT, hT', hplace⟩ := exists_usedPicture_of_halves (B := B) (K := K) (J := J)
    hJK hinj (Q := P.side) (φ := fun b y => halfLift b (P.toBall b y))
    (fun b => (P.isCompact_side b).isClosed)
    (fun b => (continuousOn_halfLift b).comp (P.continuousOn_toBall b) (hball b))
    (fun b => (bijOn_halfLift b).comp (P.bijOn_toBall b))
    (fun b y hy => by
      rw [P.mem_other_iff b y hy, hP, free_blockFigure]
      constructor
      · rintro ⟨s, rfl | ⟨x, hx, rfl⟩, e⟩
        · exact .inl (e ▸ halfLift_poleSphere b)
        · exact .inr ⟨x, hx, (hplane b y hy x).2 e.symm⟩
      · rintro (h | ⟨x, hx, h⟩)
        · exact ⟨_, mem_insert _ _, ((bijOn_halfLift b).injOn (hball b y hy)
            (sphere_subset_closedBall poleSphere.2)
            (h.trans (halfLift_poleSphere b).symm)).symm⟩
        · exact ⟨_, mem_insert_of_mem _ ⟨x, hx, rfl⟩, ((hplane b y hy x).1 h).symm⟩)
    (fun y hy => by
      obtain ⟨e, s, -, hs⟩ := mem_free_of_mem_both hJK hinj P hP (b := true) hy.1 hy.2
      refine (halfLift_eq_iff (hball _ _ hy.1) (hball _ _ hy.2)).2 ⟨e, ?_⟩
      rw [← hs]
      exact mem_sphere_zero_iff_norm.1 s.2)
    (face := face) (faceCoord := faceCoord) (rim := rim) (angle := angle)
    (fun b k hk y hy => by
      rw [hnode b ⟨k, hk⟩ y hy, blockNode_eq_image, hP]
      simp only [exists_mem_image]
      exact exists_congr fun z => and_congr_right fun _ => (hplane b y hy _).symm)
    (fun b k hk y hy x e => by
      obtain ⟨z, hz, ez⟩ := (hnode b ⟨k, hk⟩ y hy.1).1 hy.2
      rw [hcoord b ⟨k, hk⟩ y hy.1 z hz ez]
      rw [hP] at ez
      obtain rfl := injective_planeToSphere
        (Subtype.ext (((hplane b y hy.1 x).1 e).symm.trans ez))
      simp [fingerPlace])
    (fun b j hj y hy => by
      rw [hband b ⟨j, hj⟩ y hy, usedRim_eq_image (hJK j hj), ← bijOn_rimParam.image_eq,
        image_image, hP]
      simp only [exists_mem_image]
      exact exists_congr fun z => and_congr_right fun _ => (hplane b y hy _).symm)
    (fun b j hj y hy q hq e => by
      obtain ⟨p, hp, ep⟩ := (hband b ⟨j, hj⟩ y hy.1).1 hy.2
      rw [hangle b ⟨j, hj⟩ y hy.1 p hp ep]
      rw [hP] at ep
      have h := injective_planeToSphere (Subtype.ext (((hplane b y hy.1 _).1 e).symm.trans ep))
      obtain ⟨-, h'⟩ := hinj j hj j hj q (rimTime B j (rimParam p), (rimParam p).2)
        (by linarith [abs_le.2 hq.2])
        (show |(rimParam p).2| ≤ 3 / 2 by linarith [abs_le.2 (bijOn_rimParam.mapsTo hp).2]) h
      rw [h']
      rfl)
  refine ⟨U, T, hU, hT, hT', fun b j y hy p hp e => ?_⟩
  rw [hP] at e
  exact hplace b j j.2 _ (bijOn_rimParam.mapsTo hp) y hy ((hplane b y hy _).2 e)

end Canon.ShadowRow

end
