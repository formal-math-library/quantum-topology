/-
Pictures made of the two halves of the sphere.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.HalfBall
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeTurn.Mirror
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Surface.PlaneChartsDomain

/-!
# Pictures in two halves

The picture of a block is, on each of two balls, a lift to a half of the sphere followed by a
motion that fixes the points high above the cones.  So its pictured part has a connected inside,
a point high over the plane is inside, and exchanging the halves reverses orientation.

## Main definitions

* `Canon.ShadowRow.IsHalvedPicture`: the pictures in two halves.

## Main results

* `Canon.ShadowRow.IsHalvedPicture.isPreconnected_interior`: the inside is connected;
* `Canon.ShadowRow.IsHalvedPicture.preserves_exchange`: exchanged halves reverse orientation.
-/

open Set Metric Function Filter Topology Real
open scoped Manifold
open Canon.CraneYetter

noncomputable section

namespace Canon.ShadowRow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A map `pic` of `R` made of two balls, the ball `b` lifted to the half `xor b flip` of the
sphere and then moved, keeping the points high above the cones. -/
structure IsHalvedPicture {X : Type*} [TopologicalSpace X] (pic : X → SphereThree) (R : Set X)
    (side : Bool → Set X) (ball : Bool → X → E3) (flip : Bool) : Prop where
  eq_union : R = side true ∪ side false
  isCompact : ∀ b, IsCompact (side b)
  continuousOn : ∀ b, ContinuousOn (ball b) (side b)
  bijOn : ∀ b, BijOn (ball b) (side b) (closedBall 0 1)
  exists_fixing : ∃ T : Bool → SphereThree ≃ₜ SphereThree,
    (∀ b, T b SphereThree.northPole = SphereThree.northPole) ∧
    (∀ b (p : E3), 25 ≤ p 1 → T b (toSphereThree p) = toSphereThree p) ∧
    ∀ b, ∀ y ∈ side b, pic y = T b (halfLift (xor b flip) (ball b y))

/-- The reflection of space in the plane of the blocks. -/
def planeFlip : E3 →L[ℝ] E3 := scaleAxes ![1, 1, -1]

theorem planeFlip_planeFlip (p : E3) : planeFlip (planeFlip p) = p := by
  ext i
  fin_cases i <;> simp [planeFlip]

/-- The other lift of a point is the reflection of its lift. -/
theorem halfLift_not {c : Bool} {x : E3} {p : E3} (hx : x ∈ closedBall (0 : E3) 1)
    (h : halfLift c x = toSphereThree p) : halfLift (!c) x = toSphereThree (planeFlip p) := by
  have hp : toSphereThree p ∈ halfSphere c := h ▸ (bijOn_halfLift c).mapsTo hx
  rw [toSphereThree_mem_halfSphere] at hp
  have hq : toSphereThree (planeFlip p) ∈ halfSphere (!c) := by
    rw [toSphereThree_mem_halfSphere]
    cases c <;> simp [planeFlip, sideSign] at hp ⊢ <;> linarith
  rw [← halfLift_halfProj hq]
  congr 1
  rw [← halfProj_halfLift c hx, h]
  have hl : sqLength (planeFlip p) = sqLength p := by
    simp [sqLength, planeFlip]
  ext i
  fin_cases i <;> simp [halfProj, toSphereThree, SphereThree.mk', hl] <;> simp [planeFlip]

/-- Read on the sphere the reflection reverses orientation. -/
theorem reverses_onSphere_planeFlip (p : E3) :
    IsTopologicallyOrientationPreservingAt (ManifoldOrientation.sphere 3)
      (-ManifoldOrientation.sphere 3) (onSphere planeFlip) (toSphereThree p) := by
  have hs : IsTopologicallyOrientationPreserving (standardOrientation 3)
      (ManifoldOrientation.sphere 3) toSphereThree :=
    isTopologicallyOrientationPreserving_of_mdifferentiable
      (contMDiff_toSphereThree.mdifferentiable (by simp)) preservesOrientationAt_toSphereThree
  have hd : planeFlip.det = -1 := by simp [planeFlip, det_scaleAxes]
  have hi : Injective planeFlip := LeftInverse.injective planeFlip_planeFlip
  have h := isTopologicallyOrientationPreservingAt_of_det planeFlip.continuous hi (p := p)
    planeFlip.hasFDerivAt (by rw [hd]; norm_num)
  rw [if_neg (by rw [hd]; norm_num)] at h
  exact isTopologicallyOrientationPreservingAt_onSphere isOpen_univ
    planeFlip.continuous.continuousOn hi.injOn (mem_univ p) (hs.at _).neg h

namespace IsHalvedPicture

section

variable {X : Type*} [TopologicalSpace X] {pic pic' : X → SphereThree} {R : Set X}
  {side : Bool → Set X} {ball : Bool → X → E3} {flip : Bool}

/-- The two balls renamed. -/
theorem exchange (h : IsHalvedPicture pic R (fun b => side (!b)) (fun b => ball (!b)) flip) :
    IsHalvedPicture pic R side ball (!flip) := by
  obtain ⟨T, hn, hT, hpic⟩ := h.exists_fixing
  refine ⟨?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => T (!b), fun b => hn _,
    fun b => hT _, fun b y hy => ?_⟩
  · rw [h.eq_union]; exact union_comm _ _
  · simpa using h.isCompact (!b)
  · simpa using h.continuousOn (!b)
  · simpa using h.bijOn (!b)
  · have h' := hpic (!b) y (by simpa using hy)
    simp only [Bool.not_not] at h'
    rw [h']
    congr 2
    cases b <;> cases flip <;> rfl

/-- A motion fixing the high points keeps a picture in halves. -/
theorem moved (h : IsHalvedPicture pic R side ball flip) (M : SphereThree ≃ₜ SphereThree)
    (hn : M SphereThree.northPole = SphereThree.northPole)
    (hM : ∀ p : E3, 25 ≤ p 1 → M (toSphereThree p) = toSphereThree p)
    (heq : ∀ y ∈ R, pic' y = M (pic y)) : IsHalvedPicture pic' R side ball flip := by
  obtain ⟨T, hTn, hT, hpic⟩ := h.exists_fixing
  refine ⟨h.eq_union, h.isCompact, h.continuousOn, h.bijOn, fun b => (T b).trans M,
    fun b => ?_, fun b p hp => ?_, fun b y hy => ?_⟩
  · rw [Homeomorph.trans_apply, hTn, hn]
  · rw [Homeomorph.trans_apply, hT b p hp, hM p hp]
  · rw [Homeomorph.trans_apply, heq y (by rw [h.eq_union]; cases b; exacts [.inr hy, .inl hy]),
      hpic b y hy]

/-- Read along a continuous injective map of a compact space onto a set that holds the part. -/
theorem comap [T2Space X] {X' : Type*} [TopologicalSpace X'] [CompactSpace X'] {e : X' → X}
    (h : IsHalvedPicture pic R side ball flip) (he : Continuous e) (hei : Injective e)
    (hR : R ⊆ range e) :
    IsHalvedPicture (pic ∘ e) (e ⁻¹' R) (fun b => e ⁻¹' side b) (fun b => ball b ∘ e) flip := by
  obtain ⟨T, hn, hT, hpic⟩ := h.exists_fixing
  have hsub : ∀ b, side b ⊆ range e := fun b y hy =>
    hR (by rw [h.eq_union]; cases b; exacts [.inr hy, .inl hy])
  refine ⟨by rw [h.eq_union]; rfl,
    fun b => ((h.isCompact b).isClosed.preimage he).isCompact,
    fun b => (h.continuousOn b).comp he.continuousOn fun y hy => hy,
    fun b => (h.bijOn b).comp ⟨fun y hy => hy, hei.injOn, fun y hy => ?_⟩,
    T, hn, hT, fun b y hy => hpic b (e y) hy⟩
  obtain ⟨x, rfl⟩ := hsub b hy
  exact ⟨x, hy, rfl⟩

end

variable {Y : ClosedOrientedManifold 3} {pic pic' : Y.carrier → SphereThree} {R : Set Y.carrier}
  {side : Bool → Set Y.carrier} {ball : Bool → Y.carrier → E3} {flip flip' : Bool}

theorem side_subset (h : IsHalvedPicture pic R side ball flip) (b : Bool) : side b ⊆ R := by
  rw [h.eq_union]; cases b; exacts [subset_union_right, subset_union_left]

theorem isCompact_part (h : IsHalvedPicture pic R side ball flip) : IsCompact R :=
  h.eq_union ▸ (h.isCompact true).union (h.isCompact false)

/-- The inverse of a ball, open on the open ball. -/
theorem exists_inverse [Nonempty Y.carrier] (h : IsHalvedPicture pic R side ball flip) (b : Bool) :
    ∃ g : E3 → Y.carrier, ContinuousOn g (closedBall 0 1) ∧
      BijOn g (closedBall 0 1) (side b) ∧ InvOn g (ball b) (side b) (closedBall 0 1) ∧
      ∀ W ⊆ Metric.ball (0 : E3) 1, IsOpen W → IsOpen (g '' W) := by
  have hinv : InvOn (invFunOn (ball b) (side b)) (ball b) (side b) (closedBall 0 1) :=
    (h.bijOn b).invOn_invFunOn
  have hc : ContinuousOn (invFunOn (ball b) (side b)) (closedBall 0 1) := by
    rw [← (h.bijOn b).image_eq]
    exact Jordan.continuousOn_invFunOn (h.isCompact b) (h.continuousOn b) (h.bijOn b).injOn
  refine ⟨_, hc, (h.bijOn b).symm hinv.symm, hinv, fun W hW hWo => ?_⟩
  exact Brouwer.isOpen_image_of_injOn_of_charts rfl
    (fun x => ⟨OpenPartialHomeomorph.refl E3, mem_univ x⟩)
    (fun y => ⟨chartAt E3 y, mem_chart_source E3 y⟩) hWo
    (hc.mono (hW.trans ball_subset_closedBall))
    (((h.bijOn b).symm hinv.symm).injOn.mono (hW.trans ball_subset_closedBall))

/-- A point high over the plane is pictured inside, on both balls. -/
theorem exists_mem_interior_high (h : IsHalvedPicture pic R side ball flip)
    (hc : ContinuousOn pic R) (hi : InjOn pic R) :
    ∃ y ∈ interior R, pic y = toSphereThree !₂[0, 26, 0] ∧ ∀ b, y ∈ side b := by
  obtain ⟨T, -, hT, hpic⟩ := h.exists_fixing
  set q : E3 := !₂[0, 26, 0] with hq
  have hq1 : (25 : ℝ) ≤ q 1 := by norm_num [hq]
  -- every high point of the sphere is in the picture
  have hmem : ∀ p : E3, 25 ≤ p 1 → ∀ c, toSphereThree p ∈ halfSphere c →
      ∃ y ∈ side (xor c flip), pic y = toSphereThree p := by
    intro p hp c hpc
    obtain ⟨x, hx, hxe⟩ := (bijOn_halfLift c).surjOn hpc
    obtain ⟨y, hy, rfl⟩ := (h.bijOn (xor c flip)).surjOn hx
    refine ⟨y, hy, ?_⟩
    rw [hpic _ y hy, Bool.xor_assoc, Bool.xor_self, Bool.xor_false, hxe, hT _ p hp]
  have hqb : ∀ b, ∃ y ∈ side b, pic y = toSphereThree q := fun b => by
    have := hmem q hq1 (xor b flip) (toSphereThree_mem_halfSphere.2 (by simp [hq]))
    rwa [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at this
  obtain ⟨y, hy, hye⟩ := hqb true
  refine ⟨y, ?_, hye, fun b => ?_⟩
  · -- the inverse of the picture is open over the high points
    have : Nonempty Y.carrier := ⟨y⟩
    set W : Set SphereThree := toSphereThree '' {p | 25 < p 1}
    have hWo : IsOpen W := isOpen_image_toSphereThree (isOpen_lt continuous_const (by fun_prop))
    have hW : W ⊆ pic '' R := by
      rintro _ ⟨p, hp : 25 < p 1, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c, toSphereThree p ∈ halfSphere c := by
        simp only [toSphereThree_mem_halfSphere]
        rcases le_total 0 (p 2) with h2 | h2
        exacts [⟨true, by simp [sideSign, h2]⟩, ⟨false, by simp [sideSign, h2]⟩]
      obtain ⟨z, hz, hze⟩ := hmem p hp.le c hc
      exact ⟨z, h.side_subset _ hz, hze⟩
    have hg : ContinuousOn (invFunOn pic R) W :=
      (Jordan.continuousOn_invFunOn h.isCompact_part hc hi).mono hW
    have hgo : IsOpen (invFunOn pic R '' W) := Brouwer.isOpen_image_of_injOn_of_charts rfl
      (fun x => ⟨chartAt E3 x, mem_chart_source E3 x⟩)
      (fun x => ⟨chartAt E3 x, mem_chart_source E3 x⟩) hWo hg
      fun a ha a' ha' e => by rw [← invFunOn_eq (hW ha), e, invFunOn_eq (hW ha')]
    refine interior_maximal ?_ hgo ⟨pic y, hye ▸ ⟨q, by norm_num [hq], rfl⟩,
      hi.leftInvOn_invFunOn (h.side_subset _ hy)⟩
    rintro _ ⟨a, ha, rfl⟩
    exact invFunOn_mem (hW ha)
  · obtain ⟨z, hz, hze⟩ := hqb b
    rwa [hi (h.side_subset _ hy) (h.side_subset _ hz) (hye.trans hze.symm)]

/-- **The inside of a picture in halves is connected.** -/
theorem isPreconnected_interior (h : IsHalvedPicture pic R side ball flip)
    (hc : ContinuousOn pic R) (hi : InjOn pic R) : IsPreconnected (interior R) := by
  obtain ⟨y, hy, -, hyb⟩ := h.exists_mem_interior_high hc hi
  have : Nonempty Y.carrier := ⟨y⟩
  choose g hgc hg _ hgo using h.exists_inverse
  let D : Bool → Set Y.carrier := fun b => g b '' Metric.ball 0 1
  have hcl : ∀ b, side b ⊆ closure (D b) := fun b => by
    rw [← (hg b).image_eq, ← closure_ball (0 : E3) one_ne_zero]
    exact ContinuousOn.image_closure (by rw [closure_ball (0 : E3) one_ne_zero]; exact hgc b)
  have hD : ∀ b, D b ⊆ interior R := fun b => interior_maximal
    ((image_mono ball_subset_closedBall).trans ((hg b).image_eq.subset.trans (h.side_subset b)))
    (hgo b _ Subset.rfl isOpen_ball)
  have hpc : ∀ b, IsPreconnected (insert y (D b)) := fun b =>
    ((convex_ball (0 : E3) 1).isPreconnected.image _
      ((hgc b).mono ball_subset_closedBall)).subset_closure (subset_insert _ _)
      (insert_subset (hcl b (hyb b)) subset_closure)
  refine ((hpc true).union y (mem_insert _ _) (mem_insert _ _) (hpc false)).subset_closure
    (union_subset (insert_subset hy (hD true)) (insert_subset hy (hD false))) fun z hz => ?_
  have hzR := interior_subset hz
  rw [h.eq_union] at hzR
  rw [closure_union]
  exact hzR.imp (fun h' => closure_mono (subset_insert _ _) (hcl _ h'))
    fun h' => closure_mono (subset_insert _ _) (hcl _ h')

/-- On an open set inside two pictures of the same balls differ by nothing or by the reflection,
as the halves are the same or exchanged. -/
theorem exists_eventuallyEq (h : IsHalvedPicture pic R side ball flip)
    (h' : IsHalvedPicture pic' R side ball flip') :
    ∃ a ∈ interior R, ∃ p : E3, pic a = toSphereThree p ∧
      (flip = flip' → pic =ᶠ[𝓝 a] pic') ∧
      (flip ≠ flip' → onSphere planeFlip ∘ pic =ᶠ[𝓝 a] pic') := by
  obtain ⟨T, -, hT, hpic⟩ := h.exists_fixing
  obtain ⟨T', -, hT', hpic'⟩ := h'.exists_fixing
  set c := xor true flip
  set p₀ : E3 := !₂[0, 26, sideSign c] with hp₀
  have hp₀c : toSphereThree p₀ ∈ halfSphere c :=
    toSphereThree_mem_halfSphere.2 (by rw [hp₀]; generalize c = d; cases d <;> simp [sideSign])
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ ∈ side true ∧ ball true y₀ = halfProj (toSphereThree p₀) :=
    (h.bijOn true).surjOn (halfProj_mem _)
  have : Nonempty Y.carrier := ⟨y₀⟩
  obtain ⟨g, hgc, hg, hinv, hgo⟩ := h.exists_inverse true
  set W : Set E3 := Metric.ball 0 1 ∩ halfLift c ⁻¹' (toSphereThree '' {p | 25 < p 1}) with hW
  have hWo : IsOpen W := ((continuousOn_halfLift c).mono ball_subset_closedBall).isOpen_inter_preimage
    isOpen_ball (isOpen_image_toSphereThree (isOpen_lt continuous_const (by fun_prop)))
  have hx₀ : halfProj (toSphereThree p₀) ∈ W := by
    refine ⟨?_, p₀, by norm_num [hp₀], (halfLift_halfProj hp₀c).symm⟩
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (halfProj_mem _)) fun hn => ?_
    have h2 := sq_height (toSphereThree p₀)
    rw [hn] at h2
    have hne : (toSphereThree p₀).1 2 ≠ 0 := by
      simp [toSphereThree, SphereThree.mk', hp₀, (sqLength_add_one_pos _).ne']
      generalize c = d
      cases d <;> simp [sideSign]
    exact hne (pow_eq_zero_iff two_ne_zero |>.1 (by rw [h2]; ring))
  have hgW : IsOpen (g '' W) := hgo W inter_subset_left hWo
  have hWsub : g '' W ⊆ side true :=
    (image_mono (inter_subset_left.trans ball_subset_closedBall)).trans hg.image_eq.subset
  have key : ∀ y ∈ g '' W, ∃ p : E3, 25 < p 1 ∧ pic y = toSphereThree p ∧
      (flip = flip' → pic' y = toSphereThree p) ∧
      (flip ≠ flip' → pic' y = toSphereThree (planeFlip p)) := by
    rintro y ⟨x, hxW, rfl⟩
    have hx : x ∈ closedBall (0 : E3) 1 := ball_subset_closedBall hxW.1
    obtain ⟨p, hp : 25 < p 1, hpe⟩ := hxW.2
    have hy := hWsub (mem_image_of_mem g hxW)
    refine ⟨p, hp, ?_, fun e => ?_, fun e => ?_⟩
    · rw [hpic true _ hy, hinv.2 hx, ← hpe, hT _ p hp.le]
    · rw [hpic' true _ hy, hinv.2 hx, ← e, ← hpe, hT' _ p hp.le]
    · rw [hpic' true _ hy, hinv.2 hx,
        show xor true flip' = !c by revert e; cases flip <;> cases flip' <;> simp [c],
        halfLift_not hx hpe.symm, hT' _ _ (by simp [planeFlip]; linarith)]
  refine ⟨g (halfProj (toSphereThree p₀)),
    interior_maximal (hWsub.trans (h.side_subset true)) hgW (mem_image_of_mem g hx₀), ?_⟩
  obtain ⟨p, -, hpa, -⟩ := key _ (mem_image_of_mem g hx₀)
  have hn := hgW.mem_nhds (mem_image_of_mem g hx₀)
  refine ⟨p, hpa, fun e => eventually_of_mem hn fun y hy => ?_,
    fun e => eventually_of_mem hn fun y hy => ?_⟩ <;> obtain ⟨r, -, h1, h2, h3⟩ := key y hy
  · rw [h1, h2 e]
  · rw [comp_apply, h1, onSphere_toSphereThree, h3 e]

/-- **Exchanged halves reverse orientation**, and halves kept keep it. -/
theorem preserves_exchange (h : IsHalvedPicture pic R side ball flip)
    (h' : IsHalvedPicture pic' R side ball flip') (hc : ContinuousOn pic R) (hi : InjOn pic R)
    (hc' : ContinuousOn pic' R) (hi' : InjOn pic' R) {o : ManifoldOrientation (𝓡 3) Y.carrier}
    (hpos : ∀ y ∈ interior R, IsTopologicallyOrientationPreservingAt
      (bif xor flip flip' then -o else o) (ManifoldOrientation.sphere 3) pic y) :
    ∀ y ∈ interior R, IsTopologicallyOrientationPreservingAt o (ManifoldOrientation.sphere 3)
      pic' y := by
  obtain ⟨a, ha, p, hpa, hsame, hflip⟩ := h.exists_eventuallyEq h'
  refine fun y hy => IsTopologicallyOrientationPreservingAt.of_isPreconnected isOpen_interior
    (h'.isPreconnected_interior hc' hi') (hc'.mono interior_subset) (hi'.mono interior_subset)
    ha hy ?_
  have h1 := hpos a ha
  by_cases e : flip = flip'
  · rw [e, Bool.xor_self, cond_false] at h1
    exact h1.congr (hsame e)
  · rw [show xor flip flip' = true by revert e; cases flip <;> cases flip' <;> simp,
      cond_true] at h1
    have h2 : IsTopologicallyOrientationPreservingAt (-o) (-ManifoldOrientation.sphere 3)
        (onSphere planeFlip ∘ pic) a := by
      set U := interior R ∩ pic ⁻¹' (toSphereThree '' univ)
      refine (isTopologicallyOrientationPreservingAt_comp_iff isOpen_interior ha
        (hc.mono interior_subset) (hi.mono interior_subset) (isOpen_image_toSphereThree isOpen_univ)
        (hpa ▸ mem_image_of_mem _ (mem_univ p)) (continuousOn_onSphere planeFlip.continuous.continuousOn)
        (injOn_onSphere (LeftInverse.injective planeFlip_planeFlip).injOn) h1).2 ?_
      rw [hpa]
      exact reverses_onSphere_planeFlip p
    have h3 := h2.neg
    rw [neg_neg, neg_neg] at h3
    exact h3.congr (hflip e)

end IsHalvedPicture

end Canon.ShadowRow

end
