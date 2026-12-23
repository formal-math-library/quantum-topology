/-
The renumbered codes of a third move as copies of the move in the hole.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ApexReading
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MinimalSurfaces
import Canon.Bridge.Proofs.ClarkMorrisonWalker.NormalUnique

/-!
# The copies of a third move

Where a triangle on renumbered codes has as outer points those off the inner arcs of the hole and
slides each to its renamed point, the renumberings are hole copies both from the first diagram to
itself and to the second diagram.  At a normal state the two signs of the renumberings cancel.

## Main results

* `ClarkMorrisonWalker.IsHoleTriangle.isHoleCopy_keep`, `.isHoleCopy_slide`;
* `ClarkMorrisonWalker.IsHoleTriangle.copySign_normal`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace BarNatan

open ArcDiagram OrientedPlanarArcCode

/-- The darts kept. -/
def OrientedTangleDiagram.DartTransfer.refl {s : List Bool} (L : OrientedTangleDiagram s) :
    L.DartTransfer L where
  dart := Equiv.refl _
  pair_map x := by simp
  loops_eq := rfl

namespace OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)

theorem seamLoopTransfer_refl (γ : D.SeamLoop (withActive L T)) :
    seamLoopTransfer D (OrientedTangleDiagram.DartTransfer.refl L) T γ = γ := by
  have hid : ∀ z, seamTransfer (OrientedTangleDiagram.DartTransfer.refl L) T z = z := by
    rintro (x | ⟨i, (p | w)⟩)
    · rfl
    · rfl
    · cases i using Fin.cases <;> rfl
  obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
  refine Subtype.ext (Eq.symm ?_)
  exact hz.symm.trans ((congrArg _ (hid z)).symm.trans ((mk_eq_closedCurveEquiv_iff
    _ _ _ _ _ (seamTransfer_substArc D _ T) (seamTransfer_substSeam _ T) z γ).2 hz))

theorem loopTransfer_refl (k : Fin (D.composite (withActive L T) J ν hJ).arcs.loops) :
    loopTransfer D (OrientedTangleDiagram.DartTransfer.refl L) T
      (J := J) (ν := ν) (hJ := hJ) (J' := J) (ν' := ν) (hJ' := hJ) k = k := by
  refine (D.loopKind _ ν).injective
    ((D.loopKind_loopTransfer _ T J ν hJ J ν hJ k).trans ?_)
  generalize D.loopKind _ ν k = z
  rcases z with (l | ⟨i, l⟩) | γ
  · rfl
  · cases i using Fin.cases <;> rfl
  · exact congrArg Sum.inr (seamLoopTransfer_refl D T γ)

/-- Keeping the darts keeps every point. -/
theorem actPoint_refl
    (p : Canon.LinkHomology.MarkedPoint
      (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram) :
    D.actPoint (OrientedTangleDiagram.DartTransfer.refl L)
      (OrientedTangleDiagram.DartTransfer.refl L).dart T J ν hJ J ν hJ p = p := by
  rcases p with x | k
  · obtain ⟨⟨i, w⟩, rfl⟩ := D.slotOf_surjective (withActive L T) J ν hJ x
    rw [ClarkMorrisonWalker.actPoint_slotOf]
    refine congrArg (fun z => Sum.inl (D.slotOf (withActive L T) J ν hJ ⟨i, z⟩)) ?_
    cases i using Fin.cases <;> rfl
  · exact congrArg Sum.inr (loopTransfer_refl D T J ν hJ k)

end OrientedPlanarArcCode

end BarNatan

namespace Canon.ClarkMorrisonWalker.Triangle

open LinkHomology

variable {D D' : LinkDiagram} (U : Triangle D D')

/-- The numbering after the slide keeps the numbers. -/
theorem val_position_apply (x : Fin D.numCrossings) : (U.position x : ℕ) = x := by
  rcases U with M | M <;> rfl

variable {B : Finset (Fin D.numCrossings)}

/-- The normalised surface has minimal seams. -/
theorem isMinimalSeamSurface_normalSurface (hB : U.IsNormalState B) :
    IsMinimalSeamSurface U.position U.corners U.slideOuter B (B.image U.position)
      (U.normalSurface hB rfl) := by
  rcases U with M | M
  exacts [isMinimalSeamSurface_normal_three M hB, isMinimalSeamSurface_normal_mirrorThree M hB]

/-- At a normal state it is the only one. -/
theorem eq_normalSurface (hB : U.IsNormalState B)
    {f : DisorientedSurface (disorientedSmoothing D B)
      (disorientedSmoothing D' (B.image U.position))}
    (hf : IsMinimalSeamSurface U.position U.corners U.slideOuter B (B.image U.position) f) :
    f = U.normalSurface hB rfl := by
  rcases U with M | M
  exacts [eq_normalSurface_three M hB hf, eq_normalSurface_mirrorThree M hB hf]

end Canon.ClarkMorrisonWalker.Triangle

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode BarNatan.MovieStep
open BarNatan.OrientedTangleDiagram (triangle triangle' triangleTransfer)
open Canon.ClarkMorrisonWalker (IsOuterPoint pointEquiv)
open Triangle (corner apex heights)

namespace Triangle

variable (h : Equiv.Perm (Fin 3)) (a b c : Bool)

theorem isPositive_triangle (x : Fin 3) :
    decide ((triangle h a b c).sign x = 1) = (![a == b, a == c, b == c] x != heights h x) := by
  have hstart : ((triangle h a b c).start (Sum.inr ⟨x, (0 : Fin 4)⟩) ==
      (triangle h a b c).start (Sum.inr ⟨x, (1 : Fin 4)⟩)) = ![a == b, a == c, b == c] x :=
    (by decide +kernel : ∀ (a b c : Bool) (x : Fin 3),
      ((triangle 1 a b c).start (Sum.inr ⟨x, (0 : Fin 4)⟩) ==
        (triangle 1 a b c).start (Sum.inr ⟨x, (1 : Fin 4)⟩)) = ![a == b, a == c, b == c] x) a b c x
  unfold OrientedTangleDiagram.sign
  rw [hstart]
  show decide ((if (_ != heights h x) = true then (1 : ℤ) else -1) = 1) = _
  split_ifs with e <;> simp [e]

/-- The normal state: exchanging the crossings of the sliding strand keeps it, and at most one of
them is smoothed against the directions. -/
theorem normalState_facts :
    (∀ x, normalState h a b c (Equiv.swap (corner h 0) (corner h 1) x) = normalState h a b c x) ∧
      ¬(normalState h a b c (corner h 0) =
          decide ((triangle h a b c).sign (corner h 0) = 1) ∧
        normalState h a b c (corner h 1) =
          decide ((triangle h a b c).sign (corner h 1) = 1)) := by
  unfold normalState IsDisorientedLayer
  simp only [decide_not, isPositive_triangle]
  revert h a b c
  decide +kernel

end Triangle

variable {d : ℕ} {ss : Fin d → List Bool} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive (triangle h a b c) T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle h a b c) T))) ≃
    D.SeamLoop (withActive (triangle h a b c) T)}
  {hJ : D.IsRegionGluing (withActive (triangle h a b c) T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive (triangle' h a b c) T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive (triangle' h a b c) T))) ≃
    D.SeamLoop (withActive (triangle' h a b c) T)}
  {hJ' : D.IsRegionGluing (withActive (triangle' h a b c) T) J'}
  {P Q : Canon.LinkDiagram} (M : (firstRecord D T J ν hJ).linkCode.Relabelling P)
  (N : (secondRecord D T J' ν' hJ').linkCode.Relabelling Q)
  (U : Canon.ClarkMorrisonWalker.Triangle P Q)

/-- A triangle on copies of the two codes with the corners of the hole, the apex off the sliding
strand, whose outer points are those off the inner arcs, that slides each to its renamed point and
identifies crossings by position as the copies do up to exchanging the two other corners. -/
structure IsHoleFrame : Prop where
  a_eq : U.a = M.crossing (holeCorner D T J ν hJ 0)
  b_eq : U.b = M.crossing (holeCorner D T J ν hJ 1)
  c_eq : U.c = M.crossing (holeCorner D T J ν hJ 2)
  adjacent : (U.b : ℕ) = U.a + 1
  position_eq : ∀ x, U.position (M.crossing x) = N.crossing (triangleCrossing D T J ν hJ J' ν' hJ'
    (Equiv.swap (holeCorner D T J ν hJ 0) (holeCorner D T J ν hJ 1) x))
  outer_iff : ∀ p, IsOuterPoint U.sides (M.point p) ↔ IsOffInner D T J ν hJ p
  slide_eq : ∀ p, U.slide (M.point p) = N.point (D.actPoint (triangleTransfer h a b c)
    (triangleTransfer h a b c).dart T J ν hJ J' ν' hJ' p)

variable {M N U} (hU : IsHoleFrame M N U)
include hU

/-- The corners of the triangle are the crossings of the hole. -/
theorem IsHoleFrame.mem_corners_iff (k : Fin (firstRecord D T J ν hJ).numCrossings) :
    M.crossing k ∈ U.corners ↔ k ∈ holeCrossings D (L := triangle h a b c) T J ν hJ := by
  unfold Canon.ClarkMorrisonWalker.Triangle.corners
  rw [hU.a_eq, hU.b_eq, hU.c_eq, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    M.crossing.injective.eq_iff, M.crossing.injective.eq_iff, M.crossing.injective.eq_iff]
  constructor
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩
    rcases Triangle.corner_cases h x with rfl | rfl | rfl
    · exact .inr (.inr (congrArg (fun z : Fin 3 => holeIndex D (L := triangle h a b c) T J ν hJ z)
        (Triangle.corner_two h).symm))
    · exact .inl rfl
    · exact .inr (.inl rfl)

/-- **The first diagram to itself.** -/
theorem IsHoleFrame.isHoleCopy_keep :
    IsHoleCopy D (OrientedTangleDiagram.DartTransfer.refl (triangle h a b c)) T J ν hJ J ν hJ
      M M id U.corners U.keepOuter where
  join_iff p q := by
    constructor
    · rintro ⟨x, hx, hp, hq⟩
      obtain ⟨u, rfl⟩ := (pointEquiv M).surjective x
      refine ⟨u, (hU.outer_iff u).1 (Canon.ClarkMorrisonWalker.pointEquiv_apply M u ▸ hx),
        (pointEquiv M).injective.sumMap (pointEquiv M).injective hp,
        (pointEquiv M).injective.sumMap (pointEquiv M).injective (hq.trans ?_)⟩
      exact congrArg (fun z => Sum.inr (pointEquiv M z)) (D.actPoint_refl T J ν hJ u).symm
    · rintro ⟨u, hu, rfl, rfl⟩
      refine ⟨pointEquiv M u, (Canon.ClarkMorrisonWalker.pointEquiv_apply M u).symm ▸
        (hU.outer_iff u).2 hu, rfl, ?_⟩
      exact congrArg (fun z => Sum.inr (pointEquiv M z)) (D.actPoint_refl T J ν hJ u)
  mem_iff := hU.mem_corners_iff
  image_iff k := by rw [Set.image_id]; exact hU.mem_corners_iff k
  outside_eq _ _ := rfl

theorem IsHoleFrame.position_outsideIndex (j : Fin d) (y : Fin (T j).numCrossings) :
    U.position (M.crossing (outsideIndex D (L := triangle h a b c) T J ν hJ j y)) =
      N.crossing (outsideIndex D (L := triangle' h a b c) T J' ν' hJ' j y) := by
  rw [hU.position_eq, swap_holeCorner_outsideIndex, triangleCrossing_outsideIndex]

/-- Exchanging the two other corners, in the hole. -/
theorem IsHoleFrame.position_holeIndex (x : Fin 3) :
    U.position (M.crossing (holeIndex D (L := triangle h a b c) T J ν hJ x)) =
      N.crossing (holeIndex D (L := triangle' h a b c) T J' ν' hJ'
        (Equiv.swap (corner h 0) (corner h 1) x)) := by
  rw [hU.position_eq, Function.Injective.swap_apply
    (f := fun y : Fin 3 => holeIndex D (L := triangle h a b c) T J ν hJ y)
    (fun i j e => eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective e)).2)]
  exact congrArg N.crossing (triangleCrossing_holeCrossing D T J ν hJ J' ν' hJ' _)

/-- **The first diagram to the second.** -/
theorem IsHoleFrame.isHoleCopy_slide :
    IsHoleCopy D (triangleTransfer h a b c) T J ν hJ J' ν' hJ' M N U.position U.corners
      U.slideOuter where
  join_iff p q := by
    have hs : ∀ u, U.slide (pointEquiv M u) = pointEquiv N (D.actPoint (triangleTransfer h a b c)
        (triangleTransfer h a b c).dart T J ν hJ J' ν' hJ' u) := fun u => by
      rw [Canon.ClarkMorrisonWalker.pointEquiv_apply, Canon.ClarkMorrisonWalker.pointEquiv_apply]
      exact hU.slide_eq u
    constructor
    · rintro ⟨x, hx, hp, hq⟩
      obtain ⟨u, rfl⟩ := (pointEquiv M).surjective x
      exact ⟨u, (hU.outer_iff u).1 (Canon.ClarkMorrisonWalker.pointEquiv_apply M u ▸ hx),
        (pointEquiv M).injective.sumMap (pointEquiv N).injective hp,
        (pointEquiv M).injective.sumMap (pointEquiv N).injective
          (hq.trans (congrArg Sum.inr (hs u)))⟩
    · rintro ⟨u, hu, rfl, rfl⟩
      exact ⟨pointEquiv M u, (Canon.ClarkMorrisonWalker.pointEquiv_apply M u).symm ▸
        (hU.outer_iff u).2 hu, rfl, congrArg Sum.inr (hs u).symm⟩
  mem_iff := hU.mem_corners_iff
  image_iff k := by
    constructor
    · rintro ⟨z, hz, e⟩
      obtain ⟨z, rfl⟩ := M.crossing.surjective z
      obtain ⟨x, rfl⟩ := (hU.mem_corners_iff z).1 hz
      rw [hU.position_holeIndex] at e
      exact ⟨_, N.crossing.injective e⟩
    · rintro ⟨x, rfl⟩
      refine ⟨M.crossing (holeIndex D (L := triangle h a b c) T J ν hJ
        (Equiv.swap (corner h 0) (corner h 1) x)), (hU.mem_corners_iff _).2 ⟨_, rfl⟩, ?_⟩
      rw [hU.position_holeIndex, Equiv.swap_apply_self]
  outside_eq := hU.position_outsideIndex

omit hU in
/-- The renaming of the crossings keeps the numbers. -/
theorem val_triangleCrossing_apply (k : Fin (firstRecord D T J ν hJ).numCrossings) :
    (triangleCrossing D T J ν hJ J' ν' hJ' k : ℕ) = k := by
  by_cases hk : 3 ≤ (k : ℕ)
  · exact val_triangleCrossing D T J ν hJ J' ν' hJ' k hk
  obtain ⟨x, rfl⟩ : ∃ x, D.holeCrossing (L := triangle h a b c) T J ν hJ x = k :=
    ⟨⟨k, Nat.lt_of_not_le hk⟩, Fin.ext (D.val_holeCrossing (L := triangle h a b c) T J ν hJ _)⟩
  rw [triangleCrossing_holeCrossing]
  exact (D.val_holeCrossing (L := triangle' h a b c) T J' ν' hJ' x).trans
    (D.val_holeCrossing (L := triangle h a b c) T J ν hJ x).symm

omit hU in
/-- Exchanging two neighbours keeps the order of other pairs. -/
theorem swap_lt_swap_iff {n : ℕ} {A B p q : Fin n} (hAB : (B : ℕ) = A + 1)
    (hne : ¬(p = A ∧ q = B) ∧ ¬(p = B ∧ q = A)) :
    Equiv.swap A B p < Equiv.swap A B q ↔ p < q := by
  simp only [Fin.ext_iff] at hne
  rw [Fin.lt_def, Fin.lt_def, Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff] at * <;> omega

variable {u : (firstRecord D T J ν hJ).State} {w : (secondRecord D T J' ν' hJ').State}

/-- **At a normal state the signs of the two copies cancel.** -/
theorem IsHoleFrame.copySign_normal
    (hw : ∀ k, w (triangleCrossing D T J ν hJ J' ν' hJ' k) =
      u (Equiv.swap (holeCorner D T J ν hJ 0) (holeCorner D T J ν hJ 1) k))
    (hu : pieceState (withActive (triangle h a b c) T) u 0 = Triangle.normalState h a b c) :
    copySign M N u w = 1 := by
  obtain ⟨hswap, hone⟩ := Triangle.normalState_facts h a b c
  have hu' : ∀ x : Fin 3, u (holeIndex D (L := triangle h a b c) T J ν hJ x) =
      Triangle.normalState h a b c x := congrFun hu
  have hfix : ∀ k, u (Equiv.swap (holeCorner D T J ν hJ 0) (holeCorner D T J ν hJ 1) k) = u k := by
    refine (forall_crossing (hJ := hJ)).2 ⟨fun x => ?_, fun j y => ?_⟩
    · rw [Function.Injective.swap_apply
        (f := fun y : Fin 3 => holeIndex D (L := triangle h a b c) T J ν hJ y)
        (fun i j e => eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective e)).2), hu', hu', hswap]
    · rw [swap_holeCorner_outsideIndex]
  have hdis : ∀ k,
      Canon.ClarkMorrisonWalker.IsDisorientedAt (secondRecord D T J' ν' hJ').linkCode
          ((secondRecord D T J' ν' hJ').stateSet w)
          (triangleCrossing D T J ν hJ J' ν' hJ' k) ↔
        Canon.ClarkMorrisonWalker.IsDisorientedAt (firstRecord D T J ν hJ).linkCode
          ((firstRecord D T J ν hJ).stateSet u) k := fun k => by
    unfold Canon.ClarkMorrisonWalker.IsDisorientedAt
    rw [isPositive_triangleCrossing, congrFun ((secondRecord D T J' ν' hJ').decide_mem_stateSet w),
      congrFun ((firstRecord D T J ν hJ).decide_mem_stateSet u), hw, hfix]
  have hset : Finset.univ.filter (Canon.ClarkMorrisonWalker.IsDisorientedAt
      (secondRecord D T J' ν' hJ').linkCode ((secondRecord D T J' ν' hJ').stateSet w)) =
      (Finset.univ.filter (Canon.ClarkMorrisonWalker.IsDisorientedAt
        (firstRecord D T J ν hJ).linkCode ((firstRecord D T J ν hJ).stateSet u))).image
          (triangleCrossing D T J ν hJ J' ν' hJ') := by
    ext k
    obtain ⟨k, rfl⟩ := (triangleCrossing D T J ν hJ J' ν' hJ').surjective k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      (triangleCrossing D T J ν hJ J' ν' hJ').injective.mem_finset_image]
    exact hdis k
  unfold copySign Canon.LinkHomology.MovieStep.relabelSign
  rw [← pow_add, hset]
  refine Even.neg_one_pow ⟨Canon.LinkHomology.inversionsOn M.crossing
    (Finset.univ.filter (Canon.ClarkMorrisonWalker.IsDisorientedAt
      (firstRecord D T J ν hJ).linkCode ((firstRecord D T J ν hJ).stateSet u))),
    congrArg (_ + ·) ?_⟩
  unfold Canon.LinkHomology.inversionsOn
  refine (Finset.sum_image (triangleCrossing D T J ν hJ J' ν' hJ').injective.injOn).trans ?_
  refine Finset.sum_congr rfl fun x hx => ?_
  refine (Finset.sum_image (triangleCrossing D T J ν hJ J' ν' hJ').injective.injOn).trans ?_
  refine Finset.sum_congr rfl fun y hy => ?_
  have hval : ∀ z, (N.crossing (triangleCrossing D T J ν hJ J' ν' hJ' z) : ℕ) =
      Equiv.swap U.a U.b (M.crossing z) := fun z => by
    rw [hU.a_eq, hU.b_eq, M.crossing.injective.swap_apply]
    refine Eq.trans ?_ (U.val_position_apply _)
    rw [hU.position_eq]
    exact congrArg (fun t => (N.crossing (triangleCrossing D T J ν hJ J' ν' hJ' t) : ℕ))
      (Equiv.swap_apply_self _ _ z).symm
  refine if_congr (and_congr ?_ ?_) rfl rfl
  · rw [Fin.lt_def, Fin.lt_def, val_triangleCrossing_apply, val_triangleCrossing_apply]
  · rw [Fin.lt_def, hval, hval, ← Fin.lt_def]
    refine swap_lt_swap_iff hU.adjacent ?_
    have hd : ∀ i : Fin 3, Canon.ClarkMorrisonWalker.IsDisorientedAt
        (firstRecord D T J ν hJ).linkCode ((firstRecord D T J ν hJ).stateSet u)
        (holeCorner D T J ν hJ i) → Triangle.normalState h a b c (corner h i) =
          decide ((triangle h a b c).sign (corner h i) = 1) := fun i hi =>
      (hu' _).symm.trans ((isDisorientedAt_hole_iff D (L := triangle h a b c) T J ν hJ u _).1 hi)
    have hx' := (Finset.mem_filter.1 hx).2
    have hy' := (Finset.mem_filter.1 hy).2
    rw [hU.a_eq, hU.b_eq, M.crossing.injective.eq_iff, M.crossing.injective.eq_iff,
      M.crossing.injective.eq_iff, M.crossing.injective.eq_iff]
    refine ⟨?_, ?_⟩ <;> rintro ⟨rfl, rfl⟩
    exacts [hone ⟨hd 0 hy', hd 1 hx'⟩, hone ⟨hd 0 hx', hd 1 hy'⟩]

end ClarkMorrisonWalker

end
