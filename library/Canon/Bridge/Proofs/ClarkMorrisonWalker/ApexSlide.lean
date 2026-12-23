/-
The slide and the joins of a third move inside a diagram.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ApexFrame
import Canon.Bridge.Proofs.ClarkMorrisonWalker.JoinClasses
import Canon.Bridge.Proofs.ClarkMorrisonWalker.StandardSlide
import Canon.Bridge.Proofs.ClarkMorrisonWalker.SeamStrands

/-!
# The slide and the joins of a third move

An interaction without joins of its own joins, up to the places, each point off the inner arcs of
the hole to its renamed point.  At a third move these points are those off the sides of the
triangle named at the apex, and the renamed point is where they slide.

## Main results

* `ClarkMorrisonWalker.stateSurface_actJoin`: the joins may be replaced by the outer joins;
* `ClarkMorrisonWalker.actPoint_eq_slide`, `isOffSides_apexTriangle_iff`: those of a third move.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Canon.ClarkMorrisonWalker

open LinkHomology Sum

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {join : EndPoint D D' → EndPoint D D' → Prop}

/-- Joined points are in one class. -/
theorem regionPoints_of_join {z z' : EndPoint D D'} (h : join z z') :
    regionPoints B B' join z z' :=
  .rel _ _ (.inr (.inr ⟨z, z', isEndAt_iff.2 rfl, isEndAt_iff.2 rfl, h⟩))

/-- Points at one place after the movie are in one class. -/
theorem regionPoints_of_samePlace {P Q : MarkedPoint D'.toUnorientedDiagram}
    (h : D'.SamePlace P Q) : regionPoints B B' join (inr P) (inr Q) := by
  rcases h with rfl | ⟨x, rfl, rfl⟩
  · exact Setoid.refl' _ _
  · exact .rel _ _ (.inr (.inl ⟨_, _, rfl, rfl, Setoid.symm' _ (cutSetoid_edge x)⟩))

end Canon.ClarkMorrisonWalker

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode BarNatan.MovieStep
open BarNatan.OrientedTangleDiagram (triangle triangle' triangleTransfer numCrossings_triangle)
open Canon.LinkHomology (MarkedPoint)

section General

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (φ : L.DartTransfer L')
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- The point is no dart on an arc between two crossings of the hole. -/
abbrev IsOffInner
    (p : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram) : Prop :=
  ∀ x, p = D.holePoint T J ν hJ x → ∃ k, L.arcs.pair (Sum.inr x) = Sum.inl k

/-- The renamed slot of a dart. -/
theorem actPoint_slotOf (i : Fin (d + 1)) (w : Σ _ : Fin (withActive L T i).numCrossings, Fin 4) :
    D.actPoint φ φ.dart T J ν hJ J' ν' hJ' (Sum.inl (D.slotOf (withActive L T) J ν hJ ⟨i, w⟩)) =
      Sum.inl (D.slotOf (withActive L' T) J' ν' hJ' ⟨i, pieceDart φ.dart T i w⟩) :=
  D.actPoint_dartSlot φ φ.dart T J ν hJ J' ν' hJ' i w.1 w.2

/-- The renamed circle. -/
theorem actPoint_inr (k : Fin (D.composite (withActive L T) J ν hJ).arcs.loops) :
    D.actPoint φ φ.dart T J ν hJ J' ν' hJ' (Sum.inr k) = Sum.inr (loopTransfer D φ T (J := J)
      (ν := ν) (hJ := hJ) (J' := J') (ν' := ν') (hJ' := hJ') k) :=
  rfl

/-- Off the inner arcs, read on a slot. -/
theorem isOffInner_slotOf_iff (y : Σ i, Σ _ : Fin (withActive L T i).numCrossings, Fin 4) :
    IsOffInner D T J ν hJ (Sum.inl (D.slotOf (withActive L T) J ν hJ y)) ↔
      ∀ x, y = ⟨0, x⟩ → ∃ k, L.arcs.pair (Sum.inr x) = Sum.inl k :=
  ⟨fun h x e => h x (e ▸ rfl), fun h x e => h x
    (D.slotOf_injective (withActive L T) J ν hJ (Sum.inl_injective e))⟩

/-- A joined point is off the inner arcs of the hole. -/
theorem isOffInner_of_actJoin {p} {q}
    (h : ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) (Sum.inl (codePoint _ p)) q) :
    IsOffInner D T J ν hJ p := by
  rintro x rfl
  rcases h with ⟨u, v, z, hu, -, hp, -⟩ | ⟨y, hy, -⟩ | ⟨_, _, hf, -, -⟩
  · obtain rfl := Sum.inl_injective hu
    rw [isAtMarkedPoint_iff] at hp
    refine D.exists_pair_inl_of_onCurve T (z := z) ?_
    exact Setoid.trans' _ ((D.samePlace_placePoint_inl_iff (withActive L T) J ν hJ _ _).1 hp)
      ((D.slotPlace_dartSlot (withActive L T) J ν hJ 0 x.1 x.2) ▸ Setoid.refl' _ _)
  · rw [outsidePoint_eq] at hy
    have e := (codePoint _).injective (Sum.inl_injective hy)
    rcases y with ⟨j, c, v⟩ | l | ⟨j, l⟩
    · have e' : (⟨0, x⟩ : Σ i, Σ _ : Fin (withActive L T i).numCrossings, Fin 4) =
          ⟨j.succ, c, v⟩ := D.slotOf_injective (withActive L T) J ν hJ (Sum.inl_injective e)
      exact absurd (congrArg Sigma.fst e').symm (Fin.succ_ne_zero j)
    · exact absurd e Sum.inl_ne_inr
    · exact absurd e Sum.inl_ne_inr
  · exact hf.elim

variable {a : (D.composite (withActive L T) J ν hJ).State}
  {a' : (D.composite (withActive L' T) J' ν' hJ').State}

include φ in
/-- **The surfaces with the joins of an interaction without joins of its own** are those with the
outer points joined to their renamed points. -/
theorem stateSurface_actJoin (h0 : L.arcs.loops = 0)
    {mate : CodeMark D T J ν hJ J' ν' hJ' a a' → CodeMark D T J ν hJ J' ν' hJ' a a'}
    (hm : Canon.ClarkMorrisonWalker.IsSeamPairing
      (S := Canon.ClarkMorrisonWalker.disorientedSmoothing
        (D.composite (withActive L T) J ν hJ).linkCode
        ((D.composite (withActive L T) J ν hJ).stateSet a))
      (T := Canon.ClarkMorrisonWalker.disorientedSmoothing
        (D.composite (withActive L' T) J' ν' hJ').linkCode
        ((D.composite (withActive L' T) J' ν' hJ').stateSet a')) mate) :
    Canon.ClarkMorrisonWalker.stateSurface hm (fun p q => ActJoin D T J ν hJ J' ν' hJ'
        (fun _ _ => False) (Sum.map (codePoint _) (codePoint _) p)
        (Sum.map (codePoint _) (codePoint _) q)) =
      Canon.ClarkMorrisonWalker.stateSurface hm (outerJoin D φ T J ν hJ J' ν' hJ') := by
  refine Canon.ClarkMorrisonWalker.stateSurface_congr_regionPoints hm ?_ ?_
  · intro p q hpq
    obtain ⟨u, v, rfl, rfl⟩ : ∃ u v, p = Sum.inl u ∧ q = Sum.inr v := by
      rcases hpq with ⟨u, v, z, hu, hv, -, -⟩ | ⟨y, hu, hv⟩ | ⟨_, _, hf, -, -⟩
      rotate_right
      · exact hf.elim
      all_goals
        rcases p with p | p
        · rcases q with q | q
          · exact absurd hv Sum.inl_ne_inr
          · exact ⟨p, q, rfl, rfl⟩
        · exact absurd hu Sum.inr_ne_inl
    refine Setoid.trans' _ (Canon.ClarkMorrisonWalker.regionPoints_of_join ?_)
      (Canon.ClarkMorrisonWalker.regionPoints_of_samePlace
        (samePlace_actPoint_of_actJoin D φ T J ν hJ J' ν' hJ' hpq))
    exact ⟨u, isOffInner_of_actJoin D T J ν hJ J' ν' hJ' hpq, rfl, rfl⟩
  · rintro p q ⟨u, hu, rfl, rfl⟩
    exact Canon.ClarkMorrisonWalker.regionPoints_of_join
      (actJoin_actPoint D φ T J ν hJ J' ν' hJ' h0 _ u hu)

end General

variable {d : ℕ} {ss : Fin d → List Bool} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (triangle h a b c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle h a b c) T))) ≃
    D.SeamLoop (withActive (triangle h a b c) T))
  (hJ : D.IsRegionGluing (withActive (triangle h a b c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (triangle' h a b c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (triangle' h a b c) T))) ≃
    D.SeamLoop (withActive (triangle' h a b c) T))
  (hJ' : D.IsRegionGluing (withActive (triangle' h a b c) T) J')

theorem apexTriangle_leave :
    (apexTriangle D T J ν hJ J' ν' hJ').leave = apexSlot D T J ν hJ :=
  rfl

/-- The dart that takes the place of a dart, as the code does. -/
theorem pieceDart_triangle (i : Fin (d + 1))
    (w : Σ _ : Fin (withActive (triangle h a b c) T i).numCrossings, Fin 4) :
    pieceDart (triangleTransfer h a b c).dart T i w =
      sameDart T (numCrossings_triangle h a b c) i (slidDart T i w) := by
  refine Eq.trans ?_ (pieceTransfer_eq T i w)
  cases i using Fin.cases <;> rfl

/-- The slide of the named triangle moves each dart to the one that takes its place. -/
theorem slideMove_apexTriangle (i : Fin (d + 1))
    (w : Σ _ : Fin (withActive (triangle h a b c) T i).numCrossings, Fin 4) :
    Prod.map (triangleCrossing D T J ν hJ J' ν' hJ') id
        ((firstRecord D T J ν hJ).linkCode.slideMove (apexTriangle D T J ν hJ J' ν' hJ').leave
          (D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨i, w⟩)) =
      D.slotOf (withActive (triangle' h a b c) T) J' ν' hJ'
        ⟨i, sameDart T (numCrossings_triangle h a b c) i (slidDart T i w)⟩ := by
  rw [apexTriangle_leave, Canon.LinkDiagram.slideMove_congr
    (D := (firstRecord D T J ν hJ).linkCode) (z := sideSlot D T J ν hJ)
    (z' := apexSlot D T J ν hJ) (isSideOf_apexSlot_iff D T J ν hJ)]
  exact (congrArg (Prod.map (triangleCrossing D T J ν hJ J' ν' hJ') id)
    (slideMove_slotOf D T J ν hJ i w)).trans (map_slotOf D T J ν hJ J' ν' hJ' i _)

/-- **The renamed point is where a point slides.** -/
theorem actPoint_eq_slide (p : MarkedPoint (firstRecord D T J ν hJ).linkCode.toUnorientedDiagram) :
    D.actPoint (triangleTransfer h a b c) (triangleTransfer h a b c).dart T J ν hJ J' ν' hJ' p =
      Sum.map (fun x => Prod.map (triangleCrossing D T J ν hJ J' ν' hJ') id
        ((firstRecord D T J ν hJ).linkCode.slideMove
          (apexTriangle D T J ν hJ J' ν' hJ').leave x)) (thirdCircle D T J ν hJ J' ν' hJ') p := by
  rcases p with x | k
  · obtain ⟨⟨i, w⟩, rfl⟩ := D.slotOf_surjective (withActive (triangle h a b c) T) J ν hJ x
    rw [actPoint_slotOf, Sum.map_inl, pieceDart_triangle,
      slideMove_apexTriangle D T J ν hJ J' ν' hJ' i w]
  · rw [Sum.map_inr]
    exact actPoint_inr D (triangleTransfer h a b c) T J ν hJ J' ν' hJ' k

/-- **The points off the sides are those off the inner arcs.** -/
theorem isOffSides_apexTriangle_iff
    (p : MarkedPoint (firstRecord D T J ν hJ).linkCode.toUnorientedDiagram) :
    (apexTriangle D T J ν hJ J' ν' hJ').IsOffSides p ↔ IsOffInner D T J ν hJ p := by
  rcases p with x | k
  · obtain ⟨⟨i, w⟩, rfl⟩ := D.slotOf_surjective (withActive (triangle h a b c) T) J ν hJ x
    refine (not_congr ((isSideOf_apexSlot_iff D T J ν hJ _).trans
      (isSideOf_slotOf_iff D T J ν hJ _))).trans (not_not.trans (Iff.trans ?_
        (isOffInner_slotOf_iff D T J ν hJ ⟨i, w⟩).symm))
    constructor
    · intro ho x e
      rcases hk : (triangle h a b c).arcs.pair (Sum.inr x) with q | y
      · exact ⟨q, rfl⟩
      · exact absurd hk (ho x y e)
    · intro ho x y e hy
      obtain ⟨k, hk⟩ := ho x e
      exact Sum.inl_ne_inr (hk.symm.trans hy)
  · exact iff_of_true trivial fun x hx => absurd hx Sum.inr_ne_inl

end ClarkMorrisonWalker
