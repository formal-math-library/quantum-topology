/-
The allowed entries of a third move on copies of the codes.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ApexCopies
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MinimalEntries
import Canon.Lemmas.ClarkMorrisonWalker.MoveThreeNormal

/-!
# The allowed entries of a third move

A triangle on copies of the two codes with the states of the hole allows, from a state of the
retract, exactly the minimal surfaces to the targets of the inclusions, by the coefficients of the
move in the hole.  So its entries are the minimal entries of the move in the hole.

## Main results

* `Canon.ClarkMorrisonWalker.Triangle.isRetractEntry_iff`, `isSlideEntry_iff`;
* `ClarkMorrisonWalker.IsHoleStates.isRetractEntry_iff`, `.isSlideEntry_iff`: in the hole;
* `ClarkMorrisonWalker.IsHoleStates.isMinimalEntry_retract`, `.isMinimalEntry_slide` and the same
  upside down.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker.Triangle

open LinkHomology

variable {D D' : LinkDiagram} {U : Triangle D D'} {R : Type} [CommRing R]
  {B A : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}

/-- The allowed corrections of the inclusion of the retract. -/
theorem isRetractEntry_iff (hA : A ≠ B) {k : R}
    {f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D A)} :
    U.IsRetractEntry R B A k f ↔
      (U.IsStraight B ∧ A = U.toggle B) ∧ IsUnit k ∧
        IsMinimalSeamSurface id U.corners U.keepOuter B A f := by
  unfold IsRetractEntry
  rw [if_neg hA]
  split_ifs with h <;> simp [h]

/-- The allowed entries of the inclusion after the slide: at the normal state the minimal surface
is the normalised one. -/
theorem isSlideEntry_iff (hB : U.InSummand B) {k : R}
    {f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')} :
    U.IsSlideEntry R B B' k f ↔
      ((B' = B.image U.position ∨ U.IsStraight B ∧ B' = (U.toggle B).image U.position) ∧
        IsUnit k ∧ (U.IsNormalState B → k = if D.isPositive U.c = U.isotopyAt then -1 else 1)) ∧
        IsMinimalSeamSurface U.position U.corners U.slideOuter B B' f := by
  have hdisj : U.IsStraight B → ¬U.InIsotopyLayer B := fun hs hi =>
    Bool.not_ne_self U.isotopyAt (hs.1.symm.trans hi)
  unfold IsSlideEntry
  by_cases hiso : U.InIsotopyLayer B
  · have hns : ¬U.IsStraight B := fun hs => hdisj hs hiso
    by_cases hB' : B' = B.image U.position
    · rw [if_pos ⟨hiso, hB'⟩]
      subst hB'
      by_cases hn : U.IsNormalState B
      · constructor
        · rintro ⟨h, -⟩
          obtain ⟨rfl, rfl⟩ := h hn rfl
          refine ⟨⟨.inl rfl, ?_, fun _ => rfl⟩, U.isMinimalSeamSurface_normalSurface hn⟩
          split_ifs <;> simp
        · exact fun ⟨⟨_, _, hk⟩, hf⟩ =>
            ⟨fun _ _ => ⟨hk hn, U.eq_normalSurface hn hf⟩, fun h => (h hn).elim⟩
      · exact ⟨fun ⟨_, h⟩ => ⟨⟨.inl rfl, (h hn).1, fun h' => (hn h').elim⟩, (h hn).2⟩,
          fun ⟨⟨_, hk, _⟩, hf⟩ => ⟨fun h' => (hn h').elim, fun _ => ⟨hk, hf⟩⟩⟩
    · rw [if_neg fun h => hB' h.2, if_neg fun h => hns h.1]
      exact iff_of_false id fun h => h.1.1.elim hB' fun h' => hns h'.1
  · have hs : U.IsStraight B := hB.resolve_left hiso
    have hn : ¬U.IsNormalState B := fun h => hiso h.1
    rw [if_neg fun h => hiso h.1]
    by_cases h : B' = B.image U.position ∨ B' = (U.toggle B).image U.position
    · rw [if_pos ⟨hs, h⟩]
      exact ⟨fun ⟨hk, hf⟩ => ⟨⟨h.imp id fun h => ⟨hs, h⟩, hk, fun h' => (hn h').elim⟩, hf⟩,
        fun ⟨⟨_, hk, _⟩, hf⟩ => ⟨hk, hf⟩⟩
    · rw [if_neg fun h' => h h'.2]
      exact iff_of_false id fun h' => h (h'.1.1.imp id And.right)

end Canon.ClarkMorrisonWalker.Triangle

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode BarNatan.MovieStep
open BarNatan.OrientedTangleDiagram (triangle triangle' triangleTransfer)
open Canon.ClarkMorrisonWalker (StateHom dottedMap IsMinimalSeamSurface)
open Canon.ClarkMorrisonWalker.Triangle (IsEntryOf IsReverseEntryOf)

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

/-- A triangle in the hole on copies of the two codes, with the states of the hole. -/
structure IsHoleStates : Prop extends IsHoleFrame M N U where
  inSummand_iff : ∀ u, Triangle.IsRetractState h (holeState (triangle h a b c) T u) ↔
    U.InSummand (imageState M u)
  includesTo_iff : ∀ u v,
    (v = u ∨ U.IsStraight (imageState M u) ∧ imageState M v = U.toggle (imageState M u)) ↔
      AgreesOutside (triangle h a b c) (triangle h a b c) T u v ∧
        Triangle.IncludesTo h (holeState (triangle h a b c) T u)
          (holeState (triangle h a b c) T v)
  slidesTo_iff : ∀ u w, U.InSummand (imageState M u) →
    ((imageState N w = (imageState M u).image U.position ∨ U.IsStraight (imageState M u) ∧
        imageState N w = (U.toggle (imageState M u)).image U.position) ↔
      AgreesOutside (triangle h a b c) (triangle' h a b c) T u w ∧
        Triangle.SlidesTo h (holeState (triangle h a b c) T u)
          (holeState (triangle' h a b c) T w))
  isNormalState_iff : ∀ u, U.IsNormalState (imageState M u) ↔
    holeState (triangle h a b c) T u = Triangle.normalState h a b c
  isDisorientedLayer_iff : P.isPositive U.c = U.isotopyAt ↔ Triangle.IsDisorientedLayer h a b c

variable {M N U} {R : Type} [CommRing R] {ω : Rˣ}

theorem isUnit_copySign_mul {X Y : OrientedTangleDiagram []} {P Q : Canon.LinkDiagram}
    (M : X.linkCode.Relabelling P) (N : Y.linkCode.Relabelling Q) (u : X.State) (w : Y.State)
    {k : R} : IsUnit ((copySign M N u w : R) * k) ↔ IsUnit k := by
  refine IsUnit.mul_iff.trans (and_iff_right ?_)
  refine .of_mul_eq_one (copySign M N u w : R) ?_
  rw [← Int.cast_mul, copySign_mul_self, Int.cast_one]

variable (hU : IsHoleStates M N U) {u v : (firstRecord D T J ν hJ).State}
  {w : (secondRecord D T J' ν' hJ').State}
include hU

/-- The corrections allowed on the copies. -/
theorem IsHoleStates.isRetractEntry_iff (hvu : v ≠ u) (k : R) (f) :
    U.IsRetractEntry R (imageState M u) (imageState M v) k f ↔
      (AgreesOutside (triangle h a b c) (triangle h a b c) T u v ∧
        Triangle.IncludesTo h (holeState (triangle h a b c) T u)
            (holeState (triangle h a b c) T v) ∧
          IsUnit ((copySign M M u v : R) * k)) ∧
      IsMinimalSeamSurface id U.corners U.keepOuter (imageState M u) (imageState M v) f := by
  rw [Canon.ClarkMorrisonWalker.Triangle.isRetractEntry_iff
      fun e => hvu ((imageState_bijective M).1 e), isUnit_copySign_mul, ← and_assoc (a :=
      AgreesOutside (triangle h a b c) (triangle h a b c) T u v), ← hU.includesTo_iff]
  simp only [hvu, false_or]
  tauto

omit hU in
/-- The states of the two codes, crossing by crossing, at the position of a state. -/
theorem IsHoleFrame.state_of_image_position (hF : IsHoleFrame M N U)
    (hw : imageState N w = (imageState M u).image U.position)
    (k : Fin (firstRecord D T J ν hJ).numCrossings) :
    w (triangleCrossing D T J ν hJ J' ν' hJ' k) =
      u (Equiv.swap (holeCorner D T J ν hJ 0) (holeCorner D T J ν hJ 1) k) := by
  have hx := hF.position_eq (Equiv.swap (holeCorner D T J ν hJ 0) (holeCorner D T J ν hJ 1) k)
  rw [Equiv.swap_apply_self] at hx
  have e : N.crossing (triangleCrossing D T J ν hJ J' ν' hJ' k) ∈ imageState N w ↔
      M.crossing (Equiv.swap (holeCorner D T J ν hJ 0) (holeCorner D T J ν hJ 1) k) ∈
        imageState M u := by
    rw [hw, ← hx]
    exact U.position.injective.mem_finset_image
  exact Bool.eq_iff_iff.2 (((Diagram.PD.mem_stateFinset (secondRecord D T J' ν' hJ').toCode.1 w
    _).symm.trans N.crossing.injective.mem_finset_image.symm).trans (e.trans
      (M.crossing.injective.mem_finset_image.trans
        (Diagram.PD.mem_stateFinset (firstRecord D T J ν hJ).toCode.1 u _))))

/-- The entries after the slide allowed on the copies. -/
theorem IsHoleStates.isSlideEntry_iff (hω : (ω : R) ^ 2 = -1)
    (hu : Triangle.IsRetractState h (holeState (triangle h a b c) T u)) (k : R) (f) :
    U.IsSlideEntry R (imageState M u) (imageState N w) k f ↔
      (AgreesOutside (triangle h a b c) (triangle' h a b c) T u w ∧
        IsSlideCoefficient h a b c ω (holeState (triangle h a b c) T u)
          (holeState (triangle' h a b c) T w) ((copySign M N u w : R) * k)) ∧
      IsMinimalSeamSurface U.position U.corners U.slideOuter (imageState M u) (imageState N w)
        f := by
  have hB := (hU.inSummand_iff u).1 hu
  rw [Canon.ClarkMorrisonWalker.Triangle.isSlideEntry_iff hB]
  refine and_congr_left' ?_
  unfold IsSlideCoefficient
  rw [isUnit_copySign_mul, ← and_assoc (a :=
    AgreesOutside (triangle h a b c) (triangle' h a b c) T u w), ← hU.slidesTo_iff u w hB,
    ← hU.isNormalState_iff]
  refine and_congr_right fun ht => and_congr_right fun _ => forall_congr' fun hn => ?_
  have hw : imageState N w = (imageState M u).image U.position := by
    refine ht.resolve_right fun ⟨hs, _⟩ => ?_
    exact Bool.not_ne_self U.isotopyAt (hs.1.symm.trans hn.1)
  rw [hU.toIsHoleFrame.copySign_normal (hU.toIsHoleFrame.state_of_image_position hw)
    ((hU.isNormalState_iff u).1 hn), Int.cast_one, one_mul]
  rw [Triangle.normalCoefficient_eq]
  by_cases hl : Triangle.IsDisorientedLayer h a b c
  · rw [if_pos (hU.isDisorientedLayer_iff.2 hl), if_pos hl, hω]
  · rw [if_neg (mt hU.isDisorientedLayer_iff.1 hl), if_neg hl]

/-- **An allowed correction on the copies is one in the hole.** -/
theorem IsHoleStates.isMinimalEntry_retract (hvu : v ≠ u)
    {x : StateHom R ω (imageState M u) (imageState M v)}
    (hx : IsEntryOf R ω (U.IsRetractEntry R (imageState M u) (imageState M v)) x) :
    IsRuledMultiple D T J ν hJ J ν hJ (fun p q k => Triangle.IncludesTo h p q ∧ IsUnit k) u v
      ((relabelledHom R ω M M u v).symm (dottedMap x)) :=
  isMinimalEntry_of_isEntryOf hU.toIsHoleFrame.isHoleCopy_keep
    (OrientedTangleDiagram.loops_triangle h a b c)
    (OrientedTangleDiagram.exists_pair_inl_triangle h a b c)
    (hU.isRetractEntry_iff hvu) hx

/-- **An allowed correction upside down on the copies is one back in the hole.** -/
theorem IsHoleStates.isMinimalEntry_retract_reverse (hvu : v ≠ u)
    {x : StateHom R ω (imageState M v) (imageState M u)}
    (hx : IsReverseEntryOf R ω (U.IsRetractEntry R (imageState M u) (imageState M v)) x) :
    IsRuledMultiple D T J ν hJ J ν hJ (fun q p k => Triangle.IncludesTo h p q ∧ IsUnit k) v u
      ((relabelledHom R ω M M v u).symm (dottedMap x)) :=
  isMinimalEntry_of_isReverseEntryOf hU.toIsHoleFrame.isHoleCopy_keep
    (OrientedTangleDiagram.loops_triangle h a b c)
    (OrientedTangleDiagram.exists_pair_inl_triangle h a b c)
    (hU.isRetractEntry_iff hvu) hx

variable (hω : (ω : R) ^ 2 = -1)
  (hu : Triangle.IsRetractState h (holeState (triangle h a b c) T u))
include hω hu

/-- **An allowed entry after the slide on the copies is one in the hole.** -/
theorem IsHoleStates.isMinimalEntry_slide
    {x : StateHom R ω (imageState M u) (imageState N w)}
    (hx : IsEntryOf R ω (U.IsSlideEntry R (imageState M u) (imageState N w)) x) :
    IsRuledMultiple D T J ν hJ J' ν' hJ' (IsSlideCoefficient h a b c ω) u w
      ((relabelledHom R ω M N u w).symm (dottedMap x)) :=
  isMinimalEntry_of_isEntryOf hU.toIsHoleFrame.isHoleCopy_slide
    (OrientedTangleDiagram.loops_triangle h a b c)
    (OrientedTangleDiagram.exists_pair_inl_triangle h a b c)
    (hU.isSlideEntry_iff hω hu) hx

/-- **An allowed entry upside down on the copies is one back in the hole.** -/
theorem IsHoleStates.isMinimalEntry_slide_reverse
    {x : StateHom R ω (imageState N w) (imageState M u)}
    (hx : IsReverseEntryOf R ω (U.IsSlideEntry R (imageState M u) (imageState N w)) x) :
    IsRuledMultiple D T J' ν' hJ' J ν hJ (fun q p k => IsSlideCoefficient h a b c ω⁻¹ p q k) w u
      ((relabelledHom R ω N M w u).symm (dottedMap x)) := by
  rw [isSlideCoefficient_inv hω]
  exact isMinimalEntry_of_isReverseEntryOf hU.toIsHoleFrame.isHoleCopy_slide
    (OrientedTangleDiagram.loops_triangle h a b c)
    (OrientedTangleDiagram.exists_pair_inl_triangle h a b c)
    (hU.isSlideEntry_iff hω hu) hx

end ClarkMorrisonWalker

end
