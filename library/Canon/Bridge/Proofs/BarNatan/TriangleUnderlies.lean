/-
Third moves between the codes of the two composites that underlie the step between them.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleStep
import Canon.Bridge.Proofs.BarNatan.MoveReading

/-!
# Third moves under a step of a movie

With a numbering in which the corners come last, the apex as the very last crossing, the slid
triangle of a third move gives a dressed third move that underlies the step of the movie and
keeps the colours on the left; read backwards it does so for the inverse step.

## Main results

* `Canon.LinkHomology.DressedStep.reversed`: a move read backwards;
* `BarNatan.MovieStep.underlies_dressedThree`, `compat_dressedThree` and companions;
* `Fin.exists_perm_lastThree`: a numbering with three given crossings last.
-/

noncomputable section

/-- A permutation that sends three given numbers to the last three. -/
theorem Fin.exists_perm_lastThree {n : ℕ} (h3 : 3 ≤ n) {v : Fin 3 → Fin n}
    (hv : Function.Injective v) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ (v i) = Canon.LinkHomology.lastThreeCrossing h3 i := by
  classical
  let w := Canon.LinkHomology.lastThreeCrossing (m := n) h3
  have hw : Function.Injective w := fun i j e =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  refine ⟨((Equiv.ofInjective v hv).symm.trans (Equiv.ofInjective w hw)).extendSubtype,
    fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨i, rfl⟩, Equiv.trans_apply,
    Equiv.ofInjective_symm_apply]
  rfl

namespace Canon

open LinkHomology

namespace LinkDiagram

variable {D X : LinkDiagram}

namespace SlidTriangle

variable {F : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4} (T : D.SlidTriangle F)

include T in
/-- There are at least three crossings. -/
theorem three_le : 3 ≤ D.numCrossings := by
  simpa using Fintype.card_le_of_injective _ T.corner_injective

end SlidTriangle

end LinkDiagram

namespace LinkHomology.DressedStep

variable {D D' S S' : LinkDiagram}

/-- A move between relabellings, read backwards. -/
def reversed (m : ReidemeisterMove S S') (pre : D.Relabelling S) (post : S'.Relabelling D') :
    DressedStep D' D :=
  ⟨S', S, post.inverse, .unmove m, pre.inverse⟩

theorem reversed_stepRel (m : ReidemeisterMove S S') (pre : D.Relabelling S)
    (post : S'.Relabelling D') :
    (reversed m pre post).stepRel = (DressedStep.stepRel ⟨S, S', pre, .move m, post⟩).swap := by
  refine (stepRel_unmove_eq_swap m post.inverse pre.inverse).trans (congrArg StepRel.swap ?_)
  simp only [stepRel, StepRel.comp, relabelRel, StepRel.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext u v <;> simp [LinkDiagram.Relabelling.inverse,
    LinkDiagram.Relabelling.between, identityRelabelling]

theorem compat_reversed (m : ReidemeisterMove S S') (pre : D.Relabelling S)
    (post : S'.Relabelling D') {c : MarkedPoint D.toUnorientedDiagram → Bool}
    {c' : MarkedPoint D'.toUnorientedDiagram → Bool}
    (h : DressedStep.Compat ⟨S, S', pre, .move m, post⟩ c c') :
    (reversed m pre post).Compat c' c := by
  obtain ⟨c₁, c₂, h₁, h₂, h₃⟩ := h
  refine ⟨c₂, c₁, fun p => ?_, h₂, fun p => ?_⟩
  · exact (h₃ _).symm.trans (congrArg c' (post.point_point_inverse p))
  · exact (h₁ _).symm.trans (congrArg c₁ (pre.point_point_inverse p))

/-- A third move ties no free circle to a slot. -/
theorem not_circleSlot_three {μ : DressedStep D D'}
    (hμ : (∃ M, μ.step = .move (.three M)) ∨ ∃ M, μ.step = .move (.mirrorThree M)) :
    (∀ k y, ¬μ.stepRel.circleSlot k y) ∧ ∀ x l, ¬μ.stepRel.slotCircle x l := by
  rcases hμ with ⟨M, hM⟩ | ⟨M, hM⟩ <;>
    simp only [stepRel, StepRel.comp, relabelRel, hM, MovieStep.stepRel, ReidemeisterMove.stepRel,
      false_and, and_false, exists_false, or_false, not_false_iff, implies_true, and_self]

end LinkHomology.DressedStep

namespace LinkDiagram.SlidTriangle

variable {D D' : LinkDiagram} {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  (T : D.SlidTriangle (D.edgeAlong e)) (π : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
  (hsign : ∀ k, D'.isPositive (e k) = D.isPositive k)
  (σ : Equiv.Perm (Fin D.numCrossings)) (h3 : 3 ≤ D.numCrossings)

/-- The kind and the relations of the move of a slid triangle. -/
theorem dressedThree_relations (hσ : ∀ i, σ (T.corner i) = lastThreeCrossing h3 i)
    (hover : T.StartsStandard) :
    (T.dressedThree π hsign σ h3 hσ hover).step.codeKind = .reidemeister ∧
      (∀ k k', (T.dressedThree π hsign σ h3 hσ hover).stepRel.crossing k k' ↔ k' = e k) ∧
      (∀ k l, (T.dressedThree π hsign σ h3 hσ hover).stepRel.circle k l ↔ l = π k) ∧
      (∀ k y, ¬(T.dressedThree π hsign σ h3 hσ hover).stepRel.circleSlot k y) ∧
      ∀ x l, ¬(T.dressedThree π hsign σ h3 hσ hover).stepRel.slotCircle x l :=
  ⟨rfl, T.dressedThree_crossing π hsign σ h3 hσ hover,
    T.dressedThree_circle π hsign σ h3 hσ hover,
    DressedStep.not_circleSlot_three (.inl ⟨_, rfl⟩)⟩

/-- The kind and the relations of the move of a slid triangle of the second configuration. -/
theorem dressedMirrorThree_relations
    (hσ : ∀ i, σ (T.corner i) = lastThreeCrossing h3 i)
    (hmirror : (T.mirrorTriangle hsign).StartsStandard) :
    (T.dressedMirrorThree π hsign σ h3 hσ hmirror).step.codeKind = .reidemeister ∧
      (∀ k k', (T.dressedMirrorThree π hsign σ h3 hσ hmirror).stepRel.crossing k k' ↔ k' = e k) ∧
      (∀ k l, (T.dressedMirrorThree π hsign σ h3 hσ hmirror).stepRel.circle k l ↔ l = π k) ∧
      (∀ k y, ¬(T.dressedMirrorThree π hsign σ h3 hσ hmirror).stepRel.circleSlot k y) ∧
      ∀ x l, ¬(T.dressedMirrorThree π hsign σ h3 hσ hmirror).stepRel.slotCircle x l :=
  ⟨rfl, T.dressedMirrorThree_crossing π hsign σ h3 hσ hmirror,
    T.dressedMirrorThree_circle π hsign σ h3 hσ hmirror,
    DressedStep.not_circleSlot_three (.inr ⟨_, rfl⟩)⟩

end LinkDiagram.SlidTriangle

end Canon

namespace BarNatan

open ArcDiagram Canon.LinkHomology

theorem TangleDiagram.sameEnd_comm {k : ℕ} (L L' : TangleDiagram k) (c : Fin L.numCrossings)
    (p : Fin 4) (c' : Fin L'.numCrossings) (p' : Fin 4) :
    L.SameEnd L' c p c' p' ↔ L'.SameEnd L c' p' c p :=
  ⟨fun ⟨q, q', h₁, h₂, h₃, h₄⟩ => ⟨q, q', h₂, h₁, h₄, h₃⟩,
    fun ⟨q, q', h₁, h₂, h₃, h₄⟩ => ⟨q, q', h₂, h₁, h₄, h₃⟩⟩

namespace OrientedTangleDiagram.DartTransfer

variable {s : List Bool} {L L' : OrientedTangleDiagram s}

/-- A renaming backwards. -/
def symm (φ : L.DartTransfer L') : L'.DartTransfer L where
  dart := φ.dart.symm
  pair_map x := by
    obtain ⟨y, rfl⟩ : ∃ y, Sum.map id φ.dart y = x :=
      ⟨Sum.map id φ.dart.symm x, by rcases x with q | w <;> simp⟩
    have e : ∀ z : Fin s.length ⊕ (Σ _ : Fin L.numCrossings, Fin 4),
        Sum.map id φ.dart.symm (Sum.map id φ.dart z) = z := fun z => by
      rcases z with q | w <;> simp
    rw [φ.pair_map, e, e]
  loops_eq := φ.loops_eq.symm

end OrientedTangleDiagram.DartTransfer

namespace OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}

theorem actDart_comm (x : Fin (∑ j, (pieces L T j).numCrossings) × ZMod 4)
    (y : Fin (∑ j, (pieces L' T j).numCrossings) × ZMod 4) :
    actDart L L' T x y ↔ actDart L' L T y x :=
  or_congr
    ⟨fun ⟨j, c, h₁, h₂, h₃⟩ => ⟨j, c, h₂, h₁, h₃.symm⟩,
      fun ⟨j, c, h₁, h₂, h₃⟩ => ⟨j, c, h₂, h₁, h₃.symm⟩⟩
    ⟨fun ⟨c, c', h₁, h₂, h₃⟩ => ⟨c', c, h₂, h₁, (TangleDiagram.sameEnd_comm _ _ _ _ _ _).1 h₃⟩,
      fun ⟨c', c, h₁, h₂, h₃⟩ => ⟨c, c', h₂, h₁, (TangleDiagram.sameEnd_comm _ _ _ _ _ _).1 h₃⟩⟩

theorem actLoop_comm (hL : ∀ q, ∃ x, L.arcs.pair (Sum.inl q) = Sum.inr x)
    (hL' : ∀ q, ∃ x, L'.arcs.pair (Sum.inl q) = Sum.inr x)
    (n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops)
    (n' : Fin (D.composite (withActive L' T) J' ν' hJ').arcs.loops) :
    actLoop D.toPlanarArcCode.toArcDiagram L L' T ν ν' n n' ↔
      actLoop D.toPlanarArcCode.toArcDiagram L' L T ν' ν n' n := by
  refine or_congr ⟨fun h => ⟨h.2 ▸ h.1, h.2.symm⟩, fun h => ⟨h.2 ▸ h.1, h.2.symm⟩⟩ (or_congr
    ⟨fun ⟨j, l, h₁, h₂⟩ => ⟨j, l, h₂, h₁⟩, fun ⟨j, l, h₁, h₂⟩ => ⟨j, l, h₂, h₁⟩⟩ ?_)
  exact ⟨fun ⟨q, q', z, h₁, h₂, h₃, h₄, _⟩ =>
      ⟨q', q, z, h₂, h₁, h₄, h₃, fun p => seamLoop_ne_active D T hL' _ p⟩,
    fun ⟨q, q', z, h₁, h₂, h₃, h₄, _⟩ =>
      ⟨q', q, z, h₂, h₁, h₄, h₃, fun p => seamLoop_ne_active D T hL _ p⟩⟩

theorem slotDart_slotOf (x : Σ i, Σ _ : Fin (withActive L T i).numCrossings, Fin 4) :
    (OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν hJ)).slotDart
        (OrientedTangleDiagram.toOrientation _) (D.slotOf (withActive L T) J ν hJ x) =
      (finSigmaFinEquiv ⟨x.1, x.2.1⟩, x.2.2) :=
  OrientedTangleDiagram.slotDart_dartSlot _ _ _

variable (hc : L.numCrossings = L'.numCrossings)
  (ho : ∀ k, L'.oddOver (finCongr hc k) = L.oddOver k)
  (hst : ∀ k p, L'.start (Sum.inr ⟨finCongr hc k, p⟩) = L.start (Sum.inr ⟨k, p⟩))
  (hs : ∀ k p k' p', L.toTangleDiagram.SameEnd L'.toTangleDiagram k p k' p' ↔
    k' = finCongr hc k ∧ p' = p)

include hs in
/-- The darts of the step are those of the same crossing and number. -/
theorem actDart_iff_sameDart (x : Σ i, Σ _ : Fin (withActive L T i).numCrossings, Fin 4)
    (y : Σ i, Σ _ : Fin (withActive L' T i).numCrossings, Fin 4) :
    actDart L L' T (finSigmaFinEquiv ⟨x.1, x.2.1⟩, x.2.2) (finSigmaFinEquiv ⟨y.1, y.2.1⟩, y.2.2) ↔
      y = ⟨x.1, sameDart T hc x.1 x.2⟩ := by
  obtain ⟨i, k, p⟩ := x
  obtain ⟨i', k', p'⟩ := y
  have inj : ∀ {K : OrientedTangleDiagram s₀} {u v : Σ i, Fin (withActive K T i).numCrossings},
      (finSigmaFinEquiv u : ℕ) = finSigmaFinEquiv v → u = v :=
    fun h => finSigmaFinEquiv.injective (Fin.ext h)
  constructor
  · rintro (⟨j, c, h₁, h₂, h₃⟩ | ⟨c, c', h₁, h₂, h₃⟩)
    · obtain ⟨rfl, hk⟩ := Sigma.mk.inj (inj h₁)
      obtain ⟨rfl, hk'⟩ := Sigma.mk.inj (inj h₂)
      obtain rfl := eq_of_heq hk
      obtain rfl := eq_of_heq hk'
      obtain rfl : p' = p := h₃
      rfl
    · obtain ⟨rfl, hk⟩ := Sigma.mk.inj (inj h₁)
      obtain ⟨rfl, hk'⟩ := Sigma.mk.inj (inj h₂)
      obtain rfl := eq_of_heq hk
      obtain rfl := eq_of_heq hk'
      obtain ⟨e, e'⟩ := (hs _ _ _ _).1 h₃
      obtain rfl : p' = p := e'
      exact congrArg (fun z => (⟨0, z, p'⟩ : Σ i, Σ _ : Fin (withActive L' T i).numCrossings,
        Fin 4)) e
  · intro e
    cases e
    revert k
    refine Fin.cases (motive := fun i => ∀ k : Fin (withActive L T i).numCrossings,
      actDart L L' T (finSigmaFinEquiv ⟨i, k⟩, p)
        (finSigmaFinEquiv ⟨i, (sameDart T hc i ⟨k, p⟩).1⟩, p)) (fun k => ?_) (fun j k => ?_) i
    · exact .inr ⟨k, finCongr hc k, rfl, rfl, (hs _ _ _ _).2 ⟨rfl, rfl⟩⟩
    · exact .inl ⟨j, k, rfl, rfl, rfl⟩

include hs ho hst in
/-- On the slots the step keeps crossing and number. -/
theorem actDart_slotDart_iff (x : Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4)
    (y : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings × Fin 4) :
    actDart L L' T
        ((OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν hJ)).slotDart
          (OrientedTangleDiagram.toOrientation _) x)
        ((OrientedTangleDiagram.toPD (D.composite (withActive L' T) J' ν' hJ')).slotDart
          (OrientedTangleDiagram.toOrientation _) y) ↔
      y.1 = actCrossingEquiv T hc x.1 ∧ y.2 = x.2 := by
  obtain ⟨⟨i, w⟩, rfl⟩ := D.slotOf_surjective (withActive L T) J ν hJ x
  obtain ⟨⟨i', w'⟩, rfl⟩ := D.slotOf_surjective (withActive L' T) J' ν' hJ' y
  erw [slotDart_slotOf, slotDart_slotOf, actDart_iff_sameDart T hc hs ⟨i, w⟩ ⟨i', w'⟩]
  refine Iff.trans ?_ (Prod.ext_iff (y := (actCrossingEquiv T hc
    (D.slotOf (withActive L T) J ν hJ ⟨i, w⟩).1, (D.slotOf (withActive L T) J ν hJ ⟨i, w⟩).2)))
  rw [show (actCrossingEquiv T hc (D.slotOf (withActive L T) J ν hJ ⟨i, w⟩).1,
      (D.slotOf (withActive L T) J ν hJ ⟨i, w⟩).2) = _ from
    map_slotOf_actCrossingEquiv D T hc ho hst (J' := J') (ν' := ν') (hJ' := hJ') i w]
  exact ⟨congrArg _, fun e => D.slotOf_injective _ J' ν' hJ' e⟩

end OrientedPlanarArcCode

namespace MovieStep

open OrientedPlanarArcCode OrientedTangleDiagram
open Canon.LinkDiagram (SlidTriangle)

section Third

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

/-- The step of the third move. -/
abbrev thirdStep : MovieStep (firstRecord D T J ν hJ) (secondRecord D T J' ν' hJ') :=
  .act D (.r3 h a b c) T J ν hJ J' ν' hJ'

/-- The inverse step of the third move. -/
abbrev thirdStepInv : MovieStep (secondRecord D T J' ν' hJ') (firstRecord D T J ν hJ) :=
  .act D (.r3Inv h a b c) T J' ν' hJ' J ν hJ

/-- The free circles that correspond. -/
abbrev thirdCircle : Fin (firstRecord D T J ν hJ).arcs.loops ≃
    Fin (secondRecord D T J' ν' hJ').arcs.loops :=
  loopTransfer D (triangleTransfer h a b c) T (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν')
    (hJ' := hJ')

theorem sameEnd_triangle_iff (k : Fin (triangle h a b c).numCrossings) (p : Fin 4)
    (k' : Fin (triangle' h a b c).numCrossings) (p' : Fin 4) :
    (triangle h a b c).toTangleDiagram.SameEnd (triangle' h a b c).toTangleDiagram k p k' p' ↔
      k' = finCongr (numCrossings_triangle h a b c) k ∧ p' = p := by
  have h₁ := numCrossings_triangle_eq_three h a b c
  have h₂ := numCrossings_triangle'_eq_three h a b c
  refine (OrientedTangleDiagram.sameEnd_triangle h a b c (Fin.cast h₁ k) p (Fin.cast h₂ k')
    p').trans
    (and_congr_left fun _ => ?_)
  rw [← Fin.cast_inj (eq := h₂), finCongr_three h₁ h₂]

/-- A dressed step with the crossings and free circles that correspond underlies the step, and,
read backwards, its inverse. -/
theorem underlies_thirdStep {μ : DressedStep (firstRecord D T J ν hJ).linkCode
      (secondRecord D T J' ν' hJ').linkCode}
    (hk : μ.step.codeKind = .reidemeister)
    (hd : ∀ k k', μ.stepRel.crossing k k' ↔ k' = triangleCrossing D T J ν hJ J' ν' hJ' k)
    (hl : ∀ k l, μ.stepRel.circle k l ↔ l = thirdCircle D T J ν hJ J' ν' hJ' k)
    (hn : (∀ k y, ¬μ.stepRel.circleSlot k y) ∧ ∀ x l, ¬μ.stepRel.slotCircle x l) :
    μ.Underlies (thirdStep D T J ν hJ J' ν' hJ').toKnot := by
  refine ⟨hk, fun x y => ?_, fun k l => ?_, fun k y => ?_, fun x l => ?_⟩
  · refine (actDart_slotDart_iff D T _ (oddOver_triangle_same h a b c) (start_triangle_same h a b c)
      (sameEnd_triangle_iff (h := h) (a := a) (b := b) (c := c)) x y).trans ?_
    exact and_congr (hd _ _).symm Iff.rfl
  · exact ((actLoop_iff D (triangleTransfer h a b c) T ν ν' hJ hJ' (loops_triangle h a b c)
      (exists_pair_inl_triangle h a b c) k l).trans eq_comm).trans (hl k l).symm
  · exact iff_of_false (not_loopOnStrand D (triangleTransfer h a b c) T ν
      (hJ := hJ) _ k _) (hn.1 k y)
  · exact iff_of_false (not_loopOnStrand D (triangleTransfer h a b c).symm T ν'
      (hJ := hJ') _ l _) (hn.2 x l)

/-- Relations that underlie the step, swapped, underlie the inverse step. -/
theorem underlies_thirdStepInv {μ : DressedStep (firstRecord D T J ν hJ).linkCode
      (secondRecord D T J' ν' hJ').linkCode}
    (hu : μ.Underlies (thirdStep D T J ν hJ J' ν' hJ').toKnot)
    {μ' : DressedStep (secondRecord D T J' ν' hJ').linkCode (firstRecord D T J ν hJ).linkCode}
    (hk : μ'.step.codeKind = .reidemeister) (hrel : μ'.stepRel = μ.stepRel.swap) :
    μ'.Underlies (thirdStepInv D T J ν hJ J' ν' hJ').toKnot := by
  obtain ⟨-, hd, hl, hld, hdl⟩ := hu
  have hr : ∀ x y, μ'.stepRel.crossing x y ↔ μ.stepRel.crossing y x := fun x y => by rw [hrel]; rfl
  have hc : ∀ x y, μ'.stepRel.circle x y ↔ μ.stepRel.circle y x := fun x y => by rw [hrel]; rfl
  have hs : ∀ k y, μ'.stepRel.circleSlot k y ↔ μ.stepRel.slotCircle y k := fun x y => by
    rw [hrel]; rfl
  have hs' : ∀ x l, μ'.stepRel.slotCircle x l ↔ μ.stepRel.circleSlot l x := fun x y => by
    rw [hrel]; rfl
  refine ⟨hk, fun x y => ?_, fun k l => ?_, fun k y => ?_, fun x l => ?_⟩
  · exact ((actDart_comm T _ _).trans (hd y x)).trans (and_congr (hr _ _).symm eq_comm)
  · exact ((actLoop_comm D T (hJ := hJ') (hJ' := hJ) (exists_pair_inl_triangle' h a b c)
      (exists_pair_inl_triangle h a b c) k l).trans (hl l k)).trans (hc k l).symm
  · exact (hdl y k).trans (hs k y).symm
  · exact (hld l x).trans (hs' x l).symm

variable
  (σ : Equiv.Perm (Fin (firstRecord D T J ν hJ).linkCode.numCrossings))
  (h3 : 3 ≤ (firstRecord D T J ν hJ).linkCode.numCrossings)


theorem underlies_dressedThree
    (hσ : ∀ i, σ ((frameTriangle D T J ν hJ J' ν' hJ').corner i) = lastThreeCrossing h3 i)
    (hover : (frameTriangle D T J ν hJ J' ν' hJ').StartsStandard) :
    ((frameTriangle D T J ν hJ J' ν' hJ').dressedThree (thirdCircle D T J ν hJ J' ν' hJ')
      (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hover).Underlies
        (thirdStep D T J ν hJ J' ν' hJ').toKnot :=
  have r := SlidTriangle.dressedThree_relations (frameTriangle D T J ν hJ J' ν' hJ')
    (thirdCircle D T J ν hJ J' ν' hJ') (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')
    σ h3 hσ hover
  underlies_thirdStep D T J ν hJ J' ν' hJ' r.1 r.2.1 r.2.2.1 r.2.2.2

theorem underlies_dressedMirrorThree
    (hσ : ∀ i, σ ((frameTriangle D T J ν hJ J' ν' hJ').corner i) = lastThreeCrossing h3 i)
    (hmirror : ((frameTriangle D T J ν hJ J' ν' hJ').mirrorTriangle
      (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')).StartsStandard) :
    ((frameTriangle D T J ν hJ J' ν' hJ').dressedMirrorThree (thirdCircle D T J ν hJ J' ν' hJ')
      (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hmirror).Underlies
        (thirdStep D T J ν hJ J' ν' hJ').toKnot :=
  have r := SlidTriangle.dressedMirrorThree_relations (frameTriangle D T J ν hJ J' ν' hJ')
    (thirdCircle D T J ν hJ J' ν' hJ') (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')
    σ h3 hσ hmirror
  underlies_thirdStep D T J ν hJ J' ν' hJ' r.1 r.2.1 r.2.2.1 r.2.2.2

theorem leftColour_slide_frame (x : Fin (firstRecord D T J ν hJ).numCrossings × Fin 4)
    (hx : ¬(frameTriangle D T J ν hJ J' ν' hJ').IsSide x) :
    (secondRecord D T J' ν' hJ').leftColour (Sum.inl (Prod.map
        (triangleCrossing D T J ν hJ J' ν' hJ') id
        ((firstRecord D T J ν hJ).linkCode.slideMove
          (frameTriangle D T J ν hJ J' ν' hJ').leave x))) =
      (firstRecord D T J ν hJ).leftColour (Sum.inl x) := by
  have hside := frameTriangle_isSide_iff D T J ν hJ J' ν' hJ'
  refine (congrArg (fun z => (secondRecord D T J' ν' hJ').leftColour (Sum.inl (Prod.map
    (triangleCrossing D T J ν hJ J' ν' hJ') id z)))
    (Canon.LinkDiagram.slideMove_congr (D := (firstRecord D T J ν hJ).linkCode)
      (z := sideSlot D T J ν hJ) (z' := (frameTriangle D T J ν hJ J' ν' hJ').leave) hside x)).trans
    ?_
  exact leftColour_slide D T J ν hJ J' ν' hJ' x fun h => hx ((hside x).2 h)

theorem compat_dressedThree
    (hσ : ∀ i, σ ((frameTriangle D T J ν hJ J' ν' hJ').corner i) = lastThreeCrossing h3 i)
    (hover : (frameTriangle D T J ν hJ J' ν' hJ').StartsStandard) :
    ((frameTriangle D T J ν hJ J' ν' hJ').dressedThree (thirdCircle D T J ν hJ J' ν' hJ')
      (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hover).Compat
        (firstRecord D T J ν hJ).leftColour (secondRecord D T J' ν' hJ').leftColour :=
  SlidTriangle.dressedThree_compat _ _ _ _ _ _ _
    (leftColour_slide_frame D T J ν hJ J' ν' hJ') (leftColour_loopTransfer D T J ν hJ J' ν' hJ')

theorem compat_dressedMirrorThree
    (hσ : ∀ i, σ ((frameTriangle D T J ν hJ J' ν' hJ').corner i) = lastThreeCrossing h3 i)
    (hmirror : ((frameTriangle D T J ν hJ J' ν' hJ').mirrorTriangle
      (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')).StartsStandard) :
    ((frameTriangle D T J ν hJ J' ν' hJ').dressedMirrorThree (thirdCircle D T J ν hJ J' ν' hJ')
      (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hmirror).Compat
        (firstRecord D T J ν hJ).leftColour (secondRecord D T J' ν' hJ').leftColour :=
  SlidTriangle.dressedMirrorThree_compat _ _ _ _ _ _ _
    (leftColour_slide_frame D T J ν hJ J' ν' hJ') (leftColour_loopTransfer D T J ν hJ J' ν' hJ')

end Third

end MovieStep

end BarNatan
