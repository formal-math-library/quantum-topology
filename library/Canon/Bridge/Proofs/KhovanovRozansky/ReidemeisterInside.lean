import Canon.Bridge.Proofs.BarNatan.BigonSides
import Canon.Bridge.Proofs.BarNatan.TriangleFootprint
import Canon.Bridge.Proofs.KhovanovRozansky.MarkedInside
import Canon.Bridge.Proofs.KhovanovRozansky.MatchedStrands
import Canon.Bridge.Proofs.Knot.Movie.MoveRelations

/-!
# What the matching of a Reidemeister move does inside its disc

A matching made by a Reidemeister move follows the relations of the move: crossings outside go to
related crossings, marks of circles to related places, and across a triangle an outer end to the
end to which the inner end of its strand is taken.  Inside it has a face of one, two or three
corners against as many arcs or against a second triangle.

## Main definitions

* `DiagramMatching.PlacesFollow`, `TriangleFollows`, `HasMoveShape`, `FollowsMove`.

## Main results

* `DiagramMatching.IsMove.followsMove`.
-/

noncomputable section

open MvPolynomial

namespace Canon

variable {D D' : LinkDiagram}

open LinkHomology.KhovanovRozansky.DiagramMatching (faceStep)

/-- The triangle of a slide is a face: it goes round through the sides to the three corners. -/
theorem LinkDiagram.SlidTriangle.exists_face
    {F : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4} (T : D.SlidTriangle F) :
    ∃ x, (faceStep D)^[3] x = x ∧
      Set.InjOn (fun i => ((faceStep D)^[i] x).1) (Set.Iio 3) ∧
      (∀ c, T.IsCorner c ↔ ∃ i < 3, ((faceStep D)^[i] x).1 = c) ∧
      ∀ y, T.IsSide y ↔ ∃ i < 3, y = (faceStep D)^[i] x ∨ y = D.edge ((faceStep D)^[i] x) := by
  suffices h : ∃ z : Fin 3 → Fin D.numCrossings × Fin 4,
      (∀ j, faceStep D (z j) = z (j + 1)) ∧ Function.Injective (fun j => (z j).1) ∧
      (∀ c, T.IsCorner c ↔ ∃ j, (z j).1 = c) ∧
      ∀ y, T.IsSide y ↔ ∃ j, y = z j ∨ y = D.edge (z j) by
    obtain ⟨z, hz, hinj, hc, hs⟩ := h
    have h₀ : (faceStep D)^[0] (z 0) = z 0 := rfl
    have h₁ : (faceStep D)^[1] (z 0) = z 1 := hz 0
    have h₂ : (faceStep D)^[2] (z 0) = z 2 := (congrArg (faceStep D) (hz 0)).trans (hz 1)
    have hit : ∀ j : Fin 3, (faceStep D)^[j] (z 0) = z j := by
      intro j
      fin_cases j
      exacts [h₀, h₁, h₂]
    refine ⟨z 0, ?_, fun i hi j hj h => ?_, fun c => ?_, fun y => ?_⟩
    · exact (congrArg (fun w => faceStep D w) h₂).trans (hz 2)
    · have h' : (z ⟨i, hi⟩).1 = (z ⟨j, hj⟩).1 :=
        ((congrArg Prod.fst (hit ⟨i, hi⟩)).symm.trans h).trans (congrArg Prod.fst (hit ⟨j, hj⟩))
      exact congrArg Fin.val (hinj h')
    · rw [hc]
      exact ⟨fun ⟨j, e⟩ => ⟨j, j.2, (congrArg Prod.fst (hit j)).trans e⟩,
        fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, by rw [← hit]; exact e⟩⟩
    · rw [hs]
      exact ⟨fun ⟨j, e⟩ => ⟨j, j.2, by rwa [hit]⟩,
        fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, by rwa [← hit]⟩⟩
  rcases T.step_odd with h | h
  · refine ⟨T.leave, fun j => ?_, T.corner_injective, fun c => Iff.rfl, fun y => Iff.rfl⟩
    show D.turn (D.edge (T.leave j)) = _
    rw [T.edge_leave, h]
    exact Prod.ext rfl (sub_add_cancel ..)
  · refine ⟨fun j => D.edge (T.leave (-j)), fun j => ?_, fun i j e => ?_, fun c => ?_, fun y => ?_⟩
    · show D.turn (D.edge (D.edge (T.leave (-j)))) = D.edge (T.leave (-(j + 1)))
      rw [D.edge_edge, T.edge_leave (-(j + 1)), h, show -(j + 1) + 1 = -j by abel]
      exact Prod.ext rfl ((by decide : ∀ s : Fin 4, s + 1 = s - 3) _)
    · simp only [T.edge_leave] at e
      have := T.corner_injective e
      simpa using this
    · constructor
      · rintro ⟨k, e⟩
        exact ⟨-(k - 1), by
          show (D.edge (T.leave (- -(k - 1)))).1 = c
          rwa [neg_neg, T.edge_leave, sub_add_cancel]⟩
      · rintro ⟨j, e⟩
        change (D.edge (T.leave (-j))).1 = c at e
        exact ⟨-j + 1, by rwa [T.edge_leave] at e⟩
    · simp only [D.edge_edge]
      exact ⟨fun ⟨k, e⟩ => ⟨-k, by rw [neg_neg]; exact e.symm⟩,
        fun ⟨j, e⟩ => ⟨-j, e.symm⟩⟩

namespace LinkHomology

open UnorientedDiagram in
/-- Off the bigon, the points of one circle of the resolution in which the strands run past each
other are on one component, if the circle meets no old crossing of that component. -/
theorem ReidemeisterTwoData.componentSetoid_of_stateSetoid (M : ReidemeisterTwoData D D')
    {z z' : Fin D'.numCrossings × Fin 4}
    (hl : ∀ c u, D'.stateSetoid {M.crossingB} z (M.old c, u) →
      ¬ D'.componentSetoid z (M.old c, u))
    (hz : ¬ M.IsInner z) (hz' : ¬ M.IsInner z') (h : D'.stateSetoid {M.crossingB} z z') :
    D'.componentSetoid z z' := by
  classical
  set B : Finset (Fin D'.numCrossings) := {M.crossingB}
  have ha : M.crossingA ∉ B := by simp [B, M.crossingA_ne_crossingB]
  have hb : M.crossingB ∈ B := by simp [B]
  obtain ⟨pa₀, pa₁, pa₂, pa₃⟩ := (smoothPartner_even B M.crossingA M.s_even).2 ha
  obtain ⟨pb₀, pb₁, pb₂, pb₃⟩ := (smoothPartner_even B M.crossingB M.t_even).1 hb
  let r : Fin D'.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4 :=
    fun y => if M.IsInner y then D'.smoothPartner B y else y
  have hedge : ∀ y, D'.componentSetoid y (D'.edge y) := fun y => .rel _ _ (Or.inl rfl)
  have hopp : ∀ y, D'.componentSetoid y (D'.opposite y) := fun y => .rel _ _ (Or.inr rfl)
  -- the outer slots that one side joins through the bigon
  have path₁ : D'.componentSetoid (M.crossingA, M.s + 1) (M.crossingB, M.t + 3) := by
    refine .trans _ _ _ (hopp _) ?_
    rw [show D'.opposite (M.crossingA, M.s + 1) = (M.crossingA, M.s + 3) from
      Prod.ext rfl ((by decide : ∀ u : Fin 4, u + 1 + 2 = u + 3) _)]
    refine .trans _ _ _ (hedge _) ?_
    rw [M.edge_s_add_three, show (M.crossingB, M.t + 3) = D'.opposite (M.crossingB, M.t + 1) from
      Prod.ext rfl ((by decide : ∀ u : Fin 4, u + 3 = u + 1 + 2) _)]
    exact hopp _
  have path₂ : D'.componentSetoid (M.crossingA, M.s + 2) (M.crossingB, M.t + 2) := by
    refine .trans _ _ _ (.symm _ _ (hopp (M.crossingA, M.s))) ?_
    refine .trans _ _ _ (hedge _) ?_
    rw [M.edge_s]
    exact hopp _
  let P : Fin D'.numCrossings × Fin 4 → Prop :=
    fun y => D'.stateSetoid B z y ∧ D'.componentSetoid z (r y)
  have hPedge : ∀ y, P y → P (D'.edge y) := by
    rintro y ⟨hs, hy⟩
    refine ⟨.trans _ _ _ hs (.rel _ _ (Or.inl rfl)), ?_⟩
    by_cases hi : M.IsInner y
    · have hi' := M.exists_isInner_edge hi
      simp only [r, hi, hi', if_true] at hy ⊢
      refine .trans _ _ _ hy ?_
      rcases hi with rfl | rfl | rfl | rfl
      · rw [M.edge_s, pa₀, pb₀]; exact path₁
      · rw [M.edge_s_add_three, pa₃, pb₁]; exact path₂
      · rw [M.edge_t, pa₀, pb₀]; exact .symm _ _ path₁
      · rw [M.edge_t_add_one, pa₃, pb₁]; exact .symm _ _ path₂
    · have hi' : ¬ M.IsInner (D'.edge y) := fun h =>
        hi (D'.edge_edge y ▸ M.exists_isInner_edge h)
      simp only [r, hi, hi', if_false] at hy ⊢
      exact .trans _ _ _ hy (hedge y)
  have hPsm : ∀ y, P y → P (D'.smoothPartner B y) := by
    rintro ⟨c, u⟩ ⟨hs, hy⟩
    refine ⟨.trans _ _ _ hs (.rel _ _ (Or.inr rfl)), ?_⟩
    have hinv := D'.smoothPartner_involutive B (c, u)
    have hpair : (M.IsInner (c, u) ∧ ¬ M.IsInner (D'.smoothPartner B (c, u))) ∨
        (¬ M.IsInner (c, u) ∧ M.IsInner (D'.smoothPartner B (c, u))) := by
      have h₄ : ∀ v w : Fin 4, v = w ∨ v = w + 1 ∨ v = w + 2 ∨ v = w + 3 := by decide
      have hA : ∀ w : Fin 4, (w + 1 ≠ w ∧ w + 1 ≠ w + 3) ∧ (w + 2 ≠ w ∧ w + 2 ≠ w + 3) := by
        decide
      have hB : ∀ w : Fin 4, (w + 3 ≠ w ∧ w + 3 ≠ w + 1) ∧ (w + 2 ≠ w ∧ w + 2 ≠ w + 1) := by
        decide
      by_cases hcA : c = M.crossingA
      · subst hcA
        obtain ⟨h₁, h₂⟩ := hA M.s
        rcases h₄ u M.s with rfl | rfl | rfl | rfl <;>
          simp [pa₀, pa₁, pa₂, pa₃, M.isInner_crossingA_iff, h₁.1, h₁.2, h₂.1, h₂.2]
      by_cases hcB : c = M.crossingB
      · subst hcB
        obtain ⟨h₁, h₂⟩ := hB M.t
        rcases h₄ u M.t with rfl | rfl | rfl | rfl <;>
          simp [pb₀, pb₁, pb₂, pb₃, M.isInner_crossingB_iff, h₁.1, h₁.2, h₂.1, h₂.2]
      obtain ⟨c', rfl⟩ := M.exists_old_of_ne hcA hcB
      exact absurd (by simpa only [r, M.not_isInner_old c' u, if_false] using hy) (hl c' u hs)
    rcases hpair with ⟨hi, hi'⟩ | ⟨hi, hi'⟩
    · simpa [r, hi, hi'] using hy
    · simpa [r, hi, hi', hinv] using hy
  have key : ∀ y y', D'.stateSetoid B y y' → (P y ↔ P y') := by
    intro y y' hyy
    induction hyy with
    | rel a b e =>
      rcases e with rfl | rfl
      · exact ⟨hPedge a, fun h => D'.edge_edge a ▸ hPedge _ h⟩
      · exact ⟨hPsm a, fun h => D'.smoothPartner_involutive B a ▸ hPsm _ h⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have := ((key z z' h).1 ⟨.refl _, by simpa only [r, hz, if_false] using .refl _⟩).2
  simpa [r, hz'] using this

/-- In the second configuration of the third move, too, the slots slide along the triangle. -/
theorem ReidemeisterMove.rotateSlots_slidSlot (M : ReidemeisterThreeData D.mirror D'.mirror)
    (y : Fin D.numCrossings × Fin 4) :
    D'.rotateSlots (mirrorTurn D') (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u y) =
      Prod.map (slideMirrorThree M).crossing id
        (D.slideMove (slideMirrorThree M).triangle.leave (D.rotateSlots (mirrorTurn D) y)) := by
  refine (congrArg (D'.rotateSlots (ReidemeisterMove.mirrorTurn D'))
    ((M.slidSlot_eq y).trans
      (congrArg (Prod.map M.slidCrossing id) (M.slidePerm_eq_slideMove y)))).trans ?_
  have he : ∀ z, D.edge (LinkDiagram.SlidTriangle.turnSlot (D := D.mirror)
      (Equiv.refl (Fin D.numCrossings)) (mirrorTurn D) z) =
      LinkDiagram.SlidTriangle.turnSlot (D := D.mirror) (Equiv.refl (Fin D.numCrossings))
        (mirrorTurn D) (D.mirror.edge z) := fun z =>
    ((D.rotateSlots (mirrorTurn D)).apply_symm_apply _).symm
  refine Eq.trans ?_ (congrArg (Prod.map (slideMirrorThree M).crossing id)
    (M.slidTriangle.slideMove_turnSlot (X := D) (Equiv.refl (Fin D.numCrossings))
      (mirrorTurn D) he y)).symm
  have h : (!D'.isPositive (M.slidCrossing (D.mirror.slideMove M.slidTriangle.leave y).1)) =
      !D.isPositive (D.mirror.slideMove M.slidTriangle.leave y).1 := M.isPositive_eq _
  refine Prod.ext rfl ?_
  exact congrArg (fun b : Bool =>
    (D.mirror.slideMove M.slidTriangle.leave y).2 + if b then (3 : Fin 4) else 1) (Bool.not_inj h)

namespace KhovanovRozansky.DiagramMatching

/-- Matched marks on circles follow the relations of a step. -/
def PlacesFollow (L : DiagramMatching D D') (R : StepRel D D') : Prop :=
  ∀ m m', m' ∈ L.marks m →
    (∀ f g, L.marking.toMark m = .inr f → L.marking'.toMark m' = .inr g → R.circle f g) ∧
    (∀ f y, L.marking.toMark m = .inr f → L.marking'.toMark m' = .inl y → R.circleSlot f y.1) ∧
    ∀ y g, L.marking.toMark m = .inl y → L.marking'.toMark m' = .inr g → R.slotCircle y.1 g

theorem PlacesFollow.symm {L : DiagramMatching D D'} {R : StepRel D D'}
    (h : L.PlacesFollow R) : L.symm.PlacesFollow R.swap := fun m m' hm =>
  have ⟨h₁, h₂, h₃⟩ := h m' m ((PEquiv.mem_iff_mem L.marks).1 hm)
  ⟨fun f g hf hg => h₁ g f hg hf, fun f y hf hy => h₃ y f hy hf,
    fun y g hy hg => h₂ g y hg hy⟩

/-- Across a triangle an outer end goes to the end to which the inner end of its strand is
taken. -/
def TriangleFollows (L : DiagramMatching D D') (R : StepRel D D') : Prop :=
  ∀ x u, L.crossings x.1 = none → L.marking.slotVariable x = X u → L.marks u ≠ none →
    L.crossings (D.edge (D.opposite x)).1 = none →
    ∀ w, L.marking.slotVariable (D.opposite x) = X w → L.marks w = none →
    ∀ c', R.crossing (D.edge (D.opposite x)).1 c' →
    ∀ u', L.marking'.slotVariable (c', (D.edge (D.opposite x)).2) = X u' → u' ∈ L.marks u

/-- Nothing but `k` arcs is inside the first diagram. -/
def HasOnlyArcs (L : DiagramMatching D D') (k : ℕ) : Prop :=
  Nat.card {c // L.crossings c = none} = 0 ∧ Nat.card {j // L.arcs j = none} = k ∧
    Nat.card {m // L.marks m = none} = 0

/-- What is inside has the shape of a Reidemeister move. -/
def HasMoveShape (L : DiagramMatching D D') : Prop :=
  (L.HasFace 3 ∧ L.symm.HasFace 3) ∨
    ∃ k ∈ ({1, 2} : Set ℕ), (L.HasOnlyArcs k ∧ L.symm.HasFace k) ∨
      (L.HasFace k ∧ L.symm.HasOnlyArcs k)

theorem HasMoveShape.symm {L : DiagramMatching D D'} (h : L.HasMoveShape) :
    L.symm.HasMoveShape := by
  rcases h with ⟨h₁, h₂⟩ | ⟨k, hk, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  exacts [.inl ⟨h₂, h₁⟩, .inr ⟨k, hk, .inr ⟨h₂, h₁⟩⟩, .inr ⟨k, hk, .inl ⟨h₂, h₁⟩⟩]

/-- The matching follows the move in both directions and has its shape. -/
def FollowsMove (L : DiagramMatching D D') (m : ReidemeisterMove D D') : Prop :=
  (L.HasDistinctBoundary ∧ L.symm.HasDistinctBoundary) ∧
  (∀ c c', c' ∈ L.crossings c → m.stepRel.crossing c c' ∧ c ∉ m.triangle ∧
    ∀ a ∈ m.triangle, ¬ m.stepRel.crossing a c') ∧
  L.PlacesFollow m.stepRel ∧ L.TriangleFollows m.stepRel ∧
  L.symm.TriangleFollows m.stepRel.swap ∧ L.HasMoveShape

variable {L : DiagramMatching D D'} {S₀ : Finset (Fin D.numCrossings)}
  {old : Fin D.numCrossings → Fin D'.numCrossings}
  {point : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles → Prop}
  {sides : List (Fin D.numCrossings × Fin 4)} {sides' : List (Fin D'.numCrossings × Fin 4)}
  {k : ℕ}

/-- Marks of circles follow a step whose relations allow the points of a prescribed matching
without arcs inside the second diagram. -/
theorem IsPrescribed.placesFollow
    (h : L.IsPrescribed S₀ old point (sides.map .inl) (sides'.map .inl) k 0) {R : StepRel D D'}
    (hcirc : ∀ f g, point f (.inr g) → R.circle f g)
    (hslot : ∀ f y₀, point f (.inl y₀) → ¬(y₀ ∈ sides' ∨ D'.edge y₀ ∈ sides') →
      ∀ y, y = y₀ ∨ y = D'.edge y₀ → R.circleSlot f y) :
    L.PlacesFollow R := by
  intro m m' hm
  refine ⟨fun f g hf hg => ?_, fun f y hf hy => ?_, fun y g hy hg => ?_⟩
  · obtain ⟨z, hz, hz'⟩ := h.2.1 f m m' ((LinkMarking.markLiesOn_iff _ m (.inr f)).2 hf) hm
    rw [LinkMarking.markLiesOn_iff, hg] at hz'
    rcases z with y₀ | l
    · exact absurd hz'.symm (owner_inl_ne_inr y₀ g)
    · obtain rfl : g = l := Sum.inr.inj hz'
      exact hcirc f g hz
  · obtain ⟨z, hz, hz'⟩ := h.2.1 f m m' ((LinkMarking.markLiesOn_iff _ m (.inr f)).2 hf) hm
    rw [LinkMarking.markLiesOn_iff, hy] at hz'
    rcases z with y₀ | l
    · refine hslot f y₀ hz (fun hside => ?_) y.1 ((markAt_eq_inl_iff y₀ y).1 hz'.symm)
      have hnone : L.marks.symm m' = none := by
        rw [h.symm_marks_eq_none_iff, hy]
        rcases hside with hside | hside
        exacts [⟨_, hside, hz'⟩, ⟨_, hside, hz'.trans (markAt_edge D' y₀).symm⟩]
      rw [(PEquiv.mem_iff_mem L.marks).2 hm] at hnone
      cases hnone
    · exact absurd hz' Sum.inl_ne_inr
  · have harcs : ∀ j, L.arcs.symm j ≠ none := fun j hj =>
      (Finite.card_eq_zero_iff.1 h.2.2.2.2.2.2.2.2.2).false ⟨j, hj⟩
    obtain ⟨f, hf⟩ :=
      exists_toMark_eq_inr (fun j _ _ hj _ => absurd hj (harcs j)) hm hg
    rw [hy] at hf
    cases hf

/-- A move that adds crossings: what holds of a matching that it prescribes. -/
theorem IsPrescribed.followsMove_adding {m : ReidemeisterMove D D'}
    (h : L.IsPrescribed ∅ old point [] (sides'.map .inl) k 0) (hk : k ∈ ({1, 2} : Set ℕ))
    (hR : ∀ c c', m.stepRel.crossing c c' ↔ c' = old c) (htri : m.triangle = ∅)
    (hcirc : ∀ f g, point f (.inr g) → m.stepRel.circle f g)
    (hslot : ∀ f y₀, point f (.inl y₀) → ¬(y₀ ∈ sides' ∨ D'.edge y₀ ∈ sides') →
      ∀ y, y = y₀ ∨ y = D'.edge y₀ → m.stepRel.circleSlot f y)
    {x : Fin D'.numCrossings × Fin 4} (hper : (faceStep D')^[k] x = x)
    (hinj : Set.InjOn (fun i => ((faceStep D')^[i] x).1) (Set.Iio k))
    (hc : ∀ c', (∀ c, old c ≠ c') ↔ ∃ i < k, ((faceStep D')^[i] x).1 = c')
    (hsides : ∀ y, (y ∈ sides' ∨ D'.edge y ∈ sides') ↔
      ∃ i < k, y = (faceStep D')^[i] x ∨ y = D'.edge ((faceStep D')^[i] x)) :
    L.FollowsMove m := by
  have h' : L.IsPrescribed ∅ old point (([] : List _).map .inl) (sides'.map .inl) k 0 := h
  have hnone : ∀ c, L.crossings c ≠ none := fun c hc₀ =>
    Finset.notMem_empty c ((h.crossings_eq_none_iff c).1 hc₀)
  refine ⟨⟨h.2.2.1, h.2.2.2.1⟩, fun c c' hcc => ⟨(hR c c').2 ((h.1 c c').1 hcc).2.symm,
      by rw [htri]; exact Finset.notMem_empty c, fun a ha => by simp [htri] at ha⟩,
    h'.placesFollow hcirc hslot,
    fun y _ hy => absurd hy (hnone y.1), fun y u _ _ _ he w _ _ c' hc' => ?_,
    .inr ⟨k, hk, .inl ⟨⟨?_, h.2.2.2.2.2.2.2.2.1, ?_⟩, h'.hasFace_symm hper hinj
      (fun c' => ⟨fun H => (hc c').1 fun c => H c (Finset.notMem_empty c),
        fun H c _ => (hc c').2 H c⟩) hsides⟩⟩⟩
  · exact absurd ((hR c' _).1 hc').symm
      ((h.symm_crossings_eq_none_iff _).1 he c' (Finset.notMem_empty c'))
  · exact Nat.card_eq_zero.2 (.inl ⟨fun c => hnone c.1 c.2⟩)
  · refine Nat.card_eq_zero.2 (.inl ⟨fun u => ?_⟩)
    obtain ⟨y, hy, -⟩ := (h'.marks_eq_none_iff u.1).1 u.2
    exact absurd hy List.not_mem_nil

/-- A third move: what holds of a matching that it prescribes and that follows the slide. -/
theorem IsPrescribed.followsMove_slide {m : ReidemeisterMove D D'} (S : m.Slide)
    (h : L.IsPrescribed m.innerOld m.outerCrossing (fun i z => z = m.circlePoint i)
      (m.oldSides.map .inl) (m.newSides.map .inl) 0 0)
    (htri : m.triangle = m.innerOld)
    (hslide : ∀ x a a' l, a' ∈ L.marks a → L.marking.slotVariable x = X a →
      L.marking'.slotVariable (Prod.map S.crossing id (D.slideMove S.triangle.leave x)) = X l →
        a' = l) :
    L.FollowsMove m := by
  classical
  have hcorner : ∀ c, c ∈ m.innerOld ↔ S.triangle.IsCorner c := S.mem_innerOld
  have hcross : ∀ c c', c' ∈ L.crossings c → ¬S.triangle.IsCorner c ∧ S.crossing c = c' :=
    fun c c' hcc => by
      obtain ⟨hc, he⟩ := (h.1 c c').1 hcc
      rw [hcorner] at hc
      exact ⟨hc, (S.outerCrossing_eq c hc).symm.trans he⟩
  have hnew : ∀ {y u}, L.marking'.slotVariable y = X u →
      (L.marks.symm u = none ↔ m.IsNewSide y) := fun hy => h.symm_slot_eq_none_iff hy
  have hold : ∀ {y u}, L.marking.slotVariable y = X u →
      (L.marks u = none ↔ S.triangle.IsSide y) := fun hy =>
    (h.slot_eq_none_iff hy).trans (S.isOldSide_iff _)
  refine ⟨⟨h.2.2.1, h.2.2.2.1⟩, fun c c' hcc => ?_, h.placesFollow (fun f g hg => ?_)
      (fun f y₀ hy => ?_), fun x u _ hu hum _ w hw hwm c' hc' u' hu' => ?_,
    fun x u _ hu hum _ w hw hwm c' hc' u' hu' => ?_, .inl ⟨?_, ?_⟩⟩
  · obtain ⟨hc, rfl⟩ := hcross c c' hcc
    refine ⟨(S.stepRel_crossing _ _).2 rfl, by rwa [htri, hcorner], fun a ha hr => hc ?_⟩
    rw [htri, hcorner] at ha
    rwa [S.crossing.injective ((S.stepRel_crossing _ _).1 hr)]
  · rw [S.stepRel_circle]
    exact Sum.inr.inj (hg.trans (S.circlePoint_eq f))
  · exact absurd (hy.trans (S.circlePoint_eq f)) Sum.inl_ne_inr
  · -- an outer end before the slide
    have hx : S.triangle.IsSide (D.opposite x) := (hold hw).1 hwm
    obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.1 hum
    obtain rfl := (S.stepRel_crossing _ _).1 hc'
    obtain rfl := hslide x u a' u' ha' hu (by rw [S.triangle.move_opposite_side hx]; exact hu')
    exact ha'
  · -- an outer end after the slide
    obtain ⟨x₁, rfl⟩ : ∃ x₁, Prod.map S.crossing id x₁ = x :=
      ⟨Prod.map S.crossing.symm id x, Prod.ext (S.crossing.apply_symm_apply _) rfl⟩
    have hx : S.triangle.IsSide x₁ := by
      have := (S.isNewSide_iff (D.opposite x₁)).1 ((hnew hw).1 hwm)
      rwa [LinkDiagram.opposite_opposite] at this
    have he : D'.edge (D'.opposite (Prod.map S.crossing id x₁)) =
        Prod.map S.crossing id (D.opposite (D.edge x₁)) := by
      rw [← (S.triangle.isReversed_of_isSide hx : _ = _)]
      exact (LinkDiagram.map_edgeAlong S.crossing (D.opposite x₁)).symm
    rw [he] at hc'
    obtain rfl : c' = (D.opposite (D.edge x₁)).1 :=
      S.crossing.injective ((S.stepRel_crossing _ _).1 hc').symm
    rw [he] at hu'
    change L.marking.slotVariable (D.opposite (D.edge x₁)) = X u' at hu'
    obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.1 fun hn : L.marks u' = none =>
      S.triangle.not_isSide_opposite (S.triangle.isSide_edge hx) ((hold hu').1 hn)
    obtain rfl := hslide _ u' a' u ha' hu' (by
      rw [← S.triangle.move_side hx, S.triangle.move_move]; exact hu)
    exact (PEquiv.mem_iff_mem L.marks).2 ha'
  · obtain ⟨x, hper, hinj, hc, hs⟩ := S.triangle.exists_face
    exact h.hasFace hper hinj (fun c => (hcorner c).trans (hc c))
      fun y => (S.isOldSide_iff y).trans (hs y)
  · let T' := S.triangle.reverse S.crossing
      (G := fun y => Prod.map S.crossing id (D.edge (Prod.map S.crossing.symm id y)))
      (fun x => (LinkDiagram.map_edgeAlong S.crossing x).symm) (fun x => by simp [Prod.map])
    obtain ⟨x, hper, hinj, hc, hs⟩ := T'.exists_face
    refine h.hasFace_symm hper hinj (fun c' => Iff.trans ?_ (hc c')) fun y => Iff.trans ?_ (hs y)
    · obtain ⟨c, rfl⟩ := S.crossing.surjective c'
      rw [S.triangle.isCorner_reverse]
      refine ⟨fun H => by_contra fun hn => H c (mt (hcorner c).1 hn) (S.outerCrossing_eq c hn),
        fun H a ha e => ?_⟩
      rw [hcorner] at ha
      exact ha (S.crossing.injective ((S.outerCrossing_eq a ha).symm.trans e) ▸ H)
    · obtain ⟨y₁, rfl⟩ := (S.crossing.surjective.prodMap Function.surjective_id) y
      exact (S.isNewSide_iff y₁).trans (S.triangle.isSide_reverse _ _ _ y₁).symm

variable {m : ReidemeisterMove D D'}

/-- A matching made by a move follows it, provided that in a second move the points of the free
circles are off the bigon. -/
theorem IsMove.followsMove (hL : L.IsMove m)
    (hout : ∀ M, m = .two M → ∀ i x, M.freeCircle i = .inl x → ¬ m.IsNewSide x) :
    L.FollowsMove m := by
  classical
  cases m with
  | one M =>
    have hkink : D'.edge (M.crossing, M.s) = (M.crossing, M.s + 1) := M.isKink
    refine hL.followsMove_adding (.inl rfl) (fun _ _ => Iff.rfl) rfl (fun f g hg => hg.symm)
      (fun f y₀ hy _ y e => ⟨y₀, hy.symm, ?_⟩) (x := (M.crossing, M.s + 1))
      ?_ (fun i hi j hj _ => by simp only [Set.mem_Iio] at hi hj; omega) (fun c' => ?_) fun y => ?_
    · refine (Canon.mem_closureUnder_iff D'.edge.injective D'.opposite_involutive.injective).2 ?_
      rcases e with rfl | rfl
      exacts [.refl _, .rel _ _ (Or.inl rfl)]
    · show D'.turn (D'.edge (M.crossing, M.s + 1)) = _
      exact congrArg D'.turn ((congrArg D'.edge hkink.symm).trans (D'.edge_edge _))
    · refine ⟨fun H => ⟨0, one_pos, ?_⟩, ?_⟩
      · by_contra hne
        obtain ⟨c, hc⟩ := (M.isErasure.2.1 c').2 fun hm => hne (Finset.mem_singleton.1 hm).symm
        exact H c hc
      · rintro ⟨i, hi, rfl⟩ c hc
        obtain rfl : i = 0 := by omega
        exact (M.isErasure.2.1 _).1 ⟨c, hc⟩ (Finset.mem_singleton_self _)
    · have e : D'.edge (M.crossing, M.s + 1) = (M.crossing, M.s) := by
        rw [← hkink, D'.edge_edge]
      simp only [ReidemeisterMove.newSides, List.mem_singleton, Nat.lt_one_iff, exists_eq_left,
        Function.iterate_zero, id_eq, e]
      exact or_comm.trans (or_congr
        ⟨fun h => by rw [← D'.edge_edge y, h]; exact hkink, fun h => h ▸ e⟩ Iff.rfl)
  | two M =>
    refine hL.followsMove_adding (.inr rfl) (fun _ _ => Iff.rfl) rfl (fun f g hg => ?_)
      (fun f y₀ hy hside y e => ?_) (x := (M.crossingA, M.s)) ?_ ?_ (fun c' => ?_) fun y => ?_
    · change markedCircle (D := D'.toUnorientedDiagram) _ _ = markedCircle (M.freeCircle f) _
        at hg
      rcases hf : M.freeCircle f with w | l <;> rw [hf] at hg
      · exact absurd hg (markedCircle_inr_ne_inl _ _ _)
      · exact hf.trans (congrArg Sum.inr (Sum.inr.inj hg).symm)
    · change markedCircle (D := D'.toUnorientedDiagram) _ _ = markedCircle (M.freeCircle f) _
        at hy
      rcases hf : M.freeCircle f with w | l <;> rw [hf] at hy
      · refine ⟨w, hf, ?_⟩
        refine (Canon.mem_closureUnder_iff D'.edge.injective
          D'.opposite_involutive.injective).2 ?_
        have hw : ¬ M.IsInner w := fun hi => hout M rfl f w hf ((M.isNewSide_iff w).2 hi)
        have hy₀ : ¬ M.IsInner y₀ := fun hi => hside ((M.isNewSide_iff y₀).2 hi)
        have hl : ∀ c u, D'.stateSetoid {M.crossingB} w (M.old c, u) →
            ¬ D'.componentSetoid w (M.old c, u) := fun c u hs _ => by
          refine (M.freeCircle_range (markedCircle (M.freeCircle f) {M.crossingB})).1
            ⟨f, rfl⟩ c u ?_
          rw [hf]
          exact ((D'.circleThrough_eq_iff _).2 hs).symm
        have := M.componentSetoid_of_stateSetoid hl hw hy₀
          (Setoid.symm' _ ((markedCircle_inl_eq_iff _).1 hy))
        rcases e with rfl | rfl
        exacts [this, .trans _ _ _ this (.rel _ _ (Or.inl rfl))]
      · exact absurd hy.symm (markedCircle_inr_ne_inl _ _ _)
    · show D'.turn (D'.edge (D'.turn (D'.edge (M.crossingA, M.s)))) = _
      rw [M.edge_s]
      show D'.turn (D'.edge (M.crossingB, M.t + 1)) = _
      rw [M.edge_t_add_one]
      exact Prod.ext rfl ((by decide : ∀ s : Fin 4, s + 3 + 1 = s) _)
    · intro i hi j hj hij
      have h₁ : (faceStep D' (M.crossingA, M.s)).1 = M.crossingB := by
        show (D'.edge (M.crossingA, M.s)).1 = _
        rw [M.edge_s]
      simp only [Set.mem_Iio] at hi hj
      interval_cases i <;> interval_cases j <;>
        simp_all [M.crossingA_ne_crossingB, M.crossingA_ne_crossingB.symm]
    · have h₁ : (faceStep D' (M.crossingA, M.s)).1 = M.crossingB := by
        show (D'.edge (M.crossingA, M.s)).1 = _
        rw [M.edge_s]
      constructor
      · intro H
        by_cases hA : c' = M.crossingA
        · exact ⟨0, two_pos, hA.symm⟩
        · by_cases hB : c' = M.crossingB
          · exact ⟨1, one_lt_two, h₁.trans hB.symm⟩
          · obtain ⟨c, hc⟩ := M.exists_old_of_ne hA hB
            exact absurd hc (H c)
      · rintro ⟨i, hi, rfl⟩ c
        interval_cases i
        exacts [M.old_ne_crossingA c, h₁ ▸ M.old_ne_crossingB c]
    · have h₁ : faceStep D' (M.crossingA, M.s) = (M.crossingB, M.t + 1) := by
        show D'.turn (D'.edge (M.crossingA, M.s)) = _
        rw [M.edge_s]
        rfl
      refine (M.isNewSide_iff y).trans ⟨fun hi => ?_, ?_⟩
      · rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨0, two_pos, .inl rfl⟩
        · exact ⟨1, one_lt_two, .inr (by rw [Function.iterate_one, h₁, M.edge_t_add_one])⟩
        · exact ⟨0, two_pos, .inr M.edge_s.symm⟩
        · exact ⟨1, one_lt_two, .inl h₁.symm⟩
      · rintro ⟨i, hi, e⟩
        interval_cases i
        · rcases e with rfl | rfl
          exacts [.inl rfl, .inr (.inr (.inl M.edge_s))]
        · rw [Function.iterate_one, h₁, M.edge_t_add_one] at e
          rcases e with rfl | rfl
          exacts [.inr (.inr (.inr rfl)), .inr (.inl rfl)]
  | three M =>
    refine hL.1.followsMove_slide (ReidemeisterMove.slideThree M) rfl fun x a a' l ha hx hl =>
      hL.2 x a a' l ha hx ?_
    refine Eq.trans (congrArg L.marking'.slotVariable ?_) hl
    refine (M.slidSlot_eq x).trans ?_
    exact congrArg (Prod.map M.slidCrossing id) (M.slidePerm_eq_slideMove x)
  | mirrorThree M =>
    refine hL.1.followsMove_slide (ReidemeisterMove.slideMirrorThree M) rfl
      fun x a a' l ha hx hl => ?_
    obtain ⟨y, rfl⟩ := (D.rotateSlots (ReidemeisterMove.mirrorTurn D)).surjective x
    refine hL.2 y a a' l ha hx (Eq.trans ?_ hl)
    exact congrArg L.marking'.slotVariable (ReidemeisterMove.rotateSlots_slidSlot M y)

end KhovanovRozansky.DiagramMatching

end LinkHomology

end Canon

end
