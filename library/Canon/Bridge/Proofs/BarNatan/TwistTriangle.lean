/-
The links of third moves under the twists.
-/
import Canon.Bridge.Proofs.BarNatan.TwistMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleCircles

/-!
# The links of third moves commute with the twists

The two inclusions that define the map of a third move, and in the second configuration of the
triangle the two projections, are cylinders away from the triangle.  So when the triangle carries no
label their entries commute with the twists, those into the first diagram with sign one and the
others with one sign for the move.

## Main results

* `Canon.LinkHomology.commutesWithTwist_leftLink`, `Canon.LinkHomology.commutesWithTwist_rightLink`;
* `Canon.LinkHomology.commutesWithTwist_mirrorLeftLink`,
  `Canon.LinkHomology.commutesWithTwist_mirrorRightLink`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology

open _root_.Canon.BarNatan UnorientedVirtualTangleDiagram

variable {D D' : LinkDiagram} {δ : MarkedPoint D.toUnorientedDiagram → Bool}
  {δ' : MarkedPoint D'.toUnorientedDiagram → Bool}

/-- Points of one circle have one label, planar or not. -/
theorem label_eq_of_markedCircle (hδ : D.IsPieceLabelling δ) {B : Finset (Fin D.numCrossings)}
    {p q : MarkedPoint D.toUnorientedDiagram} (h : markedCircle p B = markedCircle q B) :
    δ p = δ q := by
  rcases p with x | k <;> rcases q with y | l
  · exact ((LabelledMatch.refl δ).stateSetoid_map hδ (fun _ _ => Iff.rfl)
      ((D.toUnorientedDiagram.circleThrough_eq_iff B).1 h)).1
  · nomatch h
  · nomatch h
  · exact congrArg (fun k => δ (.inr k)) (Sum.inr_injective h)

/-- A piece labelling read on the mirror image is one. -/
theorem isPieceLabelling_mirror (hδ : D.IsPieceLabelling δ) :
    D.mirror.IsPieceLabelling (δ ∘ mirrorPoint D) where
  edge := fun (x : Fin D.numCrossings × Fin 4) => by
    show δ (.inl (D.rotateSlots D.mirrorShift ((D.rotateSlots D.mirrorShift).symm
      (D.edge (D.rotateSlots D.mirrorShift x))))) = δ (.inl (D.rotateSlots D.mirrorShift x))
    rw [Equiv.apply_symm_apply, hδ.edge]
  turn := fun (x : Fin D.numCrossings × Fin 4) =>
    (label_slot hδ x.1 _).trans (label_slot hδ x.1 _).symm

section Triangle

open ReidemeisterThreeData (corner)

variable (M : ReidemeisterThreeData D D') (hδ : D.IsPieceLabelling δ)
  (hδ' : D'.IsPieceLabelling δ') (hc : ReidemeisterMove.CompatThree M δ δ')
  (h₀ : δ (.inl (M.crossingA, 0)) = false)

/-- How the labelled points of the two sides of a third move correspond. -/
abbrev trianglePoint :
    MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram :=
  mapPoint M.samePlace fun k => .inr (Fin.cast M.numFreeCircles_eq k)

include hδ h₀

/-- The corners of an unlabelled triangle are unlabelled. -/
theorem label_triangle (k : Fin 3) (i : Fin 4) : δ (.inl (M.corner k, i)) = false := by
  rw [label_slot hδ]
  match k with
  | 0 => exact h₀
  | 1 =>
    rw [← label_slot hδ (M.corner 1) M.t, show (M.corner 1, M.t) = D.edge (M.crossingA, M.s) from
      M.edge_ab.symm, hδ.edge, label_slot hδ, h₀]
  | 2 =>
    rw [← label_slot hδ (M.corner 2) (M.u + cornerTurn M.s), ← hδ.edge,
      show D.edge (M.corner 2, M.u + cornerTurn M.s) = _ from M.edge_ca, label_slot hδ]
    exact h₀

/-- A labelled crossing is not a corner of the triangle. -/
theorem ne_corner {x : Fin D.numCrossings × Fin 4} (hx : δ (.inl x) = true) (k : Fin 3) :
    M.corner k ≠ x.1 := fun e =>
  Bool.false_ne_true ((label_triangle M hδ h₀ k x.2).symm.trans
    ((congrArg (fun c => δ (.inl (c, x.2))) e).trans hx))

include hδ' hc

/-- The corners of the slid triangle are unlabelled. -/
theorem label_slidTriangle (k : Fin 3) (i : Fin 4) :
    δ' (.inl (M.samePlace (M.corner k), i)) = false := by
  obtain ⟨l, hl, hs⟩ : ∃ l, Equiv.swap (0 : Fin 3) 1 (Triangle.slide l).1 = k ∧
      Triangle.side l = l := by
    revert k; decide
  obtain ⟨-, e01, -, -, -, -, e12, -, -, e21, -, -⟩ := M.localSlot_eq
  have hn : ∀ l', Triangle.side l' ≠ l' → l ≠ l' := fun l' h e => h (e ▸ hs)
  have h₁ : M.localSlot l ∉ (ReidemeisterMove.three M).oldSides := by
    intro h
    simp only [ReidemeisterMove.oldSides, List.mem_cons, List.not_mem_nil, or_false] at h
    rw [← e01, ← e12, ← e21] at h
    rcases h with h | h | h <;> exact hn _ (by decide) (M.localSlot_injective h)
  have h₂ : D.edge (M.localSlot l) ∉ (ReidemeisterMove.three M).oldSides := by
    intro h
    simp only [ReidemeisterMove.oldSides, List.mem_cons, List.not_mem_nil, or_false] at h
    rw [← e01, ← e12, ← e21] at h
    rcases h with h | h | h <;>
      · have h' := congrArg D.edge h
        rw [D.edge_edge, M.side_localSlot _ (by decide)] at h'
        exact hn _ (by decide) (M.localSlot_injective h')
  have h₃ := hc.1 (M.localSlot l) h₁ h₂
  rw [M.slidPoint_inl, M.slideEquiv_localSlot, hl] at h₃
  exact (label_slot hδ' _ i).trans ((label_slot hδ' _ _).symm.trans
    (h₃.trans (label_triangle M hδ h₀ l.1 _)))

/-- Compatible colourings with an unlabelled triangle agree at all slid points. -/
theorem label_slidPoint (p : MarkedPoint D.toUnorientedDiagram) :
    δ' (M.slidPoint p) = δ p := by
  rcases p with x | k
  swap
  · exact hc.2 k
  by_cases hx : ∃ k, M.corner k = x.1
  · obtain ⟨l, rfl⟩ := (M.corner_or_not x).2 hx
    rw [M.slidPoint_inl, M.slideEquiv_localSlot, label_slidTriangle M hδ hδ' hc h₀]
    exact (label_triangle M hδ h₀ l.1 _).symm
  · have hn : ∀ y ∈ (ReidemeisterMove.three M).oldSides, ∃ k, M.corner k = y.1 := by
      intro y hy
      simp only [ReidemeisterMove.oldSides, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    refine hc.1 x (fun h => hx (hn x h)) fun h => hx ?_
    simp only [ReidemeisterMove.oldSides, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;>
      · rw [← D.edge_edge x, h]
        first
        | exact ⟨1, (congrArg Prod.fst M.edge_ab).symm⟩
        | exact ⟨2, (congrArg Prod.fst M.edge_bc).symm⟩
        | exact ⟨0, (congrArg Prod.fst M.edge_ca).symm⟩

omit hc hδ hδ' h₀ in
/-- The slots at which the correspondences of points differ from the slide are at the corners. -/
theorem exists_corner_of_mem {x : Fin D.numCrossings × Fin 4}
    (h : x ∈ [(M.crossingA, M.s), (M.crossingB, M.t), (M.crossingB, M.t + cornerTurn M.s),
      (M.crossingC, M.u), (M.crossingC, M.u + cornerTurn M.s),
      (M.crossingA, M.s - cornerTurn M.s)]) : ∃ k, M.corner k = x.1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩]

/-- Compatible colourings with an unlabelled triangle agree along the correspondences of points
that define the move. -/
theorem label_movedPoint (p : MarkedPoint D.toUnorientedDiagram) :
    δ' (M.bigonPoint p) = δ p ∧ δ' (M.isotopyPoint p) = δ p := by
  rcases p with x | k
  swap
  · simp only [ReidemeisterThreeData.bigonPoint, ReidemeisterThreeData.isotopyPoint, Sum.elim_inr]
    exact ⟨hc.2 k, hc.2 k⟩
  have hk : (∃ k, M.corner k = x.1) → δ (.inl x) = false := fun ⟨k, e⟩ =>
    (congrArg (fun c => δ (.inl (c, x.2))) e.symm).trans (label_triangle M hδ h₀ k x.2)
  have hif : ∀ (P : Prop) [Decidable P] (a y : Fin D.numCrossings × Fin 4),
      (P → ∃ k, M.corner k = x.1) → δ (.inl a) = false → δ (.inl y) = δ (.inl x) →
        δ (.inl (if P then a else y)) = δ (.inl x) := fun P _ a y hP ha hy => by
    by_cases h : P
    · rw [if_pos h, ha, hk (hP h)]
    · rw [if_neg h, hy]
  simp only [ReidemeisterThreeData.bigonPoint, ReidemeisterThreeData.isotopyPoint, Sum.elim_inl,
    label_slidPoint M hδ hδ' hc h₀]
  constructor
  · refine hif _ _ _ (fun h => exists_corner_of_mem M ?_) (label_triangle M hδ h₀ 0 _)
      (hif _ _ _ (fun h => exists_corner_of_mem M ?_) (label_triangle M hδ h₀ 0 _) rfl) <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
  · refine hif _ _ _ (fun h => exists_corner_of_mem M ?_) (label_triangle M hδ h₀ 2 _)
      (hif _ _ _ (fun h => exists_corner_of_mem M ?_) (label_triangle M hδ h₀ 2 _) rfl) <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)

omit hc hδ' in
/-- Off the triangle all correspondences of points are the slide. -/
theorem movedPoint_eq {p : MarkedPoint D.toUnorientedDiagram} (hp : δ p = true) :
    M.slidPoint p = trianglePoint M p ∧ M.bigonPoint p = trianglePoint M p ∧
      M.isotopyPoint p = trianglePoint M p := by
  rcases p with x | k
  swap
  · simp only [ReidemeisterThreeData.bigonPoint, ReidemeisterThreeData.isotopyPoint,
      ReidemeisterThreeData.slidPoint, mapPoint, trianglePoint, Sum.elim_inr, and_self]
  have e : M.slidPoint (.inl x) = trianglePoint M (.inl x) :=
    (M.slidPoint_inl x).trans (congrArg Sum.inl
      (M.slideEquiv_of_not (ne_corner M hδ h₀ hp)))
  have hn : ¬∃ k, M.corner k = x.1 := fun ⟨k, h⟩ => ne_corner M hδ h₀ hp k h
  simp only [ReidemeisterThreeData.bigonPoint, ReidemeisterThreeData.isotopyPoint, Sum.elim_inl]
  refine ⟨e, ?_, ?_⟩
  · refine Eq.trans (congrArg (fun y => M.slidPoint (.inl y)) ?_) e
    rw [if_neg fun h => hn (exists_corner_of_mem M ?_),
      if_neg fun h => hn (exists_corner_of_mem M ?_)] <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
  · refine Eq.trans (congrArg (fun y => M.slidPoint (.inl y)) ?_) e
    rw [if_neg fun h => hn (exists_corner_of_mem M ?_),
      if_neg fun h => hn (exists_corner_of_mem M ?_)] <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)

/-- The labelled pieces correspond across an unlabelled triangle. -/
theorem labelledMatch_triangle : LabelledMatch δ δ' M.samePlace
    fun k => .inr (Fin.cast M.numFreeCircles_eq k) where
  label p h :=
    ((congrArg δ' (movedPoint_eq M hδ h₀ h).1).symm.trans (label_slidPoint M hδ hδ' hc
        h₀ p)).trans h
  cover q h := by
    obtain ⟨p, rfl⟩ : ∃ p, M.slidPoint p = q := by
      rcases q with y | j
      · exact ⟨.inl (M.slideEquiv.symm y), (M.slidPoint_inl _).trans
          (congrArg Sum.inl (M.slideEquiv.apply_symm_apply y))⟩
      · exact ⟨.inr (Fin.cast M.numFreeCircles_eq.symm j), congrArg Sum.inr (Fin.ext rfl)⟩
    have hp : δ p = true := (label_slidPoint M hδ hδ' hc h₀ p).symm.trans h
    exact ⟨p, hp, (movedPoint_eq M hδ h₀ hp).1.symm⟩
  injective _ _ _ _ h := Fin.cast_injective _ h
  edge x hx := by
    have h : δ (.inl (D.edge x)) = true := (hδ.edge x).trans hx
    rw [← M.slideEquiv_of_not (ne_corner M hδ h₀ hx), M.edge_slideEquiv,
      M.slideEquiv_of_not (ne_corner M hδ h₀ h)]
  circle k _ := ⟨_, rfl⟩
  circle_injective _ _ _ _ h := Fin.cast_injective _ (Sum.inr_injective h)

omit hc hδ' in
/-- A state matches its image in the slid diagram. -/
theorem statesMatch_triangle (B : Finset (Fin D.numCrossings)) :
    StatesMatch δ M.samePlace B (B.image M.samePlace) ∧
      StatesMatch δ M.samePlace B (insert (M.samePlace M.crossingB)
        ((B.image M.samePlace).erase (M.samePlace M.crossingA))) := by
  have h := statesMatch_image (δ := δ) (fun _ _ h => Fin.cast_injective _ h :
    Function.Injective M.samePlace) B
  refine ⟨h, fun c hc' => (h c hc').trans ?_⟩
  have hn : ∀ k, M.samePlace c ≠ M.samePlace (M.corner k) := fun k e =>
    ne_corner M hδ h₀ (x := (c, 0)) hc' k (Fin.cast_injective _ e).symm
  simp [show M.samePlace c ≠ M.samePlace M.crossingB from hn 1,
    show M.samePlace c ≠ M.samePlace M.crossingA from hn 0]

/-- The links of the inclusion into the slid diagram are cylinders on the labelled circles. -/
theorem rightLink_spec {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    (h : M.rightLink B B' = some R) :
    StatesMatch δ M.samePlace B B' ∧
      (∀ p q, R p q → δ p = δ' q ∧
        (δ p = true → markedCircle q B' = markedCircle (trianglePoint M p) B')) ∧
      ∀ p, δ p = true → R p (trianglePoint M p) := by
  obtain ⟨hI, hG⟩ := statesMatch_triangle M hδ h₀ B
  have hb : ∀ p, δ' (M.bigonPoint p) = δ p := fun p => (label_movedPoint M hδ hδ' hc h₀ p).1
  have hi : ∀ p, δ' (M.isotopyPoint p) = δ p := fun p => (label_movedPoint M hδ hδ' hc h₀ p).2
  dsimp only [ReidemeisterThreeData.rightLink] at h
  split_ifs at h with h₁ h₂ h₃ h₄
  · obtain rfl := Option.some.inj h
    refine ⟨h₂ ▸ hI, fun p q hq => ⟨hq ▸ (hi p).symm, fun hp => ?_⟩,
      fun p hp => (movedPoint_eq M hδ h₀ hp).2.2.symm⟩
    rw [hq, (movedPoint_eq M hδ h₀ hp).2.2]
  · obtain rfl := Option.some.inj h
    refine ⟨h₃ ▸ hG, fun p q hq => ⟨hq ▸ (hb p).symm, fun hp => ?_⟩,
      fun p hp => (movedPoint_eq M hδ h₀ hp).2.1.symm⟩
    rw [hq, (movedPoint_eq M hδ h₀ hp).2.1]
  · obtain rfl := Option.some.inj h
    refine ⟨h₄ ▸ hI, fun p q hq => ?_, fun p hp => ?_⟩
    · have hl : δ p = δ' q := (hb p).symm.trans (label_eq_of_markedCircle hδ' hq.1)
      refine ⟨hl, fun hp => ?_⟩
      have hs : StatesMatch δ' id (insert (M.samePlace M.crossingB)
          ((B.image M.samePlace).erase (M.samePlace M.crossingA))) B' := by
        intro c hc'
        have hn : ∀ k, c ≠ M.samePlace (M.corner k) := fun k e => Bool.false_ne_true
          ((label_slidTriangle M hδ hδ' hc h₀ k 0).symm.trans
            ((congrArg (fun d => δ' (.inl (d, 0))) e.symm).trans hc'))
        simp [h₄, show c ≠ M.samePlace M.crossingB from hn 1,
          show c ≠ M.samePlace M.crossingA from hn 0]
      have := ((LabelledMatch.refl δ').markedCircle_eq_iff hδ' hδ' hs
        ((hb p).trans hp) (hl.symm.trans hp)).2 hq.1
      rw [mapPoint_id_inr, mapPoint_id_inr, (movedPoint_eq M hδ h₀ hp).2.1] at this
      exact this.symm
    · refine ⟨by rw [(movedPoint_eq M hδ h₀ hp).2.1], fun e => ?_⟩
      have := (label_eq_of_markedCircle hδ' e).trans
        (label_slidPoint M hδ hδ' hc h₀ (.inl (M.crossingB, M.t)))
      rw [← (movedPoint_eq M hδ h₀ hp).1, label_slidPoint M hδ hδ' hc h₀, hp] at this
      exact Bool.false_ne_true ((label_triangle M hδ h₀ 1 M.t).symm.trans this.symm)

omit hc hδ' in
/-- The links of the inclusion into the first diagram are cylinders on the labelled circles. -/
theorem leftLink_spec {B A : Finset (Fin D.numCrossings)}
    {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D.toUnorientedDiagram → Prop}
    (h : M.leftLink B A = some R) :
    StatesMatch δ id B A ∧ (∀ p q, R p q → q = p) ∧ ∀ p, δ p = true → R p p := by
  unfold ReidemeisterThreeData.leftLink at h
  split_ifs at h with h₁ h₂
  · obtain rfl := Option.some.inj h
    exact ⟨fun _ _ => by rw [h₁]; rfl, fun p q h => h.symm, fun p _ => rfl⟩
  · obtain rfl := Option.some.inj h
    refine ⟨fun c hc' => ?_, fun p q h => h.1, fun p hp => ⟨rfl, fun e => ?_⟩⟩
    · have hn : ∀ k, c ≠ M.corner k := fun k e => ne_corner M hδ h₀ (x := (c, 0)) hc' k e.symm
      simp [h₂.2, show c ≠ M.crossingB from hn 1, show c ≠ M.crossingA from hn 0]
    · exact Bool.false_ne_true ((label_triangle M hδ h₀ 1 M.t).symm.trans
        ((label_eq_of_markedCircle hδ e).symm.trans hp))

variable (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)

omit hc hδ' in
/-- The entries of the inclusion into the first diagram commute with the twists. -/
theorem commutesWithTwist_leftLink (B A : Finset (Fin D.numCrossings)) :
    CommutesWithTwist hD hD 1 δ δ (linkEntry ℤ hD hD B A (M.leftLink B A)) := by
  cases h : M.leftLink B A with
  | none => exact commutesWithTwist_zero
  | some R =>
    obtain ⟨hS, hR, hex⟩ := leftLink_spec M hδ h₀ h
    rw [← matchSign_self hD (δ := δ)]
    exact (LabelledMatch.refl δ).commutesWithTwist_pointSurface hD hD hδ hδ hS R ∅
      (fun p q h => (congrArg δ (hR p q h)).symm)
      (fun p q _ h => by rw [hR p q h, mapPoint_id_inr])
      (fun p hp => (mapPoint_id_inr p).symm ▸ hex p hp) (by simp)

/-- The entries of the inclusion into the slid diagram commute with the twists. -/
theorem commutesWithTwist_rightLink (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) :
    CommutesWithTwist hD hD' (matchSign hD hD' δ δ') δ δ'
      (linkEntry ℤ hD hD' B B' (M.rightLink B B')) := by
  cases h : M.rightLink B B' with
  | none => exact commutesWithTwist_zero
  | some R =>
    obtain ⟨hS, hR, hex⟩ := rightLink_spec M hδ hδ' hc h₀ h
    exact (labelledMatch_triangle M hδ hδ' hc h₀).commutesWithTwist_pointSurface hD hD' hδ hδ'
      hS R ∅ (fun p q h => (hR p q h).1) (fun p q hp h => (hR p q h).2 hp) hex (by simp)

end Triangle

section Mirror

variable (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
  (M : ReidemeisterThreeData D.mirror D'.mirror) (hδ : D.IsPieceLabelling δ)
  (hδ' : D'.IsPieceLabelling δ')
  (hc : ReidemeisterMove.CompatThree M (δ ∘ mirrorPoint D) (δ' ∘ mirrorPoint D'))
  (h₀ : δ (mirrorPoint D (.inl (M.crossingA, 0))) = false)

include hδ h₀

/-- Off the triangle the correspondence of points commutes with taking mirror images. -/
theorem mirrorPoint_trianglePoint {p : MarkedPoint D.mirror.toUnorientedDiagram}
    (hp : δ (mirrorPoint D p) = true) :
    mirrorPoint D' (trianglePoint M p) =
      mapPoint (D := D.toUnorientedDiagram) (D' := D'.toUnorientedDiagram) M.samePlace
        (fun k => .inr (Fin.cast M.numFreeCircles_eq k)) (mirrorPoint D p) := by
  rcases p with x | k
  swap
  · rfl
  have hn := ne_corner (δ := δ ∘ mirrorPoint D) M (isPieceLabelling_mirror hδ) h₀ hp
  have h := M.isPositive_eq x.1
  rw [Equiv.swap_apply_of_ne_of_ne (a := lastThreeCrossing M.three_le 0)
    (b := lastThreeCrossing M.three_le 1) (fun e => hn 0 e.symm) (fun e => hn 1 e.symm)] at h
  have e : D'.mirrorShift (M.samePlace x.1) = D.mirrorShift x.1 := by
    have h' : (!D'.isPositive (M.samePlace x.1)) = !D.isPositive x.1 := h
    unfold LinkDiagram.mirrorShift
    rw [Bool.not_inj h']
  exact congrArg (fun i => Sum.inl (M.samePlace x.1, x.2 + i)) e

include hδ' hc

/-- The labelled pieces correspond across an unlabelled triangle of the second configuration. -/
theorem labelledMatch_mirrorTriangle :
    LabelledMatch δ δ' M.samePlace fun k => .inr (Fin.cast M.numFreeCircles_eq k) := by
  have L := labelledMatch_triangle (δ := δ ∘ mirrorPoint D) (δ' := δ' ∘ mirrorPoint D') M
    (isPieceLabelling_mirror hδ) (isPieceLabelling_mirror hδ') hc h₀
  have hpt := fun p => mirrorPoint_trianglePoint (D' := D') M hδ h₀ (p := p)
  refine ⟨fun p hp => ?_, fun q hq => ?_, fun c c' hc₁ hc₂ h => ?_, fun x hx => ?_,
    fun k hk => L.circle k hk, fun k k' hk hk' h => ?_⟩
  · obtain ⟨p, rfl⟩ := mirrorPoint_surjective D p
    exact (congrArg δ' (hpt p hp)).symm.trans (L.label p hp)
  · obtain ⟨q, rfl⟩ := mirrorPoint_surjective D' q
    obtain ⟨p, hp, rfl⟩ := L.cover q hq
    exact ⟨_, hp, (hpt p hp).symm⟩
  · exact Fin.cast_injective _ h
  · obtain ⟨y, rfl⟩ := (D.rotateSlots D.mirrorShift).surjective x
    have hy : δ (mirrorPoint D (.inl y)) = true := hx
    have h := L.edge y hy
    have e₁ := hpt (.inl y) hy
    have e₂ := hpt (.inl (D.mirror.edge y))
      (((isPieceLabelling_mirror hδ).edge y).trans hy)
    have hm : ∀ (E : LinkDiagram) (z : Fin E.numCrossings × Fin 4),
        mirrorPoint E (.inl (E.mirror.edge z)) = .inl (E.edge (E.rotateSlots E.mirrorShift z)) :=
      fun E z => congrArg Sum.inl ((E.rotateSlots E.mirrorShift).apply_symm_apply _)
    have e₃ := (hm D' (M.samePlace y.1, y.2)).symm.trans
      ((congrArg (fun z => mirrorPoint D' (.inl z)) h).trans
        (e₂.trans (congrArg (mapPoint _ _) (hm D y))))
    exact (congrArg D'.edge (Sum.inl_injective e₁).symm).trans (Sum.inl_injective e₃)
  · exact L.circle_injective k k' hk hk' h

omit hδ' hc h₀ in
/-- Matching states of the mirror images give matching states. -/
theorem statesMatch_of_compl {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (h : StatesMatch (D := D.mirror) (D' := D'.mirror) (δ ∘ mirrorPoint D) M.samePlace
      (Bᶜ : Finset (Fin D.numCrossings)) (B'ᶜ : Finset (Fin D'.numCrossings))) :
    StatesMatch δ M.samePlace B B' := fun c hc' => by
  have h' := h c ((label_slot hδ c _).trans hc')
  exact not_iff_not.1 ((Finset.mem_compl.symm.trans h').trans Finset.mem_compl)

omit hc hδ' in
/-- The entries of the projection to the first diagram commute with the twists. -/
theorem commutesWithTwist_mirrorLeftLink (B J : Finset (Fin D.numCrossings)) :
    CommutesWithTwist hD hD 1 δ δ
      (mirrorEntry ℤ hD hD B J (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
        (Bᶜ : Finset (Fin D.numCrossings)))) := by
  unfold mirrorEntry
  refine (congrArg (CommutesWithTwist hD hD 1 δ δ)
    (int_smul_eq_zsmul _ _ _)).mpr (CommutesWithTwist.zsmul ?_ _)
  cases h : M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Bᶜ : Finset (Fin D.numCrossings)) with
  | none => exact commutesWithTwist_zero
  | some R =>
    obtain ⟨hS, hR, hex⟩ := leftLink_spec (δ := δ ∘ mirrorPoint D) M
      (isPieceLabelling_mirror hδ) h₀ h
    have hS' : StatesMatch δ id J B := fun c hc' => not_iff_not.1
      ((Finset.mem_compl.symm.trans (hS c ((label_slot hδ c _).trans hc'))).trans
        Finset.mem_compl)
    rw [← matchSign_self hD (δ := δ)]
    refine (LabelledMatch.refl δ).commutesWithTwist_pointSurface_rev hD hD hδ hδ hS' _ ∅
      ?_ ?_ (fun p hp => ?_) (by simp)
    · rintro _ _ ⟨q, p, h, rfl, rfl⟩
      exact congrArg (δ ∘ mirrorPoint D) (hR q p h)
    · rintro _ _ - ⟨q, p, h, rfl, rfl⟩
      rw [hR q p h, mapPoint_id_inr]
    · obtain ⟨q, rfl⟩ := mirrorPoint_surjective D p
      exact ⟨q, q, hex q hp, rfl, (mapPoint_id_inr _).symm⟩

/-- The entries of the projection from the slid diagram commute with the twists. -/
theorem commutesWithTwist_mirrorRightLink (B' : Finset (Fin D'.numCrossings))
    (J : Finset (Fin D.numCrossings)) :
    CommutesWithTwist hD' hD (matchSign hD' hD δ' δ) δ' δ
      (mirrorEntry ℤ hD' hD B' J (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
        (B'ᶜ : Finset (Fin D'.numCrossings)))) := by
  unfold mirrorEntry
  refine (congrArg (CommutesWithTwist hD' hD (matchSign hD' hD δ' δ) δ' δ)
    (int_smul_eq_zsmul _ _ _)).mpr (CommutesWithTwist.zsmul ?_ _)
  cases h : M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
      (B'ᶜ : Finset (Fin D'.numCrossings)) with
  | none => exact commutesWithTwist_zero
  | some R =>
    obtain ⟨hS, hR, hex⟩ := rightLink_spec (δ := δ ∘ mirrorPoint D) (δ' := δ' ∘ mirrorPoint D') M
      (isPieceLabelling_mirror hδ) (isPieceLabelling_mirror hδ') hc h₀ h
    refine (labelledMatch_mirrorTriangle M hδ hδ' hc h₀).commutesWithTwist_pointSurface_rev hD hD'
      hδ hδ' (statesMatch_of_compl M hδ hS) _ ∅ ?_ ?_ (fun p hp => ?_) (by simp)
    · rintro _ _ ⟨q, p, h, rfl, rfl⟩
      exact ((hR q p h).1).symm
    · rintro _ _ hq ⟨q, p, h, rfl, rfl⟩
      rw [← mirrorPoint_trianglePoint (D' := D') M hδ h₀ hq]
      exact (ReidemeisterOneData.markedCircle_mirrorPoint_iff D' _ _ _).2 ((hR q p h).2 hq)
    · obtain ⟨q, rfl⟩ := mirrorPoint_surjective D p
      exact ⟨q, _, hex q hp, rfl, mirrorPoint_trianglePoint (D' := D') M hδ h₀ hp⟩

end Mirror

end Canon.LinkHomology

end
