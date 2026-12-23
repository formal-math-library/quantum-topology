import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Bridge.Proofs.Knot.Movie.DrawnCrossings
import Canon.Bridge.Proofs.Knot.Movie.MoveData
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents

/-!
# The relations of a drawn Reidemeister move

For drawings that differ by a Reidemeister move over a set, the relations that the move induces
between crossings and free circles are read off the places: a crossing off the set goes to the
crossing at its point, and a free circle to the component with its points off the set.

## Main definitions

* `Canon.LinkHomology.ReidemeisterMove.triangle`: the crossings of the triangle of a third move.

## Main results

* `Canon.LinkDiagram.Drawing.mem_closureUnder_iff`;
* `Canon.LinkHomology.ReidemeisterMove.IsDrawnOver.crossing_facts`,
  `Canon.LinkHomology.ReidemeisterMove.IsDrawnOver.circle_facts`.
-/

noncomputable section

open Set Function

namespace Canon

namespace LinkDiagram.Drawing

open IsProjectionOf (component)

variable {D : LinkDiagram} {L : Link} (V : D.Drawing L)

/-- Two slots are on one component of the diagram exactly when their strands are on one component
of the link. -/
theorem mem_closureUnder_iff (x y : Fin D.numCrossings × Fin 4) :
    y ∈ closureUnder D.edge D.opposite x ↔
      component V.strand x = component V.strand y := by
  rw [Canon.mem_closureUnder_iff D.edge.injective D.opposite_involutive.injective]
  have hto : ∀ x : Fin D.numCrossings × Fin 4, generatedSetoid D.edge D.opposite x
      (x.1, D.outSlot x.1 (isUpper x)) := fun x =>
    eq_or_eq_opposite_of_isUpper.elim (fun h => h ▸ .refl _)
      fun h => .rel _ _ (Or.inr (by rw [h, D.opposite_involutive, ← h]))
  refine ⟨fun h => IsProjectionOf.component_eq_of_rel (fun c b =>
    let ⟨c', b', he, hc, _⟩ := V.next c b; ⟨c', b', he, hc⟩) h, fun h => ?_⟩
  exact .trans _ _ _ (hto x) (.trans _ _ _ (IsProjectionOf.rel_of_component_eq V.injective
    V.mem_range V.next (x := (x.1, isUpper x)) (y := (y.1, isUpper y)) h) (.symm _ _ (hto y)))

/-- The slots on the component through a marked point are those whose strands lie on the component
of a parameter there. -/
theorem onComponent_iff {z : LinkHomology.MarkedPoint D.toUnorientedDiagram}
    {p : Fin L.numComponents × ℝ}
    (hp : V.LiesOn z p) (y : Fin D.numCrossings × Fin 4) :
    D.OnComponent z y ↔ component V.strand y = p.1 := by
  cases z with
  | inl x =>
    have hx : component V.strand x = p.1 := by
      refine (congrArg (fun b => (V.strand (x.1, b)).1) ?_).trans hp.1.symm
      obtain ⟨c, s⟩ := x
      fin_cases s <;> rfl
    refine ⟨fun ⟨x', hx', hy⟩ => ?_, fun hy => ⟨x, rfl, ?_⟩⟩
    · cases hx'
      exact ((V.mem_closureUnder_iff x y).1 hy).symm.trans hx
    · exact (V.mem_closureUnder_iff x y).2 (hx.trans hy.symm)
  | inr k =>
    refine ⟨fun ⟨_, hk, _⟩ => (Sum.inr_ne_inl hk).elim, fun hy => ?_⟩
    exact ((V.freeCircle k).2 _ (hy.trans hp)).elim

end LinkDiagram.Drawing

namespace LinkHomology.ReidemeisterMove

open LinkDiagram

variable {D D' : LinkDiagram}

/-- The crossings of the triangle of a third move before it; none for the other moves. -/
def triangle : ReidemeisterMove D D' → Finset (Fin D.numCrossings)
  | .one _ | .two _ => ∅
  | .three M => {M.crossingA, M.crossingB, M.crossingC}
  | .mirrorThree M =>
      let a : Fin D.numCrossings := M.crossingA
      let b : Fin D.numCrossings := M.crossingB
      let c : Fin D.numCrossings := M.crossingC
      {a, b, c}

/-- A move relates each crossing to exactly one. -/
theorem existsUnique_stepRel_crossing (m : ReidemeisterMove D D') (c : Fin D.numCrossings) :
    ∃! d, m.stepRel.crossing c d := by
  cases m <;> exact ⟨_, rfl, fun _ h => h⟩

namespace IsDrawnOver

variable {L L' : Link} {m : ReidemeisterMove D D'} {V : D.Drawing L} {V' : D'.Drawing L'}
  {U : Set (ℝ × ℝ)} (h : m.IsDrawnOver V V' U)
include h

/-- Related crossings have one sign; one off the triangle is off the closure of the set and at
the point of its image, one of the triangle is in the set and paired with its image. -/
theorem crossing_facts {c : Fin D.numCrossings} {d : Fin D'.numCrossings}
    (hcd : m.stepRel.crossing c d) :
    D'.isPositive d = D.isPositive c ∧
      (c ∉ m.triangle ∧ V.crossingPoint c ∉ closure U ∧
          V'.crossingPoint d = V.crossingPoint c ∨
        c ∈ m.triangle ∧ V.crossingPoint c ∈ U ∧
          ∀ T, m.PairsPlaces V V' T → (V.crossingPoint c, V'.crossingPoint d) ∈ T) := by
  cases m with
  | one M =>
    obtain ⟨⟨hkeep, hin, -⟩, -⟩ := h
    cases hcd
    exact ⟨(M.isPositive_eq c).symm,
      .inl ⟨Finset.notMem_empty c, (hkeep c (Finset.notMem_empty c)).2⟩⟩
  | two M =>
    obtain ⟨⟨hkeep, hin, -⟩, -⟩ := h
    cases hcd
    exact ⟨(M.isPositive_eq c).symm,
      .inl ⟨Finset.notMem_empty c, (hkeep c (Finset.notMem_empty c)).2⟩⟩
  | three M =>
    obtain ⟨⟨hkeep, hin, -⟩, -⟩ := h
    cases hcd
    refine ⟨M.isPositive_eq c, ?_⟩
    by_cases hc : c ∈ (ReidemeisterMove.three M).triangle
    · refine .inr ⟨hc, hin c hc, fun T hT => hT c ?_⟩
      simpa [triangle] using hc
    · refine .inl ⟨hc, ?_⟩
      rw [Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hc (by simp [triangle]))
        (by rintro rfl; exact hc (by simp [triangle]))]
      exact (hkeep c hc).2
  | mirrorThree M =>
    obtain ⟨⟨hkeep, hin, -⟩, -⟩ := h
    cases hcd
    refine ⟨Bool.not_inj (M.isPositive_eq c), ?_⟩
    by_cases hc : c ∈ (ReidemeisterMove.mirrorThree M).triangle
    · exact .inr ⟨hc, hin c hc, fun T hT => hT c ((Finset.mem_insert.1 hc).imp id fun e =>
        (Finset.mem_insert.1 e).imp id Finset.mem_singleton.1)⟩
    · refine .inl ⟨hc, (hkeep c hc).2.1, Eq.trans (congrArg
        (fun k => V'.crossingPoint (M.samePlace k)) ?_) (hkeep c hc).2.2⟩
      exact Equiv.swap_apply_of_ne_of_ne (fun e => hc (Finset.mem_insert.2 (.inl e)))
        fun e => hc (Finset.mem_insert.2 (.inr (Finset.mem_insert.2 (.inl e))))

/-- A crossing off the set is related exactly to the crossing at its point. -/
theorem crossing_iff_of_notMem {c : Fin D.numCrossings} (hc : V.crossingPoint c ∉ U)
    (d : Fin D'.numCrossings) :
    m.stepRel.crossing c d ↔ V'.crossingPoint d = V.crossingPoint c := by
  obtain ⟨d₀, hd₀, huniq⟩ := m.existsUnique_stepRel_crossing c
  have h₀ : V'.crossingPoint d₀ = V.crossingPoint c :=
    (h.crossing_facts hd₀).2.elim (fun ht => ht.2.2) fun ht => absurd ht.2.1 hc
  exact ⟨fun hcd => huniq d hcd ▸ h₀, fun hd => V'.crossingPoint_injective (hd.trans h₀.symm) ▸ hd₀⟩

/-- Free circles follow the components with their points off the set: so do the slots on the
strands on which a circle has come to lie, and no strand goes to a circle. -/
theorem circle_facts (η : Fin L.numComponents ≃ Fin L'.numComponents)
    (hη : ∀ i t, L.shadow i t ∉ U → L'.curve (η i) t = L.curve i t)
    (k : Fin D.numFreeCircles) :
    (∀ l, m.stepRel.circle k l ↔ (V'.freeCircle l).1 = η (V.freeCircle k).1) ∧
      ∀ y, m.stepRel.circleSlot k y ↔
        IsProjectionOf.component V'.strand y = η (V.freeCircle k).1 := by
  obtain ⟨hagree, -⟩ : _ ∧ _ := h
  -- the component on which the point of the circle lies is the image of that of the circle
  have key : ∀ {S S' cr} {f : Fin D.numFreeCircles → MarkedPoint D'.toUnorientedDiagram},
      V.AgreesOutside V' U S S' cr f → ∃ p, V'.LiesOn (f k) p ∧ p.1 = η (V.freeCircle k).1 := by
    rintro S S' cr f ⟨-, -, -, hf, -⟩
    obtain ⟨p, p', hp, hp', hU, hpp⟩ := hf k
    refine ⟨p', hp', ?_⟩
    rw [← (show p.1 = (V.freeCircle k).1 from hp)]
    exact (L'.eq_imp _ _ _ _ ((hη _ _ hU).trans hpp)).1.symm
  have hcirc : ∀ {z : MarkedPoint D'.toUnorientedDiagram} {p : Fin L'.numComponents × ℝ},
      V'.LiesOn z p → p.1 = η (V.freeCircle k).1 → ∀ l,
        (z = .inr l ↔ (V'.freeCircle l).1 = η (V.freeCircle k).1) := by
    intro z p hp he l
    rw [← he]
    cases z with
    | inl x => exact iff_of_false Sum.inl_ne_inr fun hl => (V'.freeCircle l).2 _ (hp.1.symm.trans
        hl.symm)
    | inr j => exact ⟨fun e => Sum.inr.inj e ▸ hp.symm,
        fun hl => congrArg _ (V'.freeCircle.injective (Subtype.ext (hp.symm.trans hl.symm)))⟩
  cases m with
  | one M =>
    obtain ⟨p, hp, he⟩ := key hagree
    exact ⟨hcirc hp he, fun y => he ▸ V'.onComponent_iff hp y⟩
  | two M =>
    obtain ⟨p, hp, he⟩ := key hagree
    exact ⟨hcirc hp he, fun y => he ▸ V'.onComponent_iff hp y⟩
  | three M =>
    obtain ⟨p, hp, he⟩ := key hagree
    refine ⟨fun l => Iff.trans ⟨fun e => congrArg Sum.inr e.symm, fun e => (Sum.inr.inj e).symm⟩
      (hcirc hp he l), fun y => iff_of_false id fun hy => ?_⟩
    exact (V'.freeCircle _).2 _ (hy.trans (he.symm.trans hp))
  | mirrorThree M =>
    obtain ⟨p, hp, he⟩ := key hagree
    refine ⟨fun l => Iff.trans ⟨fun e => congrArg Sum.inr e.symm, fun e => (Sum.inr.inj e).symm⟩
      (hcirc hp he l), fun y => iff_of_false id fun hy => ?_⟩
    exact (V'.freeCircle _).2 _ (hy.trans (he.symm.trans hp))

/-- A strand at a crossing off the set stays on the component with its points. -/
theorem component_eq_of_notMem (η : Fin L.numComponents ≃ Fin L'.numComponents)
    (hη : ∀ i t, L.shadow i t ∉ U → L'.curve (η i) t = L.curve i t)
    {x : Fin D.numCrossings × Fin 4} (hU : V.crossingPoint x.1 ∉ U) {d : Fin D'.numCrossings}
    (hd : m.stepRel.crossing x.1 d) :
    IsProjectionOf.component V'.strand (d, x.2) = η (IsProjectionOf.component V.strand x) := by
  have hpt := (h.crossing_iff_of_notMem hU d).1 hd
  have hS : ∀ b, L'.shadow (η (V.strand (x.1, b)).1) (V.strand (x.1, b)).2 =
      V'.crossingPoint d ∧
      L'.curve (η (V.strand (x.1, b)).1) (V.strand (x.1, b)).2 =
        L.curve (V.strand (x.1, b)).1 (V.strand (x.1, b)).2 := fun b => by
    have hb : L.shadow (V.strand (x.1, b)).1 (V.strand (x.1, b)).2 = V.crossingPoint x.1 := by
      cases b
      exacts [(V.meets x.1).symm, rfl]
    have hc := hη _ _ (hb ▸ hU)
    refine ⟨?_, hc⟩
    rw [hpt, ← hb]
    simp only [Link.shadow, hc]
  obtain ⟨h₁, h₂⟩ := V'.sameParam_strand
    (a := (η (V.strand (x.1, true)).1, (V.strand (x.1, true)).2)) (hS true).1
    (b := (η (V.strand (x.1, false)).1, (V.strand (x.1, false)).2)) (hS false).1
    (by rw [(hS true).2, (hS false).2]; exact V.higher x.1)
  show (V'.strand (d, isUpper x)).1 = η (V.strand (x.1, isUpper x)).1
  cases isUpper x
  exacts [h₂.1, h₁.1]

/-- No strand of the first drawing becomes a free circle of the second. -/
theorem component_ne_freeCircle (η : Fin L.numComponents ≃ Fin L'.numComponents)
    (hη : ∀ i t, L.shadow i t ∉ U → L'.curve (η i) t = L.curve i t)
    (x : Fin D.numCrossings × Fin 4) (l : Fin D'.numFreeCircles) :
    (V'.freeCircle l).1 ≠ η (IsProjectionOf.component V.strand x) := by
  obtain ⟨d, hd, -⟩ := m.existsUnique_stepRel_crossing x.1
  rcases (h.crossing_facts hd).2 with ⟨-, hU, -⟩ | ⟨htri, -, -⟩
  · -- a strand off the set keeps a crossing
    exact fun hl => (V'.freeCircle l).2 (d, isUpper x) ((h.component_eq_of_notMem η hη
      (fun hm => hU (subset_closure hm)) hd).trans hl.symm)
  · -- the circles of the two sides correspond
    intro hl
    obtain ⟨k, hk⟩ : ∃ k, m.stepRel.circle k l := by
      cases m
      · exact absurd htri (Finset.notMem_empty _)
      · exact absurd htri (Finset.notMem_empty _)
      all_goals exact ⟨Fin.cast (by rename_i M; exact M.numFreeCircles_eq.symm) l, by ext; rfl⟩
    exact (V.freeCircle k).2 _ (η.injective ((hl.symm.trans (((h.circle_facts η hη k).1 l).1 hk))))

end IsDrawnOver

end LinkHomology.ReidemeisterMove

end Canon
