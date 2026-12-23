import Canon.Bridge.Proofs.Knot.Movie.Circle
import Canon.Bridge.Proofs.Knot.Movie.StillCrossing

/-!
# The relations of a birth in slots

At a birth the crossings keep their places and the circles their points, so the relations that
the step records say: a slot becomes the same slot of the crossing at its place, a free loop the
free circle with its points, and no free loop joins or leaves a strand.

## Main results

* `Canon.LinkDiagram.Drawing.eq_freeCircle_of_shadow_eq`.
* `Knot.IsBirthStep.relations`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Filter Diagram

namespace Canon.LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link} (V : D.Drawing L)

/-- Over a point of a free circle lies no other component. -/
theorem eq_freeCircle_of_shadow_eq {k : Fin D.numFreeCircles} {j : Fin L.numComponents} {s t : ℝ}
    (h : L.shadow j t = L.shadow (V.freeCircle k).1 s) : j = (V.freeCircle k).1 := by
  by_contra hne
  have hs : ¬ Canon.SameParam (j, t) ((V.freeCircle k).1, s) := fun hs => hne hs.1
  obtain ⟨c, hc⟩ := V.exists_crossingPoint_of_meet (a := (j, t)) (b := ((V.freeCircle k).1, s))
    hs h
  rcases lt_or_gt_of_ne (Link.height_ne h hs) with hz | hz
  · exact (V.freeCircle k).2 (c, true)
      (V.sameParam_strand (h.symm.trans hc.symm) hc.symm hz).1.1
  · exact (V.freeCircle k).2 (c, false)
      (V.sameParam_strand hc.symm (h.symm.trans hc.symm) hz).2.1

end Canon.LinkDiagram.Drawing

namespace Knot

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- The plane points of a component are those of its shadow. -/
theorem Frame.exists_shadow_eq (F : Frame X) {i : Fin F.n} {z : EuclideanSpace ℝ (Fin 2)}
    (h : z ∈ range (F.diagram i)) : ∃ t, F.link.toPeriodOne.shadow i t = coordPairL z := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨u / (2 * π), ?_⟩
  rw [F.shadow_eq, mul_div_cancel₀ _ (by positivity)]

/-- A component with the same space points has the same plane points. -/
theorem Frame.range_diagram_eq {i : Fin F.n} {j : Fin G.n}
    (h : range (G.link.toPeriodOne.curve j) = range (F.link.toPeriodOne.curve i)) :
    range (G.diagram j) = range (F.diagram i) := by
  have key : ∀ {A B : Σ P : PD, P.Orientation} (H : Frame A) (K : Frame B) (a : Fin H.n)
      (b : Fin K.n),
      range (H.link.toPeriodOne.curve a) ⊆ range (K.link.toPeriodOne.curve b) →
      range (H.diagram a) ⊆ range (K.diagram b) := by
    intro A B H K a b hab z hz
    obtain ⟨t, ht⟩ := H.exists_shadow_eq hz
    obtain ⟨u, hu⟩ := hab ⟨t, rfl⟩
    refine ⟨2 * π * u, coordPairL_injective ?_⟩
    rw [← K.shadow_eq, ← ht]
    simp only [Canon.Link.shadow, hu]
  exact subset_antisymm (key G F j i h.subset) (key F G i j h.superset)

/-- A birth rests over the crossings, and the first link is part of the last. -/
theorem IsBirthStep.restsOver (h : IsBirthStep F G E s) :
    (∀ k, Frame.RestsOver E (F.toDrawing.crossingPoint k)) ∧
      F.link.toPeriodOne.image ⊆ G.link.toPeriodOne.image := by
  obtain ⟨c, r, a, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, -⟩ := h
  have hcyl := mem_vertCylinder_closedBall_iff (c := c) hr.le
  have hmiss : ∀ x ∈ F.link.toPeriodOne.image,
      (x 0, x 1) ∉ Canon.roundDisc (coordPairL c) r := fun x hx hd => by
    have h0 := ((hin 0 (left_mem_Icc.2 zero_le_one) x ((hcyl x).2 hd)).1
      ((mem_image_zero_iff E x).1 hx)).2
    linarith [sq_nonneg ‖Diagram.vertProj x - c‖, (hρ 0 (left_mem_Icc.2 zero_le_one)).1 hτ0]
  refine ⟨fun k => ?_, fun x hx => ?_⟩
  · have hP : F.toDrawing.crossingPoint k ∉ Canon.roundDisc (coordPairL c) r :=
      hmiss _ (mem_iUnion.2 ⟨_, _, rfl⟩)
    filter_upwards [(Canon.isClosed_roundDisc (coordPairL c) r).isOpen_compl.mem_nhds hP]
      with q hq y hy t ht
    exact hout t ht y fun hm => hq (hy ▸ (hcyl y).1 hm)
  · rw [mem_image_one_iff E, hout 1 (right_mem_Icc.2 zero_le_one) x
      fun hm => hmiss x hx ((hcyl x).1 hm), ← F.link.image_toPeriodOne]
    exact hx

/-- The relations of a birth step, read in slots, given where the crossings and the free circles of
the first frame are in the last. -/
theorem IsBirthStep.relations (h : IsBirthStep F G E s)
    (fc : Fin X.1.numCrossings → Fin Y.1.numCrossings)
    (hc : ∀ k, G.toDrawing.crossingPoint (fc k) = F.toDrawing.crossingPoint k)
    (fl : Fin X.1.loops → Fin Y.1.loops)
    (hl : ∀ k, range (G.link.toPeriodOne.curve (G.loop (fl k)).1) =
      range (F.link.toPeriodOne.curve (F.loop k).1)) :
    (∀ x y, s.dart (X.1.slotDart X.2 x) (Y.1.slotDart Y.2 y) ↔ y.1 = fc x.1 ∧ y.2 = x.2) ∧
      (∀ k l, s.loop k l ↔ l = fl k) ∧ (∀ k d', ¬ s.loopDart k d') ∧
      ∀ d l, ¬ s.dartLoop d l := by
  obtain ⟨hrest, hsub⟩ := h.restsOver
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hdart, hloop, hld, hdl⟩ := h
  -- a free circle of the last frame meets no other component
  have hfree : ∀ (l : Fin Y.1.loops) {j : Fin G.n} {u t : ℝ},
      G.link.toPeriodOne.shadow j t = G.link.toPeriodOne.shadow (G.loop l).1 u →
        j = (G.loop l).1 := fun l j u t e =>
    G.toDrawing.eq_freeCircle_of_shadow_eq (k := (l : Fin (Y.1.toLinkDiagram Y.2).numFreeCircles)) e
  have hdartOn : ∀ (d : Y.1.Dart) (l : Fin Y.1.loops), G.comp d ≠ (G.loop l).1 := fun d l e =>
    (G.toDrawing.freeCircle (l : Fin (Y.1.toLinkDiagram Y.2).numFreeCircles)).2
      (d.1, Y.1.isOver d) ((G.strand_fst d).trans e)
  refine ⟨fun x y => ?_, fun k l => ?_, fun k d' => ?_, fun d l => ?_⟩
  · obtain ⟨k, a⟩ := x
    obtain ⟨k', a'⟩ := y
    rw [hdart]
    constructor
    · rintro ⟨hp, hray⟩
      have hk : k' = fc k := by
        refine G.toDrawing.crossingPoint_injective
          (Eq.trans (G.crossingPoint_toDrawing (Y.1.slotDart Y.2 (k', a'))) ?_)
        rw [← hp]
        exact ((hc k).trans (F.crossingPoint_toDrawing (X.1.slotDart X.2 (k, a)))).symm
      subst hk
      exact ⟨rfl, ((hrest k).sameRay_dartDir_iff (hc k) a a').1 hray⟩
    · rintro ⟨rfl : k' = fc k, rfl : a' = a⟩
      refine ⟨coordPairL_injective ?_, ((hrest k).sameRay_dartDir_iff (hc k) _ _).2 rfl⟩
      exact ((F.crossingPoint_toDrawing (X.1.slotDart X.2 (k, a'))).symm.trans
        ((hc k).symm.trans (G.crossingPoint_toDrawing (Y.1.slotDart Y.2 (fc k, a')))))
  · rw [hloop, ← Frame.range_diagram_eq (hl k)]
    refine ⟨fun e => G.loop.injective (Subtype.ext ?_), fun e => by rw [e]⟩
    obtain ⟨t, ht⟩ := G.exists_shadow_eq (e.superset (mem_range_self (0 : ℝ)))
    refine hfree (fl k) (t := 0) (u := t) ?_
    rw [G.shadow_eq, ht, mul_zero]
  · rw [hld, ← Frame.range_diagram_eq (hl k)]
    rintro ⟨z, hz, θ, -, rfl, -⟩
    obtain ⟨u, hu⟩ := G.exists_shadow_eq hz
    refine hdartOn d' (fl k)
      (hfree (fl k) (u := u) (t := (G.par d' + if Y.2.out d' = true then θ else -θ) / (2 * π)) ?_)
    rw [hu, G.shadow_eq, mul_div_cancel₀ _ (by positivity)]
  · rw [hdl]
    rintro ⟨z, ⟨θ, -, rfl, -⟩, hz⟩
    obtain ⟨u, hu⟩ := G.exists_shadow_eq hz
    set K := F.link.toPeriodOne
    set K' := G.link.toPeriodOne
    obtain ⟨j, hj⟩ := Canon.Link.exists_range_subset_of_image_subset hsub (F.comp d)
    -- the component of the dart lies in that of the crossing at its place
    have hne : j ≠ (G.loop l).1 := by
      intro e
      set V := F.toDrawing
      obtain ⟨v, hv⟩ := hj ⟨(F.dartParam d).2, rfl⟩
      have hsh : K'.shadow j v = G.toDrawing.crossingPoint (fc d.1) := by
        rw [hc, F.crossingPoint_toDrawing, ← F.shadow_dartParam]
        simp only [Canon.Link.shadow, hv]
        rfl
      have hjc : ∃ b, (G.toDrawing.strand (fc d.1, b)).1 = j := by
        by_cases hh : Canon.SameParam (G.toDrawing.strand (fc d.1, true)) (j, v)
        · exact ⟨true, hh.1⟩
        · have e₁ : K'.shadow (G.toDrawing.strand (fc d.1, true)).1
              (G.toDrawing.strand (fc d.1, true)).2 = K'.shadow j v := hsh.symm
          rcases lt_or_gt_of_ne (Canon.Link.height_ne (p := G.toDrawing.strand (fc d.1, true))
            (q := (j, v)) e₁ hh) with hz | hz
          · exact absurd (G.toDrawing.sameParam_strand (a := (j, v))
              (b := G.toDrawing.strand (fc d.1, true)) hsh rfl hz).1 hh
          · exact ⟨false, (G.toDrawing.sameParam_strand (a := G.toDrawing.strand (fc d.1, true))
              (b := (j, v)) rfl hsh hz).2.1⟩
      obtain ⟨b, hb⟩ := hjc
      exact (G.toDrawing.freeCircle (l : Fin (Y.1.toLinkDiagram Y.2).numFreeCircles)).2
        (fc d.1, b) (hb.trans e)
    obtain ⟨v, hv⟩ := hj ⟨(F.par d + if X.2.out d = true then θ else -θ) / (2 * π), rfl⟩
    refine hne (hfree l (u := u) (t := v) ?_)
    rw [hu, show K'.shadow j v =
      K.shadow (F.comp d) ((F.par d + if X.2.out d = true then θ else -θ) / (2 * π)) by
        simp only [Canon.Link.shadow, hv],
      F.shadow_eq, mul_div_cancel₀ _ (by positivity)]

end Knot

end
