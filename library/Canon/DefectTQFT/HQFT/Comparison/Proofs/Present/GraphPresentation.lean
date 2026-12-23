/-
Surgery presentations from exact drawings of graphs.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.GraphLabels

/-!
# From a drawing to a presentation

An exact drawing of link and graph of a closed filling as one closed braid becomes a surgery
presentation: the coupons stand in their band, every other slot is passed by the strand in it,
and each slot is labelled by the lane of the arc or component that is there on its turn.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.GraphBraid.topLabel`, `GraphBraid.bottomLabel`: the labels of the slots.

## Main results

* `FieldTheoryResults.SurgeryHQFT.GraphBraid.nonempty_surgeryPresentation`: the presentation.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT Braid
open DefectTQFT.SurgeryHQFT (PathDegree mapDegree)
open DefectTQFT.SurgeryHQFT.OpenBook (page toPage toPage_of_mem slotPath slotLoopAt_mem_page
  slotLoopAt_quarter)
open Complex (I)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

attribute [local instance] contractibleSpace_lowDomain contractibleSpace_laneDomain

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

namespace GraphBraid

variable (Q : GraphBraid P) (hQ : Q.IsExact) (γ : ∀ z, Path x z)
  {g : C(↥P.graph.supportᶜ, X)} (H : P.map.Homotopy g)

/-- The label of a slot above the word. -/
def topLabel (i : Fin Q.slots) : G × (P.graph.Arc ⊕ Fin Q.components) :=
  (Q.turnJoint hQ γ g (Q.owner i) (Q.turnIndex i) * Q.laneBase hQ γ H (Q.owner i), Q.owner i)

/-- The label of a slot below the word: that of the next turn of the strand that comes there. -/
def bottomLabel (i : Fin Q.slots) : G × (P.graph.Arc ⊕ Fin Q.components) :=
  (Q.turnJoint hQ γ g (Q.owner ((strandPerm Q.word).symm i))
      (Q.turnIndex ((strandPerm Q.word).symm i) + 1) *
      Q.laneBase hQ γ H (Q.owner ((strandPerm Q.word).symm i)),
    Q.owner ((strandPerm Q.word).symm i))

/-- The inputs of a coupon in a drawing are as many as its size. -/
theorem length_drawnInputs (c : Fin P.graph.coupons) :
    (P.drawnInputs c : List (G × (P.graph.Arc ⊕ Fin Q.components))).length = P.graph.size c := by
  simp [Filling.drawnInputs, Colouring.inputs]

/-- The outputs of a coupon in a drawing are as many as its size. -/
theorem length_drawnOutputs (c : Fin P.graph.coupons) :
    (P.drawnOutputs c : List (G × (P.graph.Arc ⊕ Fin Q.components))).length = P.graph.size c := by
  simp [Filling.drawnOutputs, Colouring.outputs]

section Ports

variable (hγ : γ x = Path.refl x)

include hγ in
/-- Above the word a port carries the moved element of its input. -/
theorem topLabel_port (c : Fin P.graph.coupons) (j : ℕ)
    (hj : j < (P.drawnInputs c : List (G × (P.graph.Arc ⊕ Fin Q.components))).length)
    (i : Fin Q.slots) (hi : (i : ℕ) = Q.first + P.portStart c + j) :
    Q.topLabel hQ γ H i = moveLabel (Q.couponShift hQ γ H c) (P.drawnInputs c)[j] := by
  have hj' : j < P.graph.size c := Q.length_drawnInputs c ▸ hj
  obtain rfl : i = Q.slot ⟨c, j, hj'⟩ := Fin.ext (hi.trans (Q.slot_eq ⟨c, j, hj'⟩).symm)
  obtain ⟨ho, hidx⟩ := Q.owner_eq (o := .inl ⟨c, j, hj'⟩) (j := 0)
    (i := Q.slot ⟨c, j, hj'⟩) (Q.turns_pos _) rfl
  rw [topLabel, ho, hidx, ← Q.couponShift_mul_inElem hQ γ H hγ c ⟨j, hj'⟩]
  simp [Filling.drawnInputs, Colouring.inputs, moveLabel]

include hγ in
/-- Below the word a port carries the moved element of its output. -/
theorem bottomLabel_port (c : Fin P.graph.coupons) (j : ℕ)
    (hj : j < (P.drawnOutputs c : List (G × (P.graph.Arc ⊕ Fin Q.components))).length)
    (i : Fin Q.slots) (hi : (i : ℕ) = Q.first + P.portStart c + j) :
    Q.bottomLabel hQ γ H i = moveLabel (Q.couponShift hQ γ H c) (P.drawnOutputs c)[j] := by
  have hj' : j < P.graph.size c := Q.length_drawnOutputs c ▸ hj
  obtain rfl : i = Q.slot ⟨c, j, hj'⟩ := Fin.ext (hi.trans (Q.slot_eq ⟨c, j, hj'⟩).symm)
  set a : P.graph.Arc := P.graph.perm.symm ⟨c, j, hj'⟩ with ha
  obtain ⟨m, hm⟩ : ∃ m, Q.turns a = m + 1 :=
    ⟨Q.turns a - 1, by have := Q.turns_pos a; omega⟩
  have hlast : (strandPerm Q.word ^ m) (Q.rootSlot (.inl a)) =
      (strandPerm Q.word).symm (Q.slot ⟨c, j, hj'⟩) := by
    rw [Equiv.eq_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← hm]
    exact (Q.turns_end a).trans (by rw [ha, Equiv.apply_symm_apply])
  obtain ⟨ho, hidx⟩ := Q.owner_eq (o := .inl a) (show m < Q.turns a by omega) hlast
  rw [bottomLabel, ho, hidx, ← hm, ← Q.couponShift_mul_outElem hQ γ H hγ c ⟨j, hj'⟩]
  simp [Filling.drawnOutputs, Colouring.outputs, moveLabel, ha]

end Ports

/-- **Outside the band the strands pass**: a slot has one label above and below the word. -/
theorem topLabel_eq_bottomLabel (i : Fin Q.slots)
    (hi : (i : ℕ) < Q.first ∨ Q.first + P.ports ≤ i) :
    Q.topLabel hQ γ H i = Q.bottomLabel hQ γ H i := by
  rw [topLabel, bottomLabel]
  set i' := (strandPerm Q.word).symm i
  have hstep : (strandPerm Q.word ^ (Q.turnIndex i' + 1)) (Q.rootSlot (Q.owner i')) = i := by
    rw [strandPerm_pow_succ_apply _ (Q.pow_turnIndex i'), Equiv.apply_symm_apply]
  rcases (Nat.succ_le_of_lt (Q.turnIndex_lt i')).lt_or_eq with h | h
  · obtain ⟨ho, hidx⟩ := Q.owner_eq h hstep
    rw [ho, hidx]
  · rcases hown : Q.owner i' with a | c
    · rw [hown] at hstep h
      rw [show Q.turnIndex i' + 1 = Q.turnCount (.inl a) from h, Q.pow_turns a] at hstep
      have := Q.slot_mem_band (P.graph.perm a)
      rw [hstep] at this
      omega
    · rw [hown] at hstep h
      have hN : (strandPerm Q.word ^ Q.turnCount (.inr c)) (Q.rootSlot (.inr c)) =
          Q.rootSlot (.inr c) := by
        show (strandPerm Q.word ^ Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot c))
          (Q.componentSlot c) = Q.componentSlot c
        rw [Equiv.Perm.coe_pow, Function.iterate_minimalPeriod]
      rw [show Q.turnIndex i' + 1 = Q.turnCount (.inr c) from h, hN] at hstep
      obtain ⟨ho, hidx⟩ := Q.owner_eq (o := .inr c) (j := 0)
        (ClosedBraid.minimalPeriod_pos _ _) hstep
      rw [ho, hidx, show Q.turnIndex i' + 1 = Q.turnCount (.inr c) from h]
      refine Prod.ext (congrArg (· * _) (Eq.symm ?_)) rfl
      exact laneJoint_period _ _ _ _ (Q.viewDegree_shift hQ γ) _ _ hN fun q hq =>
        Q.deg_lane_loop hQ (mapDegree φ γ g) c q hq

section Viewer

variable (hhigh : ∀ p : EuclideanSpace ℝ (Fin 3), 1 ≤ p 2 →
  ∀ h, g ⟨Q.surgery (Knot.stereoInv p), h⟩ = x) (hγ : γ x = Path.refl x)

include hhigh hγ in
/-- **The meridians have the degrees of the labels.** -/
theorem exists_meridian (i : Fin Q.slots) : ∃ p : Path x x,
    LiesAlong g (fun s => Q.surgery (Knot.stereoInv
      (spacePoint Q.slots (slotLoop i s) (Real.pi / 2)))) p ∧
    φ (FundamentalGroup.Concat.mk p) =
      strandDegree (Sum.elim P.colouring.degree (Q.componentDegree hQ γ g))
        (Q.topLabel hQ γ H i) := by
  let ℓ := ((slotPath i (1 / 4) (by norm_num) le_rfl).map (toPage Q.slots).continuous).map
    (pageAt Q.word Q.first (Q.first + P.ports) Real.cos_pi_div_two).continuous
  let q := ℓ.map (Q.freePlace hQ).continuous
  have hpos : ∀ t, (ℓ t : ℂ × ℝ) = (slotLoop i (t : ℝ), Real.pi / 2) := fun t => by
    show ((toPage Q.slots (slotPath i (1 / 4) (by norm_num) le_rfl t) : ℂ), Real.pi / 2) = _
    have hm : (slotPath i (1 / 4) (by norm_num) le_rfl t : ℂ) ∈ page Q.slots :=
      slotLoopAt_mem_page i (by norm_num) le_rfl t.2
    rw [toPage_of_mem hm]
    exact congrArg (·, Real.pi / 2) (slotLoopAt_quarter _ _)
  have hq : ∀ t, (q t : P.bare.W) =
      Q.surgery (Knot.stereoInv (spacePoint Q.slots (slotLoop i (t : ℝ)) (Real.pi / 2))) :=
    fun t => by
      show Q.surgery (Knot.stereoInv
        (spacePoint Q.slots (ℓ t : ℂ × ℝ).1 (ℓ t : ℂ × ℝ).2)) = _
      rw [hpos t]
  have hx : ∀ t : unitInterval, slotLoop i (t : ℝ) = -I → g (q t) = x := fun t e => by
    have hm := hq t ▸ (q t).2
    rw [show q t = ⟨_, hm⟩ from Subtype.ext (hq t)]
    exact hhigh _ (by rw [e, spacePoint_apply_two]; simp) _
  let p : Path x x := (q.map g.continuous).cast
    ((hx 0 (by simp [slotLoop])).symm.trans (congrArg g q.source))
    ((hx 1 (by norm_num [slotLoop])).symm.trans (congrArg g q.target))
  refine ⟨p, fun s => ⟨by beta_reduce; rw [← hq s]; exact (q s).2,
    congrArg g (Subtype.ext (hq s))⟩, ?_⟩
  rw [pathClass_of_loop φ γ hγ, pathClass_eq_mapDegree φ γ g p q fun _ => rfl]
  exact deg_slotPath_lanes _ _ _ _ (Q.viewDegree_high hQ γ hhigh) (Q.viewDegree_shift hQ γ) _
    _ i (Q.turnIndex i) (Q.pow_turnIndex i) _ (Q.owner i)
    (Q.isClearAt_of_mem _ _ (Q.top_mem_clearStretch _ _ (Q.turnIndex_lt i)))
    (Q.ringValue_owner hQ γ H hγ _ (Q.top_mem_clearStretch _ _ (Q.turnIndex_lt i)))

include hhigh hγ in
/-- **The shifts lead from the viewer to the tracks of the coupons.** -/
theorem exists_shift (c : Fin P.graph.coupons) : ∃ p : Path x (g (P.graph.couponBase c)),
    LiesAlong g (fun s => Q.surgery (Knot.stereoInv (spacePoint Q.slots
      (((Q.couponLeft c + 1 / 2 * couponWidth (P := P) c : ℝ) : ℂ) -
        (1 - 7 / 8 * s : ℝ) * I) 0))) p ∧
    φ (FundamentalGroup.Concat.mk ((p.trans (H.evalAt (P.graph.couponBase c)).symm).trans
      (P.colouring.couponTrack c).symm)) = Q.couponShift hQ γ H c := by
  set m := Q.couponLeft c + 1 / 2 * couponWidth (P := P) c with hm
  have h0 : |(0 : ℝ)| ≤ Real.pi / 2 := by rw [abs_zero]; positivity
  have hle := Q.couponLeft_add_le c half_mem_Icc
  let a : lowDomain Q.slots := ⟨((m : ℂ) - I, 0), by simpa [hm] using hle, by simp, h0⟩
  let L : Path a (Q.lowReal m 0 hle h0) :=
    ⟨⟨fun s => ⟨((m : ℂ) - (1 - 7 / 8 * (s : ℝ) : ℝ) * I, 0), by simpa [hm] using hle,
      by simp; linarith [s.2.2], h0⟩, by fun_prop⟩, Subtype.ext (by simp [a]),
      Subtype.ext (Prod.ext (by simp [lowReal]; ring) rfl)⟩
  let q := (L.map (lowMap Q.word Q.first (Q.first + P.ports)).continuous).map
    (Q.freePlace hQ).continuous
  let p : Path x (g (P.graph.couponBase c)) := (q.map g.continuous).cast
    (hhigh _ (by rw [spacePoint_apply_two]; simp)
      (Q.surgery_free_notMem hQ (lowMap Q.word Q.first (Q.first + P.ports) a).2)).symm
    (congrArg g (Q.couponBase_eq hQ c))
  refine ⟨p, fun s => ⟨(q s).2, rfl⟩, ?_⟩
  rw [pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_symm, pathClass_symm,
    pathClass_eq_mapDegree φ γ g p q fun _ => rfl, Q.deg_low_path hQ γ q L fun _ => rfl,
    show Q.lowPot hQ γ g a = 1 from lowPotential_of_im_le _ _ _ _
      (Q.viewDegree_high hQ γ hhigh) a (by simp [a])]
  rw [couponShift, couponTie, inv_one, one_mul, mul_inv_rev, mul_assoc]

end Viewer

end GraphBraid

variable [PathConnectedSpace X]

/-- **An exact drawing gives a surgery presentation.** -/
theorem GraphBraid.nonempty_surgeryPresentation (Q : GraphBraid P) (hQ : Q.IsExact) :
    Nonempty (SurgeryPresentation P) := by
  classical
  obtain ⟨g, ⟨H⟩, hhigh⟩ := Q.exists_viewed hQ
  let γ : ∀ z, Path x z := fun z =>
    if h : z = x then (Path.refl x).cast rfl h else PathConnectedSpace.somePath x z
  have hγ : γ x = Path.refl x := by simp [γ]
  set d := Sum.elim P.colouring.degree (Q.componentDegree hQ γ g)
  set segs := bandSegments P Q.first (Q.topLabel hQ γ H)
  have htop : layerTop P.drawnInputs (Q.couponShift hQ γ H) segs =
      List.ofFn (Q.topLabel hQ γ H) :=
    layerTop_bandSegments P _ Q.length_drawnInputs _ Q.first_add_ports _
      (Q.topLabel_port hQ γ H hγ)
  have hfirst := firstSlot_bandSegments P (n := Q.slots) (a := Q.first)
    (by linarith [Q.first_add_ports]) (Q.topLabel hQ γ H)
  refine ⟨{
    slots := Q.slots
    components := Q.components
    word := Q.word
    segments := segs
    segments_perm := by rw [filterMap_bandSegments]
    shift := Q.couponShift hQ γ H
    linkDegree := Q.componentDegree hQ γ g
    length_eq := by rw [htop, List.length_ofFn]
    row_eq := ?_
    slot := Q.slot
    slot_eq := fun a => by rw [hfirst, Q.slot_eq]
    turns := Q.turns
    turns_pos := Q.turns_pos
    turns_end := Q.turns_end
    turns_between := Q.turns_between
    componentSlot := Q.componentSlot
    componentSlot_label := fun c => ?_
    componentSlot_unique := Q.componentSlot_unique
    cover := Q.cover
    link := Q.link
    link_eq := Q.link_eq
    tube := Q.tube
    framing_eq := hQ.1
    surgery := Q.surgery
    isSurgeryMap := Q.isSurgeryMap
    coupon_eq := fun c q hq => by
      rw [hfirst]; exact ((Q.coupon_eq c).self_of_nhdsSet q hq).2
    arc_eq := fun a q hq => by
      rw [((Q.arc_eq a).self_of_nhdsSet q hq).2, hQ.2 a q hq]
    viewed := g
    homotopy := H
    viewed_high := hhigh
    meridian := fun i => ?_
    shift_eq := fun c => ?_ }⟩
  · rw [htop, layerBottom_bandSegments P _ Q.length_drawnOutputs _ Q.first_add_ports _ _
      (Q.topLabel_eq_bottomLabel hQ γ H) (Q.bottomLabel_port hQ γ H hγ)]
    exact wordRow_lanes _ _ _ _ (Q.viewDegree_high hQ γ hhigh) (Q.viewDegree_shift hQ γ) d
      (fun i => Q.rootSlot (Q.owner i)) Q.turnIndex Q.pow_turnIndex _ Q.owner
      (fun i => Q.isClearAt_of_mem _ _ (Q.bottom_mem_clearStretch _ _ (Q.turnIndex_lt i)))
      fun i => Q.ringValue_owner hQ γ H hγ _ (Q.bottom_mem_clearStretch _ _ (Q.turnIndex_lt i))
  · obtain ⟨ho, -⟩ := Q.owner_eq (o := .inr c) (j := 0) (i := Q.componentSlot c)
      (ClosedBraid.minimalPeriod_pos _ _) rfl
    refine ⟨(Q.topLabel hQ γ H (Q.componentSlot c)).1, ?_⟩
    rw [htop, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
    exact congrArg some (Prod.ext rfl ho)
  · obtain ⟨p, hp, e⟩ := Q.exists_meridian hQ γ H hhigh hγ i
    exact ⟨p, _, by rw [htop, List.getElem?_eq_getElem (by simp), List.getElem_ofFn], hp, e⟩
  · obtain ⟨p, hp, e⟩ := Q.exists_shift hQ γ H hhigh hγ c
    refine ⟨p, fun s => ?_, e⟩
    obtain ⟨h, e'⟩ := hp s
    have hs : (P.firstSlot segs c : ℝ) - 3 / 8 + ((P.graph.size c : ℝ) - 1 / 4) / 2 =
        Q.couponLeft c + 1 / 2 * couponWidth (P := P) c := by
      rw [hfirst, GraphBraid.couponLeft, GraphBraid.couponWidth]
      push_cast
      ring
    beta_reduce
    rw [hs]
    exact ⟨h, e'⟩

end FieldTheoryResults.SurgeryHQFT

end
