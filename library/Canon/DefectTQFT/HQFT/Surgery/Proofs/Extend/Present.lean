/-
Presentations of fillings with a given framed link among the loops of their drawing.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.GraphPresentation
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Extend.Settle

/-!
# Presentations with a given link

A filling lifted to space along a surgery map, with bands along the surgery link, has a surgery
presentation in which the bands are drawn as loops through coupons of size one, one for each
component of the presentation, with the framings and the linking numbers of the link of the lift.

## Main definitions

* `ShortProofs.SurgeryHQFT.exactPresentation`: the presentation of an exact drawing.

## Main results

* `ShortProofs.SurgeryHQFT.exists_presentation_bands`: the presentation.
-/

open Set Filter Function CategoryTheory TensorCat DefectTQFT HQFT Braid
open FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

attribute [local instance] contractibleSpace_lowDomain contractibleSpace_laneDomain

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  [PathConnectedSpace X]

open scoped Classical in
/-- A path from the base point to each point, constant at the base point. -/
def basePath (z : X) : Path x z :=
  if h : z = x then (Path.refl x).cast rfl h else PathConnectedSpace.somePath x z

/-- The chosen path to the base point is constant. -/
theorem basePath_self : basePath (x := x) x = Path.refl x := by
  simp [basePath]

/-- The map seen from the viewer of an exact drawing. -/
def exactViewed (Q : GraphBraid P) (hQ : Q.IsExact) : C(↥P.graph.supportᶜ, X) :=
  (Q.exists_viewed hQ).choose

/-- The homotopy to the map seen from the viewer. -/
def exactHomotopy (Q : GraphBraid P) (hQ : Q.IsExact) :
    P.map.Homotopy (exactViewed Q hQ) :=
  (Q.exists_viewed hQ).choose_spec.1.some

/-- **The presentation of an exact drawing**, with its slots, word, link, tube and surgery map. -/
def exactPresentation (Q : GraphBraid P) (hQ : Q.IsExact) : SurgeryPresentation P :=
  { slots := Q.slots
    components := Q.components
    word := Q.word
    segments := bandSegments P Q.first (Q.topLabel hQ basePath (exactHomotopy Q hQ))
    segments_perm := by rw [filterMap_bandSegments]
    shift := Q.couponShift hQ basePath (exactHomotopy Q hQ)
    linkDegree := Q.componentDegree hQ basePath (exactViewed Q hQ)
    length_eq := by
      rw [layerTop_bandSegments P _ Q.length_drawnInputs _ Q.first_add_ports _
        (Q.topLabel_port hQ _ (exactHomotopy Q hQ) basePath_self), List.length_ofFn]
    row_eq := by
      rw [layerTop_bandSegments P _ Q.length_drawnInputs _ Q.first_add_ports _
          (Q.topLabel_port hQ _ (exactHomotopy Q hQ) basePath_self),
        layerBottom_bandSegments P _ Q.length_drawnOutputs _ Q.first_add_ports _ _
          (Q.topLabel_eq_bottomLabel hQ _ (exactHomotopy Q hQ))
          (Q.bottomLabel_port hQ _ (exactHomotopy Q hQ) basePath_self)]
      exact wordRow_lanes _ _ _ _
        (Q.viewDegree_high hQ _ (Q.exists_viewed hQ).choose_spec.2) (Q.viewDegree_shift hQ _)
        (Sum.elim P.colouring.degree (Q.componentDegree hQ basePath (exactViewed Q hQ)))
        (fun i => Q.rootSlot (Q.owner i)) Q.turnIndex Q.pow_turnIndex _ Q.owner
        (fun i => Q.isClearAt_of_mem _ _ (Q.bottom_mem_clearStretch _ _ (Q.turnIndex_lt i)))
        fun i => Q.ringValue_owner hQ _ (exactHomotopy Q hQ) basePath_self _
          (Q.bottom_mem_clearStretch _ _ (Q.turnIndex_lt i))
    slot := Q.slot
    slot_eq := fun a => by
      rw [firstSlot_bandSegments P (by linarith [Q.first_add_ports]), Q.slot_eq]
    turns := Q.turns
    turns_pos := Q.turns_pos
    turns_end := Q.turns_end
    turns_between := Q.turns_between
    componentSlot := Q.componentSlot
    componentSlot_label := fun c => by
      obtain ⟨ho, -⟩ := Q.owner_eq (o := .inr c) (j := 0) (i := Q.componentSlot c)
        (ClosedBraid.minimalPeriod_pos _ _) rfl
      refine ⟨(Q.topLabel hQ basePath (exactHomotopy Q hQ) (Q.componentSlot c)).1, ?_⟩
      rw [layerTop_bandSegments P _ Q.length_drawnInputs _ Q.first_add_ports _
          (Q.topLabel_port hQ _ (exactHomotopy Q hQ) basePath_self),
        List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
      exact congrArg some (Prod.ext rfl ho)
    componentSlot_unique := Q.componentSlot_unique
    cover := Q.cover
    link := Q.link
    link_eq := Q.link_eq
    tube := Q.tube
    framing_eq := hQ.1
    surgery := Q.surgery
    isSurgeryMap := Q.isSurgeryMap
    coupon_eq := fun c q hq => by
      rw [firstSlot_bandSegments P (by linarith [Q.first_add_ports])]
      exact ((Q.coupon_eq c).self_of_nhdsSet q hq).2
    arc_eq := fun a q hq => by
      rw [((Q.arc_eq a).self_of_nhdsSet q hq).2, hQ.2 a q hq]
    viewed := exactViewed Q hQ
    homotopy := exactHomotopy Q hQ
    viewed_high := (Q.exists_viewed hQ).choose_spec.2
    meridian := fun i => by
      obtain ⟨p, hp, e⟩ := Q.exists_meridian hQ basePath (exactHomotopy Q hQ)
        (Q.exists_viewed hQ).choose_spec.2 basePath_self i
      exact ⟨p, _, by
        rw [layerTop_bandSegments P _ Q.length_drawnInputs _ Q.first_add_ports _
            (Q.topLabel_port hQ _ (exactHomotopy Q hQ) basePath_self),
          List.getElem?_eq_getElem (by simp), List.getElem_ofFn], hp, e⟩
    shift_eq := fun c => by
      obtain ⟨p, hp, e⟩ := Q.exists_shift hQ basePath (exactHomotopy Q hQ)
        (Q.exists_viewed hQ).choose_spec.2 basePath_self c
      refine ⟨p, fun s => ?_, e⟩
      obtain ⟨h, e'⟩ := hp s
      have hs : (P.firstSlot (bandSegments P Q.first (Q.topLabel hQ basePath (exactHomotopy Q hQ))) c : ℝ) - 3 / 8 +
          ((P.graph.size c : ℝ) - 1 / 4) / 2 =
          Q.couponLeft c + 1 / 2 * GraphBraid.couponWidth (P := P) c := by
        rw [firstSlot_bandSegments P (by linarith [Q.first_add_ports]), GraphBraid.couponLeft,
          GraphBraid.couponWidth]
        push_cast
        ring
      beta_reduce
      rw [hs]
      exact ⟨h, e'⟩ }

variable {L : GraphLift P}

/-- **A presentation with the given link among the loops.**  From a lift with bands there is a
presentation of the same filling, an orientation preserving diffeomorphism `Ξ` of the sphere that
takes the boxes of the lift and of the bands to the drawn ones, the band of a component to the
loop of the component `e c`, and an isotopy `Φ` that keeps the drawn loops and the drawn graph,
such that the surgery map of the presentation follows that of the lift. -/
theorem exists_presentation_bands (B : LoopBands L)
    (h : 0 < P.graph.coupons + L.components) :
    ∃ (Q : SurgeryPresentation P) (e : Fin L.components ≃ Fin Q.components)
      (Ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Φ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ ∧
      (∀ c, ∀ q ∈ box, Ξ (Knot.stereoInv (L.coupon c q)) = Knot.stereoInv
        (drawnCoupon Q.slots (P.firstSlot Q.segments c) (P.graph.size c) q)) ∧
      (∀ a, ∀ q ∈ box, Ξ (Knot.stereoInv (L.arc a q)) =
        Knot.stereoInv (drawnArc Q.word (Q.slot a) (Q.turns a) q)) ∧
      (∀ c, ∀ q ∈ box, Ξ (Knot.stereoInv (B.coupon c q)) =
        Knot.stereoInv (drawnCoupon Q.slots (Q.componentSlot (e c)) 1 q)) ∧
      (∀ c, ∀ q ∈ box, Ξ (Knot.stereoInv (B.arc c q)) = Knot.stereoInv
        (drawnArc Q.word (Q.componentSlot (e c))
          (minimalPeriod (strandPerm Q.word) (Q.componentSlot (e c))) q)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => Φ p.1 p.2) ∧
      (∀ y, Φ 0 y = y) ∧
      (∀ u, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (Φ u)) ∧
      (∀ u i, Φ u '' range (Q.link.toSphere i) = range (Q.link.toSphere i)) ∧
      (∀ u c, ∀ q ∈ box, Φ u (Ξ (Knot.stereoInv (L.coupon c q))) =
        Ξ (Knot.stereoInv (L.coupon c q))) ∧
      (∀ u a, ∀ q ∈ box, Φ u (Ξ (Knot.stereoInv (L.arc a q))) =
        Ξ (Knot.stereoInv (L.arc a q))) ∧
      (∀ c t, Φ 1 (Ξ (Knot.stereoInv (L.link c t))) = Q.link.toSphere (e c) t) ∧
      (∀ y, Q.surgery (Φ 1 (Ξ y)) = L.surgery y) ∧
      ∀ a b, ReshetikhinTuraev.linkingMatrix Q.word
          (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot (e a)))
          (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot (e b))) =
        if a = b then (L.tube.corePair a).sphereLinkingNumber 0 1
        else L.link.linkingNumber a b := by
  obtain ⟨R⟩ := nonempty_redrawing B h
  obtain ⟨T, σ, Φ, hσ, hΦs, hΦ0, hΦo, hΦR, hΦc, hΦa, hσΦ, hlink, hfr, hfr'⟩ := exists_settled R
  have hΩ : Injective fun y => Φ 1 (R.map y) := (Φ 1).injective.comp R.map.injective
  have hoff : ∀ (i : Fin L.components) (t : ℝ) {p q : EuclideanSpace ℝ (Fin 3)},
      (∀ i t, L.link i t ≠ p) → Φ 1 (R.map (Knot.stereoInv p)) = Knot.stereoInv q →
      R.link i t ≠ q := fun i t p q hp e hq => hp i t (Knot.stereoInv_injective (hΩ (by
    show Φ 1 (R.map (Knot.stereoInv (L.link i t))) = Φ 1 (R.map (Knot.stereoInv p))
    rw [hlink, e, ← hq]
    rfl)))
  let Q₀ : GraphBraid P :=
    { slots := R.slots
      components := L.components
      word := R.word
      first := R.first
      first_add_ports := R.first_add_ports
      slot := R.slot
      slot_eq := R.slot_eq
      turns := R.turns
      turns_pos := R.turns_pos
      turns_end := R.turns_end
      turns_between := R.turns_between
      componentSlot := R.componentSlot
      componentSlot_off := R.componentSlot_off
      componentSlot_unique := R.componentSlot_unique
      cover := R.cover
      link := R.link
      link_eq := fun _ _ => rfl
      tube := T
      surgery := σ
      isSurgeryMap := hσ
      coupon_eq := fun c => by
        filter_upwards [R.coupon_eq c, L.coupon_eq c, hΦc c] with q h₁ h₂ h₃
        rw [← h₁]
        exact ⟨fun i t => hoff i t h₂.1 ((h₃ 1).trans h₁),
          h₂.2.trans ((hσΦ _).symm.trans (congrArg σ (h₃ 1)))⟩
      arc := R.arc
      isSpaceBox_arc := R.isSpaceBox_arc
      arc_eq := fun a => by
        filter_upwards [R.arc_eq a, L.arc_eq a, hΦa a] with q h₁ h₂ h₃
        rw [← h₁]
        exact ⟨fun i t => hoff i t h₂.1 ((h₃ 1).trans h₁),
          h₂.2.trans ((hσΦ _).symm.trans (congrArg σ (h₃ 1)))⟩ }
  have hQ₀ : Q₀.IsExact := ⟨hfr, R.arc_drawn⟩
  refine ⟨exactPresentation Q₀ hQ₀, Equiv.refl _, R.map, Φ, R.map_preserves, fun c q hq => ?_,
    fun a q hq => ?_, R.bandCoupon_eq, R.bandArc_eq, hΦs, hΦ0, hΦo, hΦR,
    fun u c q hq => (hΦc c).self_of_nhdsSet q hq u,
    fun u a q hq => (hΦa a).self_of_nhdsSet q hq u, hlink, hσΦ,
    fun a b => linkingMatrix_redrawing R a b⟩
  · rw [(R.coupon_eq c).self_of_nhdsSet q hq]
    refine congrArg (fun p => Knot.stereoInv (drawnCoupon R.slots p (P.graph.size c) q)) ?_
    exact (firstSlot_bandSegments P (by linarith [R.first_add_ports]) _ c).symm
  · rw [(R.arc_eq a).self_of_nhdsSet q hq, R.arc_drawn a q hq]
    rfl

end ShortProofs.SurgeryHQFT

end
