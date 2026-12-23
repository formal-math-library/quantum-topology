/-
First and second moves in a disc: the foam map agrees with the value in Bar-Natan's theory.
-/
import Canon.Bridge.Proofs.KhRTwo.CirclesOver
import Canon.Bridge.Proofs.KhRTwo.Comparison
import Canon.Bridge.Proofs.KhRTwo.DiscOutside
import Canon.Bridge.Proofs.KhRTwo.TrackOutside
import Canon.Lemmas.Diagram.TangentAngle
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Assembly
import Canon.Lemmas.FloerLinks.MoveStep.Proofs.ReidemeisterStep
import Canon.Lemmas.FloerLinks.MovieDegree.QuadInterior
import Canon.Lemmas.FloerLinks.Reidemeister.StandardMoves
import Canon.Lemmas.FurtherProofs.StagedLoops.StandingMoves

/-!
# First and second moves in a disc

A first or second move happens over a round disc, and one of its two diagrams has no crossings
there.  So both the foam map of the move and the value of the mirror image of its cobordism keep
what lies outside the disc, and they agree up to one sign and torsion.

## Main results

* `KhRTwo.agrees_of_isReidemeisterMap`: the foam map of a first or second move agrees with the value
  of a cobordism over the disc of the move.
* `KhRTwo.exists_hasAgreeingMap_of_kink_or_bigon`: steps that add or remove a kink or a bigon have
  agreeing maps.
-/

noncomputable section

open BarNatan FoamCat FoamCat.DrawingCode GlFoam Set Filter Topology Real
open scoped Manifold
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open Canon.LinkHomology (formalChains)
open FloerLinks.MoveStep (drawnLink exists_isMoveArcs exists_moveEvent)
open FurtherProofs.LasagnaAlgebra (mirrorCobordism)

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {X Y : DrawnLink} {U : Set (ℝ × ℝ)} {m a : ℕ}

/-- A crossing numbered outside the disc does not lie over it. -/
theorem notMem_of_isCrossPoint {D : GlFoam.DrawnDiagram} (hU : Convex ℝ U)
    (hi : (interior U).Nonempty) (hD : FitsDisc D U m) {c : Fin D.numCrossings} (hc : (c : ℕ) < m)
    {p : ℝ × ℝ} (hp : Placement.IsCrossPoint D c p) : p ∉ U := by
  refine notMem_of_mem_interior hU hi (hD.2.2.1 c hc) ?_
  obtain ⟨q, hq, hq'⟩ := (D.crosses c).2
  obtain rfl := Placement.crossPoint_unique hp
    ⟨openSegment_subset_segment ℝ _ _ hq, openSegment_subset_segment ℝ _ _ hq'⟩
  rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩
  · exact mem_interior_of_strand c (.inl hl.symm) hq
  · exact mem_interior_of_strand c (.inr hr.symm) hq

/-- Each component has a segment that does not lie in the disc of a move. -/
theorem exists_not_inDisc {comp : Fin X.diagram.numEdges → Fin X.numComponents}
    {u : Fin X.diagram.numEdges → ℝ → ℝ} (H : IsTracing X.diagram X.link X.chart comp u) {k : ℕ}
    (hs : IsMoveShape X.diagram U m a k) (i : Fin X.numComponents) :
    ∃ e, comp e = i ∧ ¬InDisc X.diagram U e := by
  have hnext : ∀ e e', X.diagram.tail e' = X.diagram.head e → comp e' = comp e := fun e e' h =>
    (X.link.injective (H.next e e' h)).1
  obtain ⟨e, s, -, he⟩ := H.cover i 0
  obtain rfl : i = comp e := (X.link.injective he).1
  by_cases hin : InDisc X.diagram U e
  swap
  · exact ⟨e, rfl, hin⟩
  obtain ⟨x, hx, hxe⟩ := hs.2.2.1 e hin
  have hcomp : comp e = comp x := by
    clear he hin
    induction hxe with
    | refl => rfl
    | tail _ h ih =>
      rcases h.2.2 with h | h
      · exact (hnext _ _ h).trans ih
      · exact (hnext _ _ h).symm.trans ih
  obtain ⟨e', he', -⟩ := X.diagram.existsUnique_prev x
  exact ⟨e', (hnext e' x he'.symm).symm.trans hcomp.symm, hx.2 e' he'⟩

/-- Finitely many points off a round disc lie off a bigger one. -/
theorem exists_lt_forall_notMem {ι : Type*} [Finite ι] {c : ℝ × ℝ} {r : ℝ}
    {y : ι → ℝ × ℝ} (hy : ∀ j, y j ∉ Canon.roundDisc c r) :
    ∃ r' > r, ∀ j, y j ∉ Canon.roundDisc c r' := by
  have hev : ∀ᶠ r' in 𝓝[>] r, ∀ j, y j ∉ Canon.roundDisc c r' :=
    eventually_all.2 fun j => nhdsWithin_le_nhds <| by
      have h : r ^ 2 < ((y j).1 - c.1) ^ 2 + ((y j).2 - c.2) ^ 2 := not_le.1 (hy j)
      filter_upwards [(continuous_pow 2).continuousAt.eventually_lt continuousAt_const h]
        with r' hr' using not_le.2 hr'
  obtain ⟨r', h, h'⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨r', h', h⟩

/-- If the disc of a move has no crossings, the crossings and a point of each component lie off a
slightly bigger round disc. -/
theorem exists_clear_radius (hU : Convex ℝ U) (hi : (interior U).Nonempty)
    (hD : FitsDisc X.diagram U m) (hs : IsMoveShape X.diagram U m a 0) {c : ℝ × ℝ} {r : ℝ}
    (hcov : Canon.roundDisc c r ⊆ X.chart '' U) :
    ∃ r' > r, (∀ x, (mirrorDrawn X).drawing.crossingPoint x ∈
        (X.chart '' U ∪ Canon.roundDisc c r')ᶜ) ∧
      ∀ i, ∃ s, (mirrorDrawn X).link.shadow i s ∈ (X.chart '' U ∪ Canon.roundDisc c r')ᶜ := by
  have hcross : ∀ x, (mirrorDrawn X).drawing.crossingPoint x ∉ X.chart '' U := fun x => by
    obtain ⟨d, p, hp, hpx⟩ := exists_isAt x
    rw [hpx, X.chart.injective.mem_set_image]
    exact notMem_of_isCrossPoint hU hi hD (by have := d.2; have := hs.1; omega) hp
  have hcomp : ∀ i, ∃ s, (mirrorDrawn X).link.shadow i s ∉ X.chart '' U := fun i => by
    obtain ⟨comp, u, H⟩ := exists_isTracing X.draws
    obtain ⟨e, rfl, he⟩ := exists_not_inDisc H hs i
    obtain ⟨t, ht, hne⟩ : ∃ t ∈ Icc (0 : ℝ) 1,
        AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) t ∉ U := by
      rcases not_and_or.1 he with h | h
      · exact ⟨0, left_mem_Icc.2 zero_le_one, by rwa [AffineMap.lineMap_apply_zero]⟩
      · exact ⟨1, right_mem_Icc.2 zero_le_one, by rwa [AffineMap.lineMap_apply_one]⟩
    refine ⟨u e t / (2 * π), ?_⟩
    rwa [mirrorDrawn_shadow, mul_div_cancel₀ _ two_pi_pos.ne', H.proj e t ht,
      X.chart.injective.mem_set_image]
  choose s hs' using hcomp
  obtain ⟨r', hr', h⟩ := exists_lt_forall_notMem (y := Sum.elim
    (mirrorDrawn X).drawing.crossingPoint fun i => (mirrorDrawn X).link.shadow i (s i))
    (Sum.rec (fun x hx => hcross x (hcov hx)) fun i hx => hs' i (hcov hx))
  exact ⟨r', hr', fun x => not_or.2 ⟨hcross x, h (.inl x)⟩,
    fun i => ⟨s i, not_or.2 ⟨hs' i, h (.inr i)⟩⟩⟩

/-- **First and second moves agree.**  The foam map of a move in a disc, between diagrams with
different numbers of crossings, agrees with the value of the mirror image of a cobordism that rests
off a round disc in this one. -/
theorem agrees_of_isReidemeisterMap {f : GradedChainMap 2 X.diagram Y.diagram 0}
    (hf : IsReidemeisterMap U f) (hne : X.diagram.numCrossings ≠ Y.diagram.numCrossings)
    (hχ : EqOn X.chart Y.chart (interior U)ᶜ) {E : Knot.LinkCobordism X.link Y.link}
    {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    (hE : IsTracedBy X Y E Φ) {c : ℝ × ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hcov : Canon.roundDisc c r ⊆ X.chart '' U)
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Canon.roundDisc c r →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier)) : Agrees E f := by
  obtain ⟨φ, h⟩ := exists_isComparison X
  obtain ⟨φ', h'⟩ := exists_isComparison Y
  obtain ⟨g, hg⟩ := isOutsideEquiv_carry hf hχ h h'
  obtain ⟨m, a, k, k', -, -, -, hag, hkind, hX, hY, -⟩ := hf.exists_pieces
  obtain ⟨hU, hc, hi, -, -, hDX, hDY, -⟩ := hag
  have hYU : Y.chart '' U = X.chart '' U := by
    have hint : Y.chart '' interior U = X.chart '' interior U := by
      rw [← compl_inj_iff, ← image_compl_eq Y.chart.bijective, ← image_compl_eq X.chart.bijective,
        hχ.image_eq]
    have hrim : X.chart '' (U \ interior U) = Y.chart '' (U \ interior U) :=
      (hχ.mono fun x hx => hx.2).image_eq
    rw [← union_sdiff_cancel (interior_subset (s := U)), image_union, image_union, hint, hrim]
  -- an equivalence that leads to a link without crossings in the disc
  have key : ∀ (V : Canon.DrawnDiagram), ∀ r' > r,
      (∀ x, V.drawing.crossingPoint x ∈ (X.chart '' U ∪ Canon.roundDisc c r')ᶜ) →
      (∀ i, ∃ s, V.link.shadow i s ∈ (X.chart '' U ∪ Canon.roundDisc c r')ᶜ) →
      (∀ S F F', IsOutsideEquiv (mirrorDrawn X) (mirrorDrawn Y) (Equiv.refl _) S F F' →
        ∃ R R', IsOutsideEquiv (mirrorDrawn X) V (Equiv.refl _) S R R') → Agrees E f := by
    intro V r' hr' hcross hcomp hV
    obtain ⟨ψ, B, B', hψ, hBψ, hB⟩ :=
      exists_isOutsideEquiv (Knot.LinkCobordism.isTrack_of_levels hE.1 hE.2) hr hr' hrest
    set S := (X.chart '' U ∪ Canon.roundDisc c r')ᶜ
    have hS : IsOpen S := ((hc.image X.chart.continuous).isClosed.union
      (isClosed_le (by fun_prop) continuous_const)).isOpen_compl
    have hF := hg.mono (S' := S) (compl_subset_compl.2 subset_union_left)
    have hB := hB.mono (S' := S) (compl_subset_compl.2 subset_union_right)
    obtain ⟨R, R', hR⟩ := hV S _ _ hB
    obtain ⟨ε, m, hm, hz⟩ := hF.exists_agree hB hR
      (fun x _ hx => absurd (by simpa using hcross x) hx)
      fun B k => by simpa using exists_isOver_of_isOpen hS hcross hcomp B k
    refine ⟨φ, φ', ψ, h, h', hψ, agreesUnder_of_carry h h' ⟨ε, m, hm, fun z hz' => ?_⟩⟩
    convert add_mem (hz z hz') (zsmul_mem (hBψ z hz') (m * ε : ℤ)) using 1
    module
  obtain rfl | rfl : k = 0 ∨ k' = 0 := by
    have h1 := hX.1
    have h2 := hY.1
    rcases hkind with h | h | h | h | h <;> omega
  · obtain ⟨r', hr', h1, h2⟩ := exists_clear_radius hU.convex hi hDX hX hcov
    refine key _ r' hr' h1 h2 fun S F F' hF => ⟨F' ∘ₗ F, F' ∘ₗ F, ?_⟩
    simpa using hF.trans hF.symm
  · obtain ⟨r', hr', h1, h2⟩ := exists_clear_radius hU.convex hi hDY hY (hYU.symm ▸ hcov)
    rw [hYU] at h1 h2
    exact key _ r' hr' h1 h2 fun S F F' hF => ⟨F, F', hF⟩

/-- A drawn link has as many crossings as its projection. -/
theorem numCrossings_eq_crossingNumber {P : Diagram.PlaneDiagram X.numComponents}
    (hP : P.IsProjectionOf X.link) : X.diagram.numCrossings = P.crossingNumber := by
  obtain ⟨comp, u, H⟩ := exists_isTracing X.draws
  obtain ⟨σ, -⟩ := exists_crossings H
  have h1 : (mirrorDrawn X).diagram.numCrossings = (mirrorRecord X).frame.diagram.crossingNumber :=
    (mirrorRecord X).frame.isMarking.numCrossings_eq
  have h2 : (mirrorRecord X).frame.diagram.crossings = P.crossings :=
    Diagram.PlaneDiagram.crossings_congr fun i t =>
      ((mirrorRecord X).frame.isProjectionOf.1 i t).trans (hP.mirror.1 i t).symm
  rw [Diagram.PlaneDiagram.crossingNumber, ← h2, ← Diagram.PlaneDiagram.crossingNumber, ← h1]
  exact Fin.equiv_iff_eq.1 ⟨σ⟩

/-- Moves in arbitrary position have maps in two colours. -/
theorem hasMoveMaps_two : FloerLinks.MovePlacement.HasMoveMaps 2 :=
  FloerLinks.MovePlacement.hasMoveMaps_of_models
    (FloerLinks.MovePlacement.hasMoveModels_of_triangle two_pos
      (FloerLinks.ThirdMove.exists_triangleModel_of_localMaps
        (FloerLinks.ThirdMove.hasLocalMaps_side 2).1))

/-- **First and second moves have agreeing maps.**  The step is given by the data of
`FloerLinks.CyclicThird.IsPositiveStep`. -/
theorem exists_hasAgreeingMap_of_kink_or_bigon {P Q : Σ P : _root_.Diagram.PD, P.Orientation}
    {F : Knot.Frame P} {G : Knot.Frame Q} {E : Knot.LinkCobordism F.link G.link}
    {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} {D : Diagram.PlaneDiagram F.n} {c : EuclideanSpace ℝ (Fin 2)}
    {r t₀ : ℝ} (htr : Knot.IsTrace F G E Φ e) (hD : D.IsProjectionOf (Φ 1))
    (hgen : ∀ t ∈ Icc (0 : ℝ) 1,
      (∃ D' : Diagram.PlaneDiagram F.n, D'.IsProjectionOf (Φ t)) ↔ t ≠ t₀)
    (hdisc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ,
      (F.link i θ ∉ Knot.vertCylinder (Metric.closedBall c r) → Φ t i θ = F.link i θ) ∧
        (F.link i θ ∈ Knot.vertCylinder (Metric.closedBall c r) →
          Φ t i θ ∈ Knot.vertCylinder (Metric.closedBall c r)))
    (hkind : (∃ i a b u v, F.diagram.AddsKink D c r i a b u v ∨
        D.AddsKink F.diagram c r i a b u v) ∨
      ∃ i j a b a' b' p q, F.diagram.AddsBigon D c r i j a b a' b' p q ∨
        D.AddsBigon F.diagram c r i j a b a' b' p q) :
    ∃ (A B : DrawnLink) (T : Knot.LinkCobordism A.link B.link),
      E.SameFrames T ∧ HasAgreeingMap T := by
  obtain ⟨D₀, D₁, U, χ, χ', h, h', f, T, hT, hf, hχ, hcov, -, hE, hrest, hmap⟩ :=
    exists_moveEvent hasMoveMaps_two htr hD hgen hdisc (hkind.imp_right .inl) one_pos
  have h0 := numCrossings_eq_crossingNumber (X := drawnLink h) F.isProjectionOf
  have h1 := numCrossings_eq_crossingNumber (X := drawnLink h') hD
  refine ⟨drawnLink h, drawnLink h', T, hT, 0, f, 1, fun k _ => ?_,
    agrees_of_isReidemeisterMap (X := drawnLink h) (Y := drawnLink h')
      (c := FloerLinks.Picture.toPlane c) hf ?_ hχ hE ?_ hcov hrest⟩
  · rw [one_smul]
    exact hmap k
  · rw [h0, h1]
    show F.diagram.crossingNumber ≠ D.crossingNumber
    rcases hkind with ⟨i, a, b, u, v, hk | hk⟩ | ⟨i, j, a, b, a', b', p, q, hk | hk⟩ <;>
      have := hk.crossingNumber_eq <;> omega
  · obtain ⟨_, _, _, _, hA⟩ := exists_isMoveArcs (hkind.imp_right .inl)
    exact hA.pair.pos.le

end KhRTwo

end
