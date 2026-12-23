/-
Third moves that carry the mark of the crossing of the standing strands.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Move
import Canon.Lemmas.FurtherTheory.FoamCategories.Proofs.MoveEventUnique
import Canon.Lemmas.FurtherProofs.StagedLoops.StandingArcs

/-!
# Third moves with a standing crossing

In a positive third move in which the moving strand is the top or the bottom one, the two other
strands keep their crossing.  Drawn over the standard move, the ends have a map homotopic to that of
the move that does not lower the degree there, so the piece of the family carries a mark at that
crossing along with the marks and tracked points outside the disc.

## Main results

* `FloerLinks.Sweep.exists_draws_standing`: the drawings with their map.
* `FloerLinks.Sweep.isCarriedBetween_of_third`: **third moves carry the standing crossing**.
-/

noncomputable section

open GlFoam FoamCat FoamCat.DrawingCode Knot Set
open Diagram (PlaneDiagram vertProj)
open FloerLinks.LocalMaps FloerLinks.TraceMatching
open FloerLinks.Picture (toPlane IsDrawable)
open FloerLinks.StagedLoops
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ} {P : Fin 2 → PlaneDiagram n}
  {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ}

/-- **The drawings of a third move with a standing crossing.**  The arcs are shrunk and redrawn
over the standard move, so that there is a map of the move, and one made of pieces in its disc, with
a power of the value of a sphere, that does not lower the degree at the crossings that lie over the
crossing of the standing strands. -/
theorem exists_draws_standing (N : ℕ)
    {L : Fin 2 → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hP : ∀ e, (P e).IsProjectionOf (L e)) (hA : MoveStep.IsMoveArcs P c r I lo hi) {top : Bool}
    {p : Fin 2 → EuclideanSpace ℝ (Fin 2)} (hp : ∀ e, IsStanding top (P e) I lo hi (p e)) :
    ∃ (a : SameLink.Drawing (L 0)) (b : SameLink.Drawing (L 1)) (U : Set (ℝ × ℝ)) (m : ℕ)
      (f₀ f : GradedChainMap N a.diagram b.diagram 0) (e₀ : Fin a.diagram.numCrossings)
      (e₁ : Fin b.diagram.numCrossings),
      EqOn a.chart b.chart (interior U)ᶜ ∧ roundDisc (toPlane c) r ⊆ a.chart '' U ∧
      (∀ i s, P 0 i s ∉ Metric.closedBall c r → toPlane (P 0 i s) ∈ a.chart '' U →
        ∃ v, toPlane (P 0 i v) ∉ a.chart '' U ∧ ∀ u ∈ uIcc s v,
          P 0 i u ∉ Metric.closedBall c r ∧ MoveStep.IsSimpleAt (fun e => ⇑(P e)) i u) ∧
      IsReidemeisterMap U f₀ ∧ TangleMaps.IsTangleMap U m f ∧
      (∃ p, TangleMaps.IsRootBalanced p f) ∧
      (∀ q, Placement.IsCrossPoint a.diagram e₀ q → a.chart q = toPlane (p 0)) ∧
      (∀ q, Placement.IsCrossPoint b.diagram e₁ q → b.chart q = toPlane (p 1)) ∧
      IsMonotone (crossingDegree a.diagram e₀) (crossingDegree b.diagram e₁) f.component := by
  obtain ⟨K, lo', hi', hA', htr, hexit⟩ := exists_transversal_exit hA
  obtain ⟨φ, hφ, K₀, lo'', hi'', hA'', hnod, htr'⟩ := hA'.exists_nodal
  have hPR : ∀ e, (MoveStep.reparamDiagram (K.diagram (P e)) φ hφ).IsProjectionOf
      (MoveStep.reparamLink (K.link (hP e)) φ hφ) := fun e =>
    MoveStep.isProjectionOf_reparamLink (K.isProjectionOf_link (hP e)) φ hφ
  -- the standing crossing after shrinking and change of parameters
  have hp' : ∀ e, IsStanding top (K.diagram (P e)) I lo' hi' (K.map (p e)) := fun e =>
    (hp e).transfer (e := e) hA.pair hA'.pair (fun _ _ => rfl) (fun _ _ => rfl)
      (ψ := fun _ u => u) (fun _ => ⟨strictMono_id, Function.surjective_id⟩)
      (fun y hy => K.mem_closedBall y hy) (fun _ _ => rfl) (fun _ _ h => h) fun _ _ _ _ h => h
  have hp'' : ∀ e, IsStanding top (MoveStep.reparamDiagram (K.diagram (P e)) φ hφ) I lo'' hi''
      (K.map (p e)) := fun e =>
    (hp' e).transfer (e := e) hA'.pair hA''.pair (fun _ _ => rfl) (fun _ _ => rfl)
      (g := id) (ψ := φ) (fun i => ⟨(hφ i).strictMono, (hφ i).surjective⟩)
      (fun _ hy => hy) (fun _ _ => rfl) (fun _ _ h => h)
      fun _ _ _ _ h => (Diagram.sameParam_reparam_iff hφ).2 h
  obtain ⟨M, v, hrim⟩ := MoveStep.exists_isRimPolygon hA'' hPR (fun e q =>
    ⟨(htr' e q).1 (htr q e).1, (htr' e q).2 (htr q e).2⟩) hnod
  choose m₀ M₀ δ ε ρ d T using hrim.tight
  have hv : ∀ e, IsDrawable (m := fun _ : Fin n => M) (v e) := fun e => (T e).isDrawable
  obtain ⟨σ, m, hag, hclean, hm⟩ := hrim.exists_numbering hA'' hPR hv
  obtain ⟨ψ, hψ, hψeq, hψimg⟩ := hrim.exists_charts hA'' hPR
  have hdraw : ∀ e, Draws (renumber (hv e).drawing (σ e)) (K.link (hP e))
      ((ψ e).toFun 1) := fun e =>
    MoveStep.draws_renumber ((T e).draws (L := K.link (hP e)) (K.isProjectionOf_link (hP e))
      (τ := φ) (fun i => (hφ i).1.continuous) (fun i => (hφ i).strictMono) (fun i => (hφ i).2.1)
      (ψ e) fun i θ => by
        rw [hψ, ← PlanarStep.planeHomeo_vertProj]
        exact congrArg toPlane ((hPR e).1 i θ)) (σ e)
  have hr := hA.pair.pos
  have hle : ∀ e, m ≤ (hv e).drawing.numCrossings :=
    Fin.forall_fin_two.2 ⟨hag.2.2.2.2.2.1.1, hag.2.2.2.2.2.2.1.1⟩
  obtain ⟨na, κ, κ', hkind, hD, hD', hj, -, h₃⟩ := hrim.isStepShape hA'' hPR hag hm
  obtain rfl : na = 3 := hD.2.1.symm.trans (hrim.isMoveShape hA'' hPR (hle 0) (hm 0)).2.1
  obtain ⟨rfl, rfl⟩ : κ = 3 ∧ κ' = 3 := by
    rcases hkind with h | h | h | h | h <;> obtain ⟨h₁, h₂, h₃⟩ := h <;>
      first | exact ⟨h₂, h₃⟩ | exact absurd h₁ (by norm_num)
  obtain ⟨x, y, z, x', y', z', hl, hl', s₁, s₂, s₃, hpos, o₁, -, -⟩ := h₃ rfl
  obtain ⟨E, E', ρ', h, h', -, ⟨hap, hap'⟩, hE, hE', hhh, himg, f₀, f, e₀, e₁, hf₀, hT, hb,
      hc₀, hc₁, hmono⟩ :=
    exists_standingRedrawn N top hr hag
      (MoveStep.crossingsApart_renumber (hv 0).drawing_apart _)
      (MoveStep.crossingsApart_renumber (hv 1).drawing_apart _) (hclean 0)
      (hrim.touchesRimAtEnds_drawing hA'' (hv 0)) (hrim.touchesRimAtEnds_drawing hA'' (hv 1))
      hD hD' hj hl hl' s₁ s₂ s₃ hpos o₁
  obtain ⟨hagE, -⟩ := id hT
  refine ⟨⟨E, (h.trans ((ψ 0).toFun 1)).trans K.back, hagE.2.2.2.1, hap,
      K.draws_back (hP 0) (hE _ _ (hdraw 0))⟩,
    ⟨E', (h'.trans ((ψ 1).toFun 1)).trans K.back, hagE.2.2.2.2.1, hap',
      K.draws_back (hP 1) (hE' _ _ (hdraw 1))⟩,
    roundDisc (toPlane c) ρ', m, f₀, f, e₀, e₁, fun q hq => ?_, fun q hq => ?_, ?_, hf₀, hT, hb,
    fun q hq => ?_, fun q hq => ?_, hmono⟩
  · have hxh : h q ∉ interior (roundDisc (toPlane c) r) := fun hi => hq <| by
      rw [← himg, ← h.image_interior] at hi
      exact h.injective.mem_set_image.1 hi
    show K.back ((ψ 0).toFun 1 (h q)) = K.back ((ψ 1).toFun 1 (h' q))
    rw [← hhh hq, hψeq hxh]
  · obtain ⟨w, hw, rfl⟩ := K.roundDisc_subset_image_back hr hq
    rw [← hψimg] at hw
    obtain ⟨w, hw, rfl⟩ := hw
    obtain ⟨x, hx, rfl⟩ := himg.ge hw
    exact ⟨x, hx, rfl⟩
  · have hmem : ∀ y, toPlane y ∈ ((h.trans ((ψ 0).toFun 1)).trans K.back) ''
        roundDisc (toPlane c) ρ' ↔ K.map y ∈ Metric.closedBall c r := fun y => by
      rw [show toPlane y = K.back (toPlane (K.map y)) by
          rw [K.back_toPlane, Homeomorph.symm_apply_apply],
        show ⇑((h.trans ((ψ 0).toFun 1)).trans K.back) = ⇑K.back ∘ ⇑((ψ 0).toFun 1) ∘ ⇑h from rfl,
        image_comp, image_comp, himg, hψimg, K.back.injective.mem_set_image]
      exact MoveStep.toPlane_mem_roundDisc hr |>.1
    intro i s hs hin
    obtain ⟨w, hw, hrun⟩ := hexit i s hs ((hmem _).1 hin)
    exact ⟨w, fun h => hw ((hmem _).1 h), hrun⟩
  · show K.back ((ψ 0).toFun 1 (h q)) = _
    rw [apply_crossPoint_standing hrim hA'' hPR (hle 0) (hm 0) hl (hψ 0) (hp'' 0) (hc₀ q hq),
      K.back_toPlane, Homeomorph.symm_apply_apply]
  · show K.back ((ψ 1).toFun 1 (h' q)) = _
    rw [apply_crossPoint_standing hrim hA'' hPR (hle 1) (hm 1) hl' (hψ 1) (hp'' 1) (hc₁ q hq),
      K.back_toPlane, Homeomorph.symm_apply_apply]

variable {Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {x y t₀ : ℝ}

set_option maxHeartbeats 1000000 in
-- the drawings, marks and pieces of both ends are put together
/-- **Third moves carry the standing crossing.**  The moving arc is the last one and over at none
of its crossings or under at none; each mark is at the crossing of the two others, which stays, or
outside the disc; the tracked points are outside. -/
theorem isCarriedBetween_of_third (hQ : Link.IsLinkFamily Q)
    (hgen : ∀ u ∈ uIcc x y, u ≠ t₀ → ∃ D : PlaneDiagram n, D.IsProjectionOf (Q u))
    (hPx : (P 0).IsProjectionOf (Q x)) (hPy : (P 1).IsProjectionOf (Q y))
    (hA : MoveStep.IsMoveArcs P c r I lo hi)
    (hdisc : ∀ u ∈ uIcc x y, ∀ i θ, (vertProj (Q u i θ) ∉ Metric.closedBall c r ∨
      vertProj (Q x i θ) ∉ Metric.closedBall c r) → Q u i θ = Q x i θ)
    (hN : 2 ≤ N) {θ κ : ℝ} (hθ : θ ∈ Ioo (lo 0) (hi 0)) (hκ : κ ∈ Ioo (lo 1) (hi 1))
    (hmeet : P 0 (I 0) θ = P 0 (I 1) κ)
    (hstand : Q y (I 0) θ = Q x (I 0) θ ∧ Q y (I 1) κ = Q x (I 1) κ)
    (hside : (∀ z ∈ MoveStep.arcCrossings (P 0) I lo hi, z.1.1 ≠ 2) ∨
      ∀ z ∈ MoveStep.arcCrossings (P 0) I lo hi, z.2.1 ≠ 2)
    {α π : Type*} {M : α → Fin n × ℝ} {τ : π → Fin n × ℝ}
    (hM : ∀ e, M e = (I 0, θ) ∨ M e = (I 1, κ) ∨
      vertProj (Q x (M e).1 (M e).2) ∉ Metric.closedBall c r)
    (hτ : ∀ p, vertProj (Q x (τ p).1 (τ p).2) ∉ Metric.closedBall c r) :
    IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y))
      M M τ τ := by
  intro a' b' m₁ m₂ π₁ π₂ ha' hb'
  obtain ⟨top, htop⟩ : ∃ top : Bool, ∀ z ∈ MoveStep.arcCrossings (P 0) I lo hi,
      (bif top then z.2.1 else z.1.1) ≠ 2 := by
    rcases hside with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  have hP1 : P 1 (I 0) θ = P 0 (I 0) θ ∧ P 1 (I 1) κ = P 0 (I 1) κ := by
    rw [hPy.1, hPy.1, hstand.1, hstand.2, ← hPx.1, ← hPx.1]
    exact ⟨rfl, rfl⟩
  have hstands : ∀ e, IsStanding top (P e) I lo hi (P 0 (I 0) θ) := by
    intro e
    fin_cases e
    · exact isStanding_of_side hA htop (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hκ) 0 hmeet
    · have h := isStanding_of_side hA htop (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hκ) 1
        (hP1.1.trans (hmeet.trans hP1.2.symm))
      rwa [hP1.1] at h
  obtain ⟨a, b, U, j, f₀, f, e₀, e₁, hχ, hcov, hexit, hf₀, hT, ⟨p, hb⟩, he₀, he₁, hmono⟩ :=
    exists_draws_standing N (L := ![Q x, Q y]) (Fin.forall_fin_two.2 ⟨hPx, hPy⟩) hA hstands
  obtain ⟨hdbl, hrun⟩ := outer_runs hPx hexit
  have hproj : toPlane (P 0 (I 0) θ) = planeProj (Q x (I 0) θ) := by
    rw [hPx.1, ← PlanarStep.planeHomeo_vertProj]
    rfl
  have hpt : ∀ e, M e = (I 0, θ) ∨ M e = (I 1, κ) →
      planeProj (Q x (M e).1 (M e).2) = toPlane (P 0 (I 0) θ) ∧
        planeProj (Q y (M e).1 (M e).2) = toPlane (P 0 (I 0) θ) := by
    intro e he
    rw [hproj]
    rcases he with he | he <;> rw [he]
    · exact ⟨rfl, congrArg planeProj hstand.1⟩
    · have hm : planeProj (Q x (I 1) κ) = planeProj (Q x (I 0) θ) :=
        vertProj_eq_iff.1 (by rw [← hPx.1, ← hPx.1, hmeet])
      exact ⟨hm, (congrArg planeProj hstand.2).trans hm⟩
  have hmarks : ∀ e, ∃ (d : Fin a.diagram.numCrossings) (d' : Fin b.diagram.numCrossings),
      ((d : ℕ) = d' ∧ (d : ℕ) < j ∨ d = e₀ ∧ d' = e₁) ∧
      (∀ q, Placement.IsCrossPoint a.diagram d q →
        a.chart q = planeProj (Q x (M e).1 (M e).2)) ∧
      ∀ q, Placement.IsCrossPoint b.diagram d' q →
        b.chart q = planeProj (Q y (M e).1 (M e).2) := by
    intro e
    by_cases he : M e = (I 0, θ) ∨ M e = (I 1, κ)
    · exact ⟨e₀, e₁, .inr ⟨rfl, rfl⟩, fun q hq => (he₀ q hq).trans (hpt e he).1.symm,
        fun q hq => (he₁ q hq).trans (hpt e he).2.symm⟩
    · have hout : vertProj (Q x (M e).1 (M e).2) ∉ Metric.closedBall c r := by
        rcases hM e with h | h | h
        exacts [absurd (.inl h) he, absurd (.inr h) he, h]
      obtain ⟨d, d', hdd, hlt, hd, hd'⟩ :=
        exists_outer_mark hdisc hT.1 hχ hdbl hout (ha'.isDouble_mark e)
      exact ⟨d, d', .inl ⟨hdd, hlt⟩, hd, hd'⟩
  choose m m' hmm hma hmb using hmarks
  have hnτ : ∀ p, ¬ IsDouble (Q x) (Q x (τ p).1 (τ p).2) := fun p =>
    let ⟨_, _, _, _, _, hj⟩ := ha'.2 p
    (planeProj_mem_image_freeSupport a').1 hj.target_mem
  choose q q' hq hq' hpair using fun p =>
    exists_outer_piece hdisc hT.1 hχ hrun (hτ p) (hnτ p) m m'
  have hp : IsPowerNormal 0 f := isPowerNormal_of_isRootBalanced hN a.uncoloured b.uncoloured rfl hb
  refine IsCarriedBetween.of_drawings hN hQ (M := M) (M' := M) (τ := τ) (τ' := τ)
    (a := a) (b := b) (m := m) (m' := m') (π := q) (π' := q') ⟨hma, hq⟩ ⟨hmb, hq'⟩
    ⟨f, isCarried_of_standing hT hmono hmm
      (fun p => ⟨q p, q' p, .refl _, hpair p, .refl _⟩), hp, fun S hS => ?_⟩ ha' hb'
  -- over the disc of the move the map is that of the move
  obtain ⟨Φ, T, htr, hrest, hreg⟩ :=
    exists_trace_of_move hQ hgen hPx hPy hA hdisc (b := b) hcov S hS
  rw [← FoamKom.homologyMap_eq_of_isHomotopic (FurtherTheory.isHomotopic_of_isTangleMap
    (X := a.toDrawnLink) (Y := b.toDrawnLink) hN hf₀ hT hp htr hχ hrest hreg)]
  exact isMovieMap_of_move hQ hgen hPx hPy hA hdisc hf₀ hχ hcov S hS

end FloerLinks.Sweep

end
