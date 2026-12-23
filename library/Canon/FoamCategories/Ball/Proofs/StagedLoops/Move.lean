/-
A move inside a family of links as a carried step.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.OuterPlaces
import Canon.FoamCategories.Ball.Proofs.StagedLoops.ShrunkDisc
import Canon.Lemmas.Port.Analysis.SmoothTransition

/-!
# Moves of a family

A piece of a family of links with one projection that is not regular, at rest outside a disc in
which its ends differ as the sides of a move, has drawings of its ends with a map of the move that
is the map of its movie.  Double points outside the disc are outside the window of the map, and
free points outside run out of the window over free points outside.  So the piece carries marks and
tracked points outside the disc.

## Main results

* `FloerLinks.Sweep.isMovieMap_of_move`: a map of the move is the map of the movie.
* `FloerLinks.Sweep.outer_runs`: what is outside the disc runs out of the window.
* `FloerLinks.Sweep.exists_drawings_of_move`: the drawings and the map of the move.
* `FloerLinks.Sweep.exists_outer_mark`, `FloerLinks.Sweep.exists_outer_piece`: what is
  placed outside the disc is outside the window.
* `FloerLinks.Sweep.isCarriedBetween_of_move`: **moves carry what is outside**.
-/

noncomputable section

open GlFoam FoamCat FoamCat.DrawingCode Knot Set
open Diagram (PlaneDiagram vertProj)
open FloerLinks.LocalMaps FloerLinks.TraceMatching
open FloerLinks.Picture (toPlane)
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n na : ℕ}
  {Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {x y t₀ : ℝ}
  {P : Fin 2 → PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {I : Fin na → Fin n}
  {lo hi : Fin na → ℝ}

/-- Points with one projection have one shadow. -/
theorem vertProj_eq_iff {p q : EuclideanSpace ℝ (Fin 3)} :
    vertProj p = vertProj q ↔ planeProj p = planeProj q := by
  rw [← PlanarStep.planeHomeo_vertProj, ← PlanarStep.planeHomeo_vertProj,
    EmbeddingLike.apply_eq_iff_eq]

/-- A parameter that is simple in a projection gives a point that is not double. -/
theorem not_isDouble_of_isSimpleAt {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hP : (P 0).IsProjectionOf L) {i : Fin n} {u : ℝ}
    (h : MoveStep.IsSimpleAt (fun e => ⇑(P e)) i u) : ¬ IsDouble L (L i u) := by
  rintro ⟨-, z, hz, hne, hzu⟩
  obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hz
  obtain ⟨rfl, m, hm⟩ := h 0 j v ((hP.1 j v).trans ((vertProj_eq_iff.2 hzu).trans (hP.1 i u).symm))
  refine hne ?_
  rw [show v = u + m * (2 * Real.pi) by linarith]
  exact (L.periodic j).int_mul m u

/-- Outside the disc the double points of the two links are the same. -/
theorem isDouble_of_agree {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hLL : ∀ i θ, (vertProj (L' i θ) ∉ Metric.closedBall c r ∨
      vertProj (L i θ) ∉ Metric.closedBall c r) → L' i θ = L i θ) {i : Fin n} {θ : ℝ}
    (hout : vertProj (L i θ) ∉ Metric.closedBall c r) (h : IsDouble L (L i θ)) :
    IsDouble L' (L' i θ) := by
  obtain ⟨-, z, hz, hne, hzu⟩ := h
  obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hz
  refine ⟨mem_iUnion.2 ⟨i, θ, rfl⟩, L' j v, mem_iUnion.2 ⟨j, v, rfl⟩, ?_⟩
  rw [hLL i θ (.inr hout), hLL j v (.inr (vertProj_eq_iff.2 hzu ▸ hout))]
  exact ⟨hne, hzu⟩

/-- A mark is placed at a double point. -/
theorem IsPlacedAt.isDouble_mark {α π : Type*} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {a : SameLink.Drawing L} {m : α → Fin a.diagram.numCrossings} {q : π → a.diagram.Piece}
    {M : α → Fin n × ℝ} {τ : π → Fin n × ℝ} (h : IsPlacedAt a m q M τ) (e : α) :
    IsDouble L (L (M e).1 (M e).2) := by
  obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint (m e)
  obtain ⟨u, hu, v, hv, huv, eu, ev⟩ := Placement.isDouble_crossPoint a.draws hp
  rw [h.1 e p hp] at eu ev
  refine ⟨mem_iUnion.2 ⟨_, _, rfl⟩, ?_⟩
  by_cases hue : u = L (M e).1 (M e).2
  · exact ⟨v, hv, hue ▸ huv.symm, ev⟩
  · exact ⟨u, hu, hue, eu⟩

variable (hQ : Link.IsLinkFamily Q)
  (hgen : ∀ u ∈ uIcc x y, u ≠ t₀ → ∃ D : PlaneDiagram n, D.IsProjectionOf (Q u))
  (hPx : (P 0).IsProjectionOf (Q x)) (hPy : (P 1).IsProjectionOf (Q y))
  (hA : MoveStep.IsMoveArcs P c r I lo hi)
  (hdisc : ∀ u ∈ uIcc x y, ∀ i θ, (vertProj (Q u i θ) ∉ Metric.closedBall c r ∨
    vertProj (Q x i θ) ∉ Metric.closedBall c r) → Q u i θ = Q x i θ)

include hgen hPx hPy hA hdisc in
/-- A track of the family, between drawings of the ends with a window that covers the disc, is
traced by links that rest outside the window and have projections at all times but one. -/
theorem exists_trace_of_move {a : SameLink.Drawing (Q x)} {b : SameLink.Drawing (Q y)}
    {U : Set (ℝ × ℝ)} (hcov : roundDisc (toPlane c) r ⊆ a.chart '' U)
    (S : LinkCobordism (Q x) (Q y))
    (hS : S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y))) :
    ∃ (Φ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (T : ℝ),
      IsTracedBy a.toDrawnLink b.toDrawnLink S Φ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z, planeProj z ∉ a.chart '' U →
        ((z, t) ∈ S.carrier ↔ z ∈ (Q x).carrier)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, t ≠ T → ∃ D : PlaneDiagram n, D.IsProjectionOf (Φ t) := by
  classical
  set F := Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y) with hF
  set τ : ℝ → ℝ := fun t => x + Link.Isotopy.profile t • (y - x) with hτ
  have hmem : ∀ t, τ t ∈ uIcc x y := fun t =>
    (convex_uIcc x y).add_smul_sub_mem left_mem_uIcc right_mem_uIcc
      (Link.Isotopy.profile_mem_Icc t)
  have hends : ∀ u, u = x ∨ u = y → ∃ D : PlaneDiagram n, D.IsProjectionOf (Q u) := by
    rintro u (rfl | rfl)
    exacts [⟨P 0, hPx⟩, ⟨P 1, hPy⟩]
  -- one time at most is not regular
  obtain ⟨T, hT⟩ : ∃ T, ∀ t, τ t = t₀ → (t₀ = x ∨ t₀ = y) ∨ t = T := by
    by_cases hex : ∃ T, τ T = t₀
    swap
    · exact ⟨0, fun t ht => absurd ⟨t, ht⟩ hex⟩
    obtain ⟨T, hT⟩ := hex
    refine ⟨T, fun t ht => or_iff_not_imp_left.2 fun hne => ?_⟩
    obtain ⟨hnx, hny⟩ := not_or.1 hne
    have hyx : y - x ≠ 0 := fun h => hnx (by simp [← hT, τ, h])
    have hin : ∀ t, τ t = t₀ → 3 * t - 1 ∈ Icc (0 : ℝ) 1 := fun t ht => by
      constructor <;> by_contra hlt
      · exact hnx (by
          rw [← ht]
          simp [τ, Link.Isotopy.profile_of_le (by linarith : t ≤ 1 / 3)])
      · exact hny (by
          rw [← ht]
          simp [τ, Link.Isotopy.profile_of_ge (by linarith : 2 / 3 ≤ t)])
    have e := Port.smoothTransition_strictMonoOn.injOn (hin t ht) (hin T hT)
      (smul_left_injective ℝ hyx (add_left_cancel (ht.trans hT.symm)))
    linarith
  refine ⟨F.toFun, T, ⟨fun i => F.contDiff_apply i, fun t _ z => hS.2 t z⟩, fun t _ z hz => ?_,
    fun t _ hne => ?_⟩
  · have hout : vertProj z ∉ Metric.closedBall c r := fun hmem' => hz <| hcov <| by
      rw [← PlanarStep.planeHomeo_vertProj]
      exact (MoveStep.toPlane_mem_roundDisc hA.pair.pos).1.2 hmem'
    rw [hS.2 t z]
    show z ∈ (Q (τ t)).carrier ↔ z ∈ (Q x).carrier
    simp only [Link.carrier, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, θ, rfl⟩
      exact ⟨i, θ, (hdisc _ (hmem t) i θ (.inl hout)).symm⟩
    · rintro ⟨i, θ, rfl⟩
      exact ⟨i, θ, hdisc _ (hmem t) i θ (.inr hout)⟩
  · show ∃ D : PlaneDiagram n, D.IsProjectionOf (Q (τ t))
    by_cases ht : τ t = t₀
    · exact hends _ (ht ▸ (hT t ht).resolve_right hne)
    · exact hgen _ (hmem t) ht

include hgen hPx hPy hA hdisc in
/-- **A map of the move is the map of the movie**, for drawings of the ends with charts agreeing
outside a window that covers the disc. -/
theorem isMovieMap_of_move {a : SameLink.Drawing (Q x)} {b : SameLink.Drawing (Q y)}
    {U : Set (ℝ × ℝ)} {f : GradedChainMap N a.diagram b.diagram 0} (hf : IsReidemeisterMap U f)
    (hχ : EqOn a.chart b.chart (interior U)ᶜ) (hcov : roundDisc (toPlane c) r ⊆ a.chart '' U)
    (S : LinkCobordism (Q x) (Q y))
    (hS : S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y))) :
    IsMovieMap N k a.toDrawnLink b.toDrawnLink S (f.homologyMap k) := by
  obtain ⟨Φ, T, htr, hrest, hreg⟩ :=
    exists_trace_of_move hQ hgen hPx hPy hA hdisc (b := b) hcov S hS
  exact .event (X := a.toDrawnLink) (Y := b.toDrawnLink) (E := S)
    (.inr (.inl ⟨U, f, Φ, T, hf, rfl, htr, hχ, hrest, hreg⟩))
    (LinkCobordism.SameFrames.refl S).isotopicB

include hPx in
/-- **What is outside the disc runs out of the window**: a double point there is outside it, a
free point runs out of it over free points outside. -/
theorem outer_runs {χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {U : Set (ℝ × ℝ)}
    (hexit : ∀ i s, P 0 i s ∉ Metric.closedBall c r → toPlane (P 0 i s) ∈ χ '' U →
      ∃ v, toPlane (P 0 i v) ∉ χ '' U ∧ ∀ u ∈ uIcc s v,
        P 0 i u ∉ Metric.closedBall c r ∧ MoveStep.IsSimpleAt (fun e => ⇑(P e)) i u) :
    (∀ i s, vertProj (Q x i s) ∉ Metric.closedBall c r → IsDouble (Q x) (Q x i s) →
        planeProj (Q x i s) ∉ χ '' U) ∧
      ∀ i s, vertProj (Q x i s) ∉ Metric.closedBall c r → ¬ IsDouble (Q x) (Q x i s) →
        ∃ v, planeProj (Q x i v) ∉ χ '' U ∧ ∀ u ∈ uIcc s v,
          vertProj (Q x i u) ∉ Metric.closedBall c r ∧ ¬ IsDouble (Q x) (Q x i u) := by
  have hproj : ∀ i s, toPlane (P 0 i s) = planeProj (Q x i s) := fun i s => by
    rw [hPx.1, ← PlanarStep.planeHomeo_vertProj]
    rfl
  refine ⟨fun i s hout hdbl hin => ?_, fun i s hout hnd => ?_⟩
  · rw [← hproj] at hin
    obtain ⟨v, -, hrun⟩ := hexit i s (hPx.1 i s ▸ hout) hin
    exact not_isDouble_of_isSimpleAt hPx (hrun s left_mem_uIcc).2 hdbl
  · by_cases hin : planeProj (Q x i s) ∈ χ '' U
    swap
    · refine ⟨s, hin, fun u hu => ?_⟩
      obtain rfl : u = s := by simpa using hu
      exact ⟨hout, hnd⟩
    obtain ⟨v, hv, hrun⟩ := hexit i s (hPx.1 i s ▸ hout) ((hproj i s).symm ▸ hin)
    exact ⟨v, hproj i v ▸ hv, fun u hu => ⟨hPx.1 i u ▸ (hrun u hu).1,
      not_isDouble_of_isSimpleAt hPx (hrun u hu).2⟩⟩

include hgen hPx hPy hA hdisc in
/-- **The drawings and the map of a move of a family.**  A double point outside the disc is
outside the window, and a free point outside runs out of it over free points outside. -/
theorem exists_drawings_of_move (hN : 2 ≤ N) (hmaps : MovePlacement.HasMoveMaps N) :
    ∃ (a : SameLink.Drawing (Q x)) (b : SameLink.Drawing (Q y)) (U : Set (ℝ × ℝ))
      (f : GradedChainMap N a.diagram b.diagram 0),
      IsReidemeisterMap U f ∧ EqOn a.chart b.chart (interior U)ᶜ ∧
      roundDisc (toPlane c) r ⊆ a.chart '' U ∧
      (∀ i s, vertProj (Q x i s) ∉ Metric.closedBall c r → IsDouble (Q x) (Q x i s) →
        planeProj (Q x i s) ∉ a.chart '' U) ∧
      (∀ i s, vertProj (Q x i s) ∉ Metric.closedBall c r → ¬ IsDouble (Q x) (Q x i s) →
        ∃ v, planeProj (Q x i v) ∉ a.chart '' U ∧ ∀ u ∈ uIcc s v,
          vertProj (Q x i u) ∉ Metric.closedBall c r ∧ ¬ IsDouble (Q x) (Q x i u)) ∧
      IsPowerNormal 0 f ∧
      ∀ S : LinkCobordism (Q x) (Q y),
        S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y)) →
          IsMovieMap N k a.toDrawnLink b.toDrawnLink S (f.homologyMap k) := by
  obtain ⟨E, E', U, χ, χ', ⟨hu, hu'⟩, ⟨hap, hap'⟩, hd, hd', hχ, hcov, hexit, f, hf⟩ :=
    exists_draws_move_exit hmaps (L := ![Q x, Q y]) (Fin.forall_fin_two.2 ⟨hPx, hPy⟩) hA
  obtain ⟨hdbl, hrun⟩ := outer_runs hPx hexit
  exact ⟨⟨E, χ, hu, hap, hd⟩, ⟨E', χ', hu', hap', hd'⟩, U, f, hf, hχ, hcov, hdbl, hrun,
    isPowerNormal_of_isReidemeisterMap hN hf,
    isMovieMap_of_move hQ hgen hPx hPy hA hdisc hf hχ hcov⟩

variable {a : SameLink.Drawing (Q x)} {b : SameLink.Drawing (Q y)} {U : Set (ℝ × ℝ)} {j : ℕ}
  (hAgree : AgreeOutside a.diagram b.diagram U j) (hχ : EqOn a.chart b.chart (interior U)ᶜ)

include hAgree hχ hdisc in
/-- **A mark outside the disc** is one crossing outside the window. -/
theorem exists_outer_mark
    (hdbl : ∀ i s, vertProj (Q x i s) ∉ Metric.closedBall c r → IsDouble (Q x) (Q x i s) →
      planeProj (Q x i s) ∉ a.chart '' U) {i : Fin n} {s : ℝ}
    (hout : vertProj (Q x i s) ∉ Metric.closedBall c r) (hd : IsDouble (Q x) (Q x i s)) :
    ∃ (e : Fin a.diagram.numCrossings) (e' : Fin b.diagram.numCrossings),
      (e : ℕ) = e' ∧ (e : ℕ) < j ∧
      (∀ q, Placement.IsCrossPoint a.diagram e q → a.chart q = planeProj (Q x i s)) ∧
      ∀ q, Placement.IsCrossPoint b.diagram e' q → b.chart q = planeProj (Q y i s) := by
  obtain ⟨-, z, hz, hne, hzs⟩ := id hd
  obtain ⟨e, hp⟩ := Placement.exists_crossPoint_of_double a.draws hd.1 hz hne.symm hzs.symm
  obtain ⟨hlt, e', hee, hp', hcharts⟩ := exists_outer_crossing hAgree hχ hp
    fun h => hdbl i s hout hd ⟨_, h, a.chart.apply_symm_apply _⟩
  refine ⟨e, e', hee.symm, hlt, fun q hq => ?_, fun q hq => ?_⟩
  · rw [Placement.crossPoint_unique hq hp, Homeomorph.apply_symm_apply]
  · rw [Placement.crossPoint_unique hq hp', hcharts, Homeomorph.apply_symm_apply,
      hdisc y right_mem_uIcc i s (.inr hout)]

include hAgree hχ hdisc in
/-- **A tracked point outside the disc** is at a pair of pieces outside the window. -/
theorem exists_outer_piece {α α' : Type*}
    (hrun : ∀ i s, vertProj (Q x i s) ∉ Metric.closedBall c r → ¬ IsDouble (Q x) (Q x i s) →
      ∃ v, planeProj (Q x i v) ∉ a.chart '' U ∧ ∀ u ∈ uIcc s v,
        vertProj (Q x i u) ∉ Metric.closedBall c r ∧ ¬ IsDouble (Q x) (Q x i u)) {i : Fin n}
    {s : ℝ} (hout : vertProj (Q x i s) ∉ Metric.closedBall c r)
    (hnd : ¬ IsDouble (Q x) (Q x i s)) (m : α → Fin a.diagram.numCrossings)
    (m' : α' → Fin b.diagram.numCrossings) :
    ∃ q q', IsPiecePlace a m q (planeProj (Q x i s)) ∧
      IsPiecePlace b m' q' (planeProj (Q y i s)) ∧ IsOuterPair a.diagram b.diagram U q q' := by
  obtain ⟨v, hv, huv⟩ := hrun i s hout hnd
  refine exists_outer_place hAgree hχ hv (fun u hu => ?_) m m'
  obtain ⟨ho, hn⟩ := huv u hu
  have he : ∀ i θ, (vertProj (Q y i θ) ∉ Metric.closedBall c r ∨
      vertProj (Q x i θ) ∉ Metric.closedBall c r) → Q y i θ = Q x i θ := hdisc y right_mem_uIcc
  exact ⟨hn, fun h => hn (isDouble_of_agree (fun i θ h => (he i θ h.symm).symm)
    (by rwa [he i u (.inr ho)]) h), by rw [he i u (.inr ho)]⟩

include hgen hPx hPy hA hdisc in
/-- **Moves carry what is outside.**  The marks and the tracked points project outside the disc
and have the same parameters at both ends. -/
theorem isCarriedBetween_of_move (hN : 2 ≤ N) (hmaps : MovePlacement.HasMoveMaps N)
    {α π : Type*} {M : α → Fin n × ℝ} {τ : π → Fin n × ℝ}
    (hM : ∀ e, vertProj (Q x (M e).1 (M e).2) ∉ Metric.closedBall c r)
    (hτ : ∀ p, vertProj (Q x (τ p).1 (τ p).2) ∉ Metric.closedBall c r) :
    IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y))
      M M τ τ := by
  intro a' b' m₁ m₂ π₁ π₂ ha' hb'
  obtain ⟨a, b, U, f, hf, hχ, -, hdbl, hrun, hp, hS⟩ :=
    exists_drawings_of_move (k := k) hQ hgen hPx hPy hA hdisc hN hmaps
  obtain ⟨j, hT⟩ := TangleMaps.IsTangleMap.exists_of_isReidemeisterMap hf
  have hdM : ∀ e, IsDouble (Q x) (Q x (M e).1 (M e).2) := ha'.isDouble_mark
  have hnτ : ∀ p, ¬ IsDouble (Q x) (Q x (τ p).1 (τ p).2) := fun p =>
    let ⟨_, _, _, _, _, hj⟩ := ha'.2 p
    (planeProj_mem_image_freeSupport a').1 hj.target_mem
  choose m m' hmm hlt hma hmb using fun e => exists_outer_mark hdisc hT.1 hχ hdbl (hM e) (hdM e)
  choose q q' hq hq' hpair using fun p =>
    exists_outer_piece hdisc hT.1 hχ hrun (hτ p) (hnτ p) m m'
  exact IsCarriedBetween.of_drawings hN hQ (M := M) (M' := M) (τ := τ) (τ' := τ)
    (a := a) (b := b) (m := m) (m' := m') (π := q) (π' := q') ⟨hma, hq⟩ ⟨hmb, hq'⟩
    ⟨f, isCarried_of_isTangleMap hT (fun e => ⟨hmm e, .inl (hlt e)⟩)
      (fun p => ⟨q p, q' p, .refl _, hpair p, .refl _⟩), hp, hS⟩ ha' hb'

end FloerLinks.Sweep

end
