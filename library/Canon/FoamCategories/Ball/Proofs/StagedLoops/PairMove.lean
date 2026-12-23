/-
Pairs of crossings made and removed by moves of a family.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Chain
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Move
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Pair

/-!
# Pair blocks of two moves

A segment of a family that is one move in a disc has drawings of its ends whose crossings inside
the window are those over the disc.  So a move that makes two crossings, a stretch that carries
them with the marks, and a move that removes the first of them together with a marked crossing
are a pair block between the places, the second crossing taking the mark.

## Main definitions

* `FloerLinks.Sweep.IsMoveSegment`: segments of a family that are one move.

## Main results

* `FloerLinks.Sweep.isCarriedBetween_pairMoves`: **two such moves around a carried stretch.**
-/

noncomputable section

open GlFoam FoamCat FoamCat.DrawingCode Knot Set
open Diagram (PlaneDiagram vertProj)
open FloerLinks.LocalMaps
open FloerLinks.Picture (toPlane)
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Q : V → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The segment from `x` to `y` is one move in the disc. -/
structure IsMoveSegment (Q : V → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (x y : V)
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop where
  /-- All its positions but one at most are regular. -/
  generic : ∃ t₀, ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₀ →
    ∃ D : PlaneDiagram n, D.IsProjectionOf (Q (x + t • (y - x)))
  /-- Its ends differ by a move in the disc. -/
  arcs : ∃ (P : Fin 2 → PlaneDiagram n) (a : ℕ) (I : Fin a → Fin n) (lo hi : Fin a → ℝ),
    (P 0).IsProjectionOf (Q x) ∧ (P 1).IsProjectionOf (Q y) ∧ MoveStep.IsMoveArcs P c r I lo hi
  /-- It rests outside the disc. -/
  rests : ∀ v ∈ segment ℝ x y, ∀ l θ, (vertProj (Q v l θ) ∉ Metric.closedBall c r ∨
    vertProj (Q x l θ) ∉ Metric.closedBall c r) → Q v l θ = Q x l θ

/-- The shadow of a point read in the plane of pairs. -/
theorem toPlane_vertProj (z : EuclideanSpace ℝ (Fin 3)) : toPlane (vertProj z) = planeProj z := by
  rw [← PlanarStep.planeHomeo_vertProj]
  rfl

/-- A crossing over the open disc that the window covers is numbered inside. -/
theorem le_of_mem_ball {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {d : SameLink.Drawing L}
    {U : Set (ℝ × ℝ)} {j : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hfit : FitsDisc d.diagram U j) (hcov : roundDisc (toPlane c) r ⊆ d.chart '' U)
    {e : Fin d.diagram.numCrossings} {p : ℝ × ℝ} (hp : Placement.IsCrossPoint d.diagram e p)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : vertProj z ∈ Metric.ball c r)
    (hpz : d.chart p = planeProj z) : j ≤ (e : ℕ) := by
  by_contra hlt
  have hint : planeProj z ∈ interior (roundDisc (toPlane c) r) := by
    rw [← toPlane_vertProj]
    exact (MoveStep.toPlane_mem_roundDisc (lt_of_le_of_lt dist_nonneg hz)).2.2 hz
  have hpU : p ∈ interior U := by
    have h := interior_mono hcov (hpz ▸ hint)
    rwa [← d.chart.image_interior, d.chart.injective.mem_set_image] at h
  refine (hfit.2.2.1 e (not_le.1 hlt)).subset ⟨?_, hpU⟩
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_insert _ _))
    (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert _ _))) hp.1

/-- A crossing numbered inside lies over a double point over the disc. -/
theorem exists_double_of_le {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {d : SameLink.Drawing L} {U : Set (ℝ × ℝ)} {j : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hU : Convex ℝ U) (hfit : FitsDisc d.diagram U j)
    (hdbl : ∀ i s, vertProj (L i s) ∉ Metric.closedBall c r → IsDouble L (L i s) →
      planeProj (L i s) ∉ d.chart '' U)
    {e : Fin d.diagram.numCrossings} (he : j ≤ (e : ℕ)) {p : ℝ × ℝ}
    (hp : Placement.IsCrossPoint d.diagram e p) :
    ∃ i s, IsDouble L (L i s) ∧ vertProj (L i s) ∈ Metric.closedBall c r ∧
      planeProj (L i s) = d.chart p := by
  obtain ⟨u, hu, v, hv, huv, eu, ev⟩ := Placement.isDouble_crossPoint d.draws hp
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hu
  have hd : IsDouble L (L i s) := ⟨hu, v, hv, huv.symm, ev.trans eu.symm⟩
  refine ⟨i, s, hd, ?_, eu⟩
  by_contra hout
  exact hdbl i s hout hd (eu ▸ mem_image_of_mem _ (hU.segment_subset (hfit.2.2.2 e he).1.1
    (hfit.2.2.2 e he).1.2 hp.1))

/-- A double point is the place of a crossing. -/
theorem exists_crossing_of_isDouble {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (d : SameLink.Drawing L) {i : Fin n} {s : ℝ} (hd : IsDouble L (L i s)) :
    ∃ g, ∀ v, Placement.IsCrossPoint d.diagram g v → d.chart v = planeProj (L i s) := by
  obtain ⟨hx, v, hv, hne, hxy⟩ := hd
  obtain ⟨g, hg⟩ := Placement.exists_crossPoint_of_double d.draws hx hv hne.symm hxy.symm
  exact ⟨g, fun v hv => by rw [Placement.crossPoint_unique hv hg, Homeomorph.apply_symm_apply]⟩

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {d : SameLink.Drawing L}

/-- Crossings over different points are different. -/
theorem crossing_ne_of_places {g g' : Fin d.diagram.numCrossings} {o o' : ℝ × ℝ}
    (hg : ∀ v, Placement.IsCrossPoint d.diagram g v → d.chart v = o)
    (hg' : ∀ v, Placement.IsCrossPoint d.diagram g' v → d.chart v = o') (ho : o ≠ o') : g ≠ g' := by
  rintro rfl
  obtain ⟨v, hv, -⟩ := Placement.exists_crossPoint g
  exact ho ((hg v hv).symm.trans (hg' v hv))

variable {U : Set (ℝ × ℝ)} {j : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  (hU : Convex ℝ U) (hfit : FitsDisc d.diagram U j)
  (hdbl : ∀ i s, vertProj (L i s) ∉ Metric.closedBall c r → IsDouble L (L i s) →
    planeProj (L i s) ∉ d.chart '' U)

include hU hfit hdbl

/-- Where no double point is over the disc, no crossing is numbered inside. -/
theorem numCrossings_eq_of_none
    (hno : ∀ l θ, IsDouble L (L l θ) → vertProj (L l θ) ∉ Metric.closedBall c r) :
    d.diagram.numCrossings = j := by
  refine le_antisymm (not_lt.1 fun hlt => ?_) hfit.1
  obtain ⟨o, ho, -⟩ := Placement.exists_crossPoint (D := d.diagram) ⟨j, hlt⟩
  obtain ⟨l, θ, hd, hmem, -⟩ := exists_double_of_le hU hfit hdbl (e := ⟨j, hlt⟩) le_rfl ho
  exact hno l θ hd hmem

/-- Where the double points over the disc are two, the crossings numbered inside are those over
them. -/
theorem le_iff_of_two (hcov : roundDisc (toPlane c) r ⊆ d.chart '' U) {u v : Fin n × ℝ}
    (hu : vertProj (L u.1 u.2) ∈ Metric.ball c r) (hv : vertProj (L v.1 v.2) ∈ Metric.ball c r)
    (hin : ∀ l θ, IsDouble L (L l θ) → vertProj (L l θ) ∈ Metric.closedBall c r →
      planeProj (L l θ) = planeProj (L u.1 u.2) ∨ planeProj (L l θ) = planeProj (L v.1 v.2))
    {g g' : Fin d.diagram.numCrossings}
    (hg : ∀ o, Placement.IsCrossPoint d.diagram g o → d.chart o = planeProj (L u.1 u.2))
    (hg' : ∀ o, Placement.IsCrossPoint d.diagram g' o → d.chart o = planeProj (L v.1 v.2))
    (i : Fin d.diagram.numCrossings) : j ≤ (i : ℕ) ↔ i = g ∨ i = g' := by
  obtain ⟨o, ho, -⟩ := Placement.exists_crossPoint i
  obtain ⟨og, hog, -⟩ := Placement.exists_crossPoint g
  obtain ⟨og', hog', -⟩ := Placement.exists_crossPoint g'
  refine ⟨fun hi => ?_, ?_⟩
  · obtain ⟨l, θ, hd, hmem, hlo⟩ := exists_double_of_le hU hfit hdbl hi ho
    rcases hin l θ hd hmem with e | e <;> rw [hlo] at e
    · exact .inl (Placement.crossPoint_injective ho
        (d.chart.injective (e.trans (hg og hog).symm) ▸ hog))
    · exact .inr (Placement.crossPoint_injective ho
        (d.chart.injective (e.trans (hg' og' hog').symm) ▸ hog'))
  · rintro (rfl | rfl)
    exacts [le_of_mem_ball hfit hcov hog hu (hg og hog),
      le_of_mem_ball hfit hcov hog' hv (hg' og' hog')]

omit hU hfit hdbl

variable {x y : V}

set_option maxHeartbeats 400000 in
-- the drawings of a move have large types, which every step of the proof traverses
/-- **The window of a move segment**: drawings of the ends, in both of which double points outside
the disc are outside the window and the window covers the disc, and shared crossings and pieces
outside. -/
theorem IsMoveSegment.exists_window (hN : 2 ≤ N) (hmaps : MovePlacement.HasMoveMaps N)
    (hQ : Link.IsLinkFamily Q) (h : IsMoveSegment Q x y c r) (α α' : Type*) :
    ∃ (a : SameLink.Drawing (Q x)) (b : SameLink.Drawing (Q y)) (U : Set (ℝ × ℝ)) (j : ℕ)
      (f : GradedChainMap N a.diagram b.diagram 0),
      TangleMaps.IsTangleMap U j f ∧ IsPowerNormal 0 f ∧
      (∀ S : LinkCobordism (Q x) (Q y),
        S.IsTrackOf (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y)) →
          IsMovieMap N k a.toDrawnLink b.toDrawnLink S (f.homologyMap k)) ∧
      (roundDisc (toPlane c) r ⊆ a.chart '' U ∧ roundDisc (toPlane c) r ⊆ b.chart '' U) ∧
      (∀ i s, vertProj (Q x i s) ∉ Metric.closedBall c r → IsDouble (Q x) (Q x i s) →
        planeProj (Q x i s) ∉ a.chart '' U) ∧
      (∀ i s, vertProj (Q y i s) ∉ Metric.closedBall c r → IsDouble (Q y) (Q y i s) →
        planeProj (Q y i s) ∉ b.chart '' U) ∧
      (∀ i s, vertProj (Q x i s) ∉ Metric.closedBall c r → IsDouble (Q x) (Q x i s) →
        ∃ (e : Fin a.diagram.numCrossings) (e' : Fin b.diagram.numCrossings),
          (e : ℕ) = e' ∧ (e : ℕ) < j ∧
          (∀ q, Placement.IsCrossPoint a.diagram e q → a.chart q = planeProj (Q x i s)) ∧
          ∀ q, Placement.IsCrossPoint b.diagram e' q → b.chart q = planeProj (Q y i s)) ∧
      ∀ i s, vertProj (Q x i s) ∉ Metric.closedBall c r → ¬ IsDouble (Q x) (Q x i s) →
        ∀ (m : α → Fin a.diagram.numCrossings) (m' : α' → Fin b.diagram.numCrossings),
          ∃ q q', IsPiecePlace a m q (planeProj (Q x i s)) ∧
            IsPiecePlace b m' q' (planeProj (Q y i s)) ∧
              IsOuterPair a.diagram b.diagram U q q' := by
  obtain ⟨⟨t₀, hgen⟩, ⟨P, a', I, lo, hi, hPx, hPy, hA⟩, hrest⟩ := h
  let Q₁ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n := fun t => Q (x + t • (y - x))
  have hQ₁ : Link.IsLinkFamily Q₁ :=
    Link.IsLinkFamily.comp hQ (contDiff_const.add (contDiff_id.smul contDiff_const))
  have h₀ : Q₁ 0 = Q x := by simp [Q₁]
  have h₁ : Q₁ 1 = Q y := by simp [Q₁]
  have hF : (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y)).toFun =
      (Link.Isotopy.alongTo hQ₁ (rfl : Q₁ 0 = Q₁ 0) (rfl : Q₁ 1 = Q₁ 1)).toFun := by
    funext t
    simp [Link.Isotopy.alongTo_apply, Q₁]
  generalize Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y) = F at hF ⊢
  have hr : ∀ u ∈ uIcc (0 : ℝ) 1, ∀ i θ, (vertProj (Q₁ u i θ) ∉ Metric.closedBall c r ∨
      vertProj (Q x i θ) ∉ Metric.closedBall c r) → Q₁ u i θ = Q x i θ := fun u hu =>
    hrest _ (by rw [segment_eq_image']; exact ⟨u, uIcc_of_le (zero_le_one' ℝ) ▸ hu, rfl⟩)
  clear hrest
  generalize Q x = L, Q y = L' at h₀ h₁ F hF hPx hPy hr ⊢
  subst h₀ h₁
  obtain rfl := Link.Isotopy.eq_of_toFun_eq hF
  obtain ⟨a, b, U, f, hf, hχ, hcov, hdbl, hrun, hp, hS⟩ :=
    exists_drawings_of_move (k := k) (Q := Q₁) (x := 0) (y := 1) hQ₁
      (fun u hu hne => hgen u (uIcc_of_le (zero_le_one' ℝ) ▸ hu) hne) hPx hPy hA hr hN hmaps
  obtain ⟨j, hT⟩ := TangleMaps.IsTangleMap.exists_of_isReidemeisterMap hf
  -- the charts have one image of the window
  have himage : a.chart '' U = b.chart '' U := by
    rw [← compl_inj_iff, ← image_compl_eq a.chart.bijective, ← image_compl_eq b.chart.bijective]
    exact EqOn.image_eq (hχ.mono (compl_subset_compl.2 interior_subset))
  refine ⟨a, b, U, j, f, hT, hp, hS, ⟨hcov, himage ▸ hcov⟩, hdbl, fun i s hout hd => ?_,
    fun i s hout hd => exists_outer_mark hr hT.1 hχ hdbl hout hd,
    fun i s hout hnd m m' => exists_outer_piece hr hT.1 hχ hrun hout hnd m m'⟩
  have he : ∀ i θ, (vertProj (Q₁ 0 i θ) ∉ Metric.closedBall c r ∨
      vertProj (Q₁ 1 i θ) ∉ Metric.closedBall c r) → Q₁ 0 i θ = Q₁ 1 i θ := fun i θ h =>
    (hr 1 right_mem_uIcc i θ h.symm).symm
  rw [← he i s (.inr hout), ← himage]
  exact hdbl i s ((he i s (.inr hout)).symm ▸ hout) (isDouble_of_agree he hout hd)

/-- **Pair blocks of two moves.**  The first move makes the double points `p` and `q` over its disc,
where none was, the stretch between carries them and the marks, and the second move removes `p'`
and the mark `x₀`, leaving none over its disc, so that `q'` takes the mark. -/
theorem isCarriedBetween_pairMoves (hN : 2 ≤ N) (hmaps : MovePlacement.HasMoveMaps N)
    (hQ : Link.IsLinkFamily Q) {x y z w : V} {c c' : EuclideanSpace ℝ (Fin 2)} {r r' : ℝ}
    (hxy : IsMoveSegment Q x y c r) (hzw : IsMoveSegment Q z w c' r')
    {α P : Type*} [DecidableEq α] {A A' : α → Fin n × ℝ} {p q p' q' : Fin n × ℝ} {x₀ : α}
    {C : P → Fin n × ℝ}
    (hA : ∀ e, IsDouble (Q x) (Q x (A e).1 (A e).2) ∧
      vertProj (Q x (A e).1 (A e).2) ∉ Metric.closedBall c r)
    (hnone : ∀ l θ, IsDouble (Q x) (Q x l θ) → vertProj (Q x l θ) ∉ Metric.closedBall c r)
    (hpq : ∀ u, u = p ∨ u = q → IsDouble (Q y) (Q y (u : Fin n × ℝ).1 u.2) ∧
      vertProj (Q y u.1 u.2) ∈ Metric.ball c r)
    (hne : planeProj (Q y p.1 p.2) ≠ planeProj (Q y q.1 q.2))
    (hinside : ∀ l θ, IsDouble (Q y) (Q y l θ) → vertProj (Q y l θ) ∈ Metric.closedBall c r →
      planeProj (Q y l θ) = planeProj (Q y p.1 p.2) ∨
        planeProj (Q y l θ) = planeProj (Q y q.1 q.2))
    (hA' : ∀ e, e ≠ x₀ → IsDouble (Q z) (Q z (A' e).1 (A' e).2) ∧
      vertProj (Q z (A' e).1 (A' e).2) ∉ Metric.closedBall c' r')
    (hq' : IsDouble (Q z) (Q z q'.1 q'.2) ∧ vertProj (Q z q'.1 q'.2) ∉ Metric.closedBall c' r')
    (hpq' : ∀ u, u = A' x₀ ∨ u = p' → IsDouble (Q z) (Q z (u : Fin n × ℝ).1 u.2) ∧
      vertProj (Q z u.1 u.2) ∈ Metric.ball c' r')
    (hne' : planeProj (Q z (A' x₀).1 (A' x₀).2) ≠ planeProj (Q z p'.1 p'.2))
    (hinside' : ∀ l θ, IsDouble (Q z) (Q z l θ) → vertProj (Q z l θ) ∈ Metric.closedBall c' r' →
      planeProj (Q z l θ) = planeProj (Q z (A' x₀).1 (A' x₀).2) ∨
        planeProj (Q z l θ) = planeProj (Q z p'.1 p'.2))
    (hnone' : ∀ l θ, IsDouble (Q w) (Q w l θ) → vertProj (Q w l θ) ∉ Metric.closedBall c' r')
    (hC : ∀ i, ¬ IsDouble (Q x) (Q x (C i).1 (C i).2) ∧
      vertProj (Q x (C i).1 (C i).2) ∉ Metric.closedBall c r ∧
      ¬ IsDouble (Q z) (Q z (C i).1 (C i).2) ∧
      vertProj (Q z (C i).1 (C i).2) ∉ Metric.closedBall c' r')
    (hmid : IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q y = Q y) (rfl : Q z = Q z))
      (Sum.elim A ![p, q]) (Sum.elim A' ![p', q']) C C) :
    IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q w = Q w))
      A (Function.update A' x₀ q') C C := by
  obtain ⟨a, b, U, j, f, hf, hfp, hfS, ⟨-, hcov⟩, hdbla, hdblb, hmark, hpiece⟩ :=
    hxy.exists_window (k := k) hN hmaps hQ α (α ⊕ Fin 2)
  obtain ⟨e, e', U', j', h, hh, hhp, hhS, ⟨hcov', -⟩, hdble, hdble', hmark', hpiece'⟩ :=
    hzw.exists_window (k := k) hN hmaps hQ (α ⊕ Fin 2) α
  obtain ⟨hconv, -, -, -, -, hfa, hfb, -⟩ := id hf.1
  obtain ⟨hconv', -, -, -, -, hfe, hfe', -⟩ := id hh.1
  choose m mb hmm _ hma hmb using fun i => hmark _ _ (hA i).2 (hA i).1
  obtain ⟨cp, hcp⟩ := exists_crossing_of_isDouble b (hpq p (.inl rfl)).1
  obtain ⟨cq, hcq⟩ := exists_crossing_of_isDouble b (hpq q (.inr rfl)).1
  obtain ⟨cx, hcx⟩ := exists_crossing_of_isDouble e (hpq' _ (.inl rfl)).1
  obtain ⟨cp', hcp'⟩ := exists_crossing_of_isDouble e (hpq' p' (.inr rfl)).1
  obtain ⟨cq', cq'', hqq, -, hcq', hcq''⟩ := hmark' q'.1 q'.2 hq'.2 hq'.1
  choose me me' hee _ hme hme' using fun i : {i // i ≠ x₀} =>
    hmark' _ _ (hA' i i.2).2 (hA' i i.2).1
  let M₁ : α → Fin e.diagram.numCrossings := fun i => if hi : i = x₀ then cx else me ⟨i, hi⟩
  let M₂ : α → Fin e'.diagram.numCrossings := fun i => if hi : i = x₀ then cq'' else me' ⟨i, hi⟩
  choose π πb hπ hπb hpair using fun i => hpiece _ _ (hC i).2.1 (hC i).1 m (Sum.elim mb ![cp, cq])
  choose πe π' hπe hπ' hpair' using fun i =>
    hpiece' _ _ (hC i).2.2.2 (hC i).2.2.1 (Sum.elim M₁ ![cp', cq']) M₂
  refine isCarriedBetween_pairBlock (m := m) (mb := mb) (me := M₁) (m' := M₂) (p := cp) (q := cq)
    (p' := cp') (q' := cq') (π := π) (πb := πb) (πe := πe) (π' := π') (M := A)
    (M' := Function.update A' x₀ q') (τ := C) (τ' := C) hN hQ hf hfp hfS
    (numCrossings_eq_of_none hconv.convex hfa hdbla hnone) (crossing_ne_of_places hcp hcq hne)
    (le_iff_of_two hconv.convex hfb hdblb hcov (hpq p (.inl rfl)).2 (hpq q (.inr rfl)).2 hinside
      hcp hcq)
    hmm hmid hh hhp hhS (numCrossings_eq_of_none hconv'.convex hfe' hdble' hnone') (x₀ := x₀)
    ?_ ?_ ?_ ?_ hpair hpair'
    ⟨hma, hπ⟩ ⟨?_, hπb⟩ ⟨?_, hπe⟩ ⟨?_, hπ'⟩
  · rw [show M₁ x₀ = cx from dif_pos rfl]
    exact crossing_ne_of_places hcx hcp' hne'
  · rw [show M₁ x₀ = cx from dif_pos rfl]
    exact le_iff_of_two hconv'.convex hfe hdble hcov' (hpq' _ (.inl rfl)).2 (hpq' p' (.inr rfl)).2
      hinside' hcx hcp'
  · intro i hi
    simp only [M₁, M₂, dif_neg hi]
    exact hee ⟨i, hi⟩
  · simp only [M₂, dite_true]
    exact hqq
  · rintro (i | i) v hv
    · exact hmb i v hv
    · fin_cases i
      exacts [hcp v hv, hcq v hv]
  · rintro (i | i) v hv
    · by_cases hi : i = x₀
      · subst hi
        exact hcx v (by simpa [M₁] using hv)
      · exact hme ⟨i, hi⟩ v (by simpa [M₁, hi] using hv)
    · fin_cases i
      exacts [hcp' v hv, hcq' v hv]
  · intro i v hv
    by_cases hi : i = x₀
    · subst hi
      simpa using hcq'' v (by simpa [M₂] using hv)
    · simpa [hi] using hme' ⟨i, hi⟩ v (by simpa [M₂, hi] using hv)

end FloerLinks.Sweep

end
