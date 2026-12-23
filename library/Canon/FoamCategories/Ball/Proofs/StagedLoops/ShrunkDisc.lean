/-
Drawings of the sides of a move, with the way out of their window.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Proofs.ReidemeisterStep

/-!
# Shrunk discs

The shrinking that makes the arcs of a move transversal lengthens them by simple points only.  So a
point outside the disc whose image is in the window of the redrawn move runs out of the window over
simple points outside the disc.  The drawings are those of `MoveStep.exists_draws_move`, with this
fact kept.

## Main results

* `FloerLinks.Sweep.exists_exit`: the points shrunk into the disc run out of it.
* `FloerLinks.Sweep.exists_draws_move_exit`: drawings of a move with the way out of the window.
-/

noncomputable section

open Set Metric FoamCat Knot
open scoped Manifold ContDiff Topology

open Diagram (SameParam PlaneDiagram planeDet vertProj IsCircleReparam)
open FloerLinks.Picture (toPlane IsDrawable)
open FloerLinks.MoveStep

namespace FloerLinks.Sweep

variable {n a : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {D : Fin 2 → PlaneDiagram n}
  {I : Fin a → Fin n} {lo hi : Fin a → ℝ}

/-- Simple parameters stay simple backwards. -/
theorem isSimpleAt_neg {f : Fin 2 → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {i : Fin n} {u : ℝ} :
    IsSimpleAt (fun e j v => f e j (-v)) i u ↔ IsSimpleAt f i (-u) := by
  refine forall_congr' fun e => forall_congr' fun j => ?_
  constructor <;> intro h v hv
  · obtain ⟨hj, z, hz⟩ := h (-v) (by simpa using hv)
    exact ⟨hj, -z, by push_cast; linarith⟩
  · obtain ⟨hj, z, hz⟩ := h (-v) hv
    exact ⟨hj, -z, by push_cast; linarith⟩

/-- A point that a shrinking takes into the disc before an arc runs back out over simple points
that are outside. -/
theorem exists_exit_before {κ : Type*} [Finite κ]
    {f : Fin 2 → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {I : κ → Fin n} {lo hi lo' hi' : κ → ℝ}
    {K : DiscShrink c r} (h : IsArcPair f c r I lo hi)
    (h' : IsArcPair (fun e j u => K.map (f e j u)) c r I lo' hi')
    (hsimple : ∀ i, IsOpen {u | IsSimpleAt f i u}) (hlo : ∀ q, lo' q ≤ lo q)
    (hhi : ∀ q, hi q ≤ hi' q) (hbefore : ∀ q, ∀ u ∈ Icc (lo' q) (lo q), IsSimpleAt f (I q) u)
    (q : κ) {u₀ : ℝ} (hu₀ : u₀ ∈ Ico (lo' q) (lo q)) :
    ∃ v ≤ u₀, K.map (f 0 (I q) v) ∉ closedBall c r ∧
      ∀ u ∈ Icc v u₀, f 0 (I q) u ∉ closedBall c r ∧ IsSimpleAt f (I q) u := by
  obtain ⟨δ, hδ, hout, -, -⟩ := h'.exists_side q
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hsimple (I q)) (lo' q)
    (hbefore q _ ⟨le_rfl, hlo q⟩)
  set η := min δ (ε / 2)
  have hη : 0 < η := lt_min hδ (by linarith)
  have hKout : ∀ u ∈ Ico (lo' q - η) (lo' q), K.map (f 0 (I q) u) ∉ closedBall c r := fun u hu hb =>
    hout u ⟨by linarith [hu.1, min_le_left δ (ε / 2)], hu.2⟩
      ((h'.closed_iff 0 (I q) u).1 (mem_closedBall.1 hb))
  refine ⟨lo' q - η, by linarith [hu₀.1], hKout _ ⟨le_rfl, by linarith⟩, fun u hu => ?_⟩
  rcases lt_or_ge u (lo' q) with hlt | hge
  · refine ⟨fun hb => hKout u ⟨hu.1, hlt⟩ (K.mem_closedBall _ hb), hball ?_⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, min_le_right δ (ε / 2)]
  refine ⟨fun hb => ?_, hbefore q u ⟨hge, hu.2.trans hu₀.2.le⟩⟩
  obtain ⟨q', hq'⟩ := (h.closed_iff 0 (I q) u).1 (mem_closedBall.1 hb)
  obtain ⟨hq, k, hk⟩ := id hq'
  obtain rfl : q = q' := h'.disjoint q q' _ u
    (Diagram.PlaneDiagram.onArc_of_mem ⟨hge, by linarith [hu.2, hu₀.2, h.lt q, hhi q]⟩)
    ⟨hq, k, (hlo q').trans hk.1, hk.2.trans (hhi q')⟩
  rcases le_or_gt k 0 with hk' | hk'
  · have : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk') (by positivity)
    linarith [hk.1, hu.2, hu₀.2]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk'
    nlinarith [Real.pi_pos, h'.short q, hk.2, hhi q]

/-- **The points that a shrinking takes into the disc run out of it**, over simple points that
are outside. -/
theorem exists_exit {κ : Type*} [Finite κ]
    {f : Fin 2 → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {I : κ → Fin n} {lo hi lo' hi' : κ → ℝ}
    {K : DiscShrink c r} (h : IsArcPair f c r I lo hi)
    (h' : IsArcPair (fun e j u => K.map (f e j u)) c r I lo' hi')
    (hsimple : ∀ i, IsOpen {u | IsSimpleAt f i u}) (hlo : ∀ q, lo' q ≤ lo q)
    (hhi : ∀ q, hi q ≤ hi' q) (hbefore : ∀ q, ∀ u ∈ Icc (lo' q) (lo q), IsSimpleAt f (I q) u)
    (hafter : ∀ q, ∀ u ∈ Icc (hi q) (hi' q), IsSimpleAt f (I q) u) {i : Fin n} {s : ℝ}
    (hs : f 0 i s ∉ closedBall c r) (hK : K.map (f 0 i s) ∈ closedBall c r) :
    ∃ v, K.map (f 0 i v) ∉ closedBall c r ∧
      ∀ u ∈ uIcc s v, f 0 i u ∉ closedBall c r ∧ IsSimpleAt f i u := by
  obtain ⟨q, rfl, z, hz⟩ := (h'.closed_iff 0 i s).1 (mem_closedBall.1 hK)
  have hper : ∀ e u, f e (I q) (u + z * (2 * Real.pi)) = f e (I q) u := fun e u =>
    (h.periodic e (I q)).int_mul z u
  -- it is enough to leave from the lift of the parameter on the arc
  suffices hw : ∃ w, K.map (f 0 (I q) w) ∉ closedBall c r ∧ ∀ u ∈ uIcc (s + z * (2 * Real.pi)) w,
      f 0 (I q) u ∉ closedBall c r ∧ IsSimpleAt f (I q) u by
    obtain ⟨w, hw, hrun⟩ := hw
    refine ⟨w - z * (2 * Real.pi), ?_, fun u hu => ?_⟩
    · rw [← hper, sub_add_cancel]
      exact hw
    obtain ⟨ho, hsim⟩ := hrun (u + z * (2 * Real.pi)) <| by
      rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩),
        mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩)]
    rw [hper] at ho
    refine ⟨ho, fun e j v hv => ?_⟩
    obtain ⟨hj, k, hk⟩ := hsim e j v (hv.trans (hper e u).symm)
    exact ⟨hj, k + z, by push_cast; linarith⟩
  by_cases hb : s + z * (2 * Real.pi) < lo q
  · obtain ⟨v, hv, hKv, hrun⟩ :=
      exists_exit_before h h' hsimple hlo hhi hbefore q ⟨hz.1, hb⟩
    exact ⟨v, hKv, fun u hu => hrun u (by rwa [uIcc_of_ge hv] at hu)⟩
  have ha : hi q < s + z * (2 * Real.pi) := lt_of_not_ge fun hle => hs <| mem_closedBall.2 <|
    (h.closed_iff 0 _ _).2 ⟨q, rfl, z, not_lt.1 hb, hle⟩
  obtain ⟨v, hv, hKv, hrun⟩ := exists_exit_before (K := K) h.neg h'.neg
    (fun j => by
      rw [show {u | IsSimpleAt (fun e i u => f e i (-u)) j u} =
          Neg.neg ⁻¹' {u | IsSimpleAt f j u} from Set.ext fun u => isSimpleAt_neg]
      exact (hsimple j).preimage continuous_neg)
    (fun q => neg_le_neg (hhi q)) (fun q => neg_le_neg (hlo q))
    (fun q u hu => isSimpleAt_neg.2 (hafter q _ ⟨by linarith [hu.2], by linarith [hu.1]⟩)) q
    (u₀ := -(s + z * (2 * Real.pi))) ⟨neg_le_neg hz.2, neg_lt_neg ha⟩
  refine ⟨-v, hKv, fun u hu => ?_⟩
  rw [uIcc_of_le (by linarith)] at hu
  obtain ⟨ho, hsim⟩ := hrun (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [isSimpleAt_neg, neg_neg] at hsim
  exact ⟨by simpa using ho, hsim⟩

/-- The arcs of a move made transversal with the same crossings; what is shrunk into the disc
runs out of it over simple points. -/
theorem exists_transversal_exit (h : IsMoveArcs D c r I lo hi) :
    ∃ (K : DiscShrink c r) (lo' hi' : Fin a → ℝ),
      IsMoveArcs (fun e => K.diagram (D e)) c r I lo' hi' ∧
      (∀ q e, EntersTransversally (K.diagram (D e) (I q)) c (lo' q) ∧
        LeavesTransversally (K.diagram (D e) (I q)) c (hi' q)) ∧
      ∀ i s, D 0 i s ∉ closedBall c r → K.map (D 0 i s) ∈ closedBall c r →
        ∃ v, K.map (D 0 i v) ∉ closedBall c r ∧ ∀ u ∈ uIcc s v,
          D 0 i u ∉ closedBall c r ∧ IsSimpleAt (fun e => ⇑(D e)) i u := by
  -- room without double points at either end
  obtain ⟨δ, hδ, hlo, hhi⟩ : ∃ δ > 0,
      (∀ q, ∀ u ∈ Ioc (lo q - δ) (lo q), IsSimpleAt (fun e => ⇑(D e)) (I q) u) ∧
      ∀ q, ∀ u ∈ Ico (hi q) (hi q + δ), IsSimpleAt (fun e => ⇑(D e)) (I q) u := by
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q,
        IsSimpleAt (fun e => ⇑(D e)) (I q) (lo q - δ) ∧
        IsSimpleAt (fun e => ⇑(D e)) (I q) (hi q + δ) := by
      refine Filter.eventually_all.2 fun q => Filter.Eventually.and ?_ ?_
      · exact (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
          ((isOpen_isSimpleAt D _).mem_nhds (by simpa using h.pair.lo_simple q))
      · exact (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          ((isOpen_isSimpleAt D _).mem_nhds (by simpa using h.pair.hi_simple q))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun q u hu => ?_, fun q u hu => ?_⟩
    · have := (hδ' (y := lo q - u) (by
        rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hu.1, hu.2]) q).1
      simpa using this
    · have := (hδ' (y := u - hi q) (by
        rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hu.1, hu.2]) q).2
      simpa using this
  obtain ⟨K, lo', hi', hlo', hhi', hpair, htr, -⟩ :=
    h.pair.exists_transversal (isOpen_isSimpleAt D) hδ
  have hcr : ∀ e, arcCrossings (K.diagram (D e)) I lo' hi' = arcCrossings (D e) I lo hi := by
    intro e
    ext y
    obtain ⟨⟨q, s⟩, q', t⟩ := y
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      have h3' : D e (I q) s = D e (I q') t := K.map.injective h3
      have key : ∀ q s, s ∈ Icc (lo' q) (hi' q) → ¬ IsSimpleAt (fun e => ⇑(D e)) (I q) s →
          s ∈ Icc (lo q) (hi q) := fun q s hs hns => by
        refine ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
        · exact hns (hlo q s ⟨by linarith [(hlo' q).1, hs.1], hlt.le⟩)
        · exact hns (hhi q s ⟨hlt.le, by linarith [(hhi' q).2, hs.2]⟩)
      exact ⟨key q s h1 fun hs => h4 (hs e _ _ h3'.symm).symm,
        key q' t h2 fun ht => h4 (ht e _ _ h3'), h3', h4, h5⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨(hlo' q).2.trans h1.1, h1.2.trans (hhi' q).1⟩,
        ⟨(hlo' q').2.trans h2.1, h2.2.trans (hhi' q').1⟩, congrArg K.map h3, h4, h5⟩
  refine ⟨K, lo', hi', ⟨hpair, fun j u hu => h.over_agree j u ?_, fun e => ?_, ?_, fun ha e => ?_,
    fun ha e => ?_, fun ha => ?_⟩, htr,
    fun i s hs hK => exists_exit h.pair hpair (isOpen_isSimpleAt D) (fun q => (hlo' q).2)
      (fun q => (hhi' q).1) (fun q u hu => hlo q u ⟨(hlo' q).1.trans_le hu.1, hu.2⟩)
      (fun q u hu => hhi q u ⟨hu.1, hu.2.trans_lt (hhi' q).2⟩) hs hK⟩
  · rintro ⟨q, hj, z, hz1, hz2⟩
    exact hu ⟨q, hj, z, (hlo' q).2.trans_lt hz1, hz2.trans_le (hhi' q).1⟩
  · rw [hcr]; exact h.finite e
  · rw [hcr, hcr]; exact h.kind
  · rw [hcr]; exact h.apart ha e
  · rw [hcr]; exact h.second ha e
  · obtain ⟨T, M, B, X, Y, Z, n1, n2, n3, hset, hsign, hord⟩ := h.third ha
    refine ⟨T, M, B, X, Y, Z, n1, n2, n3, fun e => by rw [hcr]; exact hset e, ?_, hord⟩
    have hdet : ∀ q q' s t, D 0 (I q) s = D 0 (I q') t →
        (0 < planeDet (deriv (K.diagram (D 0) (I q)) s) (deriv (K.diagram (D 0) (I q')) t) ↔
          0 < planeDet (deriv (D 0 (I q)) s) (deriv (D 0 (I q')) t)) := fun q q' s t he => by
      rw [K.deriv_diagram, K.deriv_diagram, ← he]
      exact K.planeDet_pos _ _ _
    have hX : ((T, (X 0).1), M, (X 0).2) ∈ arcCrossings (D 0) I lo hi := by simp [hset 0]
    have hY : ((T, (Y 0).1), B, (Y 0).2) ∈ arcCrossings (D 0) I lo hi := by simp [hset 0]
    have hZ : ((M, (Z 0).1), B, (Z 0).2) ∈ arcCrossings (D 0) I lo hi := by simp [hset 0]
    simp only [CyclicThird.IsPositiveSigns] at hsign ⊢
    rw [hdet _ _ _ _ hX.2.2.1, hdet _ _ _ _ hY.2.2.1, hdet _ _ _ _ hZ.2.2.1]
    exact hsign

variable {N : ℕ}

/-- The two links of a move are drawn, the shrinking and the change of parameters undone in the
charts, by diagrams with a map of the move in a disc whose image covers that of the move; the
points outside that of the move that are in the image run out of it over simple points. -/
theorem exists_draws_move_exit (hmaps : MovePlacement.HasMoveMaps N) {a : ℕ}
    {P : Fin 2 → PlaneDiagram n}
    {L : Fin 2 → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hP : ∀ e, (P e).IsProjectionOf (L e)) {I : Fin a → Fin n} {lo hi : Fin a → ℝ}
    (hA : IsMoveArcs P c r I lo hi) :
    ∃ (E E' : GlFoam.DrawnDiagram) (U : Set (ℝ × ℝ)) (χ χ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      (E.IsUncoloured ∧ E'.IsUncoloured) ∧ (CrossingsApart E ∧ CrossingsApart E') ∧
      Draws E (L 0) χ ∧ Draws E' (L 1) χ' ∧ EqOn χ χ' (interior U)ᶜ ∧
      roundDisc (toPlane c) r ⊆ χ '' U ∧
      (∀ i s, P 0 i s ∉ Metric.closedBall c r → toPlane (P 0 i s) ∈ χ '' U →
        ∃ v, toPlane (P 0 i v) ∉ χ '' U ∧ ∀ u ∈ uIcc s v,
          P 0 i u ∉ Metric.closedBall c r ∧ IsSimpleAt (fun e => ⇑(P e)) i u) ∧
      ∃ f : GradedChainMap N E E' 0, IsReidemeisterMap U f := by
  obtain ⟨K, lo', hi', hA', htr, hexit⟩ := exists_transversal_exit hA
  obtain ⟨φ, hφ, K₀, lo'', hi'', hA'', hnod, htr'⟩ := hA'.exists_nodal
  set R : Fin 2 → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
    fun e => reparamLink (K.link (hP e)) φ hφ with hR
  have hPR : ∀ e, (reparamDiagram (K.diagram (P e)) φ hφ).IsProjectionOf (R e) := fun e =>
    isProjectionOf_reparamLink (K.isProjectionOf_link (hP e)) φ hφ
  obtain ⟨M, v, hrim⟩ := exists_isRimPolygon hA'' hPR (fun e q =>
    ⟨(htr' e q).1 (htr q e).1, (htr' e q).2 (htr q e).2⟩) hnod
  choose m₀ M₀ δ ε ρ d T using hrim.tight
  have hv : ∀ e, IsDrawable (m := fun _ : Fin n => M) (v e) := fun e => (T e).isDrawable
  obtain ⟨σ, m, hag, hclean, hm⟩ := hrim.exists_numbering hA'' hPR hv
  obtain ⟨ψ, hψ, hψeq, hψimg⟩ := hrim.exists_charts hA'' hPR
  have hdraw : ∀ e, Draws (renumber (hv e).drawing (σ e)) (K.link (hP e)) ((ψ e).toFun 1) :=
    fun e => draws_renumber ((T e).draws (L := K.link (hP e)) (K.isProjectionOf_link (hP e))
      (τ := φ) (fun i => (hφ i).1.continuous) (fun i => (hφ i).strictMono) (fun i => (hφ i).2.1)
      (ψ e) fun i θ => by
        rw [hψ, ← PlanarStep.planeHomeo_vertProj]
        exact congrArg toPlane ((hPR e).1 i θ)) (σ e)
  have hr := hA.pair.pos
  obtain ⟨E, E', ρ', h, h', -, ⟨hap, hap'⟩, -, hE, hE', hhh, himg, f, hf⟩ :=
    hmaps _ _ (toPlane c) r m hr hag (crossingsApart_renumber (hv 0).drawing_apart _)
      (crossingsApart_renumber (hv 1).drawing_apart _) (hclean 0)
      (hrim.touchesRimAtEnds_drawing hA'' (hv 0)) (hrim.touchesRimAtEnds_drawing hA'' (hv 1))
      (hrim.isStepShape hA'' hPR hag hm)
  obtain ⟨_, _, _, hag', -⟩ := id hf
  refine ⟨E, E', roundDisc (toPlane c) ρ', (h.trans ((ψ 0).toFun 1)).trans K.back,
    (h'.trans ((ψ 1).toFun 1)).trans K.back,
    ⟨hag'.2.2.2.1, hag'.2.2.2.2.1⟩, ⟨hap, hap'⟩, K.draws_back (hP 0) (hE _ _ (hdraw 0)),
    K.draws_back (hP 1) (hE' _ _ (hdraw 1)), fun x hx => ?_, fun y hy => ?_, ?_, f, hf⟩
  · have hxh : h x ∉ interior (roundDisc (toPlane c) r) := fun hi => hx <| by
      rw [← himg, ← h.image_interior] at hi
      exact h.injective.mem_set_image.1 hi
    show K.back ((ψ 0).toFun 1 (h x)) = K.back ((ψ 1).toFun 1 (h' x))
    rw [← hhh hx, hψeq hxh]
  · obtain ⟨z, hz, rfl⟩ := K.roundDisc_subset_image_back hr hy
    rw [← hψimg] at hz
    obtain ⟨z, hz, rfl⟩ := hz
    obtain ⟨x, hx, rfl⟩ := himg.ge hz
    exact ⟨x, hx, rfl⟩
  · have hmem : ∀ y, toPlane y ∈ ((h.trans ((ψ 0).toFun 1)).trans K.back) ''
        roundDisc (toPlane c) ρ' ↔ K.map y ∈ Metric.closedBall c r := fun y => by
      rw [show toPlane y = K.back (toPlane (K.map y)) by
          rw [K.back_toPlane, Homeomorph.symm_apply_apply],
        show ⇑((h.trans ((ψ 0).toFun 1)).trans K.back) = ⇑K.back ∘ ⇑((ψ 0).toFun 1) ∘ ⇑h from rfl,
        image_comp, image_comp, himg, hψimg, K.back.injective.mem_set_image]
      exact toPlane_mem_roundDisc hr |>.1
    intro i s hs hin
    obtain ⟨v, hv, hrun⟩ := hexit i s hs ((hmem _).1 hin)
    exact ⟨v, fun h => hv ((hmem _).1 h), hrun⟩

end FloerLinks.Sweep

end
