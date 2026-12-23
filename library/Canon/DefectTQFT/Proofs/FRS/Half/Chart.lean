/-
Two networks nice in a half disc show strips with a line in one chart.
-/
import Canon.DefectTQFT.Proofs.FRS.Half.Figure
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.FoldTrace
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.HalfRect

/-!
# The chart over a half disc

A rectangle over a half disc and the band below it, followed by a folded half disc, is a column
chart in which a network nice in the half disc shows a strip with a line.  Two such networks which
agree outside and link the points of the circle alike show in one chart strips with the same edges,
modules, fields and linking.

## Main definitions

* `DefectTQFT.FRS.IsHalfSpread`: a rectangle in a folded half disc as a column chart.
* `DefectTQFT.FRS.FitsHalfSpread`: the networks for which it is good.

## Main results

* `DefectTQFT.FRS.exists_halfChart`: the chart of two networks.
-/

open CategoryTheory MonoidalCategory Set Filter Metric RibbonGraphB
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc upper)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- A column chart made of a rectangle over a half disc and a folded half disc. -/
structure IsHalfSpread (P : Model D) (W : Disc X.carrier) (R R' r₁ rb τ θ δ d₀ : ℝ)
    (Ψ : Plane → X.carrier) (F : Set Plane) (Q : ℝ × ℝ → Plane) {n : ℕ} (a : Fin n → ℝ)
    (ℓ β u₁ ε : ℝ) (Γ : ColumnChart X) : Prop where
  centre : W.centre 0 = 0
  fold : IsFold P W R' rb τ θ δ Ψ
  rect : IsHalfRect W.centre F W.radius r₁ R' rb θ τ Γ.dom Q a ℓ β u₁ ε
  apply_eq : ∀ q, Γ q = Ψ (Q q)
  margin : 0 ≤ δ
  radius_add_le : W.radius + δ ≤ rb
  band_lt : rb < r₁
  radius_lt : r₁ < R'
  add_le : R' + δ ≤ R
  tau_pos : 0 < τ
  depth_gt : 1 / 2 < d₀
  shallow : 1 - θ / 2 < d₀

/-- The figure of the network lies in `F` and is `F` outside the half disc, and its coupons there
are deeper than `d₀`. -/
structure FitsHalfSpread (P : Model D) (W : Disc X.carrier) (R d₀ : ℝ) (F : Set Plane)
    (N : Network X) : Prop where
  ball : IsHalfBall P W R N
  part : IsHalfDiscPart P N W
  coupon : ∀ c, N.plaque c '' unitSquare ⊆ P.reach W.openPart →
    ∀ q ∈ unitSquare, d₀ < P.depth (N.plaque c q)
  subset : halfFigure P W R N ⊆ F
  sdiff_subset : F \ Metric.ball W.centre W.radius ⊆ halfFigure P W R N

omit [RightRigidCategory C] in
/-- A rectangle in a drawing map of the right orientation is a column chart. -/
theorem exists_columnChart_comp {Φ : Plane → X.carrier} {S : Set Plane} (hS : IsOpen S)
    (hΦ : IsDrawingMap Φ S) (hint : MapsTo Φ S ((𝓡∂ 2).interior X.carrier)) {σ : ℝ}
    (hσ : ∀ z ∈ S, ∀ u v : Plane, IsPositivePair X.orientation (Φ z) (drawDeriv Φ S z u)
      (drawDeriv Φ S z v) ↔ 0 < σ * area u v)
    {U : Set (ℝ × ℝ)} {Q : ℝ × ℝ → Plane} (hU : IsOpen U) (hrect : columnRect ⊆ U)
    (hQ : ContDiffOn ℝ ∞ Q U) (hQi : InjOn Q U) (hQS : MapsTo Q U S)
    (harea : ∀ q ∈ U, 0 < σ * area (fderiv ℝ Q q (1, 0)) (fderiv ℝ Q q (0, 1))) :
    ∃ Γ : ColumnChart X, Γ.dom = U ∧ ∀ q, Γ q = Φ (Q q) := by
  have hd : ∀ q ∈ U, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Φ ∘ Q) q =
      (drawDeriv Φ S (Q q)).comp (fderiv ℝ Q q) := fun q hq => by
    have h1 : HasMFDerivAt 𝓘(ℝ, Plane) (𝓡∂ 2) Φ (Q q) (drawDeriv Φ S (Q q)) :=
      (hΦ.hasMFDerivWithinAt (hQS hq)).hasMFDerivAt (hS.mem_nhds (hQS hq))
    exact (h1.comp q ((hQ.differentiableOn (by simp) q hq).differentiableAt
      (hU.mem_nhds hq)).hasFDerivAt.hasMFDerivAt).mfderiv
  exact ⟨{ toFun := Φ ∘ Q
           dom := U
           isOpen_dom := hU
           rect_subset := hrect
           contMDiffOn := hΦ.smooth.comp (contMDiffOn_iff_contDiffOn.2 hQ) hQS
           injOn := fun q hq q' hq' e => hQi hq hq' (hΦ.injOn (hQS hq) (hQS hq') e)
           mapsTo_interior := hint.comp hQS
           positive := fun q hq => by
             rw [hd q hq]
             exact (hσ _ (hQS hq) _ _).2 (harea q hq) }, rfl, fun _ => rfl⟩

namespace IsHalfBall

variable {P : Model D} {W : Disc X.carrier} {R : ℝ} {N : Network X}

/-- Linking of points of the figure in the disc is linking in the half disc. -/
theorem linked_iff (hB : IsHalfBall P W R N) {z z' : Plane}
    (hz : z ∈ halfFigure P W R N ∩ closedBall W.centre W.radius)
    (hz' : z' ∈ halfFigure P W R N ∩ closedBall W.centre W.radius) :
    z' ∈ connectedComponentIn (halfFigure P W R N ∩ closedBall W.centre W.radius) z ↔
      Net.Linked (P.push ⁻¹' N.trace) W (W.coord.symm z) (W.coord.symm z') := by
  constructor
  · refine mem_connectedComponentIn_image (T := P.push ⁻¹' N.trace ∩ W.carrier)
      (W.continuousOn_coord_symm.mono fun y hy => ⟨hy.2, hy.1.1.2⟩) fun y hy => ⟨hy.1.2, ?_⟩
    rw [W.carrier_eq_image]
    exact mem_image_of_mem _ ⟨hy.2, hy.1.1.2⟩
  · intro h
    have hmaps : MapsTo W.coord (P.push ⁻¹' N.trace ∩ W.carrier)
        (halfFigure P W R N ∩ closedBall W.centre W.radius) := fun x hx =>
      ⟨⟨⟨closedBall_subset_closedBall hB.radius_lt.le hx.2.2, W.coord_nonneg hx.2.1⟩,
        show P.push (W.coord.symm (W.coord x)) ∈ N.trace by
          rw [W.coord.left_inv (by rw [W.coord_source]; exact hx.2.1)]; exact hx.1⟩, hx.2.2⟩
    have := mem_connectedComponentIn_image (W.continuousOn_coord.mono inter_subset_right) hmaps h
    rwa [(hB.coord_symm_spec hz.1.1).1, (hB.coord_symm_spec hz'.1.1).1] at this

/-- Every point of the figure in the disc is linked to the circle. -/
theorem exists_linked_rim (hB : IsHalfBall P W R N) (h : IsHalfDiscPart P N W) {z : Plane}
    (hz : z ∈ halfFigure P W R N ∩ closedBall W.centre W.radius) :
    ∃ p ∈ halfFigure P W R N ∩ sphere W.centre W.radius,
      p ∈ connectedComponentIn (halfFigure P W R N ∩ closedBall W.centre W.radius) z := by
  have hx : W.coord.symm z ∈ W.carrier :=
    W.carrier_eq_image ▸ mem_image_of_mem _ ⟨hz.2, hz.1.1.2⟩
  obtain ⟨p, ⟨hpT, hpr⟩, hl⟩ := h.linked _ ⟨hz.1.2, hx⟩
  have he : W.coord.symm (W.coord p) = p :=
    W.coord.left_inv (by rw [W.coord_source]; exact hpr.1)
  have hp : W.coord p ∈ halfFigure P W R N ∩ sphere W.centre W.radius :=
    ⟨⟨⟨closedBall_subset_closedBall hB.radius_lt.le (sphere_subset_closedBall hpr.2),
      W.coord_nonneg hpr.1⟩, show P.push _ ∈ N.trace from he.symm ▸ hpT⟩, hpr.2⟩
  exact ⟨_, hp,
    (hB.linked_iff hz ⟨hp.1, sphere_subset_closedBall hp.2⟩).2 (he.symm ▸ hl)⟩

end IsHalfBall

namespace IsHalfSpread

variable {P : Model D} {W : Disc X.carrier} {R R' r₁ rb τ θ δ d₀ : ℝ} {Ψ : Plane → X.carrier}
  {F : Set Plane} {Q : ℝ × ℝ → Plane} {n : ℕ} {a : Fin n → ℝ} {ℓ β u₁ ε : ℝ} {Γ : ColumnChart X}
  (hS : IsHalfSpread P W R R' r₁ rb τ θ δ d₀ Ψ F Q a ℓ β u₁ ε Γ) {N : Network X}
  (hN : FitsHalfSpread P W R d₀ F N)

include hS in
theorem lt_outer : W.radius < r₁ ∧ r₁ < R :=
  ⟨by linarith [hS.margin, hS.radius_add_le, hS.band_lt],
    by linarith [hS.margin, hS.add_le, hS.radius_lt]⟩

include hS hN in
/-- Above the line the chart is the pushed half ball. -/
theorem above_spec {z : Plane} (hz : z ∈ foldDomain W.centre R' τ) (h0 : 0 ≤ z 0) :
    1 ≤ P.depth (Ψ z) ∧ (P.depth (Ψ z) = 1 ↔ z 0 = 0) ∧
      (Ψ z ∈ N.trace ↔ z ∈ halfFigure P W R N) := by
  have hzR : z ∈ closedBall W.centre R ∩ upper :=
    ⟨closedBall_subset_closedBall (by linarith [hS.margin, hS.add_le])
      (ball_subset_closedBall hz.1), h0⟩
  obtain ⟨he, hsrc⟩ := hN.ball.coord_symm_spec hzR
  rw [hS.fold.above z hz h0]
  refine ⟨P.one_le_depth_push _, P.depth_push_eq_one_iff.trans ?_, fun h => ⟨hzR, h⟩, fun h => h.2⟩
  refine (Net.isBoundaryPoint_iff_zero W.chart hsrc).trans ?_
  show W.coord (W.coord.symm z) 0 = 0 ↔ _
  rw [he]

include hS hN in
/-- Points of the square left of the vertical are in the trace when their images are in the
figure. -/
theorem mem_trace_iff {q : ℝ × ℝ} (hq : q ∈ Γ.dom) (hle : 0 ≤ Q q 0) :
    Γ q ∈ N.trace ↔ Q q ∈ halfFigure P W R N := by
  rw [hS.apply_eq]
  exact (hS.above_spec hN (hS.rect.mapsTo hq) hle).2.2

include hS hN in
/-- The line of depth `1` is the vertical. -/
theorem isLineChart : IsLineChart P Γ ℓ := fun q hq => by
  obtain ⟨h1, h2, h3⟩ := hS.rect.side q hq
  have hz := hS.rect.mapsTo hq
  rw [hS.apply_eq]
  rcases lt_trichotomy q.1 ℓ with h | h | h
  · obtain ⟨hd, hd1, -⟩ := hS.above_spec hN hz (h1 h).le
    exact ⟨iff_of_false (fun e => (h1 h).ne' (hd1.1 e)) h.ne, iff_of_false hd.not_gt h.not_gt⟩
  · obtain ⟨hd, hd1, -⟩ := hS.above_spec hN hz (h2 h).ge
    exact ⟨iff_of_true (hd1.2 (h2 h)) h, iff_of_false hd.not_gt h.not_gt⟩
  · have hd := (hS.fold.below _ hz (h3 h)).1.2
    exact ⟨iff_of_false hd.ne h.ne', iff_of_true hd h⟩

include hS hN in
/-- Below the line the network is in the band and, deep there, below an insertion. -/
theorem below_spec {z : Plane} (hz : z ∈ foldDomain W.centre R' τ) (h0 : z 0 < 0)
    (hT : Ψ z ∈ N.trace) :
    z ∈ foldBand W.centre rb θ τ ∧
      (z 0 ≤ -(θ * τ) → z 1 = W.centre 1 ∧ ∃ b, X.bdryPt b = W.centrePt) :=
  hS.fold.below_mem_foldBand hS.centre hN.ball hS.add_le hS.margin hN.part hS.shallow hS.tau_pos
    hN.coupon hS.radius_add_le hz h0 hT

include hS hN in
/-- **The deep part of the network over the half disc is in the open square.** -/
theorem mem_square {x : X.carrier} (hT : x ∈ N.trace) (hx : x ∈ P.reach W.openPart)
    (hd : d₀ ≤ P.depth x) : x ∈ Γ '' openSquare := by
  suffices h : ∃ z, z ∈ Q '' openSquare ∧ Ψ z = x by
    obtain ⟨_, ⟨q, hq, rfl⟩, he⟩ := h
    exact ⟨q, hq, (hS.apply_eq q).trans he⟩
  have hℓ := hS.rect.mem_line
  rcases hx with ⟨y, hy, rfl⟩ | ⟨-, hx1, hxW⟩
  · set z := W.coord y with hzdef
    have he : W.coord.symm z = y := W.coord.left_inv (by rw [W.coord_source]; exact hy.1)
    have hzr : z ∈ Metric.ball W.centre W.radius := hy.2
    have hzR : z ∈ halfFigure P W R N :=
      ⟨⟨closedBall_subset_closedBall hN.ball.radius_lt.le (ball_subset_closedBall hzr),
        W.coord_nonneg hy.1⟩, show P.push (W.coord.symm z) ∈ N.trace from he.symm ▸ hT⟩
    have h0 : 0 ≤ z 0 := W.coord_nonneg hy.1
    have hsub : z ∈ Q '' openSquare := by
      rcases h0.lt_or_eq with hpos | hzero
      · obtain ⟨q, hq, hqe⟩ := hS.rect.subset_image_open
          ⟨⟨hN.subset hzR, ball_subset_ball hS.lt_outer.1.le hzr⟩, hpos⟩
        exact ⟨q, ⟨⟨hq.1.1, hq.1.2.trans hℓ.2⟩, hq.2⟩, hqe⟩
      · obtain ⟨q, hq, hqe⟩ := hS.rect.line_subset z hzero.symm
          ((mem_closedBall_line hS.centre hzero.symm).symm.trans_le
            ((mem_ball.1 hzr).le.trans (by linarith [hS.margin, hS.radius_add_le])))
        exact ⟨q, ⟨by rw [show q.1 = ℓ from hq.1]; exact hℓ, hq.2⟩, hqe⟩
    obtain ⟨q, hq, hqe⟩ := hsub
    refine ⟨z, ⟨q, hq, hqe⟩, ?_⟩
    rw [hS.fold.above z (hqe ▸ hS.rect.mapsTo (hS.rect.rect_subset
      (openSquare_subset_columnRect hq))) h0, he]
  · set w := W.coord (P.proj x) with hwdef
    have hw0 : w 0 = 0 :=
      (Net.isBoundaryPoint_iff_zero W.chart hxW.1).1 (P.proj_mem_boundary hx1.le)
    have hwr : |w 1 - W.centre 1| ≤ W.radius :=
      (mem_closedBall_line hS.centre hw0).symm.trans_le (mem_ball.1 hxW.2).le
    obtain ⟨z, -, hzx, hz0, hz1, hsh, -⟩ := hS.fold.exists_preimage hS.centre hN.ball hS.add_le
      hS.margin hS.shallow hS.tau_pos hS.radius_add_le ⟨hS.depth_gt.trans_le hd, hx1⟩ hw0 hwr
      (W.coord.left_inv (by rw [W.coord_source]; exact hxW.1)).symm
    obtain ⟨q, hq, hqe⟩ := hS.rect.band_subset z ⟨(hsh hd).le, hz0⟩ hz1
    exact ⟨z, ⟨q, ⟨⟨hℓ.1.trans hq.1.1, hq.1.2⟩, hq.2⟩, hqe⟩, hzx⟩

include hN in
/-- A coupon which meets the open half disc lies in it. -/
theorem _root_.DefectTQFT.FRS.FitsHalfSpread.coupon_subset {c : Fin N.graph.coupons} {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hx : N.plaque c q ∈ P.reach W.openPart) :
    N.plaque c '' unitSquare ⊆ P.reach W.openPart :=
  (hN.ball.coupon c).resolve_right fun hdis => hdis.notMem_of_mem_left (mem_image_of_mem _ hq)
    (P.reach_mono (W.openPart_subset_carrier.trans hN.ball.carrier_subset) hx)

include hS hN in
/-- The coupons over the half disc are in the open square. -/
theorem coupon_inside {c : Fin N.graph.coupons}
    (hc : N.plaque c '' unitSquare ⊆ P.reach W.openPart) :
    N.plaque c '' unitSquare ⊆ Γ '' openSquare := by
  rintro _ ⟨q, hq, rfl⟩
  exact hS.mem_square hN (Or.inl (mem_iUnion.2 ⟨c, q, hq, rfl⟩)) (hc (mem_image_of_mem _ hq))
    (hN.coupon c hc q hq).le

include hS hN in
/-- Over the centre the square goes up to the line. -/
theorem leg_up {x : ℝ × ℝ} (hx : x ∈ unitSquare) (hxℓ : ℓ < x.1)
    (hp : P.proj (Γ x) = W.centrePt) {y : X.carrier} (hd : P.depth (Γ x) ≤ P.depth y)
    (hy : P.depth y < 1) (hpy : P.proj y = W.centrePt) : y ∈ Γ '' unitSquare := by
  have hxd := hS.rect.rect_subset (unitSquare_subset_columnRect hx)
  have hzx := hS.rect.mapsTo hxd
  have hx0 := (hS.rect.side x hxd).2.2 hxℓ
  rw [hS.apply_eq] at hp hd
  have hcR : |W.centre 1 - W.centre 1| ≤ R := by simpa using hN.ball.pos.le
  obtain ⟨z, -, hzy, hz0, hz1, -, hs⟩ := hS.fold.exists_preimage hS.centre hN.ball hS.add_le
    hS.margin hS.shallow hS.tau_pos hS.radius_add_le
    ⟨(hS.fold.below _ hzx hx0).1.1.trans_le hd, hy⟩ hS.centre
    (by simpa using W.radius_pos.le) hpy
  suffices hmem : z ∈ Q '' unitSquare by
    obtain ⟨q, hq, hqe⟩ := hmem
    exact ⟨q, hq, (hS.apply_eq q).trans (by rw [hqe, hzy])⟩
  rcases le_or_gt (z 0) (-(θ * τ)) with hdeep | hshallow
  · obtain ⟨hzc, hzd⟩ := hs hdeep
    have hxdeep : Q x 0 ≤ -(θ * τ) := by
      by_contra h
      have h1 := hS.fold.shallow _ hzx hx0 (not_le.1 h)
      have h2 : z 0 / (2 * τ) ≤ -(θ * τ) / (2 * τ) :=
        div_le_div_of_nonneg_right hdeep (by linarith [hS.tau_pos])
      rw [show -(θ * τ) / (2 * τ) = -(θ / 2) by field_simp [hS.tau_pos.ne']] at h2
      linarith
    have hxc := hS.fold.place_straight hS.centre hN.ball hS.add_le hS.margin hzx hxdeep hx0
      hS.centre hcR hp
    have hu := ((hS.rect.leg (Q x) hxc hx0).1).1 (mem_image_of_mem _ hx)
    refine ((hS.rect.leg z hzc hz0).1).2 (hu.trans ?_)
    rw [(hS.fold.straight _ hzx hxdeep).1, hzd] at hd
    exact (div_le_div_iff_of_pos_right (by linarith [hS.tau_pos] : 0 < 2 * τ)).1 (by linarith)
  · obtain ⟨q, hq, hqe⟩ := hS.rect.band_subset z ⟨hshallow.le, hz0⟩ hz1
    exact ⟨q, ⟨⟨(hS.rect.mem_line.1.trans hq.1.1).le, hq.1.2.le⟩, hq.2.1.le, hq.2.2.le⟩, hqe⟩

include hS in
/-- The centre is on the vertical of the square. -/
theorem centre_mem : ∃ t ∈ Ioo (0 : ℝ) 1, Γ (ℓ, t) = P.push W.centrePt := by
  have hrb : |W.centre 1 - W.centre 1| ≤ rb := by
    rw [sub_self, abs_zero]
    linarith [hS.margin, hS.radius_add_le, W.radius_pos]
  obtain ⟨⟨u, t⟩, ⟨hu, ht⟩, hqe⟩ := hS.rect.line_subset W.centre hS.centre hrb
  obtain rfl : u = ℓ := hu
  have hm := hS.rect.mapsTo (hS.rect.rect_subset
    (openSquare_subset_columnRect (show (u, t) ∈ openSquare from ⟨hS.rect.mem_line, ht⟩)))
  rw [hqe] at hm
  refine ⟨t, ht, ?_⟩
  rw [hS.apply_eq, hqe]
  exact hS.fold.above _ hm hS.centre.ge

include hS hN in
/-- The trace does not meet the sides of the rectangle. -/
theorem inside {q : ℝ × ℝ} (hq : q ∈ columnRect) (hT : Γ q ∈ N.trace) :
    q.1 ∈ Ioo (0 : ℝ) 1 := by
  have hqd := hS.rect.rect_subset hq
  refine hS.rect.inside q hq ?_
  rcases le_or_gt 0 (Q q 0) with h0 | h0
  · exact Or.inl ⟨h0, hN.subset ((hS.mem_trace_iff hN hqd h0).1 hT)⟩
  · rw [hS.apply_eq] at hT
    exact Or.inr (hS.below_spec hN (hS.rect.mapsTo hqd) h0 hT).1

include hS hN in
/-- Near the edges the trace consists of straight lines. -/
theorem straight : ∃ e > 0, ∀ q ∈ columnRect,
    (1 - e ≤ q.2 → (q.1 < ℓ → (Γ q ∈ N.trace ↔ q.1 ∈ range a)) ∧ (ℓ < q.1 → Γ q ∉ N.trace)) ∧
      (q.2 ≤ e → (q.1 < ℓ → Γ q ∉ N.trace) ∧
        (ℓ < q.1 → (Γ q ∈ N.trace ↔ q.1 = β ∧ ∃ b, X.bdryPt b = W.centrePt))) := by
  refine ⟨ε, hS.rect.pos, fun q hq => ?_⟩
  have hqd := hS.rect.rect_subset hq
  have hz := hS.rect.mapsTo hqd
  obtain ⟨h1, -, h3⟩ := hS.rect.side q hqd
  refine ⟨fun hε => ?_, fun hε => ?_⟩
  · obtain ⟨htop, htop'⟩ := hS.rect.near_top q hq hε
    refine ⟨fun hlt => ?_, fun hlt hT => ?_⟩
    · obtain ⟨hd, hiff⟩ := htop hlt
      rw [hS.mem_trace_iff hN hqd (h1 hlt).le, ← hiff]
      exact ⟨fun h => hN.subset h,
        fun h => hN.sdiff_subset ⟨h, fun hb => hd.not_gt (mem_ball.1 hb)⟩⟩
    · rw [hS.apply_eq] at hT
      exact htop' hlt (hS.below_spec hN hz (h3 hlt) hT).1
  · obtain ⟨hG, hβ, hband⟩ := hS.rect.near_bottom q hq hε
    refine ⟨fun hlt hT => hG hlt (hN.subset ((hS.mem_trace_iff hN hqd (h1 hlt).le).1 hT)),
      fun hlt => ⟨fun hT => ?_, fun ⟨hqβ, b, hb⟩ => ?_⟩⟩
    · rw [hS.apply_eq] at hT
      obtain ⟨hb, hdeep⟩ := hS.below_spec hN hz (h3 hlt) hT
      exact ⟨hband hlt hb, (hdeep (hβ (hband hlt hb)).2.le).2⟩
    · obtain ⟨hc, hdeep⟩ := hβ hqβ
      rw [hS.apply_eq]
      exact hS.fold.trace_of_straight hS.centre hN.ball hN.part hS.shallow hS.tau_pos hN.coupon
        hb hz hdeep.le (h3 hlt) hc

include hS hN in
/-- **The network shows a half disc chart.** -/
theorem isHalfChart : IsHalfChart P W R Γ N a ℓ β where
  ball := hN.ball
  part := hN.part
  sides := hS.isLineChart hN
  mem_reach q hq := by
    rw [hS.apply_eq]
    exact hS.fold.mem_reach hS.centre hS.add_le hS.margin (hS.rect.mapsTo hq)
  mem_line := hS.rect.mem_line
  mem_leg := hS.rect.mem_leg
  strictMono := hS.rect.strictMono
  mem_top := hS.rect.mem_top
  centre := hS.centre_mem
  inside _ hq hT := hS.inside hN hq hT
  straight := hS.straight hN
  coupon_inside c hc := hS.coupon_inside hN hc
  leg_up x hx hxℓ hp y hd hy hpy := hS.leg_up hN hx hxℓ hp hd hy hpy

include hS hN in
/-- The trace in the left part of the square is the figure. -/
theorem left_spec : IsClosed (halfFigure P W R N) ∧ halfFigure P W R N ⊆ upper ∧
    (∀ z ∈ closedBall W.centre r₁, z 0 = 0 → z ∈ halfFigure P W R N) ∧
    ∀ x ∈ leftSquare ℓ, x ∈ Γ ⁻¹' N.trace ∩ unitSquare ↔ Q x ∈ halfFigure P W R N :=
  ⟨isClosed_halfFigure hN.ball.target, fun _ hz => hz.1.2,
    fun _ hz => hN.ball.line_mem (closedBall_subset_closedBall hS.lt_outer.2.le hz),
    fun x hx => by
      rw [mem_inter_iff, mem_preimage,
        hS.mem_trace_iff hN (hS.rect.leftSquare_subset hx) (hS.rect.zero_iff hx).2]
      exact and_iff_left hx.1⟩

variable {G : Set Plane} {ρ : Plane → Plane}
  (hρ : IsRingRetraction G W.centre W.radius r₁ ρ)
  (hNG : halfFigure P W R N \ Metric.ball W.centre W.radius = G \ Metric.ball W.centre W.radius)

include hS hN hρ hNG in
/-- The trace left of the vertical is linked to the top. -/
theorem exists_linked_top {x : ℝ × ℝ} (hx : x ∈ Γ ⁻¹' N.trace ∩ unitSquare) (hlt : x.1 < ℓ) :
    ∃ i, x ∈ connectedComponentIn (Γ ⁻¹' N.trace ∩ unitSquare)
      ((Fin.snoc a ℓ : Fin (n + 1) → ℝ) i, 1) := by
  obtain ⟨hc, hup, hline, hK⟩ := hS.left_spec hN
  exact hS.rect.exists_linked_top hc hN.subset hup hline hNG hK hρ
    (fun z hz => hN.ball.exists_linked_rim hN.part hz) ⟨hx, hx.2, hlt.le⟩

include hS hN hρ hNG in
/-- Two places of the top are linked as the points of the circle below them. -/
theorem linked_top_iff (hG : IsClosed G) (hFG : F \ Metric.ball W.centre W.radius ⊆ G)
    (i j : Fin (n + 1)) :
    ((Fin.snoc a ℓ : Fin (n + 1) → ℝ) j, (1 : ℝ)) ∈ connectedComponentIn
        (Γ ⁻¹' N.trace ∩ unitSquare) ((Fin.snoc a ℓ : Fin (n + 1) → ℝ) i, 1) ↔
      Net.Linked (P.push ⁻¹' N.trace) W
        (W.coord.symm (ρ (Q ((Fin.snoc a ℓ : Fin (n + 1) → ℝ) i, 1))))
        (W.coord.symm (ρ (Q ((Fin.snoc a ℓ : Fin (n + 1) → ℝ) j, 1)))) := by
  obtain ⟨hc, hup, hline, hK⟩ := hS.left_spec hN
  have hmem : ∀ i, ρ (Q ((Fin.snoc a ℓ : Fin (n + 1) → ℝ) i, 1)) ∈
      halfFigure P W R N ∩ closedBall W.centre W.radius := fun i => by
    obtain ⟨-, h1, h2⟩ := hS.rect.top_mem hS.lt_outer.1 hline hNG hK hFG i
    obtain ⟨hG', hs⟩ := (hρ.mem _ ⟨h1, sphere_subset_closedBall h2, fun hb =>
      (hS.lt_outer.1.trans_eq (mem_sphere.1 h2).symm).not_gt (mem_ball.1 hb)⟩).1
    exact ⟨((Set.ext_iff.1 hNG _).2 ⟨hG', fun hb => (mem_sphere.1 hs).not_lt (mem_ball.1 hb)⟩).1,
      sphere_subset_closedBall hs⟩
  rw [hS.rect.linked_top_iff hS.lt_outer.1 hc hN.subset hup hline hNG inter_subset_right hK hρ hG
    hFG i j]
  exact hN.ball.linked_iff (hmem i) (hmem j)

end IsHalfSpread

/-- **Spreads good for two networks exist.** -/
theorem exists_halfSpread (P : Model D) {W : Disc X.carrier} (hW : W.centre 0 = 0)
    (hM : markSet X ∩ W.carrier ⊆ {W.centrePt}) {N N' : Network X} (h : IsHalfDiscPart P N W)
    (h' : IsHalfDiscPart P N' W)
    (hagree : Network.AgreeOn D.height N N' (P.reach W.openPart)ᶜ) :
    ∃ (R R' r₁ rb τ θ δ d₀ : ℝ) (Ψ : Plane → X.carrier) (F : Set Plane) (Q : ℝ × ℝ → Plane)
      (n : ℕ) (a : Fin n → ℝ) (ℓ β u₁ ε : ℝ) (Γ : ColumnChart X) (ρ : Plane → Plane),
      IsHalfSpread P W R R' r₁ rb τ θ δ d₀ Ψ F Q a ℓ β u₁ ε Γ ∧ d₀ < 1 ∧
        FitsHalfSpread P W R d₀ F N ∧ FitsHalfSpread P W R d₀ F N' ∧
        IsRingRetraction (halfFigure P W R N) W.centre W.radius r₁ ρ := by
  obtain ⟨R, hB, hB'⟩ := exists_halfBall hM h h'
  set c := W.centre with hc
  set r := W.radius with hr
  set G := halfFigure P W R N with hG
  set G' := halfFigure P W R N' with hG'
  have hGG' := halfFigure_sdiff_eq hB hB' hagree
  have hGc : IsClosed G := isClosed_halfFigure hB.target
  obtain ⟨r₁, ⟨hr₁, hr₁R⟩, ρ, hρ, hfin, hcross, hends⟩ := exists_halfRing hW h hB
  have hout : ∀ {z}, z ∈ G ∪ G' → z ∉ Metric.ball c r → z ∈ G := fun hz hzb =>
    hz.elim id fun hz' => ((Set.ext_iff.1 hGG' _).1 ⟨hz', hzb⟩).1
  have hsphere : ∀ p ∈ sphere c r₁, ∀ᶠ z in 𝓝 p, z ∈ G ∪ G' ↔ z ∈ G := fun p hp => by
    filter_upwards [((continuous_id.dist continuous_const).continuousAt).preimage_mem_nhds
      (Ioi_mem_nhds (hr₁.trans_eq (mem_sphere.1 hp).symm))] with z hz
    exact ⟨fun hzF => hout hzF fun hb => (show r < dist z c from hz).not_gt (mem_ball.1 hb),
      Or.inl⟩
  have hsub : (G ∪ G') ∩ sphere c r₁ ⊆ G ∩ sphere c r₁ := fun z hz =>
    ⟨(hsphere z hz.2).self_of_nhds.1 hz.1, hz.2⟩
  -- the sizes
  obtain ⟨d, hd, hdc⟩ := hB.exists_coupon_depth
  obtain ⟨d', hd', hdc'⟩ := hB'.exists_coupon_depth
  set d₀ := min d d' with hd₀
  have hd₀I : d₀ ∈ Ioo (1 / 2 : ℝ) 1 :=
    ⟨lt_min hd.1 hd'.1, (min_le_left _ _).trans_lt hd.2⟩
  set θ := 3 / 2 - d₀ with hθ
  set δ := min ((r₁ - r) / 2) ((R - r₁) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ (r₁ - r) / 2 := min_le_left _ _
  have hδ2 : δ ≤ (R - r₁) / 2 := min_le_right _ _
  set R' := (r₁ + R) / 2 with hR'
  set rb := (r + r₁) / 2 with hrb
  have hrb0 : 0 < rb := by linarith [W.radius_pos]
  have hθI : θ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hd₀I.2], by linarith [hd₀I.1]⟩
  obtain ⟨τ₀, hτ₀, hrect⟩ := exists_halfRect (F := G ∪ G')
    (hGc.union (isClosed_halfFigure hB'.target)) hW hrb0 (show rb < r₁ by linarith) hr₁
    (show r₁ < R' by linarith) hθI (hfin.subset (inter_subset_left.trans hsub))
    (fun p hp => by
      obtain ⟨γ, hγ0, hγs, hγd, η₀, hη₀, hloc⟩ := hcross p (hsub hp.1)
      refine ⟨γ, hγ0, hγs, hγd, η₀, hη₀, fun η hη => ?_⟩
      filter_upwards [hloc η hη, hsphere p hp.1.2] with z hz hzF using hzF.trans hz)
    (fun e he he0 => by
      filter_upwards [hends e he he0, hsphere e he] with z hz hzF _ hmem using hz (hzF.1 hmem))
  obtain ⟨τ₁, hτ₁, hfold⟩ := exists_isFold P W hW (R := R') (R' := R)
    (by linarith [W.radius_pos]) (by linarith) hB.target
  obtain ⟨τ, hτ, hτlt⟩ := exists_between (lt_min hτ₀ (lt_min hτ₁ (sub_pos.2
    (show r₁ < R' by linarith))))
  obtain ⟨hτ₀', hτ₁', hτR⟩ :
      τ < τ₀ ∧ τ < τ₁ ∧ τ < R' - r₁ := by simpa using hτlt
  obtain ⟨Ψ, hΨ⟩ := hfold τ ⟨hτ, hτ₁'⟩ θ hθI rb δ hrb0 hδ0 (by linarith)
  obtain ⟨σ, hσ, hsign⟩ := hΨ.drawing.exists_sign X.orientation
  obtain ⟨U, Q, n, a, ℓ, β, u₁, ε, hQ, harea⟩ := hrect τ ⟨hτ, hτ₀'⟩ σ hσ
  obtain ⟨Γ, hdom, hΓ⟩ := exists_columnChart_comp (isOpen_foldDomain _ _ _) hΨ.drawing
    hΨ.mapsTo_interior hsign hQ.isOpen hQ.rect_subset hQ.contDiffOn hQ.injOn hQ.mapsTo harea
  refine ⟨R, R', r₁, rb, τ, θ, δ, d₀, Ψ, G ∪ G', Q, n, a, ℓ, β, u₁, ε, Γ, ρ,
    ⟨hW, hΨ, hdom.symm ▸ hQ, hΓ, hδ0.le, by linarith, by linarith, by linarith, by linarith, hτ,
      hd₀I.1, by linarith [hd₀I.1]⟩, hd₀I.2,
    ⟨hB, h, fun e he q hq => (min_le_left _ _).trans_lt (hdc e he q hq), subset_union_left,
      fun z hz => hout hz.1 hz.2⟩,
    ⟨hB', h', fun e he q hq => (min_le_right _ _).trans_lt (hdc' e he q hq), subset_union_right,
      fun z hz => ((Set.ext_iff.1 hGG' z).2 ⟨hout hz.1 hz.2, hz.2⟩).1⟩, hρ⟩

/-- **The chart of two networks nice in a half disc.** -/
theorem exists_halfChart (P : Model D) {W : Disc X.carrier} (hW : W.centre 0 = 0)
    (hM : markSet X ∩ W.carrier ⊆ {W.centrePt}) {N N' : Network X} (h : IsHalfDiscPart P N W)
    (h' : IsHalfDiscPart P N' W)
    (hagree : Network.AgreeOn D.height N N' (P.reach W.openPart)ᶜ)
    (hiff : ∀ p ∈ P.push ⁻¹' N.trace ∩ W.rim, ∀ p' ∈ P.push ⁻¹' N.trace ∩ W.rim,
      Net.Linked (P.push ⁻¹' N.trace) W p p' ↔ Net.Linked (P.push ⁻¹' N'.trace) W p p') :
    ∃ (Γ : ColumnChart X) (n m : ℕ) (a : Fin n → ℝ) (b : Fin m → ℝ) (ℓ : ℝ) (src tgt : Mod C A),
      IsHalfStrip Γ N a b ℓ src tgt ∧ IsHalfStrip Γ N' a b ℓ src tgt ∧
      (∀ β, HasFieldIn Γ N β ↔ HasFieldIn Γ N' β) ∧
      Network.AgreeOn D.height N N' (Γ '' openSquare)ᶜ ∧
      ∀ i j, ((a j, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' N.trace ∩ unitSquare) (a i, 1) ↔
        (a j, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' N'.trace ∩ unitSquare) (a i, 1)) := by
  obtain ⟨R, R', r₁, rb, τ, θ, δ, d₀, Ψ, F, Q, n, a, ℓ, β, u₁, ε, Γ, ρ, hS, hd₀, hN, hN', hρ⟩ :=
    exists_halfSpread P hW hM h h' hagree
  have hC := hS.isHalfChart hN
  have hC' := hS.isHalfChart hN'
  have hNN' := halfFigure_sdiff_eq hN.ball hN'.ball hagree
  have hG : IsClosed (halfFigure P W R N) := isClosed_halfFigure hN.ball.target
  obtain ⟨m, b, hbm, hbI, hbℓ, hbr, hm2, hm1⟩ :=
    exists_halfBottom (X := X) (W := W) hC.mem_line hC.mem_leg
  obtain ⟨src, tgt, hst, hno, hlab⟩ := hC.exists_modules
  obtain ⟨src', tgt', hst', hno', hlab'⟩ := hC'.exists_modules
  obtain ⟨rfl, rfl⟩ : src' = src ∧ tgt' = tgt := by
    by_cases hb : ∃ e, X.bdryPt e = W.centrePt
    · obtain ⟨e, he⟩ := hb
      exact ⟨(hst' e he).1.symm.trans (hst e he).1, (hst' e he).2.symm.trans (hst e he).2⟩
    obtain ⟨tc, htc, hetc⟩ := hC.centre
    have htI : tc ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [htc.1], by linarith [htc.2]⟩
    have hcb : W.centrePt ∈ (𝓡∂ 2).boundary X.carrier := W.isBoundaryPoint_centrePt_iff.2 hW
    have hy : P.proj (Γ (ℓ, tc)) = W.centrePt := by rw [hetc, (P.push_boundary _ hcb).2]
    have hnone : ∀ {M : Network X}, IsHalfChart P W R Γ M a ℓ β →
        tc ∉ fieldSpan Γ M ℓ ∧ ¬ FieldBelow Γ M ℓ tc := fun hCM =>
      ⟨fun ⟨c, e, hk, hcov⟩ => hb ⟨e, (hCM.field_spec hk hcov.1).1⟩,
        fun ⟨c, e, u, hk, hcov, _⟩ => hb ⟨e, (hCM.field_spec hk hcov.1).1⟩⟩
    let y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt) :=
      ⟨W.centrePt, hcb, fun ⟨e, he⟩ => hb ⟨e, he⟩⟩
    have hsrc : src' = src :=
      ((hlab' tc htI (hnone hC').1 y hy).2 (hnone hC').2).symm.trans
        ((hlab tc htI (hnone hC).1 y hy).2 (hnone hC).2)
    exact ⟨hsrc, (hno' hb).symm.trans (hsrc.trans (hno hb))⟩
  refine ⟨Γ, n + 1, m, Fin.snoc a ℓ, b, ℓ, src', tgt',
    hC.isHalfStrip hbm hbI hbℓ hbr hm2 hm1 hst hno hlab
      (fun x hx hlt => hS.exists_linked_top hN hρ rfl hx hlt),
    hC'.isHalfStrip hbm hbI hbℓ hbr hm2 hm1 hst hno hlab'
      (fun x hx hlt => hS.exists_linked_top hN' hρ hNN' hx hlt), fun e => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨c, hc, hin⟩
    exact hC'.exists_field (hC.field_spec hc hin).1
  · rintro ⟨c, hc, hin⟩
    exact hC.exists_field (hC'.field_spec hc hin).1
  · refine agreeOn_compl_of_halfDisc h h' hN.ball hN'.ball hagree hd₀ (fun M hM c q hq hin => ?_)
      fun M hM x hx hin hout => ?_
    · have hf : FitsHalfSpread P W R d₀ F M := by rcases hM with rfl | rfl <;> assumption
      have hc := hf.coupon_subset hq hin
      exact ⟨hS.coupon_inside hf hc (mem_image_of_mem _ hq), hf.coupon c hc q hq⟩
    · have hf : FitsHalfSpread P W R d₀ F M := by rcases hM with rfl | rfl <;> assumption
      exact not_le.1 fun hle => hout (hS.mem_square hf hx hin hle)
  · intro i j
    rw [hS.linked_top_iff hN hρ rfl hG hN.sdiff_subset,
      hS.linked_top_iff hN' hρ hNN' hG hN.sdiff_subset]
    have hrim : ∀ i, W.coord.symm (ρ (Q ((Fin.snoc a ℓ : Fin (n + 1) → ℝ) i, 1))) ∈
        P.push ⁻¹' N.trace ∩ W.rim := fun i => by
      obtain ⟨-, -, hline, hK⟩ := hS.left_spec hN
      obtain ⟨-, h1, h2⟩ := hS.rect.top_mem hS.lt_outer.1 hline rfl hK hN.sdiff_subset i
      obtain ⟨hp, hs⟩ := (hρ.mem _ ⟨h1, sphere_subset_closedBall h2, fun hb =>
        (hS.lt_outer.1.trans_eq (mem_sphere.1 h2).symm).not_gt (mem_ball.1 hb)⟩).1
      obtain ⟨he, hsrc⟩ := hN.ball.coord_symm_spec hp.1
      exact ⟨hp.2, hsrc, show W.coord _ ∈ _ from he.symm ▸ hs⟩
    exact hiff _ (hrim i) _ (hrim j)

end DefectTQFT.FRS

end
