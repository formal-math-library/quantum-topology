/-
The meridians of an edge of a drawn ribbon graph are homologous.
-/
import Canon.Bridge.Proofs.CGP.GraphTriple
import Canon.Bridge.Proofs.CGP.State.Cobordism.StrandMeridian
import Canon.Bridge.Proofs.CGP.State.Value.Crossing
import Canon.Lemmas.RibbonGraph.Edge
import Canon.Other.Proofs.Lemmas.Manifold.Graph.MeridianUnique

/-!
# The meridians of an edge

A meridian disc of an edge may pass through an end of the edge on a coupon, tangent to the base of
the coupon. Moved a little along its third coordinate it crosses the edge at an inner point, where
it is one of the meridians of the strand of the edge. So any two meridians of an edge of a drawn
graph are homologous in the complement of the graph.

## Main results

* `RibbonGraphB.InManifold.Drawing.loopHomologyClass_eq_of_isMeridian`
-/

open CategoryTheory MonoidalCategory Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonGraphB.InManifold.Drawing

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

omit [IsManifold (𝓡 3) ∞ M] in
private theorem mem_disc {z : Circle} : (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (Circle.norm_coe z).le

/-- The point of space over a point of the plane at a height. -/
private def above (z : ℝ) (w : ℂ) : ℝ × ℝ × ℝ := (w.re, w.im, z)

omit [IsManifold (𝓡 3) ∞ M] in
private theorem continuous_above : Continuous fun p : ℝ × ℂ => above p.1 p.2 := by
  unfold above
  fun_prop

/-- Nearby heights keep the disc in an open set that contains it. -/
private theorem eventually_disc {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) {K : Set ℂ}
    (hK : IsCompact K) (h : ∀ w ∈ K, above 0 w ∈ N) :
    ∀ᶠ z in 𝓝 (0 : ℝ), ∀ w ∈ K, above z w ∈ N :=
  hK.eventually_forall_of_forall_eventually (P := fun z w => above z w ∈ N) fun w hw =>
    continuous_above.continuousAt.eventually_mem (hN.mem_nhds (h w hw))

/-- A strand is given by its ribbon. -/
private theorem strandRibbon_injective {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (R : D.Realisation) {κ : Type*}
    {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type*}
    (Lab : D.graph.Labelling κ Coupon) {ψ : ℝ × ℝ × ℝ → M} {V : Set (ℝ × ℝ × ℝ)}
    (hψ : IsEmbeddingOn (𝓡 3) ψ V) (hV : D.support ⊆ V) :
    Function.Injective (R.strandRibbon Lab hψ hV D.not_isFree_empty) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl ((Diagram.Realisation.loopIndex D).injective (Subtype.ext h))
  · exact absurd (((congrArg D.graph.annular h).symm.trans
      (Diagram.Realisation.loopIndex D a).2).symm.trans (Diagram.Realisation.edgeIndex D b).2)
      (by simp)
  · exact absurd (((congrArg D.graph.annular h).trans
      (Diagram.Realisation.loopIndex D b).2).symm.trans (Diagram.Realisation.edgeIndex D a).2)
      (by simp)
  · exact congrArg Sum.inr ((Diagram.Realisation.edgeIndex D).injective (Subtype.ext h))

/-- The graph read near a point in a chart of space about it. -/
private theorem exists_reading (P : Drawing C o) {β : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}
    (hN : IsOpen N) (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ β N)
    (hpos : ∀ p ∈ N,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o β p)
    (h0N : (0 : ℝ × ℝ × ℝ) ∈ N) {p : ℝ × ℝ × ℝ} (hp : p ∈ P.nhd) (hχ : P.chart p = β 0) :
    ∃ (W : Set (ℝ × ℝ × ℝ)) (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), IsOpen W ∧ p ∈ W ∧ g p = 0 ∧
      ContDiffOn ℝ ∞ g W ∧ Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β 0) ∧
      ∀ q ∈ W, q ∈ P.nhd ∧ g q ∈ N ∧ ‖(⟨(g q).1, (g q).2.1⟩ : ℂ)‖ < 1 ∧ β (g q) = P.chart q ∧
        ∀ v : ℝ × ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart q v =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β (g q) (fderiv ℝ g q v) := by
  have hβat : ∀ q ∈ N, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β q := fun q hq =>
    (hβ.contMDiffAt (hN.mem_nhds hq)).mdifferentiableAt (by simp)
  obtain ⟨A, hA, -⟩ := hpos 0 h0N
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β 0) := by
    rw [show ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β 0) = ⇑A from funext fun z => (hA z).symm]
    exact A.bijective
  have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ β 0 :=
    _root_.Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ × ℝ × ℝ)))
      (eventually_of_mem (hN.mem_nhds h0N) fun q hq => hβ.contMDiffAt (hN.mem_nhds hq)) hbij
  set L := hl.localInverse
  set g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := L ∘ P.chart
  have hg0 : g p = 0 := by
    show L (P.chart p) = 0
    rw [hχ]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  set W₁ : Set (ℝ × ℝ × ℝ) := P.nhd ∩ P.chart ⁻¹' L.source
  have hW₁ : IsOpen W₁ := P.continuousOn_chart.isOpen_inter_preimage P.isOpen_nhd L.open_source
  have hgs : ContDiffOn ℝ ∞ g W₁ := fun q hq =>
    (contMDiffAt_iff_contDiffAt.1 ((L.contMDiffOn_toFun.contMDiffAt
      (L.open_source.mem_nhds hq.2)).comp q
      (P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds hq.1)))).contDiffWithinAt
  set W := W₁ ∩ g ⁻¹' (N ∩ Metric.ball 0 (1 / 4))
  have hW : IsOpen W := hgs.continuousOn.isOpen_inter_preimage hW₁ (hN.inter Metric.isOpen_ball)
  refine ⟨W, g, hW, ⟨⟨hp, by rw [mem_preimage, hχ]; exact hl.localInverse_mem_source⟩,
      by rw [mem_preimage, hg0]; exact ⟨h0N, by simp⟩⟩, hg0,
    hgs.mono inter_subset_left, hbij, fun q hq => ?_⟩
  have hback : ∀ q ∈ W, β (g q) = P.chart q := fun q hq => hl.localInverse_right_inv hq.1.2
  refine ⟨hq.1.1, hq.2.1, ?_, hback q hq, fun v => ?_⟩
  · have h := mem_ball_zero_iff.1 hq.2.2
    rw [Prod.norm_def, max_lt_iff, Prod.norm_def, max_lt_iff] at h
    calc ‖(⟨(g q).1, (g q).2.1⟩ : ℂ)‖ ≤ |(g q).1| + |(g q).2.1| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ < 1 := by simp only [Real.norm_eq_abs] at h; linarith [h.1, h.2.1]
  · have hev : P.chart =ᶠ[𝓝 q] β ∘ g :=
      eventually_of_mem (hW.mem_nhds hq) fun q' hq' => (hback q' hq').symm
    rw [hev.mfderiv_eq, mfderiv_comp q (hβat _ hq.2.1) (mdifferentiableAt_iff_differentiableAt.2
      ((hgs.contDiffAt (hW₁.mem_nhds hq.1)).differentiableAt (by simp))), mfderiv_eq_fderiv]
    rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The boundary of a disc that avoids a set all the way up to a height, where the disc meets the
set in one point, is homotopic there to the boundary of a disc centred at that point. -/
private theorem exists_centred {K : Set M} {β : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}
    (hβ : ContinuousOn β N) {z₀ : ℝ} {w₀ : ℂ} (hw₀ : ‖w₀‖ < 1)
    (hN₀ : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, above z₀ w ∈ N)
    (hrim : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ z : Circle, above (σ * z₀) z ∈ N ∧ β (above (σ * z₀) z) ∉ K)
    (hone : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, β (above z₀ w) ∈ K → w = w₀)
    {μ : C(Circle, ↥Kᶜ)} (hμ : ∀ z : Circle, (μ z : M) = β ((z : ℂ).re, (z : ℂ).im, 0)) :
    ∃ (kk : ℝ) (δ : C(Circle, ↥Kᶜ)), 0 < kk ∧
      (∀ z : Circle, (δ z : M) = β (above z₀ w₀ + (z : ℂ).re • ((kk, 0, 0) : ℝ × ℝ × ℝ) +
        (z : ℂ).im • ((0, kk, 0) : ℝ × ℝ × ℝ))) ∧
      (∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 →
        above z₀ w₀ + x • ((kk, 0, 0) : ℝ × ℝ × ℝ) + y • ((0, kk, 0) : ℝ × ℝ × ℝ) ∈ N ∧
        (β (above z₀ w₀ + x • ((kk, 0, 0) : ℝ × ℝ × ℝ) + y • ((0, kk, 0) : ℝ × ℝ × ℝ)) ∈ K →
          x = 0 ∧ y = 0)) ∧
      Canon.loopHomologyClass μ = Canon.loopHomologyClass δ := by
  set rad : ℝ → ℝ := fun σ => 1 - σ * ‖w₀‖ with hrad
  have hr : ∀ σ ∈ Icc (0 : ℝ) 1, 0 < rad σ := fun σ hσ => by
    have := (mul_le_of_le_one_left (norm_nonneg w₀) hσ.2).trans_lt hw₀
    simp only [hrad]
    linarith
  have hin : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      (σ : ℂ) * w₀ + (rad σ : ℂ) * w ∈ Metric.closedBall (0 : ℂ) 1 := fun σ hσ w hw => by
    rw [mem_closedBall_zero_iff] at hw ⊢
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hσ.1,
      Real.norm_of_nonneg (hr σ hσ).le]
    nlinarith [hw, hr σ hσ, show rad σ = 1 - σ * ‖w₀‖ from rfl]
  have hoff₂ : ∀ p : unitInterval × Circle,
      β (above z₀ ((p.1.1 : ℂ) * w₀ + (rad p.1.1 : ℂ) * p.2)) ∈ Kᶜ := fun p hm => by
    have e1 := hone _ (hin _ p.1.2 _ mem_disc) hm
    have e2 : (rad p.1.1 : ℂ) * p.2 = ((1 - p.1.1 : ℝ) : ℂ) * w₀ := by
      push_cast
      linear_combination e1
    have e3 := congrArg norm e2
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2), Real.norm_of_nonneg (hr _ p.1.2).le] at e3
    simp only [hrad] at e3
    nlinarith
  have hc₂ : Continuous fun p : unitInterval × Circle =>
      β (above z₀ ((p.1.1 : ℂ) * w₀ + (rad p.1.1 : ℂ) * p.2)) :=
    hβ.comp_continuous (by simp only [hrad, above]; fun_prop)
      fun p => hN₀ _ (hin _ p.1.2 _ mem_disc)
  let F₂ : C(unitInterval × Circle, ↥Kᶜ) := ⟨fun p => ⟨_, hoff₂ p⟩, hc₂.subtype_mk _⟩
  have hc₁ : Continuous fun p : unitInterval × Circle => β (above (p.1.1 * z₀) p.2) :=
    hβ.comp_continuous (by simp only [above]; fun_prop) fun p => (hrim _ p.1.2 p.2).1
  let F₁ : C(unitInterval × Circle, ↥Kᶜ) :=
    ⟨fun p => ⟨_, (hrim _ p.1.2 p.2).2⟩, hc₁.subtype_mk _⟩
  let δ : C(Circle, ↥Kᶜ) :=
    ⟨fun z => F₂ (1, z), F₂.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let δ₀ : C(Circle, ↥Kᶜ) :=
    ⟨fun z => F₂ (0, z), F₂.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hadd : ∀ w : ℂ, above z₀ w₀ + w.re • ((1 - ‖w₀‖, 0, 0) : ℝ × ℝ × ℝ) +
      w.im • ((0, 1 - ‖w₀‖, 0) : ℝ × ℝ × ℝ) =
        above z₀ (((1 : ℝ) : ℂ) * w₀ + (rad 1 : ℂ) * w) := fun w => by
    simp [above, hrad, mul_comm]
  refine ⟨1 - ‖w₀‖, δ, sub_pos.2 hw₀, fun z => ?_, fun x y hxy => ?_, ?_⟩
  · rw [hadd]
    rfl
  · have hw : (⟨x, y⟩ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_one, Complex.normSq_mk]
      linarith
    rw [show above z₀ w₀ + x • ((1 - ‖w₀‖, 0, 0) : ℝ × ℝ × ℝ) +
      y • ((0, 1 - ‖w₀‖, 0) : ℝ × ℝ × ℝ) = _ from hadd ⟨x, y⟩]
    have h1 := hin 1 (by simp) _ hw
    refine ⟨hN₀ _ h1, fun hm => ?_⟩
    have e := hone _ h1 hm
    rw [Complex.ofReal_one, one_mul, add_eq_left, mul_eq_zero, Complex.ofReal_eq_zero] at e
    have e' := e.resolve_left (hr 1 (by simp)).ne'
    exact ⟨congrArg Complex.re e', congrArg Complex.im e'⟩
  · refine (Canon.loopHomologyClass_eq_of_homotopic (γ' := δ₀) ⟨
      { toFun := F₁
        continuous_toFun := F₁.continuous
        map_zero_left := fun z => Subtype.ext ?_
        map_one_left := fun z => Subtype.ext ?_ }⟩).trans
      (Canon.loopHomologyClass_eq_of_homotopic ⟨
      { toFun := F₂
        continuous_toFun := F₂.continuous
        map_zero_left := fun z => rfl
        map_one_left := fun z => rfl }⟩)
    · show β (above (0 * z₀) z) = (μ z : M)
      rw [hμ, zero_mul]
      rfl
    · show β (above (1 * z₀) z) = β (above z₀ (((0 : ℝ) : ℂ) * w₀ + (rad 0 : ℂ) * z))
      simp [hrad]

/-- **A meridian is homologous to the boundary of a flat disc of some chart** that crosses the
edge at an inner parameter of its ribbon. -/
private theorem exists_crossingDisc [T2Space M] (P : Drawing C o) {e : Set M}
    {μ : C(Circle, ↥(P.graph.support)ᶜ)} (h : P.graph.IsMeridian e μ) :
    ∃ (ρ : Fin P.diagram.graph.ribbons) (t : ℝ), P.edge ρ = e ∧ t ∈ Icc (0 : ℝ) 1 ∧
      (P.diagram.graph.annular ρ = true ∨ t ∈ Ioo (0 : ℝ) 1) ∧
      ∃ (N : Set (ℝ × ℝ × ℝ)) (β : ℝ × ℝ × ℝ → M) (q u v w : ℝ × ℝ × ℝ)
        (δ : C(Circle, ↥(P.graph.support)ᶜ)),
        IsOpen N ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ β N ∧ InjOn β N ∧
        (∀ p ∈ N,
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o β p) ∧
        q ∈ N ∧ β q = P.chart (P.diagram.strand ρ t) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart (P.diagram.strand ρ t)
          (P.diagram.dirVel ρ t) : EuclideanSpace ℝ (Fin 3)) =
            mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β q w ∧
        0 < det3 u v w ∧
        (∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → q + x • u + y • v ∈ N ∧
          (β (q + x • u + y • v) ∈ P.graph.support → x = 0 ∧ y = 0)) ∧
        (∀ z : Circle, (δ z : M) = β (q + (z : ℂ).re • u + (z : ℂ).im • v)) ∧
        Canon.loopHomologyClass μ = Canon.loopHomologyClass δ := by
  set D := P.diagram
  obtain ⟨N, β, hN, hdiscN, hβ, hinj, hpos, hmeet, ⟨X, a, ν, he, h0e, ha, hmem⟩, hμ⟩ := h
  obtain ⟨⟨p, τ, n, Y⟩, ⟨ρ, s, hs, k, hk, b, -, c, hz⟩, himage⟩ := hmem
  obtain ⟨rfl, rfl, -, -⟩ : p = D.strand ρ s ∧
      τ = (k * outward (D.graph.dir ρ)) • deriv (D.strand ρ) s ∧
      n = b • D.framing ρ s + c • deriv (D.strand ρ) s ∧ Y = D.colouring.ribbon ρ := by
    simpa [Prod.ext_iff] using hz
  have hχ : P.chart (D.strand ρ s) = β 0 := congrArg Sigma.fst himage
  have hsec : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart (D.strand ρ s)
      ((k * outward (D.graph.dir ρ)) • deriv (D.strand ρ) s) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β 0 a :=
    congrArg (fun q : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C =>
      (q.2.1 : EuclideanSpace ℝ (Fin 3))) himage
  have hedge : P.edge ρ = e := by
    obtain ⟨σ, hσ, -⟩ := P.isEdge_iff.1 he
    rw [← hσ]
    exact congrArg P.edge (P.eq_of_mem_edge (x := β 0) ⟨_, ⟨s, hs, rfl⟩, hχ⟩
      (by rw [hσ]; exact h0e))
  have h0N : (0 : ℝ × ℝ × ℝ) ∈ N := hdiscN 0 (by simp)
  obtain ⟨W₀, g, hW₀, hpW₀, hg0, hgs, hbij, hread⟩ :=
    exists_reading P hN hβ hpos h0N (P.strand_mem_nhd ρ hs) hχ
  set f : ℝ × ℝ × ℝ → ℝ := fun q => (g q).2.2 with hf
  set π₃ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hfd : ∀ q ∈ W₀, ∀ v, fderiv ℝ f q v = (fderiv ℝ g q v).2.2 := fun q hq v =>
    DFunLike.congr_fun (π₃.hasFDerivAt.comp q
      ((hgs.contDiffAt (hW₀.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt).fderiv v
  have hsupp : ∀ q ∈ D.support, P.chart q ∈ P.graph.support := fun q hq => by
    rw [P.support_graph]
    exact mem_image_of_mem _ hq
  have honly : ∀ q ∈ W₀ ∩ D.support, f q = 0 → q = D.strand ρ s := fun q ⟨hq, hqD⟩ hfq => by
    obtain ⟨hqn, -, hn, hb, -⟩ := hread q hq
    have e1 : above 0 (⟨(g q).1, (g q).2.1⟩ : ℂ) = g q := Prod.ext rfl (Prod.ext rfl hfq.symm)
    have h2 := hmeet _ (mem_closedBall_zero_iff.2 hn.le) (by
      show β (above 0 _) ∈ _
      rw [e1, hb]
      exact hsupp q hqD)
    have h3 : g q = 0 := by
      rw [← e1, h2]
      rfl
    exact P.injOn_chart hqn (P.strand_mem_nhd ρ hs) (by rw [hχ, ← hb, h3])
  have hd : 0 < fderiv ℝ f (D.strand ρ s) (D.dirVel ρ s) := by
    have hv : fderiv ℝ g (D.strand ρ s) ((k * outward (D.graph.dir ρ)) • deriv (D.strand ρ) s) = a :=
      hbij.1 (by
        have h1 := (hread _ hpW₀).2.2.2.2 ((k * outward (D.graph.dir ρ)) • deriv (D.strand ρ) s)
        rw [hg0] at h1
        exact h1.symm.trans hsec)
    rw [← smul_smul, map_smul] at hv
    rw [hfd _ hpW₀]
    have h3 : k * (fderiv ℝ g (D.strand ρ s) (D.dirVel ρ s)).2.2 = a.2.2 :=
      congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hv
    exact pos_of_mul_pos_right (h3 ▸ ha) hk.le
  obtain ⟨W, hW, hWW₀, hpW, hcross⟩ := D.exists_inner_crossing D.not_isFree_empty hs hW₀ hpW₀
    (f := f) (π₃.contDiff.comp_contDiffOn hgs :) (by show (g _).2.2 = 0; rw [hg0]; rfl) hd honly
  -- levels near the disc
  have hScl : ∀ {K : Set (ℝ × ℝ × ℝ)}, IsCompact K → K ⊆ P.nhd → IsClosed (P.chart '' K) :=
    fun hK hKn => (hK.image_of_continuousOn (P.continuousOn_chart.mono hKn)).isClosed
  have hDc : IsCompact D.support :=
    (isCompact_iUnion fun r => isCompact_Icc.image (D.strand_contDiff r).continuous).union
      (isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image
        (D.plaque_contDiff c).continuous)
  have hev₁ := eventually_disc hN (isCompact_closedBall (0 : ℂ) 1) hdiscN
  have hev₂ := eventually_disc (hβ.continuousOn.isOpen_inter_preimage hN
      (hScl (hDc.diff hW) (sdiff_subset.trans P.support_subset_nhd)).isOpen_compl)
    (isCompact_closedBall (0 : ℂ) 1) fun w hw => ⟨hdiscN w hw, fun ⟨q, hq, hqe⟩ => hq.2 (by
      have hwβ : above 0 w = 0 := by
        rw [hmeet w hw (by
          show β (above 0 w) ∈ _
          rw [← hqe]
          exact hsupp q hq.1)]
        rfl
      have : q = D.strand ρ s := P.injOn_chart (P.support_subset_nhd hq.1)
        (P.strand_mem_nhd ρ hs) (by rw [hqe, hwβ, hχ])
      rwa [this])⟩
  have hev₃ := eventually_disc (hβ.continuousOn.isOpen_inter_preimage hN
      (hScl hDc P.support_subset_nhd).isOpen_compl)
    (isCompact_sphere (0 : ℂ) 1) fun w hw => by
      obtain ⟨z, rfl⟩ : ∃ z : Circle, (z : ℂ) = w := ⟨⟨w, hw⟩, rfl⟩
      refine ⟨hdiscN _ mem_disc, fun hm => ?_⟩
      rw [← P.support_graph] at hm
      exact Circle.coe_ne_zero z (hmeet _ mem_disc hm)
  obtain ⟨η, hη, hηev⟩ := Metric.eventually_nhds_iff.1 (hev₁.and (hev₂.and hev₃))
  obtain ⟨t, ht, hint, htW, hfη, hgrow, huniq⟩ := hcross η hη
  obtain ⟨-, hq₀N, hw₀, hq₀β, hq₀v⟩ := hread _ (hWW₀ htW)
  set q₀ := D.strand ρ t
  set z₀ := f q₀
  have hz₀ : ∀ σ ∈ Icc (0 : ℝ) 1, dist (σ * z₀) 0 < η := fun σ hσ => by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hσ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hσ.2).trans_lt hfη
  have hone : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, β (above z₀ w) ∈ P.graph.support →
      w = (⟨(g q₀).1, (g q₀).2.1⟩ : ℂ) := by
    intro w hw hm
    have hev := hηev (by simpa using hz₀ 1 (by simp) : dist z₀ 0 < η)
    rw [P.support_graph] at hm
    obtain ⟨q, hq, hqe⟩ := hm
    have hqW : q ∈ W := by
      by_contra hqW
      exact (hev.2.1 w hw).2 ⟨q, ⟨hq, hqW⟩, hqe⟩
    obtain ⟨-, hgN, -, hb, -⟩ := hread q (hWW₀ hqW)
    have hgq : g q = above z₀ w := hinj hgN (hev.1 w hw) (by rw [hb, hqe])
    have hfq : f q = f q₀ := by
      show (g q).2.2 = z₀
      rw [hgq]
      rfl
    obtain rfl := huniq q ⟨hqW, hq⟩ hfq
    exact Complex.ext (congrArg Prod.fst hgq).symm
      (congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) hgq).symm
  obtain ⟨kk, δ, hkk, hδ, hdisc, hclass⟩ := exists_centred (K := P.graph.support)
    hβ.continuousOn hw₀ (hηev (by simpa using hz₀ 1 (by simp) : dist z₀ 0 < η)).1
    (fun σ hσ z => ⟨(hηev (hz₀ σ hσ)).1 _ mem_disc, fun hm =>
      ((hηev (hz₀ σ hσ)).2.2 _ z.2).2 (P.support_graph ▸ hm)⟩) hone hμ
  rw [hfd _ (hWW₀ htW)] at hgrow
  exact ⟨ρ, t, hedge, ht, hint, N, β, g q₀, (kk, 0, 0), (0, kk, 0),
    fderiv ℝ g q₀ (D.dirVel ρ t), δ, hN, hβ, hinj, hpos, hq₀N, hq₀β, hq₀v _,
    by simp only [det3]; ring_nf; positivity, hdisc, hδ, hclass⟩

open Canon in
/-- Every meridian of an edge is homologous to a meridian of its strand. -/
private theorem exists_meridianLoop [T2Space M] (P : Drawing C o) (R : P.diagram.Realisation)
    {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (Lab : P.diagram.graph.Labelling κ Coupon)
    (U : EmbeddedRibbonGraph κ Coupon (𝓡 3) M)
    (hU : U = (R.embedded Lab P.isEmbeddingOn P.support_subset_nhd
      P.diagram.not_isFree_empty).1)
    {e : Set M} {μ : C(Circle, ↥(P.graph.support)ᶜ)} (h : P.graph.IsMeridian e μ)
    (i : C(↥(P.graph.support)ᶜ, ↥U.imageᶜ)) (hi : ∀ y, (i y : M) = y) :
    ∃ (s : U.Strand) (ν : C(Circle, ↥U.imageᶜ)),
      (∀ t, U.curve s t ∈ e ∨ t ∉ Icc (0 : ℝ) 1) ∧
      IsMeridianLoop o.toOther U.image (U.curve s) (U.domain s) ν ∧
      loopHomologyClass (i.comp μ) = loopHomologyClass ν := by
  obtain ⟨ρ, t, hedge, ht, hint, N, β, q, u, v, w, δ, hN, hβ, hinj, hpos, hqN, hqβ, hvel, hdet,
    hdisc, hδ, hclass⟩ := exists_crossingDisc P h
  subst hU
  have himg : (R.embedded Lab P.isEmbeddingOn P.support_subset_nhd
      P.diagram.not_isFree_empty).1.image = P.graph.support :=
    (R.image_embedded Lab P.isEmbeddingOn _ _).trans P.support_graph.symm
  obtain ⟨s, t', ht', hs, htp⟩ := R.exists_strand_embedded Lab P.isEmbeddingOn
    P.support_subset_nhd P.diagram.not_isFree_empty ρ ht
  have ht'' : t' ∈ interior ((R.embedded Lab P.isEmbeddingOn P.support_subset_nhd
      P.diagram.not_isFree_empty).1.domain s) := by
    rcases s with j | j
    · simp [EmbeddedRibbonGraph.domain]
    · have hann : P.diagram.graph.annular ρ = false :=
        hs ▸ (Diagram.Realisation.edgeIndex P.diagram j).2
      rcases hint with h | h
      · simp [hann] at h
      refine mem_of_subset_of_mem (interior_maximal Ioo_subset_Icc_self isOpen_Ioo) ?_
      show t' ∈ Ioo (0 : ℝ) 1
      rw [← dirParam_dirParam (P.diagram.graph.dir ρ) t', htp]
      exact dirParam_mem_Ioo h
  obtain ⟨ν, hν, hν'⟩ := EmbeddedRibbonGraph.exists_isMeridianLoop_of_chart _ (o := o) hN hβ hinj
    hpos ht'' (p := q) (u := u) (v := v) (w := w) hqN
    (by rw [R.curve_embedded, hs, htp, hqβ]) one_pos
    (by
      rw [one_smul]
      have hv := R.velocity_embedded Lab P.isEmbeddingOn P.support_subset_nhd
        P.diagram.not_isFree_empty ht'
      rw [hs, htp] at hv
      exact hv.trans hvel)
    hdet (fun x y hxy => (hdisc x y hxy).1)
    (fun x y hxy hm => (hdisc x y hxy).2 (himg ▸ hm)) (γ := i.comp δ)
    fun z => (hi _).trans (hδ z)
  refine ⟨s, ν, fun u => ?_, hν, ?_⟩
  · by_cases hu : u ∈ Icc (0 : ℝ) 1
    · refine Or.inl ?_
      rw [R.curve_embedded, hs, ← hedge]
      exact ⟨_, ⟨_, dirParam_mem_Icc hu, rfl⟩, rfl⟩
    · exact Or.inr hu
  · rw [← hν', ← singularHomologyMap_loopHomologyClass, hclass,
      singularHomologyMap_loopHomologyClass]

/-- **The meridians of an edge of a drawn graph are homologous** in the complement of the
graph. -/
theorem loopHomologyClass_eq_of_isMeridian [T2Space M] (P : Drawing C o) {e : Set M}
    {μ μ' : C(Circle, ↥(P.graph.support)ᶜ)} (h : P.graph.IsMeridian e μ)
    (h' : P.graph.IsMeridian e μ') :
    Canon.loopHomologyClass μ = Canon.loopHomologyClass μ' := by
  obtain ⟨R⟩ := P.diagram.exists_realisation
  -- labels without meaning
  let Lab : P.diagram.graph.Labelling Unit (fun _ _ => Unit) :=
    { col := fun _ => ()
      lab := fun c => ⟨(P.diagram.graph.legs c false).map fun b =>
          ((), P.diagram.graph.upward b true),
        (P.diagram.graph.legs c true).map fun b => ((), P.diagram.graph.upward b false), ()⟩
      bottom_eq := fun _ => rfl
      top_eq := fun _ => rfl }
  set U := (R.embedded Lab P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty).1
  have himg : U.image = P.graph.support :=
    (R.image_embedded Lab P.isEmbeddingOn _ _).trans P.support_graph.symm
  let i : C(↥(P.graph.support)ᶜ, ↥U.imageᶜ) :=
    ⟨fun y => ⟨y, himg.symm ▸ y.2⟩,
      continuous_subtype_val.subtype_mk fun y => himg.symm ▸ y.2⟩
  let j : C(↥U.imageᶜ, ↥(P.graph.support)ᶜ) :=
    ⟨fun y => ⟨y, himg ▸ y.2⟩, continuous_subtype_val.subtype_mk fun y => himg ▸ y.2⟩
  obtain ⟨s, ν, hs, hν, e₁⟩ := exists_meridianLoop P R Lab U rfl h i fun _ => rfl
  obtain ⟨s', ν', hs', hν', e₂⟩ := exists_meridianLoop P R Lab U rfl h' i fun _ => rfl
  have hedge : ∀ {σ : U.Strand}, (∀ t, U.curve σ t ∈ e ∨ t ∉ Icc (0 : ℝ) 1) → ∃ ρ,
      R.strandRibbon Lab P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty σ = ρ ∧
        P.chart (P.diagram.strand ρ (dirParam (P.diagram.graph.dir ρ) 0)) ∈ e := fun {σ} hσ =>
    ⟨_, rfl, by
      have := (hσ 0).resolve_right fun hn => hn (left_mem_Icc.2 zero_le_one)
      rwa [R.curve_embedded] at this⟩
  obtain ⟨ρ, hρ, hρe⟩ := hedge hs
  obtain ⟨ρ', hρ', hρe'⟩ := hedge hs'
  obtain ⟨X, hX⟩ := h.exists_isEdge
  obtain ⟨σ, hσ, -⟩ := P.isEdge_iff.1 hX
  have hmem : ∀ ρ, P.chart (P.diagram.strand ρ (dirParam (P.diagram.graph.dir ρ) 0)) ∈ e →
      ρ = σ := fun ρ hρ => P.eq_of_mem_edge
    ⟨_, ⟨_, dirParam_mem_Icc (left_mem_Icc.2 zero_le_one), rfl⟩, rfl⟩ (hσ.symm ▸ hρ)
  have hρρ : R.strandRibbon Lab P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty s =
      R.strandRibbon Lab P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty s' := by
    rw [hρ, hρ', hmem ρ hρe, hmem ρ' hρe']
  obtain rfl : s = s' := strandRibbon_injective R Lab _ _ hρρ
  have key := congrArg (Canon.singularHomologyMap 1 j)
    (e₁.trans ((U.loopHomologyClass_meridian_eq s hν hν').trans e₂.symm))
  rw [Canon.singularHomologyMap_loopHomologyClass, Canon.singularHomologyMap_loopHomologyClass]
    at key
  exact key

end RibbonGraphB.InManifold.Drawing

end
