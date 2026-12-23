/-
The diagram on a closed Riemann surface of a diagram on a compact surface.
-/
import Canon.Lemmas.BorderedFloer.CompactDiagram.ClosedArc
import Canon.Lemmas.BorderedFloer.CompactDiagram.Collapse
import Canon.Lemmas.BorderedFloer.CompactDiagram.Velocity
import Canon.Lemmas.EulerStructure.Correspondence.EmbeddedBall
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.StandardCup

/-!
# The diagram on the closed surface

When the boundary circle of the surface of a compact diagram is collapsed to a point of a Riemann
surface, so that a radial collar becomes a holomorphic disc, the curves become a bordered Heegaard
diagram with a complex structure.

## Main definitions

* `BorderedFloer.CompactBorderedDiagram.closedDiagram`: the diagram.
-/

open Set Filter Function Manifold Metric Topology HeegaardFloer
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace BorderedFloer.CompactBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {D : CompactBorderedDiagram Z}
  {foot : Fin (4 * k) → ℝ} {c : EuclideanHalfSpace 1 × Circle → D.Surface} {X : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {oX : Manifold.Orientation 𝓘(ℝ, ℂ) X}
  {i : ℂ → X} {θ : D.Surface → X} {f : OpenPartialHomeomorph X ℂ}

/-- The circles of the diagram are embedded in the closed surface. -/
theorem isSmoothEmbedding_comp (h : IsCollapse D.orientation c oX i θ) {γ : Circle → D.Surface}
    (hγ : IsSmoothEmbedding (𝓡 1) (𝓡∂ 2) ∞ γ) (hint : range γ ⊆ (𝓡∂ 2).interior D.Surface) :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (θ ∘ γ) := by
  have hint' : ∀ t, (𝓡∂ 2).IsInteriorPoint (γ t) := fun t => hint (mem_range_self t)
  have hl := fun t => (h.interior _ (hint' t)).1
  refine (isSmoothEmbedding_iff_injective_mfderiv (by simp)).2 ⟨fun t =>
    (hl t).contMDiffAt.comp t (hγ.contMDiff t), fun s t hst =>
      hγ.isEmbedding.injective (h.eq_of_isInteriorPoint (hint' s) hst), fun t => ?_⟩
  rw [mfderiv_comp t ((hl t).contMDiffAt.mdifferentiableAt (by simp))
    (hγ.contMDiff.mdifferentiable (by simp) t)]
  exact ((hl t).mfderivToContinuousLinearEquiv (by simp)).injective.comp
    ((hγ.isImmersion.isImmersionAt t).mfderiv_injective (by simp))

/-- The boundary goes to the middle of the disc. -/
theorem apply_of_isBoundaryPoint (hc : D.IsRadialCollar foot c)
    (h : IsCollapse D.orientation c oX i θ) {x : D.Surface} (hx : (𝓡∂ 2).IsBoundaryPoint x) :
    θ x = i 0 := by
  obtain ⟨z, rfl⟩ := (hc.isBoundaryPoint_iff x).1 hx
  rw [h.apply_collar, clockPoint, halfLineCoord_mk, max_self, Complex.ofReal_zero, zero_mul]

/-- Points of the collar at positive height are interior points. -/
theorem isInteriorPoint_collar (hc : D.IsRadialCollar foot c) {p : EuclideanHalfSpace 1 × Circle}
    (hp : 0 < halfLineCoord p.1) : (𝓡∂ 2).IsInteriorPoint (c p) := by
  rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint, hc.isBoundaryPoint_iff]
  rintro ⟨z, hz⟩
  rw [← hc.injective hz, halfLineCoord_mk, max_self] at hp
  exact lt_irrefl _ hp

/-- The map to the closed surface is continuous. -/
theorem continuous_collapse (hc : D.IsRadialCollar foot c)
    (h : IsCollapse D.orientation c oX i θ) : Continuous θ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : (𝓡∂ 2).IsInteriorPoint x
  · exact (h.interior x hx).1.contMDiffAt.continuousAt
  · obtain ⟨z, rfl⟩ := (hc.isBoundaryPoint_iff x).1
      (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).2 hx)
    have hemb := hc.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective hc.injective
    rw [← hemb.continuousAt_iff]
    have hθc : θ ∘ c = i ∘ clockPoint := funext h.apply_collar
    rw [hθc]
    exact (h.isLocalDiffeomorph_disc.contMDiff.continuous.comp
      contMDiff_clockPoint.continuous).continuousAt

/-- Curves that miss the collar miss the disc. -/
theorem disjoint_source (h : IsCollapse D.orientation c oX i θ) (hft : f.target = ball 0 1)
    (hfi : EqOn f.symm i (ball 0 1)) {γ : Circle → D.Surface}
    (hint : range γ ⊆ (𝓡∂ 2).interior D.Surface) (hγ : ∀ t p, γ t ≠ c p) :
    Disjoint (range (θ ∘ γ)) f.source := by
  rw [disjoint_left]
  rintro _ ⟨t, rfl⟩ ht
  have ht' : θ (γ t) ∈ f.source := ht
  have h2 := hfi (hft ▸ f.map_source ht' : f (θ (γ t)) ∈ ball (0 : ℂ) 1)
  rw [f.left_inv ht', ← clockPoint_clockPolar (f (θ (γ t))), ← h.apply_collar] at h2
  exact hγ t _ (h.eq_of_isInteriorPoint (hint (mem_range_self t)) h2)

/-- The arcs are closed up by the middle of the disc. -/
theorem isEmbedding_loop (hc : D.IsRadialCollar foot c) (h : IsCollapse D.orientation c oX i θ)
    (j : Fin (2 * k)) : IsEmbedding (θ ∘ D.loop j) := by
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 → θ (D.arc j t) = i 0 := fun t ht h' =>
    apply_of_isBoundaryPoint hc h (((D.arc_spec.1 j).2.2.1 t ht).2.2 h')
  let q : Icc (0 : ℝ) 1 → Circle := fun t => Circle.exp (2 * π * t)
  have hq : Continuous q := Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  have hq' : ∀ t : Icc (0 : ℝ) 1, (θ ∘ D.loop j) (q t) = θ (D.arc j t) := fun t => by
    by_cases ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1
    · have h1 : q t = 1 := by
        rcases ht with ht | ht
        · simp [q, ht]
        · simp [q, ht, Circle.exp_two_pi]
      rw [h1, hb t t.2 ht]
      exact apply_of_isBoundaryPoint hc h (D.isBoundaryPoint_loop.2 rfl)
    · rw [not_or] at ht
      show θ (D.arc j (Gluing.circleAngle (Circle.exp (2 * π * t)) / (2 * π))) = _
      rw [Gluing.circleAngle_exp ⟨mul_pos Real.two_pi_pos (lt_of_le_of_ne t.2.1 (Ne.symm ht.1)),
        mul_lt_of_lt_one_right Real.two_pi_pos (lt_of_le_of_ne t.2.2 ht.2)⟩,
        mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  have hqs : Surjective q := fun u => ⟨⟨_, Ioc_subset_Icc_self (loopTime_mem u)⟩, by
    show Circle.exp (2 * π * (Gluing.circleAngle u / (2 * π))) = u
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Gluing.exp_circleAngle]⟩
  have hcont : Continuous (θ ∘ D.loop j) := by
    rw [(hq.isClosedMap.isQuotientMap hq hqs).continuous_iff]
    have : (θ ∘ D.loop j) ∘ q = θ ∘ (Icc (0 : ℝ) 1).domRestrict (D.arc j) := funext hq'
    rw [this]
    exact (continuous_collapse hc h).comp (D.arc_spec.1 j).1.continuousOn.domRestrict
  refine (hcont.isClosedEmbedding fun u v huv => ?_).isEmbedding
  by_cases hu : u = 1
  · by_cases hv : v = 1
    · rw [hu, hv]
    · exact (D.injective_loop j (h.eq_of_isInteriorPoint (D.isInteriorPoint_loop hv) huv.symm)).symm
  · exact D.injective_loop j (h.eq_of_isInteriorPoint (D.isInteriorPoint_loop hu) huv)

/-- In the disc the arcs are the rays in the directions of their ends. -/
theorem mem_range_loop_iff (hc : D.IsRadialCollar foot c) (h : IsCollapse D.orientation c oX i θ)
    (j : Fin (2 * k)) (z : ℂ) : i z ∈ range (θ ∘ D.loop j) ↔
      z = 0 ∨ ∃ q, Z.matching q = j ∧
        z = (‖z‖ : ℂ) * Complex.exp (((-foot q : ℝ) : ℂ) * Complex.I) := by
  by_cases hz : z = 0
  · subst hz
    exact iff_of_true ⟨1, apply_of_isBoundaryPoint hc h (D.isBoundaryPoint_loop.2 rfl)⟩ (Or.inl rfl)
  have hx : (𝓡∂ 2).IsInteriorPoint (c (clockPolar z)) := isInteriorPoint_collar hc (by
    rw [← norm_clockPoint, clockPoint_clockPolar]
    exact norm_pos_iff.2 hz)
  have hxz : θ (c (clockPolar z)) = i z := by rw [h.apply_collar, clockPoint_clockPolar]
  have h1 : i z ∈ range (θ ∘ D.loop j) ↔ c (clockPolar z) ∈ D.arcSet j := by
    rw [← D.mem_range_loop hx]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, (h.eq_of_isInteriorPoint hx (hxz.trans hu.symm)).symm⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, (congrArg θ hu).trans hxz⟩
  rw [h1, hc.mem_arcSet, or_iff_right hz]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  have h2 := Complex.norm_mul_exp_arg_mul_I z
  show (Circle.exp z.arg)⁻¹ = Circle.exp (foot q) ↔ _
  rw [inv_eq_iff_eq_inv, ← Circle.exp_neg]
  constructor
  · intro h3
    have h4 := congrArg (fun u : Circle => (u : ℂ)) h3
    simp only [Circle.coe_exp] at h4
    rw [← h4, h2]
  · intro h3
    refine Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)) ?_)
    rw [Circle.coe_exp, Circle.coe_exp, h2]
    exact h3

/-- Complements of curves that are connected in the compact surface are connected in the closed
surface. -/
theorem isConnected_compl (hc : D.IsRadialCollar foot c) (h : IsCollapse D.orientation c oX i θ)
    {K : Set D.Surface} {K' : Set X} (hK : IsClosed K) (hconn : IsConnected Kᶜ)
    (hK' : ∀ x, (𝓡∂ 2).IsInteriorPoint x → (θ x ∈ K' ↔ x ∈ K)) (h0 : i 0 ∈ K') :
    IsConnected K'ᶜ := by
  have himage : K'ᶜ = θ '' (Kᶜ ∩ (𝓡∂ 2).interior D.Surface) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := h.surjective y
      have hx : (𝓡∂ 2).IsInteriorPoint x :=
        ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hx => hy (by
          rwa [apply_of_isBoundaryPoint hc h hx])
      exact ⟨x, ⟨(hK' x hx).not.1 hy, hx⟩, rfl⟩
    · rintro ⟨x, ⟨hxK, hx⟩, rfl⟩
      exact (hK' x hx).not.2 hxK
  rw [himage]
  refine ⟨Nonempty.image _ ?_, (EulerVect.isPreconnected_inter_interior hK.isOpen_compl
    hconn.isPreconnected).image _ (continuous_collapse hc h).continuousOn⟩
  exact (ModelWithCorners.dense_interior (I := 𝓡∂ 2)).inter_open_nonempty _ hK.isOpen_compl
    hconn.nonempty

/-- Disjoint curves stay disjoint. -/
theorem disjoint_range_comp (h : IsCollapse D.orientation c oX i θ) {γ δ : Circle → D.Surface}
    (hint : range γ ⊆ (𝓡∂ 2).interior D.Surface) (hd : Disjoint (range γ) (range δ)) :
    Disjoint (range (θ ∘ γ)) (range (θ ∘ δ)) := by
  rw [disjoint_left] at hd ⊢
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  exact hd (mem_range_self s) ⟨t, (h.eq_of_isInteriorPoint (hint (mem_range_self s)) ht.symm).symm⟩

/-- The arcs are smooth with a velocity away from the puncture. -/
theorem contMDiffAt_comp_loop (h : IsCollapse D.orientation c oX i θ) (j : Fin (2 * k)) {s : Circle}
    (hs : s ≠ 1) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (θ ∘ D.loop j) s ∧ velocity (θ ∘ D.loop j) s ≠ 0 := by
  obtain ⟨h1, h2⟩ := D.contMDiffAt_loop j hs
  have hl := (h.interior _ (D.isInteriorPoint_loop (i := j) hs)).1
  refine ⟨hl.contMDiffAt.comp s h1, velocity_comp_ne_zero hl (h1.mdifferentiableAt (by simp)) ?_⟩
  rw [h2]
  intro h0
  let Q : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (D.arc j) (Icc 0 1)
    (Gluing.circleAngle s / (2 * π))
  have h3 : LinearMap.range Q.toLinearMap = ⊥ := h0
  exact ((D.arc_spec.1 j).2.2.1 _ (Ioc_subset_Icc_self (loopTime_mem s))).1
    (ContinuousLinearMap.ext fun v => DFunLike.congr_fun (LinearMap.range_eq_bot.1 h3) v)

/-- Two arcs meet in the puncture only. -/
theorem range_inter_range_loop (hc : D.IsRadialCollar foot c)
    (h : IsCollapse D.orientation c oX i θ) {j j' : Fin (2 * k)} (hj : j ≠ j') :
    range (θ ∘ D.loop j) ∩ range (θ ∘ D.loop j') = {i 0} := by
  have h1 : ∀ j, (θ ∘ D.loop j) 1 = i 0 := fun j =>
    apply_of_isBoundaryPoint hc h (D.isBoundaryPoint_loop.2 rfl)
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨1, h1 j⟩, 1, h1 j'⟩)
  rintro _ ⟨⟨u, rfl⟩, v, huv⟩
  by_cases hu : u = 1
  · rw [hu]
    exact h1 j
  · have h2 := h.eq_of_isInteriorPoint (D.isInteriorPoint_loop hu) huv.symm
    exact (disjoint_left.1 (D.arc_spec.2 hj) (D.loop_mem_arcSet j u)
      (h2 ▸ D.loop_mem_arcSet j' v)).elim

/-- **The diagram on the closed surface** of a diagram on a compact surface: the boundary circle is
collapsed to the puncture, and a radial collar is the chart there. -/
def closedDiagram [CompactSpace X] [ConnectedSpace X] (hc : D.IsRadialCollar foot c)
    (h : IsCollapse D.orientation c oX i θ) (hft : f.target = ball 0 1)
    (hfi : EqOn f.symm i (ball 0 1)) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f f.source)
    (hf' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target)
    (hX : _root_.Surface.IsOfType X (k + D.alphaCount) 0 0) : AnalyticBorderedDiagram Z where
  Surface := X
  alphaCount := D.alphaCount
  genus_spec := by
    obtain ⟨-, ⟨e⟩⟩ := hX.homeomorph_standard_of_isPlanarAt hX.isPlanarAt_of_closed
    obtain ⟨e'⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard (k + D.alphaCount)
    exact ⟨e.trans e'.symm⟩
  puncture := i 0
  endChart := f
  endChart_spec := by
    have h0 : f.symm 0 = i 0 := hfi (mem_ball_self one_pos)
    have h0' : (0 : ℂ) ∈ f.target := hft ▸ mem_ball_self one_pos
    exact ⟨h0 ▸ f.map_target h0', h0 ▸ f.right_inv h0', hft, hf, hf'⟩
  angle q := -foot q
  angle_spec := ⟨fun _ _ hpq => neg_lt_neg (hc.strictMono hpq), fun q =>
    ⟨neg_lt_neg (hc.foot_mem q).2, neg_neg_of_pos (hc.foot_mem q).1⟩⟩
  beta j := θ ∘ D.beta j
  alpha j := θ ∘ D.alpha j
  arc j := θ ∘ D.loop j
  circle_spec := ⟨fun j => ⟨isSmoothEmbedding_comp h (D.circle_spec.1 j).1 (D.circle_spec.1 j).2,
      disjoint_source h hft hfi (D.circle_spec.1 j).2 (hc.beta_ne j)⟩,
    fun j => ⟨isSmoothEmbedding_comp h (D.circle_spec.2.1 j).1 (D.circle_spec.2.1 j).2,
      disjoint_source h hft hfi (D.circle_spec.2.1 j).2 (hc.alpha_ne j)⟩,
    fun j j' hj => disjoint_range_comp h (D.circle_spec.1 j).2 (D.circle_spec.2.2.1 hj),
    fun j j' hj => disjoint_range_comp h (D.circle_spec.2.1 j).2 (D.circle_spec.2.2.2 hj)⟩
  arc_spec := ⟨fun j => ⟨isEmbedding_loop hc h j,
      apply_of_isBoundaryPoint hc h (D.isBoundaryPoint_loop.2 rfl),
      fun s hs => contMDiffAt_comp_loop h j hs, fun j' =>
        (disjoint_range_comp h (D.circle_spec.2.1 j').2 ((D.arc_spec.1 j).2.2.2.2.2 j' |>.mono_left
          (range_subset_iff.2 (D.loop_mem_arcSet j))).symm).symm⟩,
    fun j j' hj => range_inter_range_loop hc h hj⟩
  arc_rays j z hz := by
    rw [hfi hz]
    exact mem_range_loop_iff hc h j z
  transverse := by
    have hβ : ∀ j t, MDifferentiableAt (𝓡 1) (𝓡∂ 2) (D.beta j) t := fun j t =>
      (D.circle_spec.1 j).1.contMDiff.mdifferentiable (by simp) t
    have hβi : ∀ j t, (𝓡∂ 2).IsInteriorPoint (D.beta j t) := fun j t =>
      (D.circle_spec.1 j).2 (mem_range_self t)
    refine ⟨fun j j' s t hst => ?_, fun j j' s t hst => ?_⟩
    · have hst' := (h.eq_of_isInteriorPoint (hβi j' t) hst.symm).symm
      exact im_velocity_ne_zero (h.interior _ (hst' ▸ hβi j' t)).1
        ((D.circle_spec.2.1 j).1.contMDiff.mdifferentiable (by simp) s) (hβ j' t) hst'
        (D.transverse.1 j j' s t hst')
    · have hst' := (h.eq_of_isInteriorPoint (hβi j' t) hst.symm).symm
      have hi : (𝓡∂ 2).IsInteriorPoint (D.loop j s) := hst' ▸ hβi j' t
      have hs : s ≠ 1 := D.isBoundaryPoint_loop.not.1
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi)
      obtain ⟨h1, h2⟩ := D.contMDiffAt_loop j hs
      refine im_velocity_ne_zero (h.interior _ hi).1 (h1.mdifferentiableAt (by simp)) (hβ j' t)
        hst' ?_
      rw [h2]
      exact D.transverse.2 j j' _ (Ioc_subset_Icc_self (loopTime_mem s)) t hst'
  connected := by
    have hcurve : ∀ {γ : Circle → D.Surface} {x}, (𝓡∂ 2).IsInteriorPoint x →
        (θ x ∈ range (θ ∘ γ) ↔ x ∈ range γ) := fun {γ x} hx => by
      constructor
      · rintro ⟨t, ht⟩
        exact ⟨t, (h.eq_of_isInteriorPoint hx ht.symm).symm⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, rfl⟩
    have hne : ∀ x, (𝓡∂ 2).IsInteriorPoint x → θ x ≠ i 0 := fun x hx hx0 => by
      have hb : (𝓡∂ 2).IsBoundaryPoint (c (halfLineMk 0, 1)) :=
        (hc.isBoundaryPoint_iff _).2 ⟨1, rfl⟩
      have h1 := h.eq_of_isInteriorPoint hx (hx0.trans (apply_of_isBoundaryPoint hc h hb).symm)
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx (h1 ▸ hb)
    have hcl : ∀ {γ : Circle → D.Surface}, IsSmoothEmbedding (𝓡 1) (𝓡∂ 2) ∞ γ →
        IsClosed (range γ) := fun hγ => (isCompact_range hγ.contMDiff.continuous).isClosed
    refine ⟨isConnected_compl hc h (K := (⋃ j, range (D.alpha j)) ∪ ⋃ j, D.arc j '' Icc 0 1)
      ((isClosed_iUnion_of_finite fun j => hcl (D.circle_spec.2.1 j).1).union
        (isClosed_iUnion_of_finite fun j => (D.isCompact_arcSet j).isClosed)) D.connected.1
      (fun x hx => ?_) (Or.inl (Or.inl rfl)), isConnected_compl hc h (K := ⋃ j, range (D.beta j))
      (isClosed_iUnion_of_finite fun j => hcl (D.circle_spec.1 j).1) D.connected.2
      (fun x hx => ?_) (Or.inl rfl)⟩
    · simp only [mem_union, mem_singleton_iff, mem_iUnion, hne x hx, false_or, hcurve hx,
        D.mem_range_loop hx]
      rfl
    · simp only [mem_union, mem_singleton_iff, mem_iUnion, hne x hx, false_or, hcurve hx]

end BorderedFloer.CompactBorderedDiagram
