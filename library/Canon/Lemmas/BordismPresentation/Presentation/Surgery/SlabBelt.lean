/-
The belt circle of a quadratic slab of index one.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.DatumHandle
import Canon.Lemmas.BordismPresentation.Generation.Handle.FootSmooth
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.SlabFlow

/-!
# The belt of a slab

The middle disc of the handle of a slab of index one consists of the exits of the positive axis
of the chart.  Its boundary is therefore the circle of the outgoing end to which a small circle
of the axis flows: the belt circle is an upper circle.  Up discs are also kept by changes of the
function of the second order at the point.

## Main results

* `BordismPresentation.Surgery.sameCircleOn_of_radial`: concentric circles of a disc.
* `BordismPresentation.Surgery.IsUpDisc.exists_transfer`: changes of small second order.
* `BordismPresentation.Surgery.exists_isBelt_isUpperCircle`: the belt of a quadratic slab.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Surgery

/-- Concentric circles of a disc whose punctured part lies in a set are the same inside it. -/
theorem sameCircleOn_of_radial {X : Type*} [TopologicalSpace X]
    {δ : EuclideanSpace ℝ (Fin 2) → X} {S : Set X} {R r r' : ℝ}
    (hc : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, ContinuousAt δ v)
    (hS : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, v ≠ 0 → δ v ∈ S)
    (hr : r ∈ Ioc 0 R) (hr' : r' ∈ Ioc 0 R) {a b : C(Circle, X)}
    (ha : ∀ u, a u = δ (r • (discBoundary u : EuclideanSpace ℝ (Fin 2))))
    (hb : ∀ u, b u = δ (r' • (discBoundary u : EuclideanSpace ℝ (Fin 2)))) :
    SameCircleOn S a b := by
  let c : unitInterval × Circle → EuclideanSpace ℝ (Fin 2) := fun q =>
    ((1 - (q.1 : ℝ)) * r + (q.1 : ℝ) * r') • (discBoundary q.2 : EuclideanSpace ℝ (Fin 2))
  have hs : ∀ q : unitInterval × Circle, (1 - (q.1 : ℝ)) * r + (q.1 : ℝ) * r' ∈ Ioc 0 R :=
    fun q => convex_Ioc 0 R hr hr' (sub_nonneg.2 q.1.2.2) q.1.2.1 (sub_add_cancel _ _)
  have hn : ∀ q, ‖c q‖ = (1 - (q.1 : ℝ)) * r + (q.1 : ℝ) * r' := fun q => by
    rw [norm_smul, norm_discBoundary, mul_one, Real.norm_of_nonneg (hs q).1.le]
  have hmem : ∀ q, c q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := fun q =>
    mem_closedBall_zero_iff.2 ((hn q).trans_le (hs q).2)
  have hcc : Continuous c :=
    ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const))).smul
      (continuous_subtype_val.comp (continuous_discBoundary.comp continuous_snd))
  have hcS : ∀ q, δ (c q) ∈ S := fun q =>
    hS _ (hmem q) (norm_pos_iff.1 ((hn q).symm ▸ (hs q).1))
  have hδc : Continuous fun q => δ (c q) := continuous_iff_continuousAt.2 fun q =>
    ContinuousAt.comp (f := c) (hc _ (hmem q)) hcc.continuousAt
  have h0 : ∀ u, a u = δ (c (0, u)) := fun u => by simpa [c] using ha u
  have h1 : ∀ u, b u = δ (c (1, u)) := fun u => by simpa [c] using hb u
  let K : C(unitInterval × Circle, S) := ⟨fun q => ⟨δ (c q), hcS q⟩, hδc.subtype_mk _⟩
  exact ⟨K.comp ⟨fun u => (0, u), continuous_const.prodMk continuous_id⟩,
    K.comp ⟨fun u => (1, u), continuous_const.prodMk continuous_id⟩,
    fun u => (h0 u).symm, fun u => (h1 u).symm, .inl ⟨⟨K, fun _ => rfl, fun _ => rfl⟩⟩⟩

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]

/-- **Changes of small second order.**  An up disc stays one for every function with the same
value at the point which differs by at most a small multiple of the squared distance in the
chart, and along a ball which does not depend on that function. -/
theorem IsUpDisc.exists_transfer {n : ℕ} {f : W → ℝ} {p : W}
    {δ : EuclideanSpace ℝ (Fin n) → W} (h : IsUpDisc I f p δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ R : ℝ, 0 < R ∧
      (∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ContinuousAt δ v) ∧
      (∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, v ≠ 0 → f p < f (δ v)) ∧
      ∀ g : W → ℝ, g p = f p →
        (∀ x, |g x - f x| ≤ ε * ‖extChartAt I p x - extChartAt I p p‖ ^ 2) →
        IsUpDisc I g p δ ∧
          ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, v ≠ 0 → g p < g (δ v) := by
  obtain ⟨c, hc, hgrow⟩ := h.exists_growth
  have hd : DifferentiableAt ℝ (extChartAt I p ∘ δ) 0 := by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp 0 ?_
      h.mdifferentiableAt)
    rw [h.apply_zero]
    exact mdifferentiableAt_extChartAt (mem_chart_source H p)
  obtain ⟨L, hL, hLev⟩ := (hd.hasFDerivAt.isBigO_sub).exists_pos
  have hε : 0 < c / (2 * L ^ 2) := by positivity
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.eventually_iff.1
    (h.eventually_continuousAt.and (hgrow.and hLev.bound))
  have hpos : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < ‖v‖ ^ 2 := fun v hv =>
    pow_pos (norm_pos_iff.2 hv) 2
  refine ⟨_, hε, R, hR, fun v hv => (hball hv).1, fun v hv hv0 => ?_, fun g hgp hg => ?_⟩
  · linarith [(hball hv).2.1, mul_pos hc (hpos v hv0)]
  have key : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      g p + c / 2 * ‖v‖ ^ 2 ≤ g (δ v) := by
    intro v hv
    obtain ⟨-, h1, h2⟩ := hball hv
    simp only [Function.comp_apply, h.apply_zero, sub_zero] at h2
    have h3 : c / (2 * L ^ 2) * ‖extChartAt I p (δ v) - extChartAt I p p‖ ^ 2 ≤
        c / 2 * ‖v‖ ^ 2 := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) hε.le).trans
        (le_of_eq ?_)
      field_simp
    rw [hgp]
    linarith [(abs_le.1 (hg (δ v))).1]
  refine ⟨⟨h.apply_zero, h.eventually_continuousAt, h.mdifferentiableAt, c / 2, by positivity,
    nhds_basis_closedBall.eventually_iff.2 ⟨R, hR, fun v hv => key v hv⟩⟩, fun v hv hv0 => ?_⟩
  linarith [key v hv, mul_pos (half_pos hc) (hpos v hv0)]

end Transfer

variable {L L' : ClosedOrientedManifold 2} {W : BordismB L L'} {g : W.carrier → ℝ} {a b : ℝ}
  {p : W.carrier}

/-- **The belt of a quadratic slab.**  A Morse function with one critical point, quadratic of
index one there, makes the class of the bordism one of index one whose belt circle is an upper
circle of the function. -/
theorem exists_isBelt_isUpperCircle (hg : IsMorseFunctionOn W g a b)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g x} = {p})
    (hq : HasQuadraticChart (𝓡∂ (2 + 1)) g p 1 2) :
    ∃ γ : C(Circle, L'.carrier), IsBelt (Hom.mk W : L ⟶ L') γ ∧
      IsUpperCircle (𝓡∂ (2 + 1)) g p (W.outEnd.comp γ) := by
  obtain ⟨X, χ, ρ, hS, hχ⟩ := hg.exists_isSlab hC hq
  obtain ⟨η, D⟩ := Handle.exists_isHandleDatum hS hχ
  have hu : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp
  obtain ⟨d, hd, hdi, hfeet⟩ := D.exists_foot_discs finrank_euclideanSpace_fin hu
  obtain ⟨c, h, hc, hh, hhi, hcov, h0, h1, hm, hexit⟩ := D.exists_solidCylinder hu hfeet
  have hη := D.pos
  have hsη : 0 < √η := Real.sqrt_pos.2 hη
  let δ : EuclideanSpace ℝ (Fin 2) → W.carrier :=
    χ.symm ∘ ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))
  have hδ : IsUpDisc (𝓡∂ (2 + 1)) g p δ :=
    isUpDisc_symm_comp hχ.mem_source hχ.apply_eq hχ.contMDiffOn_symm _ fun v hv => by
      rw [hχ.apply_symm _ hv]
      simp [Handle.quad]
  have htar : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) √η,
      ((0 : EuclideanSpace ℝ (Fin 1)), v) ∈ χ.target := fun v hv => by
    have h2 : ‖v‖ ^ 2 ≤ η :=
      (pow_le_pow_left₀ (norm_nonneg v) (mem_closedBall_zero_iff.1 hv) 2).trans_eq
        (Real.sq_sqrt hη.le)
    rw [hχ.target_eq]
    show Handle.sqNorm ((0 : EuclideanSpace ℝ (Fin 1)), v) < ρ
    simp only [Handle.sqNorm, norm_zero]
    linarith [D.le]
  have happly : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) √η,
      g (δ v) = g p + ‖v‖ ^ 2 := fun v hv => by
    refine (hχ.apply_symm _ (htar v hv)).trans ?_
    simp [Handle.quad]
  have hcδ : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) √η, ContinuousAt δ v :=
    fun v hv => ContinuousAt.comp
      (f := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)))
      (χ.continuousAt_symm (htar v hv)) (ContinuousLinearMap.continuous _).continuousAt
  have hbd : ∀ u, √η • (discBoundary u : EuclideanSpace ℝ (Fin 2)) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) √η := fun u => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_discBoundary, mul_one,
      Real.norm_of_nonneg hsη.le]
  have hbc : ∀ r : ℝ, Continuous fun u => r • (discBoundary u : EuclideanSpace ℝ (Fin 2)) :=
    fun r => (continuous_const_smul r).comp
      (continuous_subtype_val.comp continuous_discBoundary)
  -- each point of the axis circle flows to the middle of the handle on the top
  let s : Circle → W.carrier := fun u =>
    δ (√η • (discBoundary u : EuclideanSpace ℝ (Fin 2)))
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hflow : ∀ u, Handle.FlowLine (𝓡∂ (2 + 1)) X p (b - g (s u)) (s u)
      (h (half, discBoundary u)) := fun u => by
    have hz : Handle.regionParam η ((2 * ((half : unitInterval) : ℝ) - 1) •
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
        (discBoundary u : EuclideanSpace ℝ (Fin 2))) =
        ((0 : EuclideanSpace ℝ (Fin 1)), √η • (discBoundary u : EuclideanSpace ℝ (Fin 2))) := by
      simp [Handle.regionParam, half]
    have hv : g (s u) = g p + η := by
      rw [happly _ (hbd u), norm_smul, norm_discBoundary, mul_one, Real.norm_of_nonneg hsη.le,
        Real.sq_sqrt hη.le]
    obtain ⟨e, -⟩ | ⟨-, hl⟩ := hexit (half, discBoundary u)
    · rw [hz, Prod.ext_iff] at e
      have hne := congrArg norm e.2
      rw [norm_smul, norm_discBoundary, mul_one, Real.norm_of_nonneg hsη.le, Prod.snd_zero,
        norm_zero] at hne
      exact absurd hne hsη.ne'
    · rw [hz] at hl
      refine hl.congr_time ?_
      have hq' : Handle.quad ((0 : EuclideanSpace ℝ (Fin 1)),
          √η • (discBoundary u : EuclideanSpace ℝ (Fin 2))) = η := by
        simp [Handle.quad, norm_smul, norm_discBoundary, Real.sq_sqrt hη.le, abs_of_pos hsη]
      rw [hq', Handle.stretch_self hη D.size_le, hv]
      ring
  have htop : ∀ u, ∃ y, W.outEnd y = h (half, discBoundary u) := fun u =>
    exists_outEnd_eq hS (by linarith [hS.apply_eq (hflow u)])
  choose γ₀ hγ₀ using htop
  let γ : C(Circle, L'.carrier) := ⟨γ₀, (isClosedEmbedding_outEnd W).isInducing.continuous_iff.2
    (by rw [show W.outEnd ∘ γ₀ = fun u => h (half, discBoundary u) from funext hγ₀]
        exact hh.comp (continuous_const.prodMk continuous_discBoundary))⟩
  refine ⟨γ, ⟨W, d, c, h, rfl, ⟨hd, hdi⟩, hc, hh, hhi, hcov, h0, h1, hm, hγ₀⟩, δ, hδ, ?_⟩
  let σ : C(Circle, W.carrier) := ⟨s, continuous_iff_continuousAt.2 fun u =>
    ContinuousAt.comp (f := fun u => √η • (discBoundary u : EuclideanSpace ℝ (Fin 2)))
      (hcδ _ (hbd u))
      (hbc _).continuousAt⟩
  have hσ : ∀ u, g p + η ≤ g (σ u) := fun u => by
    show _ ≤ g (s u)
    rw [happly _ (hbd u), norm_smul, norm_discBoundary, mul_one, Real.norm_of_nonneg hsη.le,
      Real.sq_sqrt hη.le]
  have hsame := sameCircleOn_outEnd_of_flowLine hS hσ (γ := γ) fun u => by
    show Handle.FlowLine (𝓡∂ (2 + 1)) X p (b - g (s u)) (s u) (W.outEnd (γ₀ u))
    rw [hγ₀]
    exact hflow u
  filter_upwards [Ioc_mem_nhdsGT hsη] with r hr
  let a : C(Circle, W.carrier) := ⟨fun u => δ (r • (discBoundary u : EuclideanSpace ℝ (Fin 2))),
    continuous_iff_continuousAt.2 fun u =>
      ContinuousAt.comp (f := fun u => r • (discBoundary u : EuclideanSpace ℝ (Fin 2)))
        (hcδ _ (mem_closedBall_zero_iff.2 (by
          rw [norm_smul, norm_discBoundary, mul_one, Real.norm_of_nonneg hr.1.le]
          exact hr.2)))
        (hbc _).continuousAt⟩
  refine ⟨a, fun u => rfl, (sameCircleOn_of_radial hcδ (fun v hv hv0 => ?_) hr ⟨hsη, le_rfl⟩
    (fun u => rfl) fun u => rfl).trans (hsame.mono fun x (hx : g p + η ≤ g x) => ?_)⟩
  · show g p < g (δ v)
    rw [happly v hv]
    linarith [pow_pos (norm_pos_iff.2 hv0) 2]
  · show g p < g x
    linarith

end BordismPresentation.Surgery
