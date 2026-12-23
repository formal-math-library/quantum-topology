/-
Embedded domains in bordered diagrams on the torus: Euler measure, corners, chords.
-/
import Canon.BorderedFloer.HolomorphicCurves
import Canon.Lemmas.BorderedFloer.DiagonalDiagram
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.HeegaardFloer.TorusDisk
import Canon.Lemmas.FurtherNotions.BoundaryCrossing
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.RiemannSurface.CayleyDisc
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Embedded domains

The indices of a domain that is one region with multiplicity one, and the local behaviour of a
holomorphic map of the disc to the torus at a corner at the puncture.

## Main results

* `BorderedFloer.EmbeddedDomain.sum_quadrantPoint`: the quarters at a crossing can be counted in
  any crossing chart.
* `BorderedFloer.EmbeddedDomain.eulerMeasure_region`: the Euler measure of one region.
* `BorderedFloer.EmbeddedDomain.exists_cornerAngle`: the angle at a right-angled corner at the
  puncture.
* `BorderedFloer.EmbeddedDomain.holomorphic_proj_comp`: a map holomorphic inside the disc gives
  one to the torus.
-/

noncomputable section

open Set Filter HeegaardFloer HeegaardFloer.AngleTorus
open scoped Manifold ContDiff Topology Real

namespace BorderedFloer.EmbeddedDomain

section Diagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The two families of curves of a diagram, as families with one member. -/
theorem curveUnion_curves :
    FloerAnalysis.curveUnion (fun _ : Fin 1 => H.alphaSet) = H.alphaSet ∧
      FloerAnalysis.curveUnion (fun _ : Fin 1 => H.betaSet) = H.betaSet :=
  ⟨iUnion_const _, iUnion_const _⟩

/-- A crossing chart for the curves makes a crossing. -/
theorem isCrossing_of_chart {a : H.Surface} {c}
    (hc : Manifold3.IsCrossingChart univ H.alphaSet H.betaSet a c) :
    FloerAnalysis.IsCrossing (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) a :=
  ⟨c, by rw [(curveUnion_curves H).1, (curveUnion_curves H).2]; exact hc⟩

/-- A crossing lies on both families. -/
theorem mem_of_isCrossing {a : H.Surface} (h : FloerAnalysis.IsCrossing
    (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) a) :
    a ∈ H.alphaSet ∧ a ∈ H.betaSet := by
  obtain ⟨c, -, h0, hax⟩ := h
  have := hax 0 (Metric.mem_ball_self one_pos)
  rw [h0, (curveUnion_curves H).1, (curveUnion_curves H).2] at this
  exact ⟨this.1.2 rfl, this.2.2 rfl⟩

/-- A function constant on regions has the same sum over the quarters of any crossing chart. -/
theorem sum_quadrantPoint {n : H.Surface → ℤ}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {a : H.Surface} {c} (hc : Manifold3.IsCrossingChart univ H.alphaSet H.betaSet a c)
    {q : ZMod 4 → H.Surface} (hq : ∀ j, q j ∈ cornerSet c j)
    (h : FloerAnalysis.IsCrossing (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) a) :
    ∑ j, n (FloerAnalysis.quadrantPoint (FloerAnalysis.crossingChart h) j) = ∑ j, n (q j) := by
  have hc' : Manifold3.IsCrossingChart univ
      (FloerAnalysis.curveUnion fun _ : Fin 1 => H.alphaSet)
      (FloerAnalysis.curveUnion fun _ : Fin 1 => H.betaSet) a c := by
    rw [(curveUnion_curves H).1, (curveUnion_curves H).2]
    exact hc
  have hc₀ : Manifold3.IsCrossingChart univ
      (FloerAnalysis.curveUnion fun _ : Fin 1 => H.alphaSet)
      (FloerAnalysis.curveUnion fun _ : Fin 1 => H.betaSet) a
      (FloerAnalysis.crossingChart h) := Classical.choose_spec h
  obtain ⟨σ, hσ⟩ := hc₀.exists_perm hc'
  rw [← Equiv.sum_comp σ fun j => n (q j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hy := hc'.cornerSet_subset (σ j) (hq (σ j))
  have hsub : FloerAnalysis.quadrantPoint (FloerAnalysis.crossingChart h) j ∈ _ :=
    (hσ j (q (σ j))).2 ((hc'.cornerSet_subset_iff _ _).2 ⟨_, hq _, mem_connectedComponentIn hy⟩)
      ⟨_, FloerAnalysis.CornerChart.middle_mem_sector j, rfl⟩
  rw [(curveUnion_curves H).1, (curveUnion_curves H).2] at hy hsub
  rw [← compl_eq_univ_sdiff] at hsub
  exact hn _ hy.2 _ hsub

/-- The point measure at a crossing, from the quarters of any crossing chart. -/
theorem pointMeasureAt_eq {n : H.Surface → ℤ}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {a : H.Surface} {c} (hc : Manifold3.IsCrossingChart univ H.alphaSet H.betaSet a c)
    {q : ZMod 4 → H.Surface} (hq : ∀ j, q j ∈ cornerSet c j) :
    FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) n a =
      ((∑ j, n (q j) : ℤ) : ℚ) / 4 := by
  rw [FloerAnalysis.pointMeasureAt, dif_pos (isCrossing_of_chart H hc), ← Int.cast_sum,
    sum_quadrantPoint H hn hc hq]

open Classical in
/-- The corners of a set that has `m` of the quarters at each of the crossings. -/
theorem cornerCount_eq {T : Set H.Surface} (P : Finset H.Surface) (m : ℕ)
    (hP : ∀ a ∈ H.alphaSet, a ∈ H.betaSet → a ∈ P)
    (hm : ∀ a ∈ P, ∃ h : FloerAnalysis.IsCrossing (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) a,
        (Finset.univ.filter fun j =>
          FloerAnalysis.quadrantPoint (FloerAnalysis.crossingChart h) j ∈ T).card = m) :
    FloerAnalysis.cornerCount (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) T =
      P.card * m := by
  let Q := P.attach.sigma fun a : {x // x ∈ P} => Finset.univ.filter fun j =>
    FloerAnalysis.quadrantPoint (FloerAnalysis.crossingChart (hm a.1 a.2).1) j ∈ T
  have hQ : Q.card = P.card * m := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun a _ => (hm a.1 a.2).2, Finset.sum_const,
      Finset.card_attach, smul_eq_mul]
  rw [FurtherNotions.cornerCount_eq_ncard_crossings, ← hQ, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun e _ => ⟨⟨e.1.1, hP _ (mem_of_isCrossing H e.1.2).1
    (mem_of_isCrossing H e.1.2).2⟩, e.2⟩) (fun e he => ?_) (fun e e' _ _ h => ?_) fun b hb => ?_
  · simpa [Q] using he
  · obtain ⟨⟨a, ha⟩, j⟩ := e
    obtain ⟨⟨a', ha'⟩, j'⟩ := e'
    simp only [Sigma.mk.injEq, Subtype.mk.injEq, heq_eq_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · obtain ⟨⟨a, ha⟩, j⟩ := b
    exact ⟨(⟨a, (hm a ha).1⟩, j), by simpa [Q] using hb, rfl⟩

open Classical in
/-- **The Euler measure of one region.**  For a function that is one on the region `T` and zero on
the others. -/
theorem eulerMeasure_region {n : H.Surface → ℤ} {T : Set H.Surface}
    (hT : T ∈ FloerAnalysis.regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet))
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet, n a = if a ∈ T then 1 else 0) :
    H.eulerMeasure n = (AlgebraicTopology.eulerCharacteristic ↥T : ℚ) -
        (FloerAnalysis.cornerCount (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) T
          : ℚ) / 4 -
      (∑ q : Fin (4 * k), ((n (H.sectorPoint q.castSucc) : ℚ) + n (H.sectorPoint q.succ))) / 4 := by
  have hoff : FloerAnalysis.offCurves (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) = (H.alphaSet ∪ H.betaSet)ᶜ := by
    rw [FloerAnalysis.offCurves, (curveUnion_curves H).1, (curveUnion_curves H).2]
  obtain ⟨y, hy, hyT⟩ := hT
  have hval : ∀ x ∈ FloerAnalysis.offCurves (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet),
      FloerAnalysis.regionValue n (connectedComponentIn (FloerAnalysis.offCurves
        (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)) x) =
      if connectedComponentIn (FloerAnalysis.offCurves
        (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)) x = T then 1 else 0 := by
    intro x hx
    have hne : (connectedComponentIn (FloerAnalysis.offCurves (fun _ : Fin 1 => H.alphaSet)
        (fun _ : Fin 1 => H.betaSet)) x).Nonempty := ⟨x, mem_connectedComponentIn hx⟩
    have hs := hne.some_mem
    rw [FloerAnalysis.regionValue, dif_pos hne,
      hn _ (hoff.subset (connectedComponentIn_subset _ _ hs))]
    refine if_congr ⟨fun h => ?_, fun h => h.subset hs⟩ rfl rfl
    rw [connectedComponentIn_eq hs, ← hyT]
    rw [← hyT] at h
    exact (connectedComponentIn_eq h).symm
  rw [AnalyticBorderedDiagram.eulerMeasure, FloerAnalysis.eulerMeasure,
    finsum_eq_single _ T fun R hne => ?_, finsum_eq_if, if_pos ⟨y, hy, hyT⟩]
  · rw [show FloerAnalysis.regionValue n T = 1 from hyT ▸ (hval y hy).trans (if_pos hyT)]
    simp
  · rw [finsum_eq_if]
    split
    · rename_i hR
      obtain ⟨x, hx, rfl⟩ := hR
      rw [hval x hx, if_neg hne]
      simp
    · rfl

end Diagram

/-- An open convex piece of the plane that the torus does not identify has Euler characteristic
one on the torus. -/
theorem eulerCharacteristic_proj {T : Set ℂ} (ho : IsOpen T) (hc : Convex ℝ T) (hne : T.Nonempty)
    (hi : InjOn proj T) : AlgebraicTopology.eulerCharacteristic ↥(proj '' T) = 1 := by
  let f : T → AngleTorus := fun z => proj z
  have hf : Topology.IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap (continuous_proj.comp continuous_subtype_val)
      (fun a b h => Subtype.ext (hi a.2 b.2 h))
      (AnalyticDiagramTest.isOpenMap_proj.domRestrict ho)
  have : ContractibleSpace T := hc.contractibleSpace hne
  have : ContractibleSpace ↥(proj '' T) :=
    (hf.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (image_eq_range _ _).symm)).symm.contractibleSpace
  unfold AlgebraicTopology.eulerCharacteristic
  rw [finsum_eq_single _ 0 fun n hn => by
      rw [AlgebraicTopology.bettiNumber_of_contractibleSpace hn]; simp,
    AlgebraicTopology.bettiNumber_zero_of_pathConnectedSpace]
  simp

open AnalyticDiagramTest in
/-- **The angle at a corner at the puncture.**  Where `u` is a map of the plane turned back by
`δ` and `g` stays in the fourth quadrant, the angle in the chart at the puncture stays between
`-π/4 - δ` and `-3π/4 - δ`, and takes these values where `g` is real and where it is imaginary. -/
theorem exists_cornerAngle {X : Type*} [TopologicalSpace X] {g : X → ℂ} (hg : Continuous g)
    {u : X → AngleTorus} (δ : ℝ)
    (hu : ∀ r, u r = proj ((Complex.exp ((δ : ℂ) * Complex.I))⁻¹ * g r)) {p : X} (hp : g p = 0)
    (hne : ∀ r, r ≠ p → g r ≠ 0) (hquad : ∀ r, 0 ≤ (g r).re ∧ (g r).im ≤ 0) :
    ∃ U ∈ 𝓝 p, ∃ θ : X → ℝ, ContinuousOn θ (U \ {p}) ∧ ∀ r ∈ U \ {p},
      (u r ∈ (endChart (AngleTorus.mk 1 1)).source ∧
        endChart (AngleTorus.mk 1 1) (u r) =
          (‖endChart (AngleTorus.mk 1 1) (u r)‖ : ℂ) * Complex.exp ((θ r : ℂ) * Complex.I) ∧
        θ r ∈ Icc (-(3 * π / 4) - δ) (-(π / 4) - δ)) ∧
      ((g r).im = 0 → θ r = -(π / 4) - δ) ∧ ((g r).re = 0 → θ r = -(3 * π / 4) - δ) := by
  have hπ := Real.pi_pos
  refine ⟨{r | ‖g r‖ < 1}, (isOpen_lt hg.norm continuous_const).mem_nhds (by simp [hp]),
    fun r => -(π / 4) - δ + (g r).arg, fun r hr => ?_,
    fun r hr => ⟨⟨?_, ?_, ?_⟩, fun h => ?_, fun h => ?_⟩⟩
  · have hs : g r ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      rcases (hquad r).1.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr fun h' => hne r hr.2 (Complex.ext h.symm h')
    exact (continuousAt_const.add
      (ContinuousAt.comp (Complex.continuousAt_arg hs) hg.continuousAt)).continuousWithinAt
  all_goals try
    have hw : rotation ((Complex.exp ((δ : ℂ) * Complex.I))⁻¹ * g r) ∈
        (endChart (AngleTorus.mk 1 1)).target := by
      rw [endChart_target, mem_ball_zero_iff, norm_rotation, norm_mul, norm_inv,
        Complex.norm_exp_ofReal_mul_I, inv_one, one_mul]
      exact hr.1
    have he : (endChart (AngleTorus.mk 1 1)).symm
        (rotation ((Complex.exp ((δ : ℂ) * Complex.I))⁻¹ * g r)) = u r := by
      show (AngleTorus.chart (AngleTorus.mk 1 1)).symm (rotation.symm (rotation _)) = _
      rw [rotation.symm_apply_apply, AngleTorus.chart_symm_apply, hu]
      show AngleTorus.mk (1 * _) (1 * _) = _
      rw [one_mul, one_mul]
      rfl
  · rw [← he]
    exact (endChart (AngleTorus.mk 1 1)).map_target hw
  · rw [← he, (endChart _).right_inv hw, norm_rotation, norm_mul, norm_inv,
      Complex.norm_exp_ofReal_mul_I, inv_one, one_mul]
    show Complex.exp ((-(π / 4) : ℝ) * Complex.I) *
      ((Complex.exp ((δ : ℂ) * Complex.I))⁻¹ * g r) = _
    rw [← Complex.exp_neg]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (g r)]
    rw [← mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · have hlo : -(π / 2) ≤ (g r).arg := Complex.neg_pi_div_two_le_arg_iff.2 (Or.inl (hquad r).1)
    have hhi : (g r).arg ≤ 0 := by
      rcases (hquad r).2.lt_or_eq with h | h
      · exact (Complex.arg_neg_iff.2 h).le
      · exact (Complex.arg_eq_zero_iff.2 ⟨(hquad r).1, h⟩).le
    exact ⟨by linarith, by linarith⟩
  · simp [Complex.arg_eq_zero_iff.2 ⟨(hquad r).1, h⟩]
  · have h2 : (g r).im < 0 :=
      lt_of_le_of_ne (hquad r).2 fun h' => hne r hr.2 (Complex.ext h h')
    simp only [Complex.arg_eq_neg_pi_div_two_iff.2 ⟨h, h2⟩]
    ring

open Canon.Models Canon.Models.CayleyDisc in
/-- **A map holomorphic inside the disc is one to the torus.** -/
theorem holomorphic_proj_comp {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (b : Bool) :
    let s := {z : ℂ | 0 < z.im}
    let U : ℂ → AngleTorus :=
      (fun q : CayleyDisc.Surface => proj (f (val q))) ∘ (chart b).symm ∘
        EuclideanHalfSpace.ofComplex
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U s ∧ ∀ z ∈ s,
      let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z
      D Complex.I = Complex.I * D 1 := by
  intro s U
  have hlt : ∀ z ∈ s, ‖invCayley b z‖ < 1 := fun z (hz : 0 < z.im) => by
    rw [norm_invCayley, div_lt_one (norm_pos_iff.2 (add_I_ne_zero hz.le)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    nlinarith
  have hval : ∀ z ∈ s, val ((chart b).symm (EuclideanHalfSpace.ofComplex z)) = invCayley b z :=
    fun z hz => by rw [val_chart_symm, EuclideanHalfSpace.toComplex_ofComplex (le_of_lt hz)]
  have hs : IsOpen s := isOpen_lt continuous_const Complex.continuous_im
  have hU : ∀ z ∈ s, U =ᶠ[𝓝 z] fun w => proj (f (invCayley b w)) := fun z hz => by
    filter_upwards [hs.mem_nhds hz] with w hw
    show proj (f (val ((chart b).symm (EuclideanHalfSpace.ofComplex w)))) = _
    rw [hval w hw]
  have hd : DifferentiableOn ℂ (fun w => f (invCayley b w)) s :=
    hf.comp (fun z hz => (((differentiableAt_id.sub_const Complex.I).const_mul
      (centre b)).div (differentiableAt_id.add_const Complex.I)
        (add_I_ne_zero (le_of_lt hz))).differentiableWithinAt)
      fun z hz => mem_ball_zero_iff.2 (hlt z hz)
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · refine (ContMDiffAt.congr_of_eventuallyEq ?_ (hU z hz)).contMDiffWithinAt
    have hsm : ContDiffAt ℝ ∞ (fun w => f (invCayley b w)) z :=
      ((hd.contDiffOn (n := ∞) hs).restrict_scalars ℝ).contDiffAt (hs.mem_nhds hz)
    have hc := hsm.continuousAt
    obtain ⟨c, hc'⟩ := eventually_chartAt_proj (proj (f (invCayley b z))) (f (invCayley b z))
      (mem_chart_source ℂ _)
    have hsm' : ContMDiffAt (M' := AngleTorus) 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (fun w => proj (f (invCayley b w))) z := by
      rw [contMDiffAt_iff]
      refine ⟨continuous_proj.continuousAt.comp hc, ?_⟩
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        Function.comp_id, modelWithCornersSelf_coe, range_id, id]
      refine ContDiffAt.contDiffWithinAt
        ((hsm.add (contDiffAt_const (c := c))).congr_of_eventuallyEq ?_)
      filter_upwards [hc.eventually hc'] with w hw
      exact hw
    exact hsm'
  · let D := deriv (fun w => f (invCayley b w)) z
    have h1 := (hd.differentiableAt (hs.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have h2 := (TorusDisk.hasMFDerivAt_proj_comp h1).congr_of_eventuallyEq (hU z hz)
    have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z =
        ((ContinuousLinearMap.toSpanSingleton ℂ D).restrictScalars ℝ) := h2.mfderiv
    show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z : ℂ →L[ℝ] ℂ) Complex.I = _
    simp only [h3]
    show Complex.I • D = Complex.I * ((1 : ℂ) • D)
    rw [one_smul, smul_eq_mul]

end BorderedFloer.EmbeddedDomain
