/-
Clocks that see the kernel of the linearised equation of a disc in a symmetric product.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.OrbitChart
import Canon.Lemmas.FloerAnalysis.GenericCurves.AdjointSolutions
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointMotion
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripClock
import Canon.Lemmas.FloerAnalysis.NICE.RegularFrame
import Canon.Lemmas.FloerAnalysis.TR.UniqueContinuation

/-!
# Clocks for the kernel

The linearised equation of a disc in a symmetric product has a kernel of finite dimension.  Its
elements are determined by the motion of the points of the tuples over small rectangles near one
end of the strip.

## Main results

* `FloerAnalysis.GenericCurves.eq_zero_of_rep_eventuallyEq`: unique continuation.
* `FloerAnalysis.GenericCurves.exists_clocks`
* `FloerAnalysis.GenericCurves.exists_forall_integral_eq`: elements of the kernel that are dual to
  these clocks.
* `FloerAnalysis.GenericCurves.exists_clock_ne_zero`: none of these clocks is zero.
-/

open Complex Filter FloerAnalysis.TR HeegaardFloer Manifold MeasureTheory Metric Set
open SymmetricProductSpace Topology
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- **Unique continuation**: an element of the kernel of the linearised equation is zero if it
vanishes near one point of the strip. -/
theorem eq_zero_of_rep_eventuallyEq {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {u : C(closedBall (0 : ℂ) 1, X)}
    {ξ : StripSections d p} (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => J) (chartZero Φ fun _ => J))
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u)
    {η : StripSections d p} (hη : linearisation Φ J ξ η = 0) {q : ℝ × ℝ}
    (hq : q ∈ Transverse.openStrip) (h0 : CR.rep η =ᶠ[𝓝 q] 0) : η = 0 := by
  obtain ⟨A, B, hA, hB, hsq, -, hlin, -⟩ :=
    exists_linearisation_eq_linOperator hp hp' hJ h hab hsm hends hξ
  obtain ⟨a, ha⟩ := hA.2 0 le_top
  obtain ⟨b, hb⟩ := hB.2 0 le_top
  have hb' (q : ℝ × ℝ) (hq : q ∈ strip) : ‖B q‖ ≤ b := by simpa using hb () q hq
  rw [hlin] at hη
  obtain ⟨hs, he⟩ := Transverse.contDiffOn_rep_of_linOperator_eq hp hp' (hA.1 ()) (hB.1 ()) hsq
    ⟨max a b, fun q hq => ⟨le_max_of_le_left (by simpa using ha () q hq),
      le_max_of_le_right (hb' q hq)⟩⟩ (g := 0) contDiffOn_const MemLp.zero' (η := η)
    (hη.trans (MemLp.toLp_zero _).symm)
  have h1 : EqOn (CR.rep η ∘ equivRealProdCLM) 0 (equivRealProdCLM ⁻¹' Transverse.openStrip) := by
    have hU : IsOpen (equivRealProdCLM ⁻¹' Transverse.openStrip) :=
      Transverse.isOpen_openStrip.preimage equivRealProdCLM.continuous
    refine FloerAnalysis.eqOn_zero_of_dbar_le (J := A ∘ equivRealProdCLM)
      (z₀ := equivRealProdCLM.symm q) hU
      (((convex_Ioo 0 1).prod convex_univ).linear_preimage
        equivRealProdCLM.toLinearMap).isPreconnected
      ((((hA.1 ()).mono Transverse.openStrip_subset_strip).of_le ENat.LEInfty.out).comp
        equivRealProdCLM.contDiff.contDiffOn fun z hz => hz)
      (fun z hz => hsq _ (Transverse.openStrip_subset_strip hz))
      ((hs.of_le ENat.LEInfty.out).comp equivRealProdCLM.contDiff.contDiffOn fun z hz => hz)
      (fun z hz => ⟨b, ?_⟩) (by simpa using hq) ?_
    · filter_upwards [hU.mem_nhds hz] with z hz
      have h1 : _ = -B (z.re, z.im) (CR.rep η (z.re, z.im)) :=
        eq_neg_of_add_eq_zero_left (he (z.re, z.im) hz)
      have h2 := (B (z.re, z.im)).le_of_opNorm_le (hb' _ (Transverse.openStrip_subset_strip hz))
        (CR.rep η (z.re, z.im))
      rw [← norm_neg, ← h1] at h2
      simpa [equivRealProdCLM.comp_right_fderiv] using h2
    · refine equivRealProdCLM.continuous.continuousAt.eventually (p := fun q => CR.rep η q = 0) ?_
      rwa [equivRealProdCLM.apply_symm_apply]
  refine GLUB.eq_of_rep_eqOn hp hp' ?_
  rw [map_zero]
  refine EqOn.of_subset_closure (s := Transverse.openStrip) (fun q hq => ?_) (CR.continuousOn_rep η)
    continuousOn_const Transverse.openStrip_subset_strip ?_
  · simpa using h1 (x := equivRealProdCLM.symm q) (by simpa using hq)
  · rw [Transverse.openStrip, closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
    rfl

/-- A simple point of a tuple is its only point in a small disc about it, away from `K`. -/
private theorem exists_mem_onePoint_disjoint {S : Type*} [TopologicalSpace S] {d : ℕ} {K : Set S}
    (hK : IsClosed K) {s : SymmetricProductSpace S d} {p : S} (hs : (points s).Nodup)
    (hp : p ∈ points s) (hpK : p ∉ K) {φ : OpenPartialHomeomorph S ℂ} (hpφ : p ∈ φ.source) :
    ∃ r > 0, closedBall (φ p) r ⊆ φ.target ∧ s ∈ onePoint φ (φ p) r d ∧
      Disjoint (φ.symm '' closedBall (φ p) r) K := by
  obtain ⟨r, hr, hrφ, q, t, hqt, hq, hqr, ht⟩ := exists_mem_onePoint hs hp hpφ
  have h1 : ∀ᶠ z in 𝓝 (φ p), φ.symm z ∉ K :=
    (φ.continuousAt_symm (φ.map_source hpφ)).eventually (p := fun z => z ∉ K) <| by
      rw [φ.left_inv hpφ]
      exact hK.isOpen_compl.mem_nhds hpK
  obtain ⟨r', hr', h1⟩ := nhds_basis_closedBall.eventually_iff.1 h1
  have h2 : q = p := by
    rw [hqt, Multiset.mem_cons] at hp
    exact (hp.resolve_right fun h => (ht p h hpφ).not_gt (by simpa)).symm
  refine ⟨min r r', lt_min hr hr', (closedBall_subset_closedBall (min_le_left _ _)).trans hrφ,
    ⟨q, t, hqt, hq, by simp [h2, hr, hr'], fun p hp hpφ => (min_le_left _ _).trans_lt
      (ht p hp hpφ)⟩, disjoint_left.2 ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact h1 (closedBall_subset_closedBall (min_le_right _ _) hz)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Tα Tβ : Set (SymmetricProductSpace S d)}
  {x y : SymmetricProductSpace S d} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {ξ : StripSections d p} {K : Set S}

/-- A field along a disc that is not zero moves one of the points of the tuple, if these are
different. -/
theorem exists_pointVelocity_ne_zero (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (hK : IsClosed K) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hqu : (points (stripForm u q)).Nodup) (hqK : ∀ s ∈ points (stripForm u q), s ∉ K)
    {v : Fin d → ℂ} (hv : v ≠ 0) :
    ∃ (φ : OpenPartialHomeomorph S ℂ) (c : ℂ) (r : ℝ), φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧
      0 < r ∧ closedBall c r ⊆ φ.target ∧ Disjoint (φ.symm '' closedBall c r) K ∧
      stripForm u q ∈ onePoint φ c r d ∧ coordinate φ c r (stripForm u q) = 0 ∧
      pointVelocity Φ φ c r (q, CR.rep ξ q) v ≠ 0 := by
  obtain ⟨s, hs⟩ := isQuotientMap_mk.surjective (stripForm u q)
  have hsi : Function.Injective s := by
    rwa [← hs, points_mk, Multiset.coe_nodup, List.nodup_ofFn] at hqu
  have h1 (j : Fin d) : s j ∈ points (stripForm u q) := hs ▸ mem_points_mk.2 ⟨j, rfl⟩
  choose r hr0 hrt hr hrK using fun j => exists_mem_onePoint_disjoint hK hqu (h1 j)
    (hqK _ (h1 j)) (mem_chart_source ℂ (s j))
  have h2 (j : Fin d) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (s j)
  have h3 (j : Fin d) : ∃ t, points (stripForm u q) = s j ::ₘ t ∧ ∀ p ∈ t,
      p ∈ (chartAt ℂ (s j)).source → r j < ‖chartAt ℂ (s j) p - chartAt ℂ (s j) (s j)‖ := by
    obtain ⟨p, t, hpt, -, -, ht⟩ := hr j
    have h3 := h1 j
    rw [hpt, Multiset.mem_cons] at h3
    obtain h3 | h3 := h3
    · exact ⟨t, h3 ▸ hpt, ht⟩
    · simpa using (hr0 j).trans (ht _ h3 (mem_chart_source ℂ (s j)))
  choose t hst ht using h3
  let A : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) := LinearMap.pi fun j =>
    (pointVelocity Φ (chartAt ℂ (s j)) (chartAt ℂ (s j) (s j)) (r j) (q, CR.rep ξ q)).toLinearMap
  have hA : Function.Surjective A := fun b => by
    refine ⟨∑ j, pointMotion Ψ u (chartAt ℂ (s j)) (chartAt ℂ (s j) (s j)) (r j) q (b j),
      funext fun i => ?_⟩
    have h4 (j : Fin d) := pointVelocity_pointMotion h hξ (h2 j) (hrt j) hq (hst j)
      (mem_chart_source ℂ (s j)) (by simpa using hr0 j) (ht j) (b j)
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · exact (h4 i).1
    · intro j _ hj
      refine (h4 j).2 _ (h2 i) _ _ (hrt i) (hr i) fun h5 => ht i _ ?_ h5
      have h6 := h1 j
      rw [hst i, Multiset.mem_cons] at h6
      exact h6.resolve_left (hsi.ne hj)
    · exact fun h => absurd (Finset.mem_univ i) h
  obtain ⟨j, hj⟩ := Function.ne_iff.1
    ((map_ne_zero_iff A (LinearMap.injective_iff_surjective.2 hA)).2 hv)
  refine ⟨_, _, _, h2 j, hr0 j, hrt j, hrK j, hr j, ?_, hj⟩
  rw [coordinate_eq_of_mem (hr j) (h1 j) (mem_chart_source ℂ (s j)) (by simpa using hr0 j),
    sub_self]

/-- Fields along the strip are continuous. -/
theorem continuousAt_rep (η : StripSections d p) {ζ : ℂ} (hζ : ζ.re ∈ Ioo 0 1) :
    ContinuousAt (fun ζ : ℂ => CR.rep η (ζ.re, ζ.im)) ζ :=
  ContinuousAt.comp (f := fun ζ : ℂ => (ζ.re, ζ.im)) ((CR.continuousOn_rep η).continuousAt
    (mem_of_superset (Transverse.isOpen_openStrip.mem_nhds
      (show (ζ.re, ζ.im) ∈ Transverse.openStrip from ⟨hζ, mem_univ _⟩))
        Transverse.openStrip_subset_strip)) (by fun_prop)

/-- The velocities of the points along a disc are continuous. -/
theorem continuousAt_pointVelocity (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target) {ζ : ℂ}
    (hζ : ζ.re ∈ Ioo 0 1) (hu : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c r d) :
    ContinuousAt (fun ζ : ℂ => pointVelocity Φ φ c r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im))) ζ := by
  have hq : (ζ.re, ζ.im) ∈ strip := ⟨Ioo_subset_Icc_self hζ, mem_univ _⟩
  have h1 : IsOpen (V ∩ Φ ⁻¹' onePoint φ c r d) :=
    h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source (isOpen_onePoint hc)
  refine ContinuousAt.comp
    (f := fun ζ : ℂ => ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im))) (g := pointVelocity Φ φ c r)
    ((contDiffOn_pointVelocity h hφ hc).continuousOn.continuousAt (h1.mem_nhds
      ⟨h.subset_source ⟨hq, hξ.mem_ball _⟩, ?_⟩))
    ((by fun_prop : ContinuousAt (fun ζ : ℂ => (ζ.re, ζ.im)) ζ).prodMk (continuousAt_rep ξ hζ))
  rwa [mem_preimage, ← hξ.2 _ hq]

/-- The function under the integral of a clock. -/
private theorem IsStripClock.continuous (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ} {α β : ℝ → ℝ}
    (hc : IsStripClock (fun ζ => stripForm u (ζ.re, ζ.im)) K φ c r α β) (e : ℂ)
    (η : StripSections d p) :
    Continuous (fun ζ : ℂ => ⟪(α ζ.re * β ζ.im) • e, pointVelocity Φ φ c r
      ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (CR.rep η (ζ.re, ζ.im))⟫) ∧
    HasCompactSupport (fun ζ : ℂ => ⟪(α ζ.re * β ζ.im) • e, pointVelocity Φ φ c r
      ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (CR.rep η (ζ.re, ζ.im))⟫) := by
  have h1 : IsCompact (tsupport α ×ℂ tsupport β) :=
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport α)
      (hc.tsupport_subset.trans Ioo_subset_Icc_self)).reProdIm hc.hasCompactSupport
  have h2 {ζ : ℂ} (hζ : ζ ∉ tsupport α ×ℂ tsupport β) : α ζ.re * β ζ.im = 0 := by
    by_contra h3
    exact hζ ⟨subset_tsupport _ (left_ne_zero_of_mul h3),
      subset_tsupport _ (right_ne_zero_of_mul h3)⟩
  refine ⟨continuous_iff_continuousAt.2 fun ζ => ?_, h1.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun ζ hζ => ?_) h1.isClosed)⟩
  · by_cases hζ : ζ ∈ tsupport α ×ℂ tsupport β
    · exact ContinuousAt.inner
        (((hc.contDiff_re.continuous.comp continuous_re).mul
          (hc.contDiff_im.continuous.comp continuous_im)).smul continuous_const).continuousAt
        ((continuousAt_pointVelocity h hξ hc.mem_maximalAtlas hc.closedBall_subset
          (hc.tsupport_subset hζ.1) (hc.mem_onePoint ζ hζ.1 hζ.2)).clm_apply
            (continuousAt_rep η (hc.tsupport_subset hζ.1)))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [h1.isClosed.isOpen_compl.mem_nhds hζ] with ζ hζ
      rw [h2 hζ, zero_smul, inner_zero_left]
  · by_contra h3
    exact hζ (by simp only [h2 h3, zero_smul, inner_zero_left])

/-- One clock for a field that is not zero at one point of the strip. -/
private theorem exists_clock (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u)
    (hK : IsClosed K) {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOs : O ⊆ Transverse.openStrip)
    (hOu : ∀ q ∈ O, (points (stripForm u q)).Nodup ∧ ∀ s ∈ points (stripForm u q), s ∉ K)
    {η : StripSections d p} {q : ℝ × ℝ} (hq : q ∈ O) (h0 : CR.rep η q ≠ 0) :
    ∃ (φ : OpenPartialHomeomorph S ℂ) (c : ℂ) (r : ℝ) (α β : ℝ → ℝ) (e : ℂ),
      IsStripClock (fun ζ => stripForm u (ζ.re, ζ.im)) K φ c r α β ∧
      ∫ ζ : ℂ, ⟪(α ζ.re * β ζ.im) • e, pointVelocity Φ φ c r
        ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (CR.rep η (ζ.re, ζ.im))⟫ ≠ 0 := by
  have hqs := hOs hq
  obtain ⟨φ, c, r, hφ, hr, hc, hcK, hqc, hc0, hne⟩ := exists_pointVelocity_ne_zero h hξ hK
    (Transverse.openStrip_subset_strip hqs) (hOu q hq).1 (hOu q hq).2 h0
  set e := pointVelocity Φ φ c r (q, CR.rep ξ q) (CR.rep η q)
  let m (ζ : ℂ) : ℂ := pointVelocity Φ φ c r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im))
    (CR.rep η (ζ.re, ζ.im))
  have h1 : ∀ᶠ ζ : ℂ in 𝓝 ⟨q.1, q.2⟩, (ζ.re, ζ.im) ∈ O ∧
      (stripForm u (ζ.re, ζ.im) ∈ onePoint φ c r d ∧
        ‖coordinate φ c r (stripForm u (ζ.re, ζ.im))‖ < r / 8) ∧ 0 < ⟪e, m ζ⟫ := by
    have h2 : Tendsto (fun ζ : ℂ => (ζ.re, ζ.im)) (𝓝 ⟨q.1, q.2⟩) (𝓝 q) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    have h3 : ContinuousAt (stripForm u) q := (StripDisc.continuousOn_stripForm u).continuousAt
      (mem_of_superset (Transverse.isOpen_openStrip.mem_nhds hqs)
        Transverse.openStrip_subset_strip)
    have h4 := (continuousAt_pointVelocity (ζ := ⟨q.1, q.2⟩) h hξ hφ hc hqs.1 hqc).clm_apply
      (continuousAt_rep η hqs.1)
    have h5 : ∀ᶠ t in 𝓝 (stripForm u q), ‖coordinate φ c r t‖ < r / 8 :=
      ((contMDiffOn_coordinate hφ hc).continuousOn.continuousAt
        ((isOpen_onePoint hc).mem_nhds hqc)).norm.eventually_lt_const (by simpa [hc0])
    exact (h2.eventually (hO.mem_nhds hq)).and (((h3.tendsto.comp h2).eventually
      (inter_mem ((isOpen_onePoint hc).mem_nhds hqc) h5)).and
        ((continuousAt_const.inner h4).eventually (lt_mem_nhds (real_inner_self_pos.2 hne))))
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 h1
  let α : ContDiffBump q.1 := ⟨ε / 9, ε / 8, by positivity, by linarith⟩
  let β : ContDiffBump q.2 := ⟨ε / 9, ε / 8, by positivity, by linarith⟩
  have h0' (ζ : ℂ) (hα : ζ.re ∈ tsupport α) (hβ : ζ.im ∈ tsupport β) :
      ζ ∈ ball (⟨q.1, q.2⟩ : ℂ) (ε / 3) := by
    rw [α.tsupport_eq, mem_closedBall, Real.dist_eq] at hα
    rw [β.tsupport_eq, mem_closedBall, Real.dist_eq] at hβ
    rw [mem_ball_iff_norm]
    refine (norm_le_abs_re_add_abs_im _).trans_lt ((add_le_add hα hβ).trans_lt ?_)
    change ε / 8 + ε / 8 < ε / 3
    linarith
  have h2 (ζ : ℂ) (hα : ζ.re ∈ tsupport α) (hβ : ζ.im ∈ tsupport β) := h1 (y := ζ)
    ((mem_ball.1 (h0' ζ hα hβ)).trans (by linarith))
  have h3 : IsStripClock (fun ζ => stripForm u (ζ.re, ζ.im)) K φ c r α β :=
    { mem_maximalAtlas := hφ
      closedBall_subset := hc
      disjoint := hcK
      contDiff_re := α.contDiff
      contDiff_im := β.contDiff
      tsupport_subset := fun s hs => (hOs (h2 ⟨s, q.2⟩ hs (by
        rw [β.tsupport_eq]
        exact mem_closedBall_self β.rOut_pos.le)).1).1
      hasCompactSupport := β.hasCompactSupport
      exists_subset_ball := ⟨⟨q.1, q.2⟩, ε / 3, by positivity, fun ζ hζ => h0' ζ hζ.1 hζ.2,
        fun ζ hζ => by
          obtain ⟨h3, h4, -⟩ := h1 (y := ζ) ((mem_closedBall.1 hζ).trans_lt (by linarith))
          exact ⟨(hOs h3).1, h4⟩⟩
      nodup := fun ζ hα hβ => (hOu _ (h2 ζ hα hβ).1).1
      notMem := fun ζ hα hβ => (hOu _ (h2 ζ hα hβ).1).2 }
  obtain ⟨h4, h5⟩ := h3.continuous h hξ e η
  refine ⟨φ, c, r, α, β, e, h3,
    (h4.integral_pos_of_hasCompactSupport_nonneg_nonzero h5 (fun ζ => ?_) (x := ⟨q.1, q.2⟩) ?_).ne'⟩
  · rw [Pi.zero_apply, real_inner_smul_left]
    by_cases h6 : α ζ.re * β ζ.im = 0
    · rw [h6, zero_mul]
    · exact mul_nonneg (mul_nonneg α.nonneg β.nonneg) (h2 ζ
        (subset_tsupport _ (left_ne_zero_of_mul h6))
        (subset_tsupport _ (right_ne_zero_of_mul h6))).2.2.le
  · rw [real_inner_smul_left]
    exact mul_ne_zero (mul_ne_zero (α.pos_of_mem_ball (mem_ball_self α.rOut_pos)).ne'
      (β.pos_of_mem_ball (mem_ball_self β.rOut_pos)).ne') (real_inner_self_pos.2 hne).ne'

/-- Some linear functions separate the points of a vector space: as many of them as it has
dimensions do so. -/
private theorem exists_forall_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E = n) {F : Set (Module.Dual ℝ E)}
    (hF : ∀ v, (∀ f ∈ F, f v = 0) → v = 0) :
    ∃ f : Fin n → Module.Dual ℝ E, (∀ i, f i ∈ F) ∧ ∀ v, (∀ i, f i v = 0) → v = 0 := by
  have h1 : Submodule.span ℝ F = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ F),
      (Submodule.eq_bot_iff _).2 fun v hv => hF v fun f hf =>
        (Submodule.mem_dualCoannihilator _).1 hv f (Submodule.subset_span hf),
      Submodule.dualAnnihilator_bot]
  have h2 := Submodule.exists_fun_fin_finrank_span_eq ℝ F
  rw [h1, finrank_top, Subspace.dual_finrank_eq, hn] at h2
  obtain ⟨f, hf, h2, -⟩ := h2
  refine ⟨f, hf, fun v hv => (Module.forall_dual_apply_eq_zero_iff ℝ v).1 fun g => ?_⟩
  refine Submodule.span_induction (p := fun g _ => g v = 0) (by rintro _ ⟨i, rfl⟩; exact hv i) rfl
    (fun a b _ _ ha hb => by rw [LinearMap.add_apply, ha, hb, add_zero])
    (fun a b _ hb => by rw [LinearMap.smul_apply, hb, smul_zero]) (h2 ▸ Submodule.mem_top : g ∈ _)

/-- **Clocks for the kernel**: as many functions in sheets of a disc, near its end at `x`, as the
kernel of the linearised equation has dimensions. The velocities of the points with zero products
with all of them are zero. -/
theorem exists_clocks (hp : 2 < p) (hp' : p ≠ ⊤) (hu : IsWhitneyDisk Tα Tβ x y u)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u)
    (hx : (points x).Nodup) (hK : IsClosed K) (hxK : ∀ s ∈ points x, s ∉ K)
    [FiniteDimensional ℝ (linearisation Φ (complexStructurePath _) ξ).ker] {n : ℕ}
    (hn : Module.finrank ℝ (linearisation Φ (complexStructurePath _) ξ).ker = n) :
    ∃ (φ : Fin n → OpenPartialHomeomorph S ℂ) (c : Fin n → ℂ) (r : Fin n → ℝ)
      (α β : Fin n → ℝ → ℝ) (e : Fin n → ℂ),
      (∀ i, IsStripClock (fun ζ => stripForm u (ζ.re, ζ.im)) K (φ i) (c i) (r i) (α i) (β i)) ∧
      ∀ η : StripSections d p, linearisation Φ (complexStructurePath _) ξ η = 0 →
        (∀ i, ∫ ζ : ℂ, ⟪(α i ζ.re * β i ζ.im) • e i, pointVelocity Φ (φ i) (c i) (r i)
          ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (CR.rep η (ζ.re, ζ.im))⟫ = 0) → η = 0 := by
  -- the strip near the end at `x`
  obtain ⟨T, hT⟩ := (NICE.exists_forall_stripForm_mem (u := u)
    ((isOpen_setOf_nodup.inter (isOpen_setOf_forall_mem hK.isOpen_compl)).mem_nhds ⟨hx, hxK⟩)).2
      (hu.1 _ rfl)
  have hO : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Iio T) := isOpen_Ioo.prod isOpen_Iio
  have hOs : Ioo (0 : ℝ) 1 ×ˢ Iio T ⊆ Transverse.openStrip := prod_mono_right (subset_univ _)
  -- the mean velocities as linear functions on the kernel
  obtain ⟨f, hf, h1⟩ := exists_forall_eq_zero
    (E := (linearisation Φ (complexStructurePath _) ξ).ker) hn (F := {f |
      ∃ (φ : OpenPartialHomeomorph S ℂ) (c : ℂ) (r : ℝ) (α β : ℝ → ℝ) (e : ℂ), IsStripClock
        (fun ζ => stripForm u (ζ.re, ζ.im)) K φ c r α β ∧ ∀ η, f η =
          ∫ ζ : ℂ, ⟪(α ζ.re * β ζ.im) • e, pointVelocity Φ φ c r
            ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (CR.rep η.1 (ζ.re, ζ.im))⟫}) fun η hη => by
    by_contra hne
    obtain ⟨q, hq, h0⟩ : ∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ Iio T, CR.rep η.1 q ≠ 0 := by
      by_contra! h0
      have hq : (1 / 2, T - 1) ∈ Ioo (0 : ℝ) 1 ×ˢ Iio T := ⟨by norm_num, sub_one_lt T⟩
      exact hne (Subtype.ext (eq_zero_of_rep_eventuallyEq hp hp'
        isAlmostComplexPath_complexStructurePath h hΦ hsm hends hξ η.2 (hOs hq)
        (eventually_of_mem (hO.mem_nhds hq) h0)))
    obtain ⟨φ, c, r, α, β, e, hc, h1⟩ := exists_clock h hξ hK hO hOs
      (fun q hq => hT q (Transverse.openStrip_subset_strip (hOs hq)) (le_of_lt hq.2)) hq h0
    have hi (η : StripSections d p) := (hc.continuous h hξ e η).1.integrable_of_hasCompactSupport
      (hc.continuous h hξ e η).2 (μ := volume)
    refine h1 (hη { toFun := _, map_add' := fun η η' => ?_, map_smul' := fun a η => ?_ }
      ⟨φ, c, r, α, β, e, hc, fun η => rfl⟩)
    · simp only [Submodule.coe_add, map_add, Pi.add_apply, inner_add_right]
      exact integral_add (hi η) (hi η')
    · simp only [Submodule.coe_smul, map_smul, Pi.smul_apply, inner_smul_right]
      exact integral_const_mul a _
  choose φ c r α β e hc hf using hf
  exact ⟨φ, c, r, α, β, e, hc, fun η hη hi =>
    congrArg Subtype.val (h1 ⟨η, hη⟩ fun i => (hf i _).trans (hi i))⟩

section

variable (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u)
  [FiniteDimensional ℝ (linearisation Φ (complexStructurePath _) ξ).ker] {n : ℕ}
  (hn : Module.finrank ℝ (linearisation Φ (complexStructurePath _) ξ).ker = n)
  {φ : Fin n → OpenPartialHomeomorph S ℂ} {c : Fin n → ℂ} {r : Fin n → ℝ}
  {α β : Fin n → ℝ → ℝ} {e : Fin n → ℂ}
  (hc : ∀ i, IsStripClock (fun ζ => stripForm u (ζ.re, ζ.im)) K (φ i) (c i) (r i) (α i) (β i))
  (hker : ∀ η : StripSections d p, linearisation Φ (complexStructurePath _) ξ η = 0 →
    (∀ i, ∫ ζ : ℂ, ⟪(α i ζ.re * β i ζ.im) • e i, pointVelocity Φ (φ i) (c i) (r i)
      ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (CR.rep η (ζ.re, ζ.im))⟫ = 0) → η = 0) (i : Fin n)

include h hξ hn hc hker

/-- If there are as many clocks as the kernel has dimensions, and they see the kernel, then each of
them has a dual element of the kernel. -/
theorem exists_forall_integral_eq : ∃ η : StripSections d p,
    linearisation Φ (complexStructurePath _) ξ η = 0 ∧
      ∀ k, ∫ ζ : ℂ, ⟪(α k ζ.re * β k ζ.im) • e k, pointVelocity Φ (φ k) (c k) (r k) ((ζ.re, ζ.im),
        CR.rep ξ (ζ.re, ζ.im)) (CR.rep η (ζ.re, ζ.im))⟫ = if k = i then 1 else 0 := by
  have hi (i) (η : StripSections d p) := ((hc i).continuous h hξ (e i) η).1
    |>.integrable_of_hasCompactSupport ((hc i).continuous h hξ (e i) η).2 (μ := volume)
  let L : (linearisation Φ (complexStructurePath _) ξ).ker →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun η i => ∫ ζ : ℂ, ⟪(α i ζ.re * β i ζ.im) • e i, pointVelocity Φ (φ i) (c i) (r i)
        ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (CR.rep η.1 (ζ.re, ζ.im))⟫
      map_add' := fun η η' => funext fun i => by
        simp only [Submodule.coe_add, map_add, Pi.add_apply, inner_add_right]
        exact integral_add (hi i η) (hi i η')
      map_smul' := fun a η => funext fun i => by
        simp only [Submodule.coe_smul, map_smul, Pi.smul_apply, inner_smul_right]
        exact integral_const_mul a _ }
  have h1 : Function.Injective L := LinearMap.ker_eq_bot.1 <| LinearMap.ker_eq_bot'.2 fun η hη =>
    Subtype.ext (hker η.1 η.2 (congrFun hη))
  obtain ⟨η, hη⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa)).1 h1
    (Pi.single i 1)
  exact ⟨η.1, η.2, fun k => (congrFun hη k).trans (Pi.single_apply i 1 k)⟩

/-- No clock is zero if there are as many as the kernel has dimensions, and they see the kernel. -/
theorem exists_clock_ne_zero : ∃ ζ : ℂ, (α i ζ.re * β i ζ.im) • e i ≠ 0 := by
  obtain ⟨η, -, hη⟩ := exists_forall_integral_eq h hξ hn hc hker i
  by_contra! h0
  refine zero_ne_one (α := ℝ) (((integral_eq_zero_of_ae <| .of_forall fun ζ =>
    (congrArg (⟪·, _⟫) (h0 ζ)).trans (inner_zero_left _)).symm.trans (hη i)).trans (if_pos rfl))

end

end FloerAnalysis.GenericCurves
