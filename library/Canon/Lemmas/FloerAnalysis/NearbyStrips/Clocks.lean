/-
The positions of the points of holomorphic maps near a disc, read off by smooth functions.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointVelocity
import Canon.Lemmas.FloerAnalysis.NearbyStrips.InnerLimit

/-!
# Clocks

We read off the position of one point of the tuples along a holomorphic disc by a smooth function
with compact support, and integrate over the strip. If a holomorphic map near the disc gives the
same integral, for a function near the given one, then the linear part of the difference is small
in comparison with the difference.

## Main results

* `FloerAnalysis.NearbyStrips.exists_clock_sq_le`
-/

open Complex Filter FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer MeasureTheory Metric
open Set Topology
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.NearbyStrips

/-- The values of a smooth function at nearby points, with the derivative in the second variable. -/
private theorem eventually_norm_sub_le {E F T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {G : E × F → T} {a : E × F} (hG : ContDiffAt ℝ ∞ G a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : (E × F) × F in 𝓝 (a, a.2), ‖G (q.1.1, q.2) - G q.1 -
      fderiv ℝ (fun v => G (q.1.1, v)) q.1.2 (q.2 - q.1.2)‖ ≤ ε * ‖q.2 - q.1.2‖ := by
  have h1 := hG.hasStrictFDerivAt (by simp)
  have h2 := (hasStrictFDerivAt_iff_isLittleO.1 h1).def (half_pos hε)
  have h3 : Tendsto (fun q : (E × F) × F => ((q.1.1, q.2), q.1)) (𝓝 (a, a.2)) (𝓝 (a, a)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have h4 : ∀ᶠ b in 𝓝 a, DifferentiableAt ℝ G b ∧ ‖fderiv ℝ G b - fderiv ℝ G a‖ < ε / 2 := by
    refine (((hG.of_le (m := 1) (by simp)).eventually (by simp)).mono fun b hb =>
      hb.differentiableAt (by simp)).and ?_
    have h5 : ContinuousAt (fderiv ℝ G) a := (hG.fderiv_right (m := 0) (by simp)).continuousAt
    simpa [dist_eq_norm] using h5.eventually (ball_mem_nhds _ (half_pos hε))
  filter_upwards [h3.eventually h2, continuous_fst.continuousAt.eventually h4] with q h5 h6
  have h7 : fderiv ℝ (fun v => G (q.1.1, v)) q.1.2 (q.2 - q.1.2) =
      fderiv ℝ G q.1 (0, q.2 - q.1.2) := by
    have h7 : HasFDerivAt G (fderiv ℝ G q.1) (q.1.1, q.1.2) := h6.1.hasFDerivAt
    exact DFunLike.congr_fun (h7.comp q.1.2 (hasFDerivAt_prodMk_right q.1.1 q.1.2)).fderiv _
  have h8 : ((q.1.1, q.2) - q.1 : E × F) = (0, q.2 - q.1.2) := by
    ext <;> simp
  rw [h8] at h5
  have h9 : ‖((0, q.2 - q.1.2) : E × F)‖ = ‖q.2 - q.1.2‖ := by simp
  rw [h7, ← h9]
  have h10 := (fderiv ℝ G q.1 - fderiv ℝ G a).le_of_opNorm_le h6.2.le (0, q.2 - q.1.2)
  rw [sub_apply] at h10
  have h11 := norm_sub_le (G (q.1.1, q.2) - G q.1 - fderiv ℝ G a (0, q.2 - q.1.2))
    (fderiv ℝ G q.1 (0, q.2 - q.1.2) - fderiv ℝ G a (0, q.2 - q.1.2))
  rw [sub_sub_sub_cancel_right] at h11
  linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Tα Tβ : Set (SymmetricProductSpace S d)}
  {x y : SymmetricProductSpace S d} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {ξ : StripSections d p}
  {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}

/-- Functions of the position of one point are nearly linear in the coordinates of a chart
family. -/
private theorem eventually_norm_clock_sub_le (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) {a : ℝ × ℝ} (ha : a ∈ Transverse.openStrip)
    (hau : stripForm u a ∈ onePoint φ c r d) {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {χ : (ℝ × ℝ) × ℂ → T} (hχ : ContDiff ℝ ∞ χ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 (a, stripForm u a), q ∈ W ∧ q.2 ∈ onePoint φ c r d ∧
      ‖χ (q.1, coordinate φ c r q.2) - χ (q.1, coordinate φ c r (stripForm u q.1)) -
        fderiv ℝ (fun w => χ (q.1, w)) (coordinate φ c r (stripForm u q.1))
          (pointVelocity Φ φ c r (q.1, CR.rep ξ q.1) (Ψ q - CR.rep ξ q.1))‖ ≤
        ε * ‖Ψ q - CR.rep ξ q.1‖ := by
  have haS := Transverse.openStrip_subset_strip ha
  have hS : strip ∈ 𝓝 a := mem_of_superset (Transverse.isOpen_openStrip.mem_nhds ha)
    Transverse.openStrip_subset_strip
  have hu : ContinuousAt (stripForm u) a :=
    (StripDisc.continuousOn_stripForm u).continuousAt hS
  obtain ⟨haW, haΨ⟩ := hξ.eq_inverse h haS
  have hΨ : ContinuousAt Ψ (a, stripForm u a) :=
    h.contMDiffOn_inverse.continuousOn.continuousAt (h.isOpen_target.mem_nhds haW)
  have hξc : ContinuousAt (CR.rep ξ) a := by
    refine (ContinuousAt.comp (f := fun q => (q, stripForm u q)) hΨ
      (continuousAt_id.prodMk hu)).congr ?_
    filter_upwards [hS] with q hq using (hξ.eq_inverse h hq).2
  have hV (q : ℝ × ℝ) (hq : q ∈ strip) : (q, CR.rep ξ q) ∈ V :=
    h.subset_source ⟨hq, hξ.mem_ball q⟩
  have hF {q : ℝ × ℝ} (hq : q ∈ strip) (hqu : stripForm u q ∈ onePoint φ c r d) :=
    contDiffAt_coordinate h hφ hc (hV q hq) (by rwa [← hξ.2 q hq])
  have h1 := eventually_norm_sub_le (hχ.contDiffAt.comp (a, CR.rep ξ a)
    (contDiffAt_fst.prodMk (hF haS hau))) hε
  have h2 : ContinuousAt (fun q : (ℝ × ℝ) × SymmetricProductSpace S d =>
      ((q.1, CR.rep ξ q.1), Ψ q)) (a, stripForm u a) :=
    (continuousAt_fst.prodMk (hξc.comp continuousAt_fst)).prodMk hΨ
  have h3 := h2.tendsto
  beta_reduce at h3
  rw [haΨ] at h3
  have hO := (isOpen_onePoint (d := d) hc).mem_nhds hau
  filter_upwards [h3.eventually h1, h.isOpen_target.mem_nhds haW, continuousAt_snd.eventually hO,
    continuousAt_fst.eventually (hS), continuousAt_fst.eventually (hu.eventually hO)]
    with q h4 h5 h6 h7 h8
  refine ⟨h5, h6, ?_⟩
  have h9 : DifferentiableAt ℝ (fun v => coordinate φ c r (Φ (q.1, v))) (CR.rep ξ q.1) :=
    ((hF h7 h8).differentiableAt (by simp)).comp _ (f := fun v => (q.1, v)) (by fun_prop)
  have h10 : fderiv ℝ (fun v => χ (q.1, coordinate φ c r (Φ (q.1, v)))) (CR.rep ξ q.1) =
      (fderiv ℝ (fun w => χ (q.1, w)) (coordinate φ c r (stripForm u q.1))).comp
        (pointVelocity Φ φ c r (q.1, CR.rep ξ q.1)) := by
    rw [hξ.2 _ h7]
    exact fderiv_comp (g := fun w => χ (q.1, w)) _ ((hχ.comp (f := fun w => (q.1, w))
      (by fun_prop)).differentiable (by simp) _) h9
  simp only [Function.comp_def, (h.right_inv q h5).2, ← hξ.2 _ h7, h10] at h4
  exact h4

/-- The square of an integral is at most a constant times the integral of the squares. -/
private theorem sq_setIntegral_norm_le {E : Type*} [NormedAddCommGroup E] {K : Set ℂ}
    (hK : IsCompact K) {G : ℂ → E} (hG : ContinuousOn G K) :
    (∫ ζ in K, ‖G ζ‖) ^ 2 ≤ (volume.real K + 1) * ∫ ζ in K, ‖G ζ‖ ^ 2 := by
  have h1 := hG.norm.integrableOn_compact (μ := volume) hK
  have h2 := (hG.norm.fun_pow 2).integrableOn_compact (μ := volume) hK
  set A := ∫ ζ in K, ‖G ζ‖
  set t := A / (volume.real K + 1)
  have hv : 0 ≤ volume.real K := measureReal_nonneg
  have hA : A = t * (volume.real K + 1) := (div_mul_cancel₀ _ (by positivity)).symm
  have h3 : 0 ≤ ∫ ζ in K, (‖G ζ‖ ^ 2 - 2 * t * ‖G ζ‖ + t ^ 2) := integral_nonneg fun ζ =>
    (sq_nonneg (‖G ζ‖ - t)).trans_eq (by ring)
  rw [integral_add (h2.fun_sub (h1.const_mul _)) (integrableOn_const hK.measure_lt_top.ne),
    integral_sub h2 (h1.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul] at h3
  change 0 ≤ _ - 2 * t * A + _ at h3
  rw [hA] at h3 ⊢
  nlinarith [sq_nonneg t]

/-- The velocities along the disc depend continuously on the time. -/
private theorem continuousAt_velocity (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) {a : ℝ × ℝ} (ha : a ∈ Transverse.openStrip)
    (hau : stripForm u a ∈ onePoint φ c r d) :
    ContinuousAt (fun q => pointVelocity Φ φ c r (q, CR.rep ξ q)) a := by
  have hS : strip ∈ 𝓝 a := mem_of_superset (Transverse.isOpen_openStrip.mem_nhds ha)
    Transverse.openStrip_subset_strip
  have haS := Transverse.openStrip_subset_strip ha
  have h1 : IsOpen (V ∩ Φ ⁻¹' onePoint φ c r d) :=
    h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source (isOpen_onePoint hc)
  refine ContinuousAt.comp (f := fun q => (q, CR.rep ξ q)) (g := pointVelocity Φ φ c r)
    ((contDiffOn_pointVelocity h hφ hc).continuousOn.continuousAt (h1.mem_nhds
      ⟨h.subset_source ⟨haS, hξ.mem_ball a⟩, ?_⟩))
    (continuousAt_id.prodMk ((CR.continuousOn_rep ξ).continuousAt hS))
  rwa [mem_preimage, ← hξ.2 a haS]

/-- The differences of the positions on a compact set, in the first order. -/
private theorem exists_clock_sub_le (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) {K : Set ℂ} (hK : IsCompact K)
    (hKu : ∀ ζ ∈ K, ζ.re ∈ Ioo 0 1 ∧ stripForm u (ζ.re, ζ.im) ∈ onePoint φ c r d) {χ : ℂ × ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {ε : ℝ} (hε : 0 < ε) :
    let s (z : SymmetricProductSpace S d) : ℂ := c + coordinate φ c r z
    ∃ ε' > 0, ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S d)), ∀ μ ∈ Ioc 0 ε',
      ∀ U : ℂ → SymmetricProductSpace S d,
      IsNearbyStrip d (fun ζ => stripForm u (ζ.re, ζ.im)) O μ U → ∀ ζ ∈ K,
        ζ.re ∈ Icc μ (1 - μ) ∧ ((ζ.re, ζ.im), U ζ) ∈ W ∧ U ζ ∈ onePoint φ c r d ∧
        ∀ χ' : ℂ × ℂ → ℝ, ContDiff ℝ 1 χ' →
          (∀ ζ w, ‖fderiv ℝ (fun w => χ' (ζ, w) - χ (ζ, w)) w‖ ≤ ε') →
          |χ' (ζ, s (U ζ)) - χ' (ζ, s (stripForm u (ζ.re, ζ.im))) -
            fderiv ℝ (fun w => χ (ζ, w)) (s (stripForm u (ζ.re, ζ.im)))
              (pointVelocity Φ φ c r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im))
                (gap Ψ (CR.rep ξ) U ζ))| ≤ ε * ‖gap Ψ (CR.rep ξ) U ζ‖ := by
  intro s
  have hK' : IsCompact ((fun ζ : ℂ => (ζ.re, ζ.im)) '' K) := hK.image (by fun_prop)
  have hKo : (fun ζ : ℂ => (ζ.re, ζ.im)) '' K ⊆ Transverse.openStrip := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact ⟨(hKu ζ hζ).1, mem_univ _⟩
  have hKu' : ∀ q ∈ (fun ζ : ℂ => (ζ.re, ζ.im)) '' K, stripForm u q ∈ onePoint φ c r d := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact (hKu ζ hζ).2
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn fun q hq =>
    (continuousAt_velocity h hξ hφ hc (hKo hq) (hKu' q hq)).continuousWithinAt
  obtain ⟨δ, hδ, hδK⟩ := hK'.exists_forall_le' (f := fun q => min q.1 (1 - q.1)) (a := 0)
    (by fun_prop) fun q hq => lt_min (hKo hq).1.1 (sub_pos.2 (hKo hq).1.2)
  let P : Set ((ℝ × ℝ) × SymmetricProductSpace S d) := {q | (q ∈ W ∧ q.2 ∈ onePoint φ c r d ∧
      ‖χ (⟨q.1.1, q.1.2⟩, s q.2) - χ (⟨q.1.1, q.1.2⟩, s (stripForm u q.1)) -
        fderiv ℝ (fun w => χ (⟨q.1.1, q.1.2⟩, w)) (s (stripForm u q.1))
          (pointVelocity Φ φ c r (q.1, CR.rep ξ q.1) (Ψ q - CR.rep ξ q.1))‖ ≤
        ε / 2 * ‖Ψ q - CR.rep ξ q.1‖) ∧
      ‖coordinate φ c r q.2 - coordinate φ c r (stripForm u q.1) -
        pointVelocity Φ φ c r (q.1, CR.rep ξ q.1) (Ψ q - CR.rep ξ q.1)‖ ≤
        1 * ‖Ψ q - CR.rep ξ q.1‖}
  have hP : ∀ q ∈ (fun ζ : ℂ => (ζ.re, ζ.im)) '' K, (q, stripForm u q) ∈ interior P := by
    intro q hq
    have h1 := eventually_norm_clock_sub_le h hξ hφ hc (hKo hq) (hKu' q hq)
      (χ := fun a => χ (⟨a.1.1, a.1.2⟩, c + a.2)) (hχ.comp ((equivRealProdCLM.symm.contDiff.comp
        contDiff_fst).prodMk (contDiff_const.add contDiff_snd))) (half_pos hε)
    have h2 := eventually_norm_clock_sub_le h hξ hφ hc (hKo hq) (hKu' q hq)
      (χ := fun a => a.2) contDiff_snd one_pos
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [h1, h2] with a h3 h4
    refine ⟨⟨h3.1, h3.2.1, ?_⟩, ?_⟩
    · have h5 := h3.2.2
      rwa [fderiv_comp_add_left (f := fun w => χ (⟨a.1.1, a.1.2⟩, w))] at h5
    · have h5 := h4.2.2
      rwa [fderiv_fun_id] at h5
  refine ⟨min δ (ε / (2 * (1 + |M|))), by positivity, _, mem_nhdsSet_diagonal hK'
    ((StripDisc.continuousOn_stripForm u).mono (hKo.trans Transverse.openStrip_subset_strip))
    isOpen_interior hP, fun μ hμ U hU ζ hζ => ?_⟩
  have hζ' : (ζ.re, ζ.im) ∈ (fun ζ : ℂ => (ζ.re, ζ.im)) '' K := ⟨ζ, hζ, rfl⟩
  have h1 := le_min_iff.1 ((hμ.2.trans (min_le_left _ _)).trans (hδK _ hζ'))
  have h2 : ζ.re ∈ Icc μ (1 - μ) := ⟨h1.1, by linarith [h1.2]⟩
  obtain ⟨⟨hW, hO, h3⟩, h4⟩ := interior_subset (hU.mem ζ h2 _ hζ' rfl)
  refine ⟨h2, hW, hO, fun χ' hχ' hd => ?_⟩
  change ‖_ - _ - fderiv ℝ (fun w => χ (ζ, w)) _ (pointVelocity Φ φ c r _ (gap Ψ (CR.rep ξ) U ζ))‖ ≤
    ε / 2 * ‖gap Ψ (CR.rep ξ) U ζ‖ at h3
  change ‖_ - _ - pointVelocity Φ φ c r _ (gap Ψ (CR.rep ξ) U ζ)‖ ≤
    1 * ‖gap Ψ (CR.rep ξ) U ζ‖ at h4
  generalize gap Ψ (CR.rep ξ) U ζ = m at h3 h4 ⊢
  dsimp only at h3 h4
  have h5 : ‖s (U ζ) - s (stripForm u (ζ.re, ζ.im))‖ ≤ (1 + |M|) * ‖m‖ := by
    have h6 := (pointVelocity Φ φ c r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im))).le_of_opNorm_le
      ((hM _ hζ').trans (le_abs_self M)) m
    rw [add_sub_add_left_eq_sub]
    linarith [norm_le_norm_sub_add (coordinate φ c r (U ζ) -
      coordinate φ c r (stripForm u (ζ.re, ζ.im)))
      (pointVelocity Φ φ c r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) m)]
  have h6 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun w => χ' (ζ, w) - χ (ζ, w)) (fun w _ => ?_) (fun w _ => hd ζ w)
    (mem_univ (s (stripForm u (ζ.re, ζ.im)))) (mem_univ (s (U ζ)))
  · have h7 : min δ (ε / (2 * (1 + |M|))) * ‖s (U ζ) - s (stripForm u (ζ.re, ζ.im))‖ ≤
        ε / 2 * ‖m‖ := by
      refine (mul_le_mul (min_le_right _ _) h5 (norm_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    refine le_trans (le_of_eq (congrArg _ ?_)) ((norm_add_le _ _).trans
      ((add_le_add (h6.trans h7) h3).trans_eq (by ring)))
    ring
  · exact ((hχ'.differentiable one_ne_zero).comp (by fun_prop : Differentiable ℝ fun w : ℂ =>
      (ζ, w)) w).sub ((hχ.differentiable (by simp)).comp (by fun_prop : Differentiable ℝ
        fun w : ℂ => (ζ, w)) w)

/-- **Clocks**: a function of the position of one point of the tuples hardly changes its integral,
in the first order, if the integral of a nearby function does not change. -/
theorem exists_clock_sq_le (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) {K : Set ℂ} (hK : IsCompact K)
    (hKu : ∀ ζ ∈ K, ζ.re ∈ Ioo 0 1 ∧ stripForm u (ζ.re, ζ.im) ∈ onePoint φ c r d) {χ : ℂ × ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχK : ∀ ζ w, χ (ζ, w) ≠ 0 → ζ ∈ K) :
    let s (z : SymmetricProductSpace S d) : ℂ := c + coordinate φ c r z
    let ψ (q : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] ℝ :=
      (fderiv ℝ (fun w => χ (⟨q.1, q.2⟩, w)) (s (stripForm u q))).comp
        (pointVelocity Φ φ c r (q, CR.rep ξ q))
    Continuous ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Transverse.openStrip ∧ ∀ ε > 0, ∃ ε' > 0,
      ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S d)), ∀ μ ∈ Ioc 0 ε',
        ∀ U : ℂ → SymmetricProductSpace S d,
        IsNearbyStrip d (fun ζ => stripForm u (ζ.re, ζ.im)) O μ U →
        ∀ χ' : ℂ × ℂ → ℝ, ContDiff ℝ 1 χ' → (∀ ζ w, χ' (ζ, w) ≠ 0 → ζ ∈ K) →
          (∀ ζ w, ‖fderiv ℝ (fun w => χ' (ζ, w) - χ (ζ, w)) w‖ ≤ ε') →
          ∫ ζ, χ' (ζ, s (U ζ)) = ∫ ζ, χ' (ζ, s (stripForm u (ζ.re, ζ.im))) →
            (∫ q in tsupport ψ, ψ q (gap Ψ (CR.rep ξ) U ⟨q.1, q.2⟩)) ^ 2 ≤
              ε * ∫ ζ in K, ‖gap Ψ (CR.rep ξ) U ζ‖ ^ 2 := by
  intro s ψ
  have hψ0 (ζ : ℂ) (hζ : ζ ∉ K) : ψ (ζ.re, ζ.im) = 0 := by
    have h1 : (fun w => χ (ζ, w)) = 0 := funext fun w => not_imp_comm.1 (hχK ζ w) hζ
    simp only [ψ, Complex.eta, h1]
    simp
  have hψs : tsupport ψ ⊆ (fun ζ : ℂ => (ζ.re, ζ.im)) '' K := by
    refine closure_minimal (fun q hq => ?_) (hK.image (by fun_prop)).isClosed
    by_contra h1
    exact hq (hψ0 ⟨q.1, q.2⟩ fun h2 => h1 ⟨_, h2, rfl⟩)
  have hs {z : SymmetricProductSpace S d} (hz : z ∈ onePoint φ c r d) : ContinuousAt s z :=
    continuousAt_const.add ((contMDiffOn_coordinate hφ hc).continuousOn.continuousAt
      ((isOpen_onePoint hc).mem_nhds hz))
  have hS {ζ : ℂ} (hζ : ζ ∈ K) : strip ∈ 𝓝 (ζ.re, ζ.im) := mem_of_superset
    (Transverse.isOpen_openStrip.mem_nhds ⟨(hKu ζ hζ).1, mem_univ _⟩)
    Transverse.openStrip_subset_strip
  have hu {ζ : ℂ} (hζ : ζ ∈ K) : ContinuousAt (fun ζ => s (stripForm u ζ)) (ζ.re, ζ.im) :=
    (hs (hKu ζ hζ).2).comp ((StripDisc.continuousOn_stripForm u).continuousAt (hS hζ))
  have hψc : Continuous ψ := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : q ∈ (fun ζ : ℂ => (ζ.re, ζ.im)) '' K
    · obtain ⟨ζ, hζ, rfl⟩ := hq
      refine ContinuousAt.clm_comp ?_
        (continuousAt_velocity h hξ hφ hc ⟨(hKu ζ hζ).1, mem_univ _⟩ (hKu ζ hζ).2)
      have h3 : ContDiff ℝ 0 fun a : (ℝ × ℝ) × ℂ =>
          fderiv ℝ (fun w => χ (⟨a.1.1, a.1.2⟩, w)) a.2 :=
        ContDiff.fderiv (m := ∞) (f := fun (a : (ℝ × ℝ) × ℂ) w => χ (⟨a.1.1, a.1.2⟩, w))
          (hχ.comp ((equivRealProdCLM.symm.contDiff.comp (contDiff_fst.comp contDiff_fst)).prodMk
            contDiff_snd)) contDiff_snd (by simp)
      exact ContinuousAt.comp (f := fun q => (q, s (stripForm u q))) h3.continuous.continuousAt
        (continuousAt_id.prodMk (hu hζ))
    · exact continuousAt_const.congr
        (notMem_tsupport_iff_eventuallyEq.1 fun h1 => hq (hψs h1)).symm
  refine ⟨hψc, (hK.image (by fun_prop)).of_isClosed_subset (isClosed_tsupport _) hψs,
    hψs.trans (by rintro _ ⟨ζ, hζ, rfl⟩; exact ⟨(hKu ζ hζ).1, mem_univ _⟩), fun ε hε => ?_⟩
  obtain ⟨ε', hε', O, hO, h1⟩ := exists_clock_sub_le h hξ hφ hc hK hKu hχ
    (ε := √(ε / (volume.real K + 1))) (by positivity)
  refine ⟨ε', hε', O, hO, fun μ hμ U hU χ' hχ' hχ'K hd hint => ?_⟩
  have h2 := h1 μ hμ U hU
  have hUc (ζ : ℂ) (hζ : ζ ∈ K) : ContinuousAt U ζ := (hU.contMDiffAt ζ (h2 ζ hζ).1).continuousAt
  have hG : ContinuousOn (gap Ψ (CR.rep ξ) U) K := fun ζ hζ =>
    ((ContinuousAt.comp (f := fun ζ : ℂ => ((ζ.re, ζ.im), U ζ))
      (h.contMDiffOn_inverse.continuousOn.continuousAt (h.isOpen_target.mem_nhds (h2 ζ hζ).2.1))
      ((by fun_prop : ContinuousAt (fun ζ : ℂ => (ζ.re, ζ.im)) ζ).prodMk (hUc ζ hζ))).sub
    (ContinuousAt.comp (f := fun ζ : ℂ => (ζ.re, ζ.im)) ((CR.continuousOn_rep ξ).continuousAt
      (hS hζ)) (by fun_prop))).continuousWithinAt
  generalize gap Ψ (CR.rep ξ) U = G at h2 hG ⊢
  have hA : ∫ q in tsupport ψ, ψ q (G ⟨q.1, q.2⟩) = ∫ ζ in K, ψ (ζ.re, ζ.im) (G ζ) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
      rw [image_eq_zero_of_notMem_tsupport hq, zero_apply],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => by rw [hψ0 ζ hζ, zero_apply]]
    exact (volume_preserving_equiv_real_prod.integral_comp' fun q => ψ q (G ⟨q.1, q.2⟩)).symm
  have hB : |∫ ζ in K, ψ (ζ.re, ζ.im) (G ζ)| ≤
      √(ε / (volume.real K + 1)) * ∫ ζ in K, ‖G ζ‖ := by
    have h3 : ContinuousOn (fun ζ => χ' (ζ, s (U ζ))) K := fun ζ hζ =>
      (ContinuousAt.comp (f := fun ζ => (ζ, s (U ζ))) hχ'.continuous.continuousAt
        (continuousAt_id.prodMk ((hs (h2 ζ hζ).2.2.1).comp (hUc ζ hζ)))).continuousWithinAt
    have h4 : ContinuousOn (fun ζ : ℂ => χ' (ζ, s (stripForm u (ζ.re, ζ.im)))) K := fun ζ hζ =>
      (ContinuousAt.comp (f := fun ζ : ℂ => (ζ, s (stripForm u (ζ.re, ζ.im))))
        hχ'.continuous.continuousAt (continuousAt_id.prodMk (ContinuousAt.comp
          (f := fun ζ : ℂ => (ζ.re, ζ.im)) (hu hζ) (by fun_prop)))).continuousWithinAt
    have h5 : ContinuousOn (fun ζ : ℂ => ψ (ζ.re, ζ.im) (G ζ)) K :=
      (hψc.comp (by fun_prop)).continuousOn.clm_apply hG
    have h6 : ∫ ζ in K, χ' (ζ, s (U ζ)) = ∫ ζ in K, χ' (ζ, s (stripForm u (ζ.re, ζ.im))) := by
      rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ =>
        not_imp_comm.1 (hχ'K ζ _) hζ, setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ =>
        not_imp_comm.1 (hχ'K ζ _) hζ]
    have h7 : ∫ ζ in K, (χ' (ζ, s (U ζ)) - χ' (ζ, s (stripForm u (ζ.re, ζ.im))) -
        ψ (ζ.re, ζ.im) (G ζ)) = -∫ ζ in K, ψ (ζ.re, ζ.im) (G ζ) := by
      rw [integral_sub ((h3.fun_sub h4).integrableOn_compact hK) (h5.integrableOn_compact hK),
        integral_sub (h3.integrableOn_compact hK) (h4.integrableOn_compact hK), h6, sub_self,
        zero_sub]
    rw [← abs_neg, ← h7, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hG.norm.integrableOn_compact hK).const_mul _) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with ζ hζ using (h2 ζ hζ).2.2.2 χ' hχ' hd
  rw [hA, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hB 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (sq_setIntegral_norm_le hK hG) (by positivity)).trans_eq ?_
  field_simp

end FloerAnalysis.NearbyStrips
