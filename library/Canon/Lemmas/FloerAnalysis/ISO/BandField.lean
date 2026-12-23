/-
The field across the bands, cut off near their boundary.
-/
import Canon.Lemmas.FloerAnalysis.IND.Field
import Canon.Lemmas.FloerAnalysis.ISO.BandModel

/-!
# The field across bands

In disjoint bands with coordinates `(x, y)` the image of the unit vector of the second coordinate,
times `max 0 (r - |y|)` for `r < 1`, extends by zero to a continuous field on the surface.  It
does not vanish for `|y| < r` and is nowhere tangent to the graph of a wave there.

## Main results

* `FloerAnalysis.Isotopy.bandField`: the field.
* `FloerAnalysis.Isotopy.IsBandFamily.isContinuousField_bandField`: it is continuous.
* `FloerAnalysis.Isotopy.IsBandFamily.im_velocity_bandField_ne_zero`: it crosses the waves.
-/

noncomputable section

namespace FloerAnalysis

namespace Isotopy

open Set Function Filter TransverseField HeegaardFloer
open scoped Topology Manifold ContDiff Real ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : Type*}

open Classical in
/-- The unit field of the second band coordinate times `max 0 (r - |y|)`, zero off the bands. -/
def bandField (G : n → ℝ × ℝ → S) (r : ℝ) (p : S) : ℂ :=
  if h : ∃ q : n × (ℝ × ℝ), |q.2.2| < 1 ∧ G q.1 q.2 = p then
    (max 0 (r - |h.choose.2.2|)) • bandDeriv (G h.choose.1) h.choose.2 (0, 1)
  else 0

variable {K : Set S} {G : n → ℝ × ℝ → S} {r : ℝ}

/-- Two preimages in the strip give the same unit vector. -/
theorem IsBand.bandDeriv_eq_of_apply_eq {G : ℝ × ℝ → S} (hG : IsBand G) {p q : ℝ × ℝ}
    (hp : |p.2| < 1) (hq : |q.2| < 1) (h : G p = G q) :
    bandDeriv G p (0, 1) = bandDeriv G q (0, 1) := by
  obtain ⟨h2, k, hk⟩ := hG.injective p q hp hq h
  have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ => (s, u)) ((0 : ℝ), (1 : ℝ)) p.2 := fun s =>
    (hasDerivAt_const p.2 s).prodMk (hasDerivAt_id p.2)
  have e₁ := hG.curveVelocity_eq (γ := fun u => G (p.1, u)) (hd p.1) EventuallyEq.rfl
  have e₂ := hG.curveVelocity_eq (γ := fun u => G (p.1, u)) (hd q.1)
    (Eventually.of_forall fun u => by
      simp only [comp_apply]
      rw [show p.1 = q.1 + k * (2 * π) by linarith, hG.periodic_int])
  rw [e₁, show ((q.1, p.2) : ℝ × ℝ) = q from Prod.ext rfl h2] at e₂
  exact e₂

/-- The field at a point of a band. -/
theorem IsBandFamily.bandField_apply (hG : IsBandFamily K G) (r : ℝ) (i : n) {q : ℝ × ℝ}
    (hq : |q.2| < 1) :
    bandField G r (G i q) = (max 0 (r - |q.2|)) • bandDeriv (G i) q (0, 1) := by
  have h : ∃ q' : n × (ℝ × ℝ), |q'.2.2| < 1 ∧ G q'.1 q'.2 = G i q := ⟨(i, q), hq, rfl⟩
  rw [bandField, dif_pos h]
  obtain ⟨hl, he⟩ := h.choose_spec
  generalize h.choose = c at hl he
  obtain ⟨j, q'⟩ := c
  obtain rfl := hG.eq_of_apply_eq j i q' q hl hq he
  simp only
  rw [(hG.isBand j).bandDeriv_eq_of_apply_eq hl hq he,
    ((hG.isBand j).injective q' q hl hq he).1]

/-- The derivative of a band read in the chart at the image of a point. -/
theorem IsBand.hasFDerivAt_chartAt [RiemannSurface S] {G : ℝ × ℝ → S} (hG : IsBand G)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {q : ℝ × ℝ}
    (hq : G q ∈ φ.source) :
    HasFDerivAt (fun x => φ (G x))
      (deriv (φ ∘ (chartAt ℂ (G q)).symm) (chartAt ℂ (G q) (G q)) • bandDeriv G q) q := by
  have h : HasFDerivAt (fun x => chartAt ℂ (G q) (G x)) (bandDeriv G q) q := by
    have h := (hG.contMDiff.mdifferentiableAt (x := q) (by simp)).hasMFDerivAt.2
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] at h
    exact hasFDerivWithinAt_univ.1 h
  have hc := (ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas (G q)) hφ
    (mem_chart_source ℂ (G q)) hq).hasDerivAt
  refine (hc.comp_hasFDerivAt q h).congr_of_eventuallyEq ?_
  filter_upwards [hG.contMDiff.continuous.continuousAt.preimage_mem_nhds
    ((chartAt ℂ (G q)).open_source.mem_nhds (mem_chart_source ℂ (G q)))] with x hx
  simp [(chartAt ℂ (G q)).left_inv hx]

/-- The component of the field in the chart at a point of a band is continuous there. -/
theorem IsBandFamily.continuousAt_component_bandField [RiemannSurface S] (hG : IsBandFamily K G)
    (r : ℝ) (i : n) {q : ℝ × ℝ} (hq : |q.2| < 1) :
    ContinuousAt (component (bandField G r) (chartAt ℂ (G i q))) (G i q) := by
  set φ := chartAt ℂ (G i q) with hφ
  obtain ⟨Φ, hqΦ, hΦ⟩ := (hG.isBand i).isLocalDiffeomorphAt q hq
  have hGc := (hG.isBand i).contMDiff.continuous
  set F : ℝ × ℝ → ℂ := fun x => φ (G i x) with hF
  set O : Set (ℝ × ℝ) := {x | |x.2| < 1} ∩ G i ⁻¹' φ.source ∩ Φ.source with hO
  have hOo : IsOpen O := ((isOpen_lt (continuous_snd.abs) continuous_const).inter
    (φ.open_source.preimage hGc)).inter Φ.open_source
  have hqO : q ∈ O := ⟨⟨hq, mem_chart_source ℂ _⟩, hqΦ⟩
  have hFs : ContDiffOn ℝ ∞ F O := fun x hx => by
    have hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ F x :=
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hx.1.2).comp x
        ((hG.isBand i).contMDiff x)
    exact hc.contDiffAt.contDiffWithinAt
  have hFd : ContinuousAt (fun x => fderiv ℝ F x ((0 : ℝ), (1 : ℝ))) q :=
    (((hFs.continuousOn_fderiv_of_isOpen hOo (by simp)).continuousAt
      (hOo.mem_nhds hqO)).clm_apply continuousAt_const)
  have hI : IsOpen (G i '' O) :=
    hG.isBandSystem.isOpen_image i O hOo fun x hx => ⟨mem_univ _, abs_lt.1 hx.1.1⟩
  have hinv : ContinuousAt Φ.symm (G i q) := by
    rw [hΦ hqΦ]
    exact Φ.toOpenPartialHomeomorph.continuousAt_symm (Φ.map_source hqΦ)
  have hqs : Φ.symm (G i q) = q := by
    rw [hΦ hqΦ]
    exact Φ.left_inv hqΦ
  have hgoal : ContinuousAt
      (fun p => (max 0 (r - |(Φ.symm p).2|)) • fderiv ℝ F (Φ.symm p) ((0 : ℝ), (1 : ℝ)))
      (G i q) := by
    have h1 : ContinuousAt (fun p => max 0 (r - |(Φ.symm p).2|)) (G i q) :=
      ((continuous_const.max (continuous_const.sub continuous_snd.abs)).continuousAt).comp hinv
    exact h1.smul (ContinuousAt.comp_of_eq hFd hinv hqs)
  refine hgoal.congr ?_
  filter_upwards [hI.mem_nhds ⟨q, hqO, rfl⟩] with p hp
  obtain ⟨x, hx, rfl⟩ := hp
  have hxs : Φ.symm (G i x) = x := by
    rw [hΦ hx.2]
    exact Φ.left_inv hx.2
  rw [hxs, component, hG.bandField_apply r i hx.1.1,
    ((hG.isBand i).hasFDerivAt_chartAt (IsManifold.chart_mem_maximalAtlas _) hx.1.2).fderiv,
    mul_smul_comm, smul_apply, smul_eq_mul]

/-- **The field is continuous.** -/
theorem IsBandFamily.isContinuousField_bandField [RiemannSurface S] [Finite n]
    (hG : IsBandFamily K G) (hr : r < 1) : IsContinuousField (bandField G r) := by
  suffices h : ∀ p, ContinuousAt (component (bandField G r) (chartAt ℂ p)) p by
    intro φ hφ p hp
    refine ContinuousAt.continuousWithinAt ?_
    have hW := ((chartAt ℂ p).open_source.inter φ.open_source).mem_nhds
      ⟨mem_chart_source ℂ p, hp⟩
    refine ((((ChartChange.continuousOn_deriv (IsManifold.chart_mem_maximalAtlas p) hφ)
      ).continuousAt hW).mul (h p)).congr ?_
    filter_upwards [hW] with x hx
    exact (component_change (IsManifold.chart_mem_maximalAtlas p) hφ _ hx.1 hx.2).symm
  intro p
  by_cases hp : ∃ i q, |q.2| < 1 ∧ G i q = p
  · obtain ⟨i, q, hq, rfl⟩ := hp
    exact hG.continuousAt_component_bandField r i hq
  · have hK : IsClosed (⋃ i, G i '' (Icc 0 (2 * π) ×ˢ Icc (-r) r)) :=
      (isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image
        (hG.isBand i).contMDiff.continuous).isClosed
    have hpK : p ∉ ⋃ i, G i '' (Icc 0 (2 * π) ×ˢ Icc (-r) r) := by
      simp only [mem_iUnion, not_exists]
      rintro i ⟨q, ⟨-, hq⟩, rfl⟩
      exact hp ⟨i, q, (abs_le.2 hq).trans_lt hr, rfl⟩
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hpK] with x hx
    suffices bandField G r x = 0 by simp [component, this]
    by_cases hq : ∃ i q, |q.2| < 1 ∧ G i q = x
    · obtain ⟨i, q, hq, rfl⟩ := hq
      rw [hG.bandField_apply r i hq, max_eq_left, zero_smul]
      by_contra hlt
      obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos q.1 (0 : ℝ)
      refine hx (mem_iUnion.2 ⟨i, (q.1 - m * (2 * π), q.2), ⟨?_, abs_le.1 (by linarith)⟩, ?_⟩)
      · rw [zero_add, zsmul_eq_mul] at hm
        exact ⟨hm.1, hm.2.le⟩
      · have h := (hG.isBand i).periodic_int (-m) q.1 q.2
        rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h
        exact h
    · rw [bandField, dif_neg]
      rintro ⟨⟨i, q⟩, h1, h2⟩
      exact hq ⟨i, q, h1, h2⟩

/-- The field does not vanish where its factor is positive. -/
theorem IsBandFamily.bandField_ne_zero (hG : IsBandFamily K G) (hr : r ≤ 1) (i : n) {q : ℝ × ℝ}
    (hq : |q.2| < r) : bandField G r (G i q) ≠ 0 := by
  rw [hG.bandField_apply r i (hq.trans_le hr), smul_ne_zero_iff]
  refine ⟨(lt_max_of_lt_right (sub_pos.2 hq)).ne', fun h => ?_⟩
  simpa using congrArg Prod.snd
    ((hG.isBand i).bandDeriv_injective (hq.trans_le hr) (h.trans (map_zero _).symm))

/-- **The field crosses the waves.** -/
theorem IsBandFamily.im_velocity_bandField_ne_zero [RiemannSurface S] (hG : IsBandFamily K G)
    {v : ℝ × ℝ} (hv : |v.1| + |v.2| < r) (hr : r ≤ 1) (i : n) (t : Circle) :
    (conj (velocity (bandCurve G v i) t) * bandField G r (bandCurve G v i t)).im ≠ 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = t := ⟨_, Circle.exp_arg t⟩
  have hs := hG.isCircleSystem_waveGraph (hv.trans_le hr)
  have e := funext fun u => Manifold.circleDescent_exp (hs.periodic i) u
  have d : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun u : ℝ => bandCurve G v i (Circle.exp u) := by
    rw [bandCurve, e]
    exact (hs.contMDiff i).of_le (by simp)
  have hval : bandCurve G v i (Circle.exp s) = waveGraph G v i s :=
    Manifold.circleDescent_exp (hs.periodic i) s
  have hsr : |wave v s| < r := (abs_wave_le v s).trans_lt hv
  rw [← RegionIndex.curveVelocity_comp_exp d, hval]
  rw [show (fun u : ℝ => bandCurve G v i (Circle.exp u)) = waveGraph G v i from e,
    (hG.isBand i).curveVelocity_eq (γ := waveGraph G v i) (q := fun u => (u, wave v u))
      ((hasDerivAt_id s).prodMk (hasDerivAt_wave v s)) EventuallyEq.rfl, waveGraph,
    hG.bandField_apply r i (hsr.trans_le hr)]
  have e' : ∀ (u w : ℂ) (c : ℝ), (conj u * c • w).im = c * signedArea u w := fun u w c => by
    simp [signedArea]
    ring
  rw [e', signedArea_map]
  refine mul_ne_zero (lt_max_of_lt_right (sub_pos.2 hsr)).ne' (mul_ne_zero ?_
    (signedArea_unit_ne_zero ((hG.isBand i).bandDeriv_injective (hsr.trans_le hr))))
  simp

end Isotopy

end FloerAnalysis
