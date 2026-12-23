/-
A birth seen from nearby: isolation, raising, and cut-off functions in its chart.
-/
import Canon.Lemmas.Manifold.FiberwiseCritical
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Birth.Analysis
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Birth.Chart

/-!
# Local facts about births

A birth is a degenerate critical point and, in dimension three, the only critical point of its
member nearby.  Being no critical point is an open condition on parameter and interior point.

## Main results

* `BordismPresentation.isOpen_setOf_interior_not_critical`: no critical point is open.
* `BordismPresentation.IsBirthPointOn.isDegenerate`,
  `BordismPresentation.IsBirthPointOn.eventually_not_isCriticalPoint`: the point of a birth.
* `BordismPresentation.IsSmoothChart.contMDiff_indicator`: cut-off functions in a chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Canon Canon.BirthJet Canon.BirthModel

noncomputable section

namespace BordismPresentation

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A function of a parameter and chart coordinates which vanishes outside a compact part of the
chart, extended by zero, is smooth. -/
theorem IsSmoothChart.contMDiff_indicator [T2Space M] {ψ : OpenPartialHomeomorph M E}
    (hψ : IsSmoothChart I ψ) {X : P × E → ℝ} (hX : ContDiffOn ℝ ∞ X (univ ×ˢ ψ.target))
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ ψ.target)
    (h0 : ∀ m, ∀ p ∈ ψ.target, p ∉ K → X (m, p) = 0) :
    ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
      fun q : P × M => ψ.source.indicator (fun x => X (q.1, ψ x)) q.2 := by
  rintro ⟨m, x⟩
  by_cases hx : x ∈ ψ.source
  · have h1 : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, P × E) ∞
        (fun q : P × M => (q.1, ψ q.2)) (m, x) :=
      contMDiffAt_fst.prodMk_space ((hψ.contMDiffOn.contMDiffAt
        (ψ.open_source.mem_nhds hx)).comp (m, x) contMDiffAt_snd)
    refine ((hX.contDiffAt ((isOpen_univ.prod ψ.open_target).mem_nhds
      ⟨trivial, ψ.map_source hx⟩)).contMDiffAt.comp _ h1).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (ψ.open_source.mem_nhds hx)] with q hq
    exact indicator_of_mem hq _
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hcl : IsClosed (ψ.symm '' K) :=
      (hK.image_of_continuousOn (ψ.continuousOn_symm.mono hKt)).isClosed
    have hxK : x ∉ ψ.symm '' K := by
      rintro ⟨p, hp, rfl⟩
      exact hx (ψ.map_target (hKt hp))
    filter_upwards [continuousAt_snd.eventually (hcl.isOpen_compl.mem_nhds hxK)] with q hq
    by_cases hqs : q.2 ∈ ψ.source
    · rw [indicator_of_mem hqs]
      exact h0 _ _ (ψ.map_source hqs) fun h => hq ⟨_, h, ψ.left_inv hqs⟩
    · exact indicator_of_notMem hqs _

variable [IsManifold I ∞ M]

/-- In a smooth family the pairs of a parameter and an interior point which is not critical form
an open set. -/
theorem isOpen_setOf_interior_not_critical {K : P → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ fun q : P × M => K q.1 q.2) :
    IsOpen {q : P × M | I.IsInteriorPoint q.2 ∧ ¬Manifold.IsCriticalPoint I (K q.1) q.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨a, x⟩ ⟨hx, hax⟩
  set e := Manifold.interiorChartAt I x
  have he : IsSmoothChart I e := isSmoothChart_interiorChartAt x
  have hxe : x ∈ e.source := Manifold.mem_interiorChartAt_source_self hx
  have hO : IsOpen ((univ : Set P) ×ˢ e.target) := isOpen_univ.prod e.open_target
  obtain ⟨h1, -⟩ := Manifold.continuousOn_fderiv_snd e.open_target
    ((he.contDiffOn_family hK).of_le (WithTop.coe_le_coe.2 le_top))
  have hne : fderiv ℝ (fun y => K a (e.symm y)) (e x) ≠ 0 := fun h =>
    hax ((he.isCriticalPoint_iff (contMDiff_member hK a) hxe).2 h)
  have hc : ContinuousAt (fun q : P × E => fderiv ℝ (fun y => K q.1 (e.symm y)) q.2) (a, e x) :=
    h1.continuousAt (hO.mem_nhds ⟨trivial, e.map_source hxe⟩)
  have hmap : Tendsto (fun q : P × M => (q.1, e q.2)) (𝓝 (a, x)) (𝓝 (a, e x)) :=
    continuousAt_fst.prodMk
      (ContinuousAt.comp (x := (a, x)) (e.continuousAt hxe) continuousAt_snd)
  filter_upwards [hmap.eventually (hc.eventually_ne hne),
    continuousAt_snd.eventually (e.open_source.mem_nhds hxe)] with q hq hqs
  exact ⟨he.isInteriorPoint hqs, fun h =>
    hq ((he.isCriticalPoint_iff (contMDiff_member hK q.1) hqs).1 h)⟩

variable [FiniteDimensional ℝ E] {F : ℝ → M → ℝ} {t₀ : ℝ} {z : M}

/-- A birth is a degenerate critical point. -/
theorem IsBirthPointOn.isDegenerate
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2)
    (hb : IsBirthPointOn I F t₀ z) :
    Manifold.IsCriticalPoint I (F t₀) z ∧
      ¬Manifold.IsNondegenerateCriticalPointB I (F t₀) z := by
  obtain ⟨x₀, hz, hzi, hj⟩ := hb
  have := (exists_isDegenerateJet_iff_degenerate hF x₀ t₀ hzi).1 hj.1
  rwa [(extChartAt I x₀).left_inv hz] at this

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Raising a family by a constant keeps its births. -/
theorem IsBirthPointOn.add_const (hb : IsBirthPointOn I F t₀ z) (a : ℝ) :
    IsBirthPointOn I (fun t x => F t x + a) t₀ z := by
  obtain ⟨x₀, hz, hzi, hj⟩ := hb
  have hs : ∀ g : ℝ × E → ℝ, spaceD (fun q => g q + a) = spaceD g := fun g => funext fun q => by
    simp [spaceD, fderiv_add_const]
  have hd : ∀ (g : ℝ × E → ℝ) (v : E), dir v (fun q => g q + a) = dir v g := fun g v =>
    funext fun q => by simp [dir, hs]
  refine ⟨x₀, hz, hzi, ?_⟩
  simpa only [IsBirthJet, IsBadJet, IsDegenerateJet, hs, hd] using hj

end Manifold

section ModelSpace

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Space H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : ℝ → M → ℝ} {t₀ : ℝ} {z : M}

/-- At the time of a birth there is no other critical point nearby. -/
theorem IsBirthPointOn.eventually_not_isCriticalPoint
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2)
    (hb : IsBirthPointOn I F t₀ z) :
    ∀ᶠ x in 𝓝[≠] z, ¬Manifold.IsCriticalPoint I (F t₀) x := by
  obtain ⟨s, s', c, κ, φ, hs, hs', hc, -, hφ, hzφ, hφz, hn⟩ := hb.exists_isNormalBirth hF
  obtain ⟨ρ, hρ, r, hr, hne⟩ := exists_forall_fderiv_ne_zero hn hs hs'
  have hsmall : ∀ᶠ x in 𝓝 z, weightNorm (φ x) < r :=
    (continuous_weightNorm.continuousAt.comp (φ.continuousAt hzφ)).eventually
      (eventually_lt_nhds (by rw [comp_apply, hφz]; simpa [weightNorm] using hr))
  filter_upwards [nhdsWithin_le_nhds hsmall,
    nhdsWithin_le_nhds (φ.open_source.mem_nhds hzφ), self_mem_nhdsWithin] with x hxr hxs hxz hcr
  have hy : φ x ≠ 0 := fun h => hxz (φ.injOn hxs hzφ (h.trans hφz.symm))
  have hN := weightNorm_pos hy
  refine (hne 0 (φ x) hy hxr (by simp only [abs_zero, zero_pow three_ne_zero]; positivity)).2 ?_
  have e : (fun w => c * F (t₀ + κ * 0) (φ.symm w)) = fun w => c * (F t₀ ∘ φ.symm) w := by simp
  show fderiv ℝ (fun w => c * F (t₀ + κ * 0) (φ.symm w)) (φ x) = 0
  rw [e, fderiv_const_mul ((hφ.contDiffAt_comp (contMDiff_member hF t₀)
    (φ.map_source hxs)).differentiableAt (by simp)),
    (hφ.isCriticalPoint_iff (contMDiff_member hF t₀) hxs).1 hcr, smul_zero]

end ModelSpace

end BordismPresentation
