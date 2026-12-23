/-
The normal discs of a holomorphic curve near a puncture as functions of few quantities.
-/
import Canon.Lemmas.EmbeddedContact.Ends.EndCylinder
import Canon.Lemmas.EmbeddedContact.Nearby.NormalInChart

/-!
# Ends of curves and their normal planes in charts

Near a puncture a holomorphic curve differs little from the cylinder over a closed orbit.  In a
chart the derivative of the curve and the frame of its normal planes are smooth functions of the
angle, the difference from the cylinder and its derivative.

## Main definitions

* `EmbeddedContact.jetFrame`: the derivative of the curve and the frame, in a chart.

## Main results

* `EmbeddedContact.Ends.HasDecay.exists_isBoundedMap`: exponentially small functions are bounded.
* `EmbeddedContact.isInvertible_jetFrame`: for the cylinder the frame is complementary to the curve.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter Manifold Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

/-- Exponentially small functions have small values and bounded derivatives. -/
theorem Ends.HasDecay.exists_isBoundedMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {δ ε : ℝ} {f : ℝ × ℝ → F} (h : HasDecay δ f) (hδ : 0 < δ) (hε : 0 < ε)
    (t ρ : ℝ) : ∃ s₁ : ℝ, ∀ s ≥ s₁,
      IsBoundedMap {z : ℝ × ℝ | s < z.1 ∧ |z.2 - t| < ρ} (ball 0 ε) f := by
  have hex {p : ℝ × ℝ → Prop} (hp : ∀ᶠ z in comap Prod.fst atTop, p z) :
      ∃ s : ℝ, ∀ z : ℝ × ℝ, s ≤ z.1 → p z := by
    obtain ⟨s, hs⟩ := eventually_atTop.1 (eventually_comap.1 hp)
    exact ⟨s, fun z hz => hs z.1 hz z rfl⟩
  obtain ⟨s₀, hs₀⟩ := h.exists_contDiffOn
  obtain ⟨s₂, hs₂⟩ := hex ((h.tendsto hδ).eventually (closedBall_mem_nhds 0 (half_pos hε)))
  refine ⟨max s₀ s₂ + 1, fun s hs => ?_⟩
  have h0 : s₀ < s := (le_max_left s₀ s₂).trans_lt ((lt_add_one _).trans_le hs)
  have h2 : s₂ < s := (le_max_right s₀ s₂).trans_lt ((lt_add_one _).trans_le hs)
  set Ω := {z : ℝ × ℝ | s < z.1 ∧ |z.2 - t| < ρ}
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)
  have hΩ₀ : IsOpen {z : ℝ × ℝ | s₀ < z.1} := isOpen_lt continuous_const continuous_fst
  have := FiniteDimensional.proper_real F
  refine ⟨⟨fun _ => hs₀.mono fun z hz => h0.trans hz.1, fun n _ => ?_⟩, closedBall 0 (ε / 2),
    closedBall_subset_ball (half_lt_self hε), isCompact_closedBall _ _, fun z hz =>
      hs₂ z (h2.trans hz.1).le⟩
  obtain ⟨C, hC⟩ := (h.isBigO n).bound
  obtain ⟨s₃, hs₃⟩ := hex hC
  have h4 : ContinuousOn (iteratedFDeriv ℝ n f) {z | s₀ < z.1} :=
    (hs₀.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hΩ₀.uniqueDiffOn).congr
      fun z hz => (iteratedFDerivWithin_of_isOpen n hΩ₀ hz).symm
  obtain ⟨C', hC'⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc s (max s₃ 0) ×ˢ Icc (t - ρ) (t + ρ))).exists_bound_of_continuousOn
      (h4.mono fun z hz => h0.trans_le hz.1.1)
  refine ⟨max |C| C', fun _ z hz => ?_⟩
  rw [iteratedFDerivWithin_of_isOpen n hΩ hz]
  rcases le_total z.1 (max s₃ 0) with h5 | h5
  · obtain ⟨h6, h7⟩ := abs_sub_lt_iff.1 hz.2
    exact (hC' z ⟨⟨hz.1.le, h5⟩, by linarith, by linarith⟩).trans (le_max_right _ _)
  · refine (hs₃ z ((le_max_left _ _).trans h5)).trans (le_trans ?_ (le_max_left _ _))
    rw [Real.norm_eq_abs, Real.abs_exp]
    have h6 : Real.exp (-δ * z.1) ≤ 1 := Real.exp_le_one_iff.2 (by
      nlinarith [(le_max_right s₃ 0).trans h5])
    calc C * Real.exp (-δ * z.1) ≤ |C| * Real.exp (-δ * z.1) := by gcongr; exact le_abs_self C
      _ ≤ |C| * 1 := by gcongr
      _ = |C| := mul_one _

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {x₀ : M} {v : Parametrisation M} {e : v.Domain → ℝ × Space}
  {ψ : (x : M) → TangentSpace (𝓡 3) x}

theorem frameInChart_eq (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) {z : v.Domain}
    (hv : v.IsHolomorphicAt α J z) (hx : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source) {c τ : ℂ}
    (hc : curveDeriv v z c ≠ 0) {w : ℝ × Space}
    (he : e z = complexLine α J (v.map z).2 (normalPart α J v z w) τ) :
    frameInChart x₀ α J e z = (chartLine α J x₀ (extChartAt (𝓡 3) x₀ (v.map z).2)
      (chartNormal α J x₀ (extChartAt (𝓡 3) x₀ (v.map z).2)
        (lineChange (v.map z).2 x₀ (v.map z).2 (curveDeriv v z c))
        (lineChange (v.map z).2 x₀ (v.map z).2 w))).comp (τ • ContinuousLinearMap.id ℝ ℂ) := by
  have h1 : chartNormal α J x₀ (extChartAt (𝓡 3) x₀ (v.map z).2)
      (lineChange (v.map z).2 x₀ (v.map z).2 (curveDeriv v z c))
      (lineChange (v.map z).2 x₀ (v.map z).2 w) =
        lineChange (v.map z).2 x₀ (v.map z).2 (normalPart α J v z w) := by
    rw [normalPart_eq hα hJ hv hc]
    simp only [chartNormal, chartStructure_lineChange hx, chartMetric_lineChange hx, map_sub,
      map_smul]
  rw [h1, chartLine_lineChange hx]
  refine ContinuousLinearMap.ext fun a => congrArg (lineChange (v.map z).2 x₀ (v.map z).2) ?_
  rw [he]
  refine (complexLine_complexLine hα hJ _ _ _ _).trans (congrArg _ ?_)
  simp [mul_comm]

theorem isInvertible_lineChange {x₁ x₂ x : M} (h₁ : x ∈ (extChartAt (𝓡 3) x₁).source)
    (h₂ : x ∈ (extChartAt (𝓡 3) x₂).source) : (lineChange x₁ x₂ x).IsInvertible :=
  .of_inverse (lineChange_comp h₂ h₁) (lineChange_comp h₁ h₂)

/-- Orthogonal complex lines in a chart. -/
theorem isInvertible_coprod_chartLine (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source) {d n : ℝ × Space} (hd : d ≠ 0) (hn : n ≠ 0)
    (h1 : metricForm α J x d n = 0) (h2 : metricForm α J x (complexStructure α J x d) n = 0) {c : ℂ}
    (hc : c ≠ 0) :
    ((chartLine α J x₀ (extChartAt (𝓡 3) x₀ x) (lineChange x x₀ x d)).coprod
      ((chartLine α J x₀ (extChartAt (𝓡 3) x₀ x) (lineChange x x₀ x n)).comp
        (c • ContinuousLinearMap.id ℝ ℂ))).IsInvertible := by
  have h3 : (((ContinuousLinearMap.id ℝ ℂ).prodMap (c • ContinuousLinearMap.id ℝ ℂ)) :
      ℂ × ℂ →L[ℝ] ℂ × ℂ).IsInvertible :=
    .of_inverse (g := (ContinuousLinearMap.id ℝ ℂ).prodMap (c⁻¹ • ContinuousLinearMap.id ℝ ℂ))
      (by ext <;> simp [hc]) (by ext <;> simp [hc])
  have h4 := ((isInvertible_lineChange (mem_extChartAt_source x) hx).comp
    (isInvertible_coprod_complexLine hα hJ hd hn h1 h2)).comp h3
  refine (congrArg ContinuousLinearMap.IsInvertible (ContinuousLinearMap.ext fun a => ?_)).mp h4
  rw [chartLine_lineChange hx, chartLine_lineChange hx]
  simp

/-- The quantities that determine a curve near a puncture and its normal planes: the angle, the
difference from the cylinder over the orbit and its derivative. -/
abbrev EndJet : Type := ℝ × (ℝ × ℝ × ℂ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ × ℂ)

section EndJets

variable (α J ψ x₀) (Ψ : ℝ × ℂ → M) (τ s t₀ : ℝ) (k : ℤ)

/-- The point in the coordinates near the orbit. -/
def jetPoint (q : EndJet) : ℝ × ℂ := (s * q.1 - t₀, 0) + q.2.1.2

/-- The derivative of the curve in the direction of the height, in a chart. -/
def jetVector (q : EndJet) : ℝ × Space :=
  (τ + s * τ * (q.2.2 (s, 0)).1,
    fderiv ℝ (fun p => extChartAt (𝓡 3) x₀ (Ψ p)) (jetPoint s t₀ q) (q.2.2 (s, 0)).2)

/-- The derivative of the curve and the frame of the normal planes, in a chart. -/
def jetFrame (q : EndJet) : ℂ × ℂ →L[ℝ] ℝ × Space :=
  let y := extChartAt (𝓡 3) x₀ (Ψ (jetPoint s t₀ q))
  let d := jetVector x₀ Ψ τ s t₀ q
  (chartLine α J x₀ y d).coprod
    ((chartLine α J x₀ y (chartNormal α J x₀ y d (0, chartVectorField (E := Space) ψ x₀ y))).comp
      (exp (2 * Real.pi * k * q.1 * I) • ContinuousLinearMap.id ℝ ℂ))

/-- The domain of these functions. -/
def jetDomain : Set EndJet := (fun q => Ψ (jetPoint s t₀ q)) ⁻¹' (extChartAt (𝓡 3) x₀).source

variable {α J ψ x₀} {Ψ τ s t₀ k}

omit [IsManifold (𝓡 3) ∞ M] in
theorem isOpen_jetDomain (hΨ : Continuous Ψ) : IsOpen (jetDomain x₀ Ψ s t₀) :=
  (isOpen_extChartAt_source x₀).preimage (hΨ.comp (by unfold jetPoint; fun_prop))

theorem contDiffOn_chart_comp (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) :
    ContDiffOn ℝ ∞ (fun p => extChartAt (𝓡 3) x₀ (Ψ p)) (Ψ ⁻¹' (extChartAt (𝓡 3) x₀).source) := by
  refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := 𝓡 3) (x := x₀)).comp
    hΨ.contMDiffOn ?_)
  rw [← extChartAt_source (𝓡 3)]

theorem contDiffOn_jetVector (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ) :
    ContDiffOn ℝ ∞ (jetVector x₀ Ψ τ s t₀) (jetDomain x₀ Ψ s t₀) := by
  have h1 := (contDiffOn_chart_comp (x₀ := x₀) hΨ).fderiv_of_isOpen
    ((isOpen_extChartAt_source x₀).preimage hΨ.continuous) (m := ∞) le_rfl
  have h2 : ContDiff ℝ ∞ (jetPoint s t₀) := by unfold jetPoint; fun_prop
  exact ContDiffOn.prodMk (by fun_prop) ((h1.comp h2.contDiffOn (mapsTo_preimage _ _)).clm_apply
    (by fun_prop))

theorem contDiffOn_jetFrame (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) :
    ContDiffOn ℝ ∞ (jetFrame α J x₀ ψ Ψ τ s t₀ k)
      (jetDomain x₀ Ψ s t₀ ∩ jetVector x₀ Ψ τ s t₀ ⁻¹' {0}ᶜ) := by
  set S := jetDomain x₀ Ψ s t₀ ∩ jetVector x₀ Ψ τ s t₀ ⁻¹' {0}ᶜ
  have h1 : ContDiffOn ℝ ∞ (fun q => extChartAt (𝓡 3) x₀ (Ψ (jetPoint s t₀ q))) S :=
    (contDiffOn_chart_comp hΨ).comp (g := fun p => extChartAt (𝓡 3) x₀ (Ψ p))
      (ContDiff.contDiffOn (by unfold jetPoint; fun_prop)) fun q hq => hq.1
  have h2 := (contDiffOn_jetVector (x₀ := x₀) (τ := τ) (s := s) (t₀ := t₀) hΨ).mono
    (inter_subset_left : S ⊆ _)
  have hy (q : EndJet) (hq : q ∈ S) :
      extChartAt (𝓡 3) x₀ (Ψ (jetPoint s t₀ q)) ∈ (extChartAt (𝓡 3) x₀).target :=
    (extChartAt (𝓡 3) x₀).map_source hq.1
  have h3 := (contDiffOn_chartVectorField hψ x₀).comp h1 hy
  have h4 := (contDiffOn_chartLine (x₀ := x₀) hα hJ).comp (h1.prodMk h2) fun q hq =>
    ⟨hy q hq, mem_univ _⟩
  have h5 := (contDiffOn_chartNormal (x₀ := x₀) hα hJ).comp (h1.prodMk (h2.prodMk
    (contDiffOn_const (c := (0 : ℝ)).prodMk h3))) fun q hq => ⟨hy q hq, hq.2, mem_univ _⟩
  have h6 := (contDiffOn_chartLine (x₀ := x₀) hα hJ).comp (h1.prodMk h5) fun q hq =>
    ⟨hy q hq, mem_univ _⟩
  have h7 : ContDiffOn ℝ ∞ (fun q : EndJet => exp (2 * Real.pi * k * q.1 * I)) S :=
    ((contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_fst)).mul
      contDiff_const).cexp.contDiffOn
  have h8 (f g : ℂ →L[ℝ] ℝ × Space) : f.coprod g = f.comp (.fst ℝ ℂ ℂ) + g.comp (.snd ℝ ℂ ℂ) := by
    ext <;> simp
  unfold jetFrame
  simp only [h8]
  exact (h4.clm_comp contDiffOn_const).add ((h6.clm_comp (h7.smul contDiffOn_const)).clm_comp
    contDiffOn_const)

theorem metricForm_height (x : M) (a : ℝ) (w : ℝ × Space) :
    metricForm α J x (a, 0) w = a * w.1 := by
  rw [metricForm_apply, map_zero, zero_mul, zero_add]
  exact (congrArg (a * w.1 + ·) (ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) rfl)).trans
    (add_zero _)

theorem lineChange_field {x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source) :
    lineChange x x₀ x (0, ψ x) =
      (0, chartVectorField (E := Space) ψ x₀ (extChartAt (𝓡 3) x₀ x)) := by
  have h := tangentCoordChange_apply_eq_chartVectorField ψ x₀ ((extChartAt (𝓡 3) x₀).map_source hx)
  rw [(extChartAt (𝓡 3) x₀).left_inv hx] at h
  exact Prod.ext rfl h

/-- In the limit the frame is complementary to the curve. -/
theorem isInvertible_jetFrame (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hτ : τ ≠ 0) {t : ℝ} (hx : Ψ (s * t - t₀, 0) = x₀) (h1 : α x₀ (fun _ => ψ x₀) = 0)
    (h2 : ψ x₀ ≠ 0) : (jetFrame α J x₀ ψ Ψ τ s t₀ k (t, 0, 0)).IsInvertible := by
  have hx₀ := mem_extChartAt_source (I := 𝓡 3) x₀
  have h3 : jetPoint s t₀ (t, 0, 0) = (s * t - t₀, 0) := by simp [jetPoint]
  have h4 : jetVector x₀ Ψ τ s t₀ (t, 0, 0) = lineChange x₀ x₀ x₀ (τ, 0) := by
    simp [jetVector, lineChange]
  have h5 : metricForm α J x₀ (τ, 0) (0, ψ x₀) = 0 := (metricForm_height _ _ _).trans (mul_zero _)
  have h6 : metricForm α J x₀ (complexStructure α J x₀ (τ, 0)) (0, ψ x₀) = 0 := by
    rw [← neg_eq_zero, ← metricForm_complexStructure_right hα hJ, metricForm_height]
    refine mul_eq_zero_of_right _ ?_
    refine neg_eq_zero.2 ((contactCovector_apply x₀ _).trans h1)
  have h7 : chartNormal α J x₀ (extChartAt (𝓡 3) x₀ x₀) (lineChange x₀ x₀ x₀ (τ, 0))
      (lineChange x₀ x₀ x₀ (0, ψ x₀)) = lineChange x₀ x₀ x₀ (0, ψ x₀) := by
    simp only [chartNormal, chartStructure_lineChange hx₀, chartMetric_lineChange hx₀]
    rw [h5, h6, zero_div, zero_smul, zero_smul, sub_zero, sub_zero]
  unfold jetFrame
  simp only [h3, h4, hx]
  rw [← lineChange_field hx₀, h7]
  exact isInvertible_coprod_chartLine hα hJ hx₀ (fun h => hτ (congrArg Prod.fst h))
    (fun h => h2 (congrArg Prod.snd h)) h5 h6 (exp_ne_zero _)

end EndJets

end EmbeddedContact
