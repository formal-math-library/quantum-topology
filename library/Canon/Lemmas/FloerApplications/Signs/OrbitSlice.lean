/-
The slice of the disks of a class on which a reading is constant, parametrised by a second one.
-/
import Canon.Lemmas.FloerApplications.Signs.OrbitSetting
import Canon.Lemmas.FloerApplications.Signs.ReadingSections
import Canon.Lemmas.FloerAnalysis.GLUB.OrbitChart
import Canon.Lemmas.FloerAnalysis.TR.RegularManifold
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Slices of a class of index two

Where two readings frame the linearisation at a disk, the inverse function theorem parametrises
the disks near it on which the first reading keeps its value by the value of the second.

## Main results

* `FarFloer.Signs.IsOrbitSetting.eventually_exists_section`: nearby disks are nearby zeros.
* `FarFloer.Signs.IsOrbitSetting.exists_slice`: the slice.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : FloerAnalysis.Orientation.FramedTori (d := d) Tα Tβ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {u : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ} {ξ : FloerAnalysis.TR.StripSections d p}

/-- Three strictly differentiable maps whose derivatives, read as one with values in a product
with two forms, are bijective form a map with invertible derivative; the first derivative is onto
with finite kernel. -/
theorem exists_equiv_of_bijective {A Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] {f : A → Z}
    {g₁ g₂ : A → ℝ} {f' : A →L[ℝ] Z} {l₁ l₂ : A →L[ℝ] ℝ} {a : A} (hf : HasStrictFDerivAt f f' a)
    (h₁ : HasStrictFDerivAt g₁ l₁ a) (h₂ : HasStrictFDerivAt g₂ l₂ a)
    (h : Function.Bijective fun w => (f' w, ![l₁ w, l₂ w])) :
    (Function.Surjective f' ∧ FiniteDimensional ℝ f'.ker) ∧
      ∃ E : A ≃L[ℝ] Z × ℝ × ℝ, (∀ w, E w = (f' w, l₁ w, l₂ w)) ∧
        HasStrictFDerivAt (fun z => (f z, g₁ z, g₂ z)) (E : A →L[ℝ] Z × ℝ × ℝ) a := by
  have hD : Function.Bijective (f'.prod (l₁.prod l₂)) := by
    have e : ⇑(f'.prod (l₁.prod l₂)) = (fun z : Z × (Fin 2 → ℝ) => (z.1, (z.2 0, z.2 1))) ∘
        fun w => (f' w, ![l₁ w, l₂ w]) := funext fun w => by simp
    rw [e]
    exact Function.Bijective.comp ⟨fun z z' h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (funext fun i => by fin_cases i; exacts [h.2.1, h.2.2]),
      fun z => ⟨(z.1, ![z.2.1, z.2.2]), rfl⟩⟩ h
  refine ⟨⟨fun z => (hD.2 (z, 0, 0)).imp fun w hw => congrArg Prod.fst hw,
    FiniteDimensional.of_injective (((l₁.prod l₂ : A →L[ℝ] ℝ × ℝ) : A →ₗ[ℝ] ℝ × ℝ).comp
      f'.ker.subtype) fun k k' hk => Subtype.ext (hD.1
        (Prod.ext ((LinearMap.mem_ker.1 k.2).trans (LinearMap.mem_ker.1 k'.2).symm) hk))⟩,
    ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hD.1)
    (LinearMap.range_eq_top.2 hD.2), fun w => rfl, ?_⟩
  rw [ContinuousLinearEquiv.coe_ofBijective]
  exact hf.prodMk (h₁.prodMk h₂)

/-- Where three maps form a local diffeomorphism, the zeros of the first on which the second keeps
its value are a curve parametrised by the value of the third. -/
theorem exists_curve_of_equiv {A Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : A → Z} {g₁ g₂ : A → ℝ} {a : A}
    {E : A ≃L[ℝ] Z × ℝ × ℝ}
    (hG : HasStrictFDerivAt (fun z => (f z, g₁ z, g₂ z)) (E : A →L[ℝ] Z × ℝ × ℝ) a)
    (h0 : f a = 0) :
    ∃ γ : ℝ → A, γ (g₂ a) = a ∧ HasDerivAt γ (E.symm (0, 0, 1)) (g₂ a) ∧
      (∀ᶠ t in 𝓝 (g₂ a), ContinuousAt γ t ∧ f (γ t) = 0 ∧ g₁ (γ t) = g₁ a ∧ g₂ (γ t) = t) ∧
      ∀ᶠ z in 𝓝 a, f z = 0 → g₁ z = g₁ a → γ (g₂ z) = z := by
  set G := fun z => (f z, g₁ z, g₂ z)
  set P := hG.toOpenPartialHomeomorph G
  have hPsrc : a ∈ P.source := hG.mem_toOpenPartialHomeomorph_source
  let ι : ℝ → Z × ℝ × ℝ := fun t => (0, g₁ a, t)
  have hι : Continuous ι := by fun_prop
  have hι₀ : G a = ι (g₂ a) := by simp [G, ι, h0]
  refine ⟨fun t => P.symm (ι t), ?_, ?_, ?_, ?_⟩
  · show P.symm (ι (g₂ a)) = a
    rw [← hι₀]
    exact P.left_inv hPsrc
  · have hi : HasDerivAt ι (0, 0, 1) (g₂ a) :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    have h := hG.to_localInverse.hasFDerivAt
    rw [hι₀] at h
    exact h.comp_hasDerivAt _ hi
  · have hmem : ι (g₂ a) ∈ P.target := by rw [← hι₀]; exact P.map_source hPsrc
    filter_upwards [hι.continuousAt.preimage_mem_nhds (P.open_target.mem_nhds hmem)] with t ht
    have h : G (P.symm (ι t)) = ι t := P.right_inv ht
    exact ⟨(P.continuousAt_symm ht).comp hι.continuousAt, congrArg Prod.fst h,
      congrArg (fun z => z.2.1) h, congrArg (fun z => z.2.2) h⟩
  · filter_upwards [P.open_source.mem_nhds hPsrc] with z hz hf hg
    show P.symm (ι (g₂ z)) = z
    refine (congrArg P.symm ?_).trans (P.left_inv hz)
    show ι (g₂ z) = G z
    simp [ι, G, hf, hg]

namespace IsOrbitSetting

/-- The section of a disk is a zero of the equation. -/
theorem equation_eq_zero (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) :
    FloerAnalysis.Continuation.equation (p := p) Φ (fun _ => J) ξ = 0 :=
  FloerAnalysis.TR.stripMap_eq_zero_of_isSectionOf
    (J := fun _ : EuclideanSpace ℝ (Fin 0) => J) hc hS.isPath.1 u.2.2.2.2 hξ

/-- The equation is strictly differentiable at the section. -/
theorem hasStrictFDerivAt_equation (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) :
    HasStrictFDerivAt (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J)
      (fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ) ξ := by
  have hN : ContDiffAt ℝ ∞ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ :=
    ((FloerAnalysis.TR.contDiffOn_stripMap hS.two_lt hS.ne_top (hS.isStripCoeff hc)).contDiffAt
      ((FloerAnalysis.TR.isOpen_stripDomain hS.two_lt hS.ne_top isOpen_univ ρ).mem_nhds
        (show ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ FloerAnalysis.TR.stripDomain univ ρ from
          ⟨mem_univ _, hξ.1⟩))).comp ξ (contDiffAt_const.prodMk contDiffAt_id)
  exact hN.hasStrictFDerivAt (by simp)

/-- The zeros near the section are sections of disks of the class. -/
theorem eventually_exists_disc (hS : IsOrbitSetting p F J T φ) (hx : x ∈ Tα ∩ Tβ)
    (hy : y ∈ Tα ∩ Tβ) (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) :
    ∀ᶠ η in 𝓝 ξ, FloerAnalysis.Continuation.equation (p := p) Φ (fun _ => J) η = 0 →
      ∃ v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ,
        FloerAnalysis.TR.IsSectionOf Φ ρ η v.1 := by
  have hdom' : ∀ᶠ η : FloerAnalysis.TR.StripSections d p in 𝓝 ξ,
      ((0 : EuclideanSpace ℝ (Fin 0)), η) ∈ FloerAnalysis.TR.stripDomain (univ : Set _) ρ :=
    (Continuous.prodMk_right _).continuousAt.preimage_mem_nhds
      ((FloerAnalysis.TR.isOpen_stripDomain hS.two_lt hS.ne_top isOpen_univ ρ).mem_nhds
        ⟨mem_univ _, hξ.1⟩)
  obtain ⟨hJc, hu, hcls, -⟩ := id u.2
  filter_upwards [hdom', FloerAnalysis.TR.eventually_forall_disc_mem hc hS.two_lt hS.ne_top hu hξ
    (hS.eventually_class u.1 hu)] with η hη hnear h0
  obtain ⟨v, hv, hhol, hvη⟩ := FloerAnalysis.TR.exists_disc_of_stripMap_eq_zero
    (J := fun _ : EuclideanSpace ℝ (Fin 0) => J) hS.two_lt hS.ne_top hc (c := 0) hS.isPath hx hy
    hη.2 h0
  exact ⟨⟨v, hJc, hv, (hnear v hv hvη hv).trans hcls, hhol⟩, hvη⟩

/-- The value of a reading is strictly differentiable in the section, with the evaluation in the
frame as derivative. -/
theorem exists_hasStrictFDerivAt_value (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) (e : PointReading d X) (he : e.point ∈ strip)
    (hz : FloerAnalysis.stripForm u.1 e.point ∈
      (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source) :
    ∃ L : FloerAnalysis.TR.StripSections d p →L[ℝ] ℝ,
      HasStrictFDerivAt (fun η : FloerAnalysis.TR.StripSections d p =>
        e.form (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre
          (Φ (e.point, FloerAnalysis.CR.rep η e.point)))) L ξ ∧
        ∀ w, L w = e.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
          (FloerAnalysis.CR.rep w e.point) := by
  obtain ⟨hU, hgs⟩ := FloerAnalysis.Transverse.contDiffOn_chart_comp hc e.centre
  have hV : (e.point, FloerAnalysis.CR.rep ξ e.point) ∈ V :=
    hc.subset_source ⟨he, hξ.mem_ball _⟩
  have hsrc : Φ (e.point, FloerAnalysis.CR.rep ξ e.point) ∈
      (chartAt (Fin d → ℂ) e.centre).source := by
    rw [← hξ.2 _ he]
    rwa [extChartAt_source] at hz
  have hg := (hgs.contDiffAt (hU.mem_nhds ⟨hV, hsrc⟩)).hasStrictFDerivAt (by simp)
  refine ⟨_, e.form.hasStrictFDerivAt.comp ξ (HasStrictFDerivAt.comp (g := extChartAt
    𝓘(ℝ, Fin d → ℂ) e.centre ∘ Φ) ξ hg ((hasStrictFDerivAt_const e.point ξ).prodMk
      (FloerAnalysis.Orientation.evalAt hS.two_lt hS.ne_top ⟨e.point, he⟩).hasStrictFDerivAt)),
    fun w => ?_⟩
  simp [PointReading.inFrame, FloerAnalysis.Transverse.frameInChart_chartRep hc hV hsrc,
    FloerAnalysis.Orientation.evalAt]

/-- Near a small section at which the linearised equation is onto with finite kernel, the nearby
disks are the nearby zeros. -/
theorem eventually_exists_section (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) (hr : 2 * r < ρ)
    (hsmall : ∀ q, ‖FloerAnalysis.CR.rep ξ q‖ ≤ r)
    (hsurj : Function.Surjective
      (fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ))
    [FiniteDimensional ℝ
      (fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ).ker]
    {O : Set (FloerAnalysis.TR.StripSections d p)} (hO : O ∈ 𝓝 ξ) :
    ∀ᶠ v in 𝓝 u, ∃ η ∈ O, FloerAnalysis.TR.IsSectionOf Φ ρ η v.1 ∧
      FloerAnalysis.Continuation.equation (p := p) Φ (fun _ => J) η = 0 := by
  classical
  have hab := hS.isStripCoeff hc
  have hW : ∀ v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ,
      IsWhitneyDisk Tα Tβ x y v.1 ∧ IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J v.1 :=
    fun v => ⟨v.2.2.1, v.2.2.2.2⟩
  have h0 := hS.equation_eq_zero hc hξ
  let rd : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ → FloerAnalysis.TR.StripSections d p :=
    fun v => if h : ∃ η, FloerAnalysis.TR.IsSectionOf Φ ρ η v.1 then h.choose else ξ
  have hrd : ∀ v η, FloerAnalysis.TR.IsSectionOf Φ ρ η
      (v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ).1 → rd v = η := by
    intro v η hη
    have h : ∃ η, FloerAnalysis.TR.IsSectionOf Φ ρ η v.1 := ⟨η, hη⟩
    simp only [rd, dif_pos h]
    exact FloerAnalysis.GLUB.eq_of_rep_eqOn hS.two_lt hS.ne_top fun q hq =>
      (h.choose_spec.eq_inverse hc hq).2.symm.trans (hη.eq_inverse hc hq).2
  have hnear : ∀ᶠ v in 𝓝 u, FloerAnalysis.TR.IsSectionOf Φ ρ (rd v) v.1 ∧
      FloerAnalysis.Continuation.equation (p := p) Φ (fun _ => J) (rd v) = 0 := by
    filter_upwards [(continuous_subtype_val.tendsto u).eventually
      (FloerAnalysis.TR.eventually_forall_inverse_close hc hS.two_lt hS.ne_top (hW u).1 hξ
        (ε := (ρ - 2 * r) / 4) (by linarith))] with v hv
    obtain ⟨η, -, hη, -, hη0, -⟩ := FloerAnalysis.GLUB.exists_zero_of_disc
      (P := EuclideanSpace ℝ (Fin 0))
      (c := 0) hS.two_lt hS.ne_top hc hS.isPath hab (hW v).1 (hW v).2 (hS.discs _ v.2).1
      (hS.discs _ v.2).2 (r := (ρ + 2 * r) / 4) (by linarith) fun q hq => ⟨(hv q hq).1, by
        have := norm_le_norm_add_norm_sub' (Ψ (q, FloerAnalysis.stripForm v.1 q))
          (FloerAnalysis.CR.rep ξ q)
        linarith [(hv q hq).2, hsmall q]⟩
    exact ⟨(hrd v η hη).symm ▸ hη, (hrd v η hη).symm ▸ hη0⟩
  have hρ : 0 < ρ - r := by linarith [(norm_nonneg _).trans (hsmall (0, 0))]
  have hrdt : Tendsto rd (𝓝 u) (𝓝 ξ) := by
    have : FiniteDimensional ℝ (LinearMap.ker
        (fderiv ℝ (fun η => FloerAnalysis.TR.stripMap
          (FloerAnalysis.TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
          (FloerAnalysis.TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) (0, η)) ξ :
          FloerAnalysis.TR.StripSections d p →ₗ[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip))) :=
      ‹_›
    refine FloerAnalysis.TR.tendsto_section_of_stripMap_eq_zero hS.two_lt hS.ne_top hab
      (an := fun _ => FloerAnalysis.TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (bn := fun _ => FloerAnalysis.TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (fun _ => hab) (mem_univ 0) (r := (ρ + r) / 2) (by linarith) (r₀ := (ρ - r) / 2)
      (by linarith) (fun q _ => by linarith [hsmall q]) h0 ?_
      (fun e he => Eventually.of_forall fun _ q _ v _ => by simp [he.le]) (fun m hm => ?_)
      (hnear.mono fun v hv => hv.2)
    · show IsClosed (range
        (fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ))
      rw [hsurj.range_eq]
      exact isClosed_univ
    · filter_upwards [hnear, (continuous_subtype_val.tendsto u).eventually
        (FloerAnalysis.TR.eventually_norm_repBounded_sub_le hc hS.two_lt hS.ne_top (hW u).1 hξ hm)]
        with v hv hle q hq
      have h := ((FloerAnalysis.TR.repBounded hS.two_lt hS.ne_top (rd v) -
        FloerAnalysis.TR.repBounded hS.two_lt hS.ne_top ξ).norm_coe_le_norm ⟨q, hq⟩).trans
          (hle _ hv.1)
      simpa using h
  filter_upwards [hnear, hrdt.eventually hO] with v hv hvO
  exact ⟨rd v, hvO, hv⟩

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **The slice.**  Where two readings frame the linearisation at a disk, the disks near it with
the value of the first are parametrised by the value of the second, differentiably at the disk,
with velocity in the kernel. -/
theorem exists_slice (hS : IsOrbitSetting p F J T φ) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) (hr : 2 * r < ρ)
    (hsmall : ∀ q, ‖FloerAnalysis.CR.rep ξ q‖ ≤ r) {a b : PointReading d X}
    (ha : a.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hb : b.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hza : FloerAnalysis.stripForm u.1 a.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre).source)
    (hzb : FloerAnalysis.stripForm u.1 b.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) b.centre).source)
    (hfr : (pairBorder (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)) a
        b).IsFraming ((FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)).operator J)
      (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ (γ : ℝ → FloerAnalysis.TR.StripSections d p) (w : FloerAnalysis.TR.StripSections d p)
      (g : ℝ → moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ) (δ : ℝ), 0 < δ ∧
      γ (b.value u.1) = ξ ∧ HasDerivAt γ w (b.value u.1) ∧
      fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ w = 0 ∧
      a.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
        (FloerAnalysis.CR.rep w a.point) = 0 ∧
      b.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
        (FloerAnalysis.CR.rep w b.point) = 1 ∧
      g (b.value u.1) = u ∧ ContinuousOn g (Ioo (b.value u.1 - δ) (b.value u.1 + δ)) ∧
      (∀ t ∈ Ioo (b.value u.1 - δ) (b.value u.1 + δ),
        FloerAnalysis.TR.IsSectionOf Φ ρ (γ t) (g t).1 ∧
        a.value (g t).1 = a.value u.1 ∧ b.value (g t).1 = t) ∧
      ∀ᶠ v in 𝓝 u, a.value v.1 = a.value u.1 → g (b.value v.1) = v := by
  classical
  have := FloerAnalysis.completeSpace_stripBoundarySpace (V := Fin d → ℂ) (p := p) hS.two_lt
    hS.ne_top (fun _ => FloerAnalysis.CR.realSubspace d) (fun _ => FloerAnalysis.CR.realSubspace d)
  have hap : a.point ∈ strip := ⟨Ioo_subset_Icc_self ha.1, mem_univ _⟩
  have hbp : b.point ∈ strip := ⟨Ioo_subset_Icc_self hb.1, mem_univ _⟩
  have hW : ∀ v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ, IsWhitneyDisk Tα Tβ x y v.1 :=
    fun v => v.2.2.1
  set f := FloerAnalysis.CR.rep ξ
  set rep := FloerAnalysis.Transverse.chartRep Φ J f
  set N := FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J
  set t₀ := b.value u.1
  -- the equation with the two readings
  let val : PointReading d X → FloerAnalysis.TR.StripSections d p → ℝ := fun e η =>
    e.form (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre (Φ (e.point, FloerAnalysis.CR.rep η e.point)))
  have hval : ∀ e : PointReading d X, e.point ∈ strip →
      ∀ (η : FloerAnalysis.TR.StripSections d p) (v : C(closedBall (0 : ℂ) 1, X)),
      FloerAnalysis.TR.IsSectionOf Φ ρ η v → val e η = e.value v := fun e he η v hv => by
    simp only [val, PointReading.value, hv.2 _ he]
  obtain ⟨La, hLa, hLa'⟩ := hS.exists_hasStrictFDerivAt_value hc hξ a hap hza
  obtain ⟨Lb, hLb, hLb'⟩ := hS.exists_hasStrictFDerivAt_value hc hξ b hbp hzb
  have hNd := hS.hasStrictFDerivAt_equation hc hξ
  have hbij := (hS.isFraming_pairBorder_iff hc u.2 hξ hap hbp).1 hfr
  obtain ⟨⟨hsurj, hfin⟩, E, hEd, hE⟩ : (Function.Surjective (fderiv ℝ N ξ) ∧
      FiniteDimensional ℝ (fderiv ℝ N ξ).ker) ∧ ∃ E : FloerAnalysis.TR.StripSections d p ≃L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict strip) × ℝ × ℝ,
      (∀ w, E w = (fderiv ℝ N ξ w, La w, Lb w)) ∧
      HasStrictFDerivAt (fun η => (N η, val a η, val b η))
        (E : FloerAnalysis.TR.StripSections d p →L[ℝ] _) ξ :=
    exists_equiv_of_bijective hNd hLa hLb (by simpa [hLa', hLb', rep, f, N] using hbij)
  have hN0 : N ξ = 0 := hS.equation_eq_zero hc hξ
  have hA0 : val a ξ = a.value u.1 := hval a hap ξ u.1 hξ
  have hB0 : val b ξ = t₀ := hval b hbp ξ u.1 hξ
  obtain ⟨γ, hγ₀, hγd, hγe, hγu⟩ := exists_curve_of_equiv hE hN0
  rw [hB0] at hγ₀ hγd hγe
  set w := E.symm (0, 0, 1)
  have hDw : (fderiv ℝ N ξ w, La w, Lb w) = (0, 0, 1) :=
    (hEd w).symm.trans (E.apply_symm_apply _)
  have hev : ∀ᶠ t in 𝓝 t₀, ContinuousAt γ t ∧ val a (γ t) = a.value u.1 ∧ val b (γ t) = t ∧
      ∃ v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ,
        FloerAnalysis.TR.IsSectionOf Φ ρ (γ t) v.1 := by
    filter_upwards [hγe, hγd.continuousAt.eventually (hγ₀.symm ▸ hS.eventually_exists_disc
      hx hy hc hξ)]
      with t ⟨hct, hN, hA, hB⟩ hd
    exact ⟨hct, hA.trans hA0, hB, hd hN⟩
  obtain ⟨δ, hδ, hδS⟩ := Metric.eventually_nhds_iff_ball.1 hev
  rw [Real.ball_eq_Ioo] at hδS
  let g : ℝ → moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ := fun t =>
    if h : ∃ v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ,
      FloerAnalysis.TR.IsSectionOf Φ ρ (γ t) v.1 then h.choose else u
  have hgu : ∀ t (v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ),
      FloerAnalysis.TR.IsSectionOf Φ ρ (γ t) v.1 → g t = v := fun t v hv => by
    have h : ∃ v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ,
      FloerAnalysis.TR.IsSectionOf Φ ρ (γ t) v.1 := ⟨v, hv⟩
    simp only [g, dif_pos h]
    exact Subtype.ext (FloerAnalysis.TR.IsSectionOf.disc_unique (hW _) (hW _) h.choose_spec hv)
  have hon : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), FloerAnalysis.TR.IsSectionOf Φ ρ (γ t) (g t).1 ∧
      a.value (g t).1 = a.value u.1 ∧ b.value (g t).1 = t := by
    intro t ht
    obtain ⟨-, hA, hB, v, hv⟩ := hδS t ht
    rw [hgu t v hv]
    exact ⟨hv, (hval a hap _ _ hv).symm.trans hA, (hval b hbp _ _ hv).symm.trans hB⟩
  refine ⟨γ, w, g, δ, hδ, hγ₀, hγd, congrArg Prod.fst hDw, ?_, ?_, hgu _ _ (hγ₀.symm ▸ hξ), ?_,
    hon, ?_⟩
  · rw [← hLa']
    exact congrArg (fun z => z.2.1) hDw
  · rw [← hLb']
    exact congrArg (fun z => z.2.2) hDw
  · intro t ht
    refine ContinuousAt.continuousWithinAt (tendsto_subtype_rng.2 ?_)
    refine FloerAnalysis.TR.tendsto_of_tendsto_repBounded hc hS.two_lt hS.ne_top (hW _)
      (hon t ht).1 (ξ := γ) ?_
      (((FloerAnalysis.TR.repBounded hS.two_lt hS.ne_top).continuous.tendsto _).comp
        (hδS t ht).1)
    filter_upwards [isOpen_Ioo.mem_nhds ht] with t' ht' using ⟨hW _, (hon t' ht').1⟩
  · filter_upwards [hS.eventually_exists_section hc hξ hr hsmall hsurj hγu]
      with v ⟨η, hηu, hη, hη0⟩ hva
    refine hgu _ v ?_
    have he := hηu hη0 ((hval a hap η v.1 hη).trans (hva.trans hA0.symm))
    rw [hval b hbp η v.1 hη] at he
    rwa [he]

end IsOrbitSetting

end FarFloer.Signs
