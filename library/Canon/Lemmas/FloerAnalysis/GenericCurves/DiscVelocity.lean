/-
The motion of a disc in the time lies in the kernel of the linearised equation.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartTranslation
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointVelocity
import Canon.Lemmas.FloerAnalysis.GenericCurves.SmoothSections

/-!
# The velocity of a disc

When a holomorphic disc is translated in the time, it remains holomorphic. So its velocity, in
coordinates along the disc, solves the linearised equation, and each point of its tuples moves with
the derivative of its coordinate in the time.

## Main results

* `FloerAnalysis.GenericCurves.exists_velocity_of_disc`: **the velocity of a disc** is in the
  kernel of the linearised equation.
* `FloerAnalysis.GenericCurves.hasDerivAt_coordinate`: the velocities of its points.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis.TR
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p}

/-- **The velocity of a disc** is in the kernel of the linearised equation. -/
theorem exists_velocity_of_disc (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hu : IsWhitneyDisk Tα Tβ x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath X) u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u) :
    ∃ η : StripSections d p, linearisation Φ (complexStructurePath X) ξ η = 0 ∧
      EqOn (CR.rep η) (GLUB.chartVelocity Ψ (stripForm u)) strip := by
  have hJ := isAlmostComplexPath_complexStructurePath (d := d) (X := X)
  have hf := TR.contMDiffOn_stripForm_of_smooth hsm
  have hin (q : ℝ × ℝ) (hq : q ∈ strip) := hξ.eq_inverse h hq
  have hc := (GLUB.contDiffOn_chartVelocity h hf fun q hq => (hin q hq).1).1
  obtain ⟨η, hη⟩ := GLUB.exists_section_of_hasDecayingJet (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (GLUB.hasDecayingJet_chartVelocity h hf (fun q hq => (hin q hq).1) hends.1 hends.2)
    fun t => GLUB.chartVelocity_mem_realVectors h hf (fun q hq => (hin q hq).1) (fun q hq => by
      rw [(hin q hq).2]
      exact mem_ball_zero_iff.1 (hξ.mem_ball q)) (StripDisc.stripForm_mem_of_zero hu)
        (StripDisc.stripForm_mem_of_one hu) t
  have hrep : EqOn (CR.rep η) (GLUB.chartVelocity Ψ (stripForm u)) strip :=
    CR.rep_eqOn η hc.continuousOn (hη.mono fun q hq => congrArg Prod.fst hq)
  have hint : interior strip = openStrip := by
    rw [strip, interior_prod_eq, interior_univ, interior_Icc, openStrip]
  have hae : ∀ᵐ q ∂(volume.restrict strip), q ∈ openStrip := by
    rw [← restrict_interior_strip, ← hint]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have hAB := GLUB.contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn h.isInvertible hJ
  refine ⟨η, Lp.eq_zero_iff_ae_eq_zero.2 ?_, hrep⟩
  filter_upwards [linearisation_ae_eq h hp hp' hsm hends hξ ((hc.of_le (by simp)).mono
    (hint ▸ interior_subset)) hrep, hae] with q hq hqo
  have hnh : strip ∈ 𝓝 q := mem_of_superset (isOpen_openStrip.mem_nhds hqo)
    (hint ▸ interior_subset)
  have hqs := mem_of_mem_nhds hnh
  have hev : CR.rep ξ =ᶠ[𝓝 q] fun a => Ψ (a, stripForm u a) :=
    eventually_of_mem hnh fun a ha => (hin a ha).2.symm
  have hV : V ∩ {a : (ℝ × ℝ) × (Fin d → ℂ) | a.1.1 ∈ Icc (0 : ℝ) 1} ∈
      𝓝 (q, Ψ (q, stripForm u q)) :=
    inter_mem (h.isOpen_source.mem_nhds (h.right_inv _ (hin q hqs).1).1)
      ((continuous_fst.comp continuous_fst).continuousAt (Icc_mem_nhds hqo.1.1 hqo.1.2))
  have hv : DifferentiableAt ℝ (fun v : Fin d → ℂ => (q, v)) (Ψ (q, stripForm u q)) := by fun_prop
  rw [hq, linearExpr, hev.fderiv_eq, hev.eq_of_nhds]
  exact GLUB.quasilinearDeriv_chartVelocity (J := complexStructurePath X) h hf
    (fun q hq => (hin q hq).1) (fun z hz => GLUB.flat_equation_of_isHolomorphicDisk hJ.1 hhol hz)
    hqo.1 (DA := fderiv ℝ fun v => GLUB.chartA Φ (complexStructurePath X) (q, v))
    (DB := fderiv ℝ fun v => GLUB.chartB Φ (complexStructurePath X) (q, v))
    (((hAB.1.contDiffAt hV).differentiableAt (by simp)).comp _ hv).hasFDerivAt
    (((hAB.2.contDiffAt hV).differentiableAt (by simp)).comp _ hv).hasFDerivAt

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- **The velocities of the points** of a disc in the time. -/
theorem hasDerivAt_coordinate {Tα Tβ : Set (SymmetricProductSpace S d)}
    {x y : SymmetricProductSpace S d} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ} (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u) (hξ : IsSectionOf Φ ρ ξ u)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target) {q : ℝ × ℝ}
    (hq : q ∈ strip) (hqs : stripForm u q ∈ onePoint φ c r d) :
    HasDerivAt (fun t => coordinate φ c r (stripForm u (q.1, t)))
      (pointVelocity Φ φ c r (q, CR.rep ξ q) (GLUB.chartVelocity Ψ (stripForm u) q)) q.2 := by
  have hin (q : ℝ × ℝ) (hq : q ∈ strip) := hξ.eq_inverse h hq
  obtain ⟨h1, h2⟩ := (GLUB.contDiffOn_chartVelocity h (TR.contMDiffOn_stripForm_of_smooth hsm)
    fun q hq => (hin q hq).1).2 q hq
  obtain ⟨h3, h4⟩ := h.right_inv _ (hin q hq).1
  have h5 : DifferentiableAt ℝ (fun v => coordinate φ c r (Φ (q, v))) (Ψ (q, stripForm u q)) :=
    ((contDiffAt_coordinate h hφ hc h3 (by rwa [h4])).differentiableAt (by simp)).comp _
      (f := fun v => (q, v)) (by fun_prop)
  have h6 : HasDerivAt (fun τ => coordinate φ c r (stripForm u (q.1, q.2 + τ)))
      (pointVelocity Φ φ c r (q, CR.rep ξ q) (GLUB.chartVelocity Ψ (stripForm u) q)) 0 := by
    rw [← (hin q hq).2]
    refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by
      rw [add_zero]
      exact h5.hasFDerivAt) h1).congr_of_eventuallyEq (h2.mono fun τ hτ => ?_)
    exact congrArg (coordinate φ c r) (h.right_inv _ hτ).2.symm
  have h7 := HasDerivAt.comp_const_add (-q.2) q.2 (by simpa using h6)
  simp only [add_neg_cancel_left] at h7
  exact h7

end FloerAnalysis.GenericCurves
