/-
Functionals at fields along a disc that are cut off at a point of the strip.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Strand

/-!
# Cutting off a field at a point

Let a functional annihilate the linearised equation of a disc at the sections that vanish near a
point, and at a field together with a section that cancels it near this point.  Then it annihilates
the linearised equation at the field cut off near the point.

## Main result

* `FloerAnalysis.GenericCurves.exists_cutOff`
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis.TR
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p}

/-- The linearised equation is homogeneous in the field. -/
theorem linearExpr_const_smul (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (ξ : ℝ × ℝ → Fin d → ℂ)
    (c : ℝ) {σ : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ} (hσ : DifferentiableAt ℝ σ q) :
    linearExpr Φ J ξ (fun q => c • σ q) q = c • linearExpr Φ J ξ σ q := by
  simp only [linearExpr, fderiv_fun_const_smul hσ, smul_apply, map_smul, smul_add]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- A field along a disc can be cut off near a point so that a functional annihilates the linearised
equation there, if it annihilates the equation at the field together with a section that cancels the
field near the point. -/
theorem exists_cutOff (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∉ strip ∨ q₀ ∈ openStrip) {l : Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ η : StripSections d p, (∀ᶠ q in 𝓝[strip] q₀, CR.rep η q = 0) →
      l (linearisation Φ (complexStructurePath X) ξ η) = 0)
    {σ₀ : ℝ × ℝ → Fin d → ℂ} (hσ₀ : ContDiffOn ℝ ∞ σ₀ strip) {T : ℝ}
    (hT : ∀ q ∈ strip, T ≤ |q.2| → σ₀ q = 0) {η : StripSections d p}
    (hη : ∀ᶠ q in 𝓝[strip] q₀, σ₀ q + CR.rep η q = 0)
    {E : Lp (Fin d → ℂ) p (volume.restrict strip)}
    (hE : E =ᵐ[volume.restrict strip] linearExpr Φ (complexStructurePath X) (CR.rep ξ) σ₀)
    (hlE : l (E + linearisation Φ (complexStructurePath X) ξ η) = 0) (κ : ℝ) :
    ∃ σ : ℝ × ℝ → Fin d → ℂ, ContDiffOn ℝ ∞ σ strip ∧ (∀ q ∈ strip, T ≤ |q.2| → σ q = 0) ∧
      (∀ᶠ q in 𝓝[strip] q₀, σ q = 0) ∧
      (∀ t : ℝ, σ (0, t) = κ • σ₀ (0, t) ∧ σ (1, t) = κ • σ₀ (1, t)) ∧
      ∀ hm : MemLp (linearExpr Φ (complexStructurePath X) (CR.rep ξ) σ) p (volume.restrict strip),
        l (hm.toLp _) = 0 := by
  have hne : q₀.1 ≠ 0 ∧ q₀.1 ≠ 1 := by
    rcases hq₀ with h0 | h0
    · exact ⟨fun h => h0 ⟨by simp [h], mem_univ _⟩, fun h => h0 ⟨by simp [h], mem_univ _⟩⟩
    · exact ⟨h0.1.1.ne', h0.1.2.ne⟩
  have ho : IsOpen {q : ℝ × ℝ | q.1 ≠ 0 ∧ q.1 ≠ 1} :=
    (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_fst)
  obtain ⟨r, hr, hro⟩ := nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hne)
  let χ : ContDiffBump q₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχ0 : ∀ q : ℝ × ℝ, ¬(q.1 ≠ 0 ∧ q.1 ≠ 1) → χ q = 0 := fun q hq =>
    χ.zero_of_le_dist (not_lt.1 fun h => hq (hro (mem_closedBall.2 h.le)))
  have hχ1 : ∀ᶠ q in 𝓝 q₀, χ q = 1 := Filter.eventually_of_mem (closedBall_mem_nhds q₀ χ.rIn_pos)
    fun q hq => χ.one_of_mem_closedBall hq
  -- the part of the field near the point is a section
  set τ : ℝ × ℝ → Fin d → ℂ := fun q => χ q • σ₀ q with hτ
  have hτs : ContDiffOn ℝ ∞ τ strip := χ.contDiff.contDiffOn.smul hσ₀
  obtain ⟨η₁, hη₁⟩ := exists_section_of_eq_zero (p := p) hp' (hτs.of_le (by simp)) (T := T)
    (fun q hq hqT => by simp only [hτ, hT q hq hqT, smul_zero]) fun t => by
      simp only [hτ]
      rw [hχ0 _ fun h => h.1 rfl, hχ0 _ fun h => h.2 rfl, zero_smul, zero_smul]
      exact ⟨zero_mem _, zero_mem _⟩
  have hcancel := hl (η + η₁) (by
    filter_upwards [hη, self_mem_nhdsWithin, nhdsWithin_le_nhds hχ1] with q hq hqs hq1
    rw [map_add, Pi.add_apply, hη₁ hqs, hτ]
    simp only [hq1, one_smul]
    rw [add_comm, hq])
  have hae := linearisation_ae_eq h hp hp' hsm hends hξ (η := η₁) (σ := τ)
    ((hτs.of_le (by simp)).mono fun q hq => ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩) hη₁
  refine ⟨fun q => κ • (σ₀ q - τ q), (hσ₀.sub hτs).const_smul κ, fun q hq hqT => ?_, ?_,
    fun t => ?_, fun hm => ?_⟩
  · simp only [hτ, hT q hq hqT, smul_zero, sub_zero]
  · filter_upwards [nhdsWithin_le_nhds hχ1] with q hq
    simp only [hτ, hq, one_smul, sub_self, smul_zero]
  · simp only [hτ]
    rw [hχ0 _ fun h => h.1 rfl, hχ0 _ fun h => h.2 rfl, zero_smul, zero_smul, sub_zero, sub_zero]
    exact ⟨rfl, rfl⟩
  · have hint : interior strip = openStrip := by
      rw [strip, interior_prod_eq, interior_univ, interior_Icc, openStrip]
    have haes : ∀ᵐ q ∂(volume.restrict strip), q ∈ openStrip := by
      rw [← restrict_interior_strip, ← hint]
      exact ae_restrict_mem isOpen_interior.measurableSet
    have hdiff : ∀ {σ : ℝ × ℝ → Fin d → ℂ}, ContDiffOn ℝ ∞ σ strip → ∀ q ∈ openStrip,
        DifferentiableAt ℝ σ q := fun hσ q hq => (hσ.contDiffAt (mem_of_superset
          (isOpen_openStrip.mem_nhds hq) (hint ▸ interior_subset))).differentiableAt (by simp)
    have h1 : hm.toLp _ = κ • (E - linearisation Φ (complexStructurePath X) ξ η₁) := by
      refine Lp.ext (hm.coeFn_toLp.trans ?_)
      filter_upwards [Lp.coeFn_smul κ (E - linearisation Φ (complexStructurePath X) ξ η₁),
        Lp.coeFn_sub E (linearisation Φ (complexStructurePath X) ξ η₁), hE, hae, haes]
        with q hq1 hq2 hq3 hq4 hq5
      rw [hq1, Pi.smul_apply, hq2, Pi.sub_apply, hq3, hq4, linearExpr_const_smul _ _ _
        ((hdiff hσ₀ q hq5).fun_sub (hdiff hτs q hq5)), linearExpr_sub _ _ (hdiff hσ₀ q hq5)
        (hdiff hτs q hq5)]
    rw [map_add] at hlE
    rw [map_add, map_add] at hcancel
    rw [h1, map_smul, map_sub, smul_eq_mul, mul_eq_zero]
    right
    linarith

end FloerAnalysis.GenericCurves
