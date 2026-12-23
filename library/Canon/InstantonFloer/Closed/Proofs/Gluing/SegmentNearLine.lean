/-
One line of kernel near a solution along a segment of coefficients.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantEnd
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentLine

/-!
# One line of kernel near a solution along a segment

Let a regular contraction with smooth coefficients have, where it does not move, no solutions of
negative value and no kernel at value zero. Let a solution at an inner parameter have one line of
kernel in the parameter and the path. The solutions at near parameters which are uniformly near it
end at transforms of its end of the same value, so they have one line of kernel as well. So do the
solutions near any path with ends of value zero, for one radius, as near spliced paths of a
trajectory and an exceptional solution.

## Main results

* `FarTopology.InstantonClosed.exists_radius_line_of_value`: near paths with ends of value zero.
* `FarTopology.InstantonClosed.exists_radius_line_near`: near solutions have one line of kernel.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  {F : ℝ → OrientedFrame o}

/-- **Solutions near a path with ends of value zero have one line of kernel**, with one radius
for all inner parameters and all such paths. -/
theorem exists_radius_line_of_value (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
    (hT : 1 ≤ T) {ρ : ℝ × ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
    (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) (hρout : ∀ r t, T + 1 ≤ |t| → ρ (r, t) = 0)
    (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {δ : ℝ} (hδ : IsShift P π δ)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsSmall P π) {f : Form M → ℝ}
    (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
    (hreg : IsRegularContraction H K T c fun _ => F)
    (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
      ∀ t, deriv (fun s => ρ (s, t)) r = 0)
    {α β : Form M} (hgood : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
      ∀ g ∈ gaugeGroup M, ∀ B,
        IsPathSolution e F (contractionGradient H K T c r) α (gaugeTransform e g β) B →
          pathValue P π f α (gaugeTransform e g β) ≤ 0 →
            pathValue P π f α (gaugeTransform e g β) = 0 ∧ ∀ u ∈ sections e,
              pathLinearization e F (contractionGradient H K T c r) B u = 0 → u = 0)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β) (hval : pathValue P π f α β = 0) :
    ∃ ρ₁ > 0, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ A : ℝ → Form M,
      IsExpSmall e (Ici 0) (fun t => (0, A t - β)) → ∀ g ∈ gaugeGroup M, ∀ B,
      IsPathSolution e F (contractionGradient H K T c r) α (gaugeTransform e g β) B →
      (∀ t i x, ‖B t i x - A t i x‖ ≤ ρ₁) →
      ∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
        parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r B τ₀ v₀ = 0 ∧
        ∀ τ, ∀ u ∈ sections e,
          parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r B τ u = 0 →
            ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀ := by
  obtain ⟨R, hR, hcs⟩ := exists_radius_perturbedChernSimons_eq P π
  refine ⟨R, hR, fun r hr A hA g hg B hB hnear => ?_⟩
  refine (line_iff_pathValue_eq_zero hF hT hρ hc hρout hFe hB hδ hM hπ hadd hα
    ⟨gaugeTransform_mem_criticalSet P π hg hβ.1, isIrreducible_gaugeTransform hβ.2 hg⟩ hreg hrest
    hr fun hmid => hgood r hr hmid g hg B hB).2 ?_
  have hone : gaugeTransform e (1 : M → ℍ[ℝ]) β = β := gaugeTransform_one_apply β
  have heq : perturbedChernSimons P π (gaugeTransform e g β) = perturbedChernSimons P π β := by
    have h := hcs β hβ.1 g hg 1 one_mem_gaugeGroup fun i x => ?_
    · rwa [hone] at h
    have hlimA := tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hA i x
    have hlimB := tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hB.2.2.2.2 i x
    rw [hone]
    exact le_of_tendsto (hlimB.sub hlimA).norm (Eventually.of_forall fun t => hnear t i x)
  rw [pathValue, heq, hinv g hg β hβ.1.1]
  exact hval

/-- **Near solutions have one line of kernel**: with the parameter inner and the path uniformly
near, the solutions to transforms of the end have the line where the solution has it. -/
theorem exists_radius_line_near (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
    (hT : 1 ≤ T) {ρ : ℝ × ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
    (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) (hρout : ∀ r t, T + 1 ≤ |t| → ρ (r, t) = 0)
    (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {δ : ℝ} (hδ : IsShift P π δ)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsSmall P π) {f : Form M → ℝ}
    (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
    (hreg : IsRegularContraction H K T c fun _ => F)
    (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
      ∀ t, deriv (fun s => ρ (s, t)) r = 0)
    {α β : Form M} (hgood : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
      ∀ g ∈ gaugeGroup M, ∀ B,
        IsPathSolution e F (contractionGradient H K T c r) α (gaugeTransform e g β) B →
          pathValue P π f α (gaugeTransform e g β) ≤ 0 →
            pathValue P π f α (gaugeTransform e g β) = 0 ∧ ∀ u ∈ sections e,
              pathLinearization e F (contractionGradient H K T c r) B u = 0 → u = 0)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
    {A : ℝ → Form M} (hA : IsPathSolution e F (contractionGradient H K T c r₀) α β A)
    (hline : ∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
      parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r₀ A τ₀ v₀ = 0 ∧
      ∀ τ, ∀ u ∈ sections e,
        parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r₀ A τ u = 0 →
          ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀) :
    ∃ ρ₁ > 0, ∀ r, |r - r₀| ≤ ρ₁ → ∀ g ∈ gaugeGroup M, ∀ B,
      IsPathSolution e F (contractionGradient H K T c r) α (gaugeTransform e g β) B →
      (∀ t i x, ‖B t i x - A t i x‖ ≤ ρ₁) →
      ∃ (τ₀ : ℝ) (v₀ : PairPath M), v₀ ∈ sections e ∧ (τ₀ ≠ 0 ∨ v₀ ≠ 0) ∧
        parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r B τ₀ v₀ = 0 ∧
        ∀ τ, ∀ u ∈ sections e,
          parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r B τ u = 0 →
            ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v₀ := by
  obtain ⟨R, hR, hline'⟩ := exists_radius_line_of_value hF hT hρ hc hρout hFe hδ hM hπ hadd hreg
    hrest hgood hinv hα hβ ((line_iff_pathValue_eq_zero hF hT hρ hc hρout hFe hA hδ hM hπ hadd hα
      hβ hreg hrest hr₀ fun hmid => by
        have h := hgood r₀ hr₀ hmid 1 one_mem_gaugeGroup A
        rw [gaugeTransform_one_apply] at h
        exact h hA).1 hline)
  obtain ⟨h₀, h₁⟩ := hr₀
  refine ⟨min R (min r₀ (1 - r₀) / 2), lt_min hR (half_pos (lt_min h₀ (by linarith))),
    fun r hr g hg B hB hnear => ?_⟩
  have hr' := abs_le.1 (hr.trans (min_le_right _ _))
  have hmin := And.intro (min_le_left r₀ (1 - r₀)) (min_le_right r₀ (1 - r₀))
  exact hline' r ⟨by linarith [hmin.1], by linarith [hmin.2]⟩ A hA.2.2.2.2 g hg B hB
    fun t i x => (hnear t i x).trans (min_le_left _ _)

end FarTopology.InstantonClosed

end
