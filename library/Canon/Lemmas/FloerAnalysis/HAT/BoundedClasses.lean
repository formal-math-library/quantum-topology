/-
Finitely many classes with bounded multiplicities carry discs, from the energy bound and
compactness.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.CPT.EnergyStrip

/-!
# Classes with bounded multiplicities

The energy of a disc is bounded by its multiplicities at the marked points, and the energy bounds
the Dirichlet integral of the strip form.  So if finitely many classes of a kind carry discs whose
strip forms have Dirichlet integral below any given number, then finitely many of them have
multiplicities below any given number.

## Main results

* `FloerAnalysis.finite_classes_of_bounded_multiplicity`: the finiteness.
-/

open scoped Manifold ContDiff NNReal ENNReal
open Set HeegaardFloer

namespace FloerAnalysis

variable {D : PointedDiagram}

/-- **Bounded multiplicities give finitely many classes with discs**, when the energy is bounded
by the multiplicities and finitely many classes have discs of bounded Dirichlet integral. -/
theorem finite_classes_of_bounded_multiplicity (A : NearlySymmetricData D)
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {x y : SymmetricProductSpace D.Surface D.d}
    (p : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y → Prop)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun q : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e)
    (henergy : ∃ C : ℝ≥0, ∀ φ, p φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x y φ, ∀ M : ℕ,
      (∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) z φ n → n ≤ (M : ℤ)) →
      energy G (Metric.ball 0 1) (diskExtension u) ≤ C * M)
    (hfin : ∀ B : ℝ≥0, {φ | p φ ∧
      ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x y φ, dirichletIntegral (e ∘ stripForm u) univ ≤ B}.Finite)
    (M : ℕ) : {φ | p φ ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x y φ).Nonempty ∧
      ∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) z φ n → n ≤ (M : ℤ)}.Finite := by
  obtain ⟨C, hC⟩ := henergy
  have hK : IsCompact (univ : Set (SymmetricProductSpace D.Surface D.d)) := by
    rw [← SymmetricProductSpace.mk_surjective.range_eq]
    exact isCompact_range SymmetricProductSpace.mk.continuous
  obtain ⟨C', hC'⟩ := exists_forall_dirichletIntegral_stripForm_le G he hK
  refine (hfin (C' * (C * M))).subset ?_
  rintro φ ⟨hp, ⟨O, u, hu, rfl⟩, hM⟩
  refine ⟨hp, u, hu, ?_⟩
  obtain ⟨-, -, -, hhol⟩ := id hu
  refine (hC' u (diskExtension u) (fun _ _ => rfl) (mapsTo_univ _ _)
    fun z hz => ((hhol.1.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt).trans ?_
  push_cast
  gcongr
  exact hC φ hp u hu M hM

end FloerAnalysis
