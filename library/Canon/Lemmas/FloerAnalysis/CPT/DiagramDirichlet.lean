/-
Bounded energy gives a bounded Dirichlet integral for the discs of a pointed diagram.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.CPT.EnergyStrip

/-!
# The Dirichlet integral of the discs of a diagram

A bound on the energies of discs in the symmetric product, for any Riemannian metric, bounds the
Dirichlet integrals of their strip forms read in a normed space.

## Main results

* `FloerAnalysis.exists_forall_dirichletIntegral_le_mul`: one constant for all discs.
* `FloerAnalysis.exists_forall_dirichletIntegral_le_of_finite`: finitely many classes.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff NNReal ENNReal

namespace FloerAnalysis

variable {D : PointedDiagram}
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun q : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}

/-- **Energy and Dirichlet integral in a diagram.**  One constant `K` serves all the holomorphic
discs of a diagram: if the energy of the disc is at most `C`, the Dirichlet integral of its strip
form is at most `K C`. -/
theorem exists_forall_dirichletIntegral_le_mul
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) :
    ∃ K : ℝ≥0, ∀ (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
      (Ta Tb : Set (SymmetricProductSpace D.Surface D.d))
      (x y : SymmetricProductSpace D.Surface D.d) (φ : WhitneyClass Ta Tb x y),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J Ta Tb x y φ, ∀ C : ℝ≥0,
        (∀ v : ℂ → SymmetricProductSpace D.Surface D.d,
          (∀ z : Metric.closedBall (0 : ℂ) 1, v z = u z) → energy G (Metric.ball 0 1) v ≤ C) →
        dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal (K * C) := by
  have hK : IsCompact (univ : Set (SymmetricProductSpace D.Surface D.d)) := by
    rw [← SymmetricProductSpace.mk_surjective.range_eq]
    exact isCompact_range SymmetricProductSpace.mk.continuous
  obtain ⟨K, hK'⟩ := exists_forall_dirichletIntegral_stripForm_le G he hK
  refine ⟨K, fun J Ta Tb x y φ u hu C hC => ?_⟩
  obtain ⟨-, -, -, hhol⟩ := hu
  refine (hK' u (diskExtension u) (fun _ _ => rfl) (mapsTo_univ _ _)
    fun z hz => ((hhol.1.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt).trans ?_
  rw [← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
  gcongr
  exact hC _ fun z => StripDisc.diskExtension_apply z.2

/-- **Finitely many classes.**  If the energies of the discs of each class of a finite set are
bounded, the Dirichlet integrals of their strip forms have one bound. -/
theorem exists_forall_dirichletIntegral_le_of_finite
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e)
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    {Ta Tb : Set (SymmetricProductSpace D.Surface D.d)}
    {x y : SymmetricProductSpace D.Surface D.d} {Φ : Set (WhitneyClass Ta Tb x y)} (hΦ : Φ.Finite)
    (hE : ∀ φ ∈ Φ, ∃ C : ℝ≥0, ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J Ta Tb x y φ,
      ∀ v : ℂ → SymmetricProductSpace D.Surface D.d,
        (∀ z : Metric.closedBall (0 : ℂ) 1, v z = u z) → energy G (Metric.ball 0 1) v ≤ C) :
    ∃ B : ℝ, ∀ φ ∈ Φ, ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J Ta Tb x y φ,
      dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal B := by
  obtain ⟨K, hK⟩ := exists_forall_dirichletIntegral_le_mul G he
  choose C hC using hE
  have := hΦ.to_subtype
  obtain ⟨B, hB⟩ := (Set.finite_range fun φ : Φ => ((K * C φ.1 φ.2 : ℝ≥0) : ℝ)).bddAbove
  refine ⟨B, fun φ hφ u hu => (hK J Ta Tb x y φ u hu (C φ hφ) (hC φ hφ u hu)).trans ?_⟩
  exact ENNReal.ofReal_le_ofReal (by simpa using hB ⟨⟨φ, hφ⟩, rfl⟩)

end FloerAnalysis
