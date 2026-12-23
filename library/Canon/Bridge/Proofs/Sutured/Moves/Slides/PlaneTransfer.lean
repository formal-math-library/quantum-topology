/-
Circles and bands of a Riemann surface read in the Euclidean model of surfaces.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NodeCurves
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlaneModel
import Canon.Lemmas.Sutured.Slides.CappingBasic

/-!
# The Euclidean model of the surface of a system

The surgery and parallel lemmas for curves are stated for surfaces modelled on the Euclidean
plane.  A Riemann surface is diffeomorphic to an oriented one, and there its circles are simple
closed curves and the bands of a capping are annular bands whose middles are the circles.

## Main results

* `Sutured.Slides.exists_planeModel`: the model.
* `Sutured.Slides.exists_curve`, `Sutured.Slides.exists_circle_of_curve`: circles and curves.
* `Sutured.Slides.Capping.isAnnularBand_band`, `Sutured.Slides.Capping.range_parallel_zero`.
-/

open Set Topology Function Canon
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides

/-- A Riemann surface is diffeomorphic to an oriented surface modelled on the Euclidean plane. -/
theorem exists_planeModel (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
      (_ : IsManifold (𝓡 2) ∞ F) (_ : T2Space F) (_ : ManifoldOrientation (𝓡 2) F),
      Nonempty (X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) := by
  let c : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set ψ := c.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ ψ.source := c.contDiff.contMDiff.contMDiffOn
  have hψ' : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target := c.symm.contDiff.contMDiff.contMDiffOn
  have h : ∀ x : X, chartAt ℂ x x ∈ ψ.source := fun _ => mem_univ _
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := inferInstance
  have : IsManifold (𝓡 2) ∞ (Manifold.ModelChange ψ X h) :=
    Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' X h
  have : IsManifold (𝓡 2) 1 (Manifold.ModelChange ψ X h) := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, ℂ) 1 X := .of_le (n := ∞) (by simp)
  obtain ⟨o, -⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation X
  have d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Manifold.ModelChange ψ X h :=
    Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' X h
  exact ⟨_, inferInstance, inferInstance, inferInstance, d.toHomeomorph.t2Space,
    (Manifold.ModelChange.orientation (hψ.of_le (by simp)) (hψ'.of_le (by simp)) o).toOther, ⟨d⟩⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]
  {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F)

/-- A diffeomorphism keeps circles smoothly embedded. -/
theorem isSmoothEmbedding_diffeomorph_comp {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [T2Space N] (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ N) {c : Circle → M}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ c) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E') ∞ (e ∘ c) := by
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
    (e.contMDiff.comp hc.contMDiff) (e.injective.comp hc.isEmbedding.injective) fun u => ?_
  rw [mfderiv_comp u (e.mdifferentiable (by simp) _) (hc.contMDiff.mdifferentiableAt (by simp))]
  exact ((e.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
    (hc.isImmersion.injective_mfderiv (by simp) u)

/-- A circle of the surface is a simple closed curve of the model. -/
theorem exists_curve {c : Circle → X} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) :
    ∃ z : SimpleClosedCurve (𝓡 2) F, z.range = d '' range c := by
  obtain ⟨z, hz⟩ := FloerAnalysis.MOV.exists_simpleClosedCurve
    (isSmoothEmbedding_diffeomorph_comp d hc)
  exact ⟨z, hz.trans (range_comp d c)⟩

/-- A simple closed curve of the model is a circle of the surface. -/
theorem exists_circle_of_curve [T2Space X] (z : SimpleClosedCurve (𝓡 2) F) :
    ∃ c : Circle → X, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧ d '' range c = z.range := by
  obtain ⟨g, hg, hr⟩ := FloerAnalysis.MOV.exists_circle z
  refine ⟨d.symm ∘ g, isSmoothEmbedding_diffeomorph_comp d.symm hg, ?_⟩
  rw [← range_comp, ← hr]
  exact congrArg range (funext fun u => d.apply_symm_apply (g u))

namespace Capping

variable {n : ℕ} {γ : Fin n → Circle → X} (C : Capping γ)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A band of a capping is an annular band of the model. -/
theorem isAnnularBand_band (i : Fin n) : IsAnnularBand (𝓡 2) (d ∘ C.band i) where
  contMDiff := d.contMDiff.comp (C.contMDiff_band i)
  periodic x s := congrArg d (C.periodic_band i x s)
  injective_mod p q h := C.injective_mod_band i p q (d.injective h)
  bijective_mfderiv q := by
    rw [mfderiv_comp q (d.mdifferentiable (by simp) _)
      ((C.contMDiff_band i).mdifferentiableAt (by simp))]
    exact ((d.isLocalDiffeomorph _).bijective_mfderiv (by simp)).comp
      ⟨C.injective_mfderiv_band i q, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (show ℝ × ℝ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (C.band i) q).toLinearMap)
        (by simp [Complex.finrank_real_complex])).1 (C.injective_mfderiv_band i q)⟩

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The middle of a band is its circle. -/
theorem range_parallel_zero (i : Fin n) :
    ((C.isAnnularBand_band d i).parallel 0).range = d '' range (γ i) := by
  rw [← C.range_core i, ← range_comp]
  rfl

end Capping

end Sutured.Slides

end
