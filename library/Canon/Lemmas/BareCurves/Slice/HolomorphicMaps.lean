/-
Lemmas only: isomorphisms of complex structures as holomorphic maps to the double.
-/
import Canon.Lemmas.BareCurves.Slice.DoubleStructure

/-!
# Isomorphisms of surfaces as maps to the double

The isomorphisms of complex structures of surfaces with boundary are holomorphic maps to the double,
with the boundary on the seam.  Near the seam the double has a fixed complex structure.

## Main results

* `BareCurves.Double.isMapSolution_upper`: isomorphisms are holomorphic maps.
* `BareCurves.Double.existsUnique_real`: the seam is totally real.
-/

open Manifold Set SkeinCount
open StatementNotions.OpenModuli (toComplex)
open scoped ContDiff

noncomputable section

namespace BareCurves.Double

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]
  {j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- Isomorphisms of complex structures of surfaces are holomorphic maps to the double. -/
theorem isMapSolution_upper {R : Type} [TopologicalSpace R] [ChartedSpace (EuclideanHalfSpace 2) R]
    {i : R → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (g : R ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (hg : ∀ p b, mfderiv (𝓡∂ 2) (𝓡∂ 2) g p (i p b) =
      j (g p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) g p b)) :
    IsMapSolution (seam S) (fun _ => upperStructure j) i fun p => upper (g p) := by
  refine ⟨fun p => (isHalf_upper.contMDiff (g p)).comp p (g.contMDiff p), fun p hp =>
    mem_image_of_mem _ ((Set.ext_iff.1 (g.isLocalDiffeomorph.preimage_boundary (by simp)) p).2 hp),
    fun p v => ?_⟩
  have h1 (v : EuclideanSpace ℝ (Fin 2)) : curveDeriv (E := ℂ) (fun p => upper (g p)) p v =
      toComplex (mfderiv (𝓡∂ 2) (𝓡∂ 2) g p v) :=
    congrArg (· v) ((hasMFDerivAt_upper (g p)).comp p
      (g.mdifferentiable (by simp) p).hasMFDerivAt).mfderiv
  rw [h1, h1, hg]
  exact (congrArg (fun v => toComplex (j (g p) v)) (toComplex.symm_apply_apply _).symm).trans
    (upperStructure_upper j (g p) (toComplex (mfderiv (𝓡∂ 2) (𝓡∂ 2) g p v))).symm

/-- Each tangent vector of the double is the sum of a real one and of one that the complex structure
makes real, where that of the surface is the given one. -/
theorem existsUnique_real {s : S} (h : j s = turn) (e : ℂ) :
    ∃! t : ℂ × ℂ, t.1 ∈ {e : ℂ | e.im = 0} ∧ t.2 ∈ {e : ℂ | e.im = 0} ∧
      t.1 + structureAt (upperStructure j) (upper s) t.2 = e := by
  have h1 (e : ℂ) : structureAt (upperStructure j) (upper s) e = Complex.I * e :=
    upperStructure_eq_smul (fun t ht => isClosedEmbedding_upper.injective ht ▸ h) e
  refine ⟨((e.re : ℂ), (e.im : ℂ)), ⟨Complex.ofReal_im _, Complex.ofReal_im _, ?_⟩, ?_⟩
  · exact (congrArg _ (h1 _)).trans ((congrArg _ (mul_comm _ _)).trans (Complex.re_add_im e))
  · rintro t ⟨h2, h3, h4⟩
    have h5 : t.1 + Complex.I * t.2 = e := (congrArg _ (h1 t.2)).symm.trans h4
    have h6 : t.1.re = e.re := by simpa [show t.2.im = 0 from h3] using congrArg Complex.re h5
    have h7 : t.2.re = e.im := by simpa [show t.1.im = 0 from h2] using congrArg Complex.im h5
    exact Prod.ext (Complex.ext h6 h2) (Complex.ext h7 h3)

end BareCurves.Double
