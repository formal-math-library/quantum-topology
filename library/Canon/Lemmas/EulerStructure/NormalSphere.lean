/-
A field that crosses a sphere outwards is not homologous to one that crosses it inwards.
-/
import Canon.EulerStructure.RelativeVectorField
import Canon.Lemmas.Topology.SphereDegree
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Fields along a sphere

A map to Euclidean space that is an immersion along a sphere reads a homotopy of fields along the
sphere as a homotopy of maps of the sphere without zeros.  So no homotopy leads from the outward
normal to the inward one: the identity of the two-sphere would be homotopic to the antipodal map.

## Main results

* `SmoothEulerStructure.not_homologous_of_sphere`.
-/

open Set
open scoped Manifold ContDiff

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Two fields that go to the outward and to the inward normal of the two-sphere, under the
differential of a map that is an immersion along an image of the sphere, are not homologous. -/
theorem not_homologous_of_sphere {u v : ∀ x : M, TangentSpace I x}
    {f : M → EuclideanSpace ℝ (Fin 3)} (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 f)
    {ι : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M} (hι : Continuous ι) {x : M}
    (hx : ∀ q, ι q ∈ connectedComponent x \ {x})
    (hinj : ∀ q, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f (ι q)))
    (hu : ∀ q, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f (ι q) (u (ι q)) =
      (q : EuclideanSpace ℝ (Fin 3)))
    (hv : ∀ q, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f (ι q) (v (ι q)) =
      -(q : EuclideanSpace ℝ (Fin 3))) : ¬ Homologous I u v := fun h => by
  obtain ⟨F, hF, hne, hends⟩ := h x
  let Φ : unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      EuclideanSpace ℝ (Fin 3) := fun p =>
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f (ι p.2) (F p.1 (ι p.2))
  have hΦ : Continuous Φ :=
    (continuous_snd.comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).continuous).comp
      ((hf.continuous_tangentMap le_rfl).comp
        (hF.comp_continuous (f := fun p : unitInterval × Metric.sphere _ _ => ((p.1 : ℝ), ι p.2))
          (by fun_prop) fun p => ⟨p.1.2, hx p.2⟩))
  have hdet := SphereDegree.det_eq_one_of_homotopy
    (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) Φ hΦ
    (fun p h0 => (hne p.1 p.1.2 _ (hx p.2)).1 (hinj p.2 (h0.trans (map_zero _).symm)))
    (fun q => (congrArg _ (hends _ (hx q)).1).trans (hu q))
    (fun q => (congrArg _ (hends _ (hx q)).2).trans (hv q))
  have h1 : ((LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 3)).toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = (-1 : ℝ) • LinearMap.id :=
    LinearMap.ext fun x => by simp
  rw [h1, LinearMap.det_smul, LinearMap.det_id] at hdet
  norm_num at hdet

end SmoothEulerStructure
