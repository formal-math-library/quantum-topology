/-
The first Pontryagin class of the collapsed tangent bundle relative to the base point.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollapsedBundleMap
import Canon.Lemmas.ComparisonTheorems.FramingNumber.PontryaginExistence
import Canon.Lemmas.ComparisonTheorems.FramingNumber.PontryaginInvariance
import Canon.Lemmas.RelativeCohomology.ForgetPoint

/-!
# The relative first Pontryagin class of a framed boundary

The tangent bundle of a compact four-manifold with framed boundary descends to a bundle over the
space in which the boundary is collapsed to a point.  Its first Pontryagin class comes from exactly
one class relative to that point, which does not depend on the choice of the bundle.

## Main results

* `ComparisonTheorems.FramingNumber.existsUnique_relativeClass`: existence and uniqueness for one bundle.
* `ComparisonTheorems.FramingNumber.relativeClass_unique`: independence of the bundle.
-/

open AlgebraicTopology Bundle Manifold
open scoped ContDiff

namespace ComparisonTheorems.FramingNumber

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M} {W : BordismB.Bounding (𝓡 3) M o}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **The first Pontryagin class of the collapsed tangent bundle comes from exactly one class
relative to the base point.** -/
theorem existsUnique_relativeClass (X : CollapsedTangentBundle W τ) :
    ∃! e : relativeCohomology ℤ (CollapsedSpace W) ℤ {KTheory.collapsePoint _} 4,
      IsFirstPontryaginClass (EuclideanSpace ℝ (Fin 4)) X.E
        (relativeCohomology.forget ℤ (CollapsedSpace W) ℤ {KTheory.collapsePoint _} 4 e) := by
  have : Nonempty (CollapsedSpace W) := ⟨KTheory.collapsePoint _⟩
  obtain ⟨p, hp, huniq⟩ := existsUnique_isFirstPontryaginClass (F := EuclideanSpace ℝ (Fin 4))
    (E := X.E)
  have h := relativeCohomology.forget_singleton_bijective ℤ ℤ
    (KTheory.collapsePoint (boundingCorners.boundary W.carrier)) 2
  obtain ⟨e, rfl⟩ := h.2 p
  exact ⟨e, hp, fun e' he' => h.1 (huniq _ he')⟩

/-- **The relative class does not depend on the bundle** to which the tangent bundle descends. -/
theorem relativeClass_unique {X Y : CollapsedTangentBundle W τ}
    {e e' : relativeCohomology ℤ (CollapsedSpace W) ℤ {KTheory.collapsePoint _} 4}
    (h : IsFirstPontryaginClass (EuclideanSpace ℝ (Fin 4)) X.E
      (relativeCohomology.forget ℤ (CollapsedSpace W) ℤ {KTheory.collapsePoint _} 4 e))
    (h' : IsFirstPontryaginClass (EuclideanSpace ℝ (Fin 4)) Y.E
      (relativeCohomology.forget ℤ (CollapsedSpace W) ℤ {KTheory.collapsePoint _} 4 e')) :
    e = e' := by
  obtain ⟨φ, hφ, -⟩ := X.exists_iso Y
  let Φ : BundleMap ℝ (EuclideanSpace ℝ (Fin 4)) X.E (EuclideanSpace ℝ (Fin 4)) Y.E :=
    { baseMap := id, fiberEquiv := φ, continuous_toFun := hφ }
  refine (relativeCohomology.forget_singleton_bijective ℤ ℤ _ 2).1 ((h.eq_map Φ rfl h').trans ?_)
  exact LinearMap.congr_fun (singularCohomologyB.map_id ℤ ℤ 4) _

end ComparisonTheorems.FramingNumber
