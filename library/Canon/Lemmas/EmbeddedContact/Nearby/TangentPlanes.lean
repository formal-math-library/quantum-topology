/-
Tangent planes of surfaces near cylinders over closed orbits and near a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphEquation

/-!
# Nearly vertical and nearly tangent planes

A surface in a symplectisation is compared with the cylinders over trajectories of the Reeb field
and with a given holomorphic curve.  If it meets the discs normal to the curve in planes that are
nearly tangent, it is near the curve the graph of a function with a small derivative.

## Main definitions

* `EmbeddedContact.IsNearlyVertical α J v η ζ`: the surface `v` is nearly tangent to a cylinder.
* `EmbeddedContact.IsNearlyTangent α J E u e Y v η z w ζ`: it is nearly tangent to the curve `u`.
-/

open FarFloer.Taubes
open scoped Manifold ContDiff

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)

/-- At `ζ` the surface `v` is immersed, and its tangent vectors are vertical and multiples of the
Reeb vector up to the relative error `η`. -/
def IsNearlyVertical (v : Parametrisation M) (η : ℝ) (ζ : v.Domain) : Prop :=
  ∀ h : ℂ, h ≠ 0 → let w := curveDeriv v ζ h
    metricLength α J (v.map ζ).2 (0, w.2 - contactCovector α (v.map ζ).2 w.2 •
      reebVector α (v.map ζ).2) < η * metricLength α J (v.map ζ).2 w

/-- At `ζ`, over the point `w` of the disc normal to the curve `u` at `z`, the tangent plane of the
surface `v` is the graph of a linear map of size at most `η` in the coordinates given by the curve
and its normal discs. -/
def IsNearlyTangent (E : TangentBundle (𝓡 3) M → M) (u : Parametrisation M)
    (e : u.Domain → ℝ × Space) (Y : u.Domain → ℂ) (v : Parametrisation M) (η : ℝ) (z : u.Domain)
    (w : ℂ) (ζ : v.Domain) : Prop :=
  ∃ (A : ℂ ≃L[ℝ] ℂ) (L : ℂ →L[ℝ] ℂ), ‖L‖ ≤ η ∧
    ∀ h, curveDeriv v ζ h = normalDeriv α J E u e Y z w (A h, L (A h))

end EmbeddedContact
