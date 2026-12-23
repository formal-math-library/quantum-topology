/-
The surfaces of a holomorphic current.
-/
import Canon.Lemmas.EmbeddedContact.Index.Fibre
import Canon.Lemmas.EmbeddedContact.IndexLimits.Basic
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Structure

/-!
# The surfaces of a current

## Main definition

* `EmbeddedContact.IsResolution α X p m 𝒞 v`: the surfaces `v` are the components of the current `𝒞`
  and have few common points.
-/

universe u

open scoped Manifold ContDiff
open FarFloer.Taubes

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (X : M → ℝ × Space →L[ℝ] ℝ × Space)

/-- The holomorphic curves `v k` are the components of the current `𝒞`, which goes from the orbit
set `p` to the orbit set `m`. Only finitely many points lie on two sheets of them. -/
structure IsResolution (p m : Set M →₀ ℕ) (𝒞 : Set (ℝ × M) →₀ ℕ)
    (v : ↥𝒞.support → Parametrisation M) : Prop where
  isTamedCurve (k : ↥𝒞.support) : (v k).IsTamedCurve α X
  image_eq (k : ↥𝒞.support) : (v k).image = (k : Set (ℝ × M))
  hasFamilyEnds : HasFamilyEnds α v (fun k => 𝒞 (k : Set (ℝ × M))) p m
  finite_multiple : {q | ¬(fibre v q).Subsingleton}.Finite

variable {α X} {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} {v : ↥𝒞.support → Parametrisation M}

theorem IsResolution.isTamedCurrent (h : IsResolution α X p m 𝒞 v) : IsTamedCurrent α X p m 𝒞 := by
  obtain ⟨P, N, h1, h2, h3⟩ := h.hasFamilyEnds
  exact ⟨v, P, N, fun k => ⟨h.isTamedCurve k, h.image_eq k, h1 k⟩, h2, h3⟩

end EmbeddedContact
