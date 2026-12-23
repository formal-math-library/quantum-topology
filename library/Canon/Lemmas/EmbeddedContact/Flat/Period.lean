/-
The coordinates near a closed orbit over one period.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Basic
import Canon.Lemmas.EmbeddedContact.Flat.TubeFunctions

/-!
# Contact tubes over one period

Coordinates near a closed Reeb orbit are periodic in the first variable, so every point has
coordinates in one period, and the tubes of smaller radius are closed.

## Main results

* `EmbeddedContact.Flat.IsContactTube.exists_mem_Ioc`: coordinates in one period.
* `EmbeddedContact.Flat.IsContactTube.isClosed_image`: the tubes are closed.
-/

open Set
open scoped Manifold

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}

/-- Every point has coordinates in one period. -/
theorem IsContactTube.exists_mem_Ioc (h : IsContactTube α T ρ Ψ H) (hT : 0 < T) {p : ℝ × ℂ}
    (hp : ‖p.2‖ < ρ) : ∃ t ∈ Ioc 0 T, Ψ (t, p.2) = Ψ p := by
  refine ⟨toIocMod hT 0 p.1, by simpa using toIocMod_mem_Ioc hT 0 p.1,
    ((h.eq_iff p (toIocMod hT 0 p.1, p.2) hp hp).2 ⟨rfl, -toIocDiv hT 0 p.1, ?_⟩).symm⟩
  have := toIocMod_add_toIocDiv_zsmul hT 0 p.1
  rw [zsmul_eq_mul] at this
  push_cast
  linarith

/-- The tubes of smaller radius are closed. -/
theorem IsContactTube.isClosed_image [T2Space M] (h : IsContactTube α T ρ Ψ H) (hT : 0 < T) {r : ℝ}
    (hr : r < ρ) : IsClosed (Ψ '' {p | ‖p.2‖ ≤ r}) :=
  isClosed_image_of_eq_iff hT hr h.contMDiffOn.continuousOn h.eq_iff

end EmbeddedContact.Flat
