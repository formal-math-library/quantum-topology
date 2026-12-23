/-
Coordinates near the cylinder over a closed orbit in which the planes across it are complex lines.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Basic
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Basic

/-!
# Fibred charts

Near the cylinder over a closed Reeb orbit there are coordinates `(s, t, z)` on the product of the
line with a contact manifold in which the planes of `z` are complex lines. The cylinder is `z = 0`,
and `s` tends to plus infinity in one of the two directions of the line.

## Main definitions

* `EmbeddedContact.Ends.IsFibredChart α X σ C K Φ`: the map `Φ` gives such coordinates.
-/

open Function Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The differential of a map to the product of the line with the manifold, by its components. -/
def chartDeriv (Φ : ℝ × ℝ × ℂ → ℝ × M) (p : ℝ × ℝ × ℂ) : ℝ × ℝ × ℂ →L[ℝ] ℝ × Space :=
  (fderiv ℝ (fun p => (Φ p).1) p).prod
    (show ℝ × ℝ × ℂ →L[ℝ] Space from mfderiv 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 3) (fun p => (Φ p).2) p)

variable [IsManifold (𝓡 3) ∞ M]

/-- The map `Φ` gives coordinates near the cylinder over the closed orbit `C`, and the structure `X`
is `K` in them. The height tends to plus infinity for `σ = 1` and to minus infinity for `σ = -1`. -/
structure IsFibredChart (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (X : M → ℝ × Space →L[ℝ] ℝ × Space) (σ : ℤˣ) (C : Set M)
    (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (Φ : ℝ × ℝ × ℂ → ℝ × M) : Prop extends
    IsFibredTube K where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ
  map_add_one (p : ℝ × ℝ × ℂ) : Φ (p + (0, 1, 0)) = Φ p
  exists_isReebOrbit : ∃ (γ : ℝ → M) (T : ℝ), Manifold3.IsReebOrbit α γ T ∧ range γ = C ∧
    (∀ s t : ℝ, Φ (s, t, 0) = ((σ : ℤ) * T * s, γ ((σ : ℤ) * T * t))) ∧
    ∀ (a : ℝ) (p : ℝ × ℝ × ℂ), Φ (p + (a, 0, 0)) = raise ((σ : ℤ) * T * a) (Φ p)
  exists_eq_add (p p' : ℝ × ℝ × ℂ) : ‖p.2.2‖ < 1 → ‖p'.2.2‖ < 1 → Φ p = Φ p' →
    ∃ k : ℤ, p' = p + (0, (k : ℝ), 0)
  injective_chartDeriv (p : ℝ × ℝ × ℂ) : ‖p.2.2‖ < 1 → Injective (chartDeriv Φ p)
  chartDeriv_comp (p : ℝ × ℝ × ℂ) : ‖p.2.2‖ < 1 →
    (chartDeriv Φ p).comp (K p.2) = (X (Φ p).2).comp (chartDeriv Φ p)

end EmbeddedContact.Ends
