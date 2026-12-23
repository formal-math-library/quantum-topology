/-
Closed two-forms on the product of the line with a contact three-manifold that count intersections.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Thick
import Canon.Manifold.FrameVolume

/-!
# Thick forms

The zeros of a solution of the Seiberg-Witten equations with a large perturbation are described by a
closed two-form on the product of the line with a contact manifold. It is near each point a thick
curve. Its energy in a slab is the integral of the contact form over the slices.

## Main definitions

* `EmbeddedContact.boxForm Φ τ`: the two-form `τ` in the coordinates `Φ`.
* `EmbeddedContact.IsCountingForm Z c τ`: the integrals of `τ` over discs are the numbers `c`.
* `EmbeddedContact.IsThickFormAt X Z τ a x`: near `x` the forms `τ n`, moved down, are thick curves.
* `EmbeddedContact.slabEnergy e α τ s`: the energy between the heights `s` and `s + 1`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric MeasureTheory FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The two-form `τ` in the coordinates `Φ`. -/
def boxForm (Φ : ℂ × ℂ → ℝ × M) (τ : ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ) (p : ℂ × ℂ) :
    (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  (τ (Φ p)).compContinuousLinearMap (boxDeriv Φ p)

variable [IsManifold (𝓡 3) ∞ M]

/-- The closed two-form `τ` vanishes off `Z`, and its integral over a disc with boundary off `Z` is
the number `c` of intersections of the disc with `Z`. -/
structure IsCountingForm (Z : Set (ℝ × M)) (c : (ℂ → ℝ × M) → ℤ)
    (τ : ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  contDiffOn (Φ : ℂ × ℂ → ℝ × M) (W : Set (ℂ × ℂ)) : IsOpen W →
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W → ContDiffOn ℝ ∞ (boxForm Φ τ) W
  extDeriv_eq_zero (Φ : ℂ × ℂ → ℝ × M) (W : Set (ℂ × ℂ)) : IsOpen W →
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W → ∀ p ∈ W, extDeriv (boxForm Φ τ) p = 0
  eq_zero (p : ℝ × M) : p ∉ Z → τ p = 0
  eq_integral (D : ℂ → ℝ × M) : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D →
    (∀ z, ‖z‖ = 1 → D z ∉ Z) → c D = ∫ z in ball 0 1,
      τ (D z) ![curveDeriv (planeMap ∅ D) z 1, curveDeriv (planeMap ∅ D) z Complex.I]

/-- Near the point `x` the two-forms `τ n`, moved down by `a n`, are thick curves for the structure
`X` with widths that tend to zero. -/
def IsThickFormAt (X : M → ℝ × Space →L[ℝ] ℝ × Space) (Z : ℕ → Set (ℝ × M))
    (τ : ℕ → ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ) (a : ℕ → ℝ) (x : ℝ × M) : Prop :=
  ∃ (K : ℝ) (ε : ℕ → ℝ) (Φ : ℂ × ℂ → ℝ × M) (J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ),
    IsBox X (ball 0 1) Φ J₀ ∧ Φ 0 = x ∧ (∀ u, J₀ 0 u = Complex.I • u) ∧
    IsNearlyStandard J₀ K (ball 0 1) ∧ (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, IsThickCurve J₀ K (ε n) (ball 0 1) {p | raise (a n) (Φ p) ∈ Z n}
        (boxForm (fun p => raise (a n) (Φ p)) (τ n)) ∧
      ∫ p in ball 0 1, ‖boxForm (fun p => raise (a n) (Φ p)) (τ n) p‖ ≤ K

/-- The energy of the closed two-form `τ` between the heights `s` and `s + 1`: the mean value of the
integrals of `α ∧ τ` over the slices. -/
def slabEnergy [MeasurableSpace M] [BorelSpace M] (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (τ : ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ) (s : ℝ) : ℝ :=
  ∫ t in s..(s + 1), ∫ y, ∑ k, α y (fun _ => e k y) * τ (t, y) ![(0, e (k + 1) y), (0, e (k + 2) y)]
    ∂Manifold.frameVolume e

end EmbeddedContact
