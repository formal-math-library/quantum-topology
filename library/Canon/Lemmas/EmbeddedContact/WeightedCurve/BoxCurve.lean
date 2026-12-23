/-
Holomorphic curves in dimension four as measures on tangent vectors.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Basic

/-!
# Holomorphic curves as currents

A holomorphic curve in an open set of `ℂ × ℂ` is a measure on its tangent vectors `v`: the plane of
`v` and `J v` has the area `‖v‖ ^ 2`, up to a factor. By Stokes' theorem the integrals of exact
two-forms vanish, and the intersections with discs are counted by integrals over smooth densities.

## Main definitions

* `EmbeddedContact.fourDet`: the determinant of four vectors.
* `EmbeddedContact.IsHolomorphicCycle J U ν y v`: the vectors `v t` at the points `y t` are a
  holomorphic curve in `U`.
* `EmbeddedContact.HasDiscIntegral J U S ν y v D n`: the disc `D` meets it `n` times.
* `EmbeddedContact.IsBoxCurve J K U S ν y v c`: such a curve with bounds for its area.
-/

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace EmbeddedContact

/-- The determinant of four vectors of `ℂ × ℂ`. -/
def fourDet (a b v w : ℂ × ℂ) : ℝ :=
  Matrix.det !![a.1.re, b.1.re, v.1.re, w.1.re; a.1.im, b.1.im, v.1.im, w.1.im;
    a.2.re, b.2.re, v.2.re, w.2.re; a.2.im, b.2.im, v.2.im, w.2.im]

variable {Ω : Type*} [MeasurableSpace Ω] (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (K : ℝ)
  (U S : Set (ℂ × ℂ)) (ν : Measure Ω) (y v : Ω → ℂ × ℂ)

/-- The planes of the vectors `v t` and `J (v t)` at the points `y t` form a closed current in the
open set `U`: the integrals of exact two-forms with compact support in `U` vanish. -/
structure IsHolomorphicCycle : Prop where
  aemeasurable_point : AEMeasurable y ν
  aemeasurable_vector : AEMeasurable v ν
  ae_mem : ∀ᵐ t ∂ν, y t ∈ U
  integrable : Integrable (fun t => ‖v t‖ ^ 2) ν
  integral_eq_zero (f g : ℂ × ℂ → ℝ) : ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → HasCompactSupport f →
    HasCompactSupport g → tsupport f ⊆ U → tsupport g ⊆ U →
      ∫ t, (fderiv ℝ f (y t) (v t) * fderiv ℝ g (y t) (J (y t) (v t)) -
        fderiv ℝ f (y t) (J (y t) (v t)) * fderiv ℝ g (y t) (v t)) ∂ν = 0

/-- The integral over the disc `D` of the current, spread out with any density `ρ`, is `n`, if the
boundary of the disc is far from the set `S`. -/
def HasDiscIntegral (D : ℂ → ℂ × ℂ) (n : ℤ) : Prop :=
  ∀ (ρ : ℂ × ℂ → ℝ) (ε : ℝ), ContDiff ℝ ∞ ρ → (∀ x, 0 ≤ ρ x) → tsupport ρ ⊆ ball 0 ε →
    ∫ x, ρ x = 1 → (∀ z, ‖z‖ ≤ 1 → ball (D z) ε ⊆ U) →
    (∀ z, ‖z‖ = 1 → ∀ x ∈ U ∩ S, ε ≤ dist (D z) x) →
      ∫ z in ball 0 1, ∫ t, ρ (D z - y t) * fourDet (fderiv ℝ D z 1) (fderiv ℝ D z I) (v t)
        (J (y t) (v t)) ∂ν = n

/-- The holomorphic curve lies in `S` and fills it, its area is at most `K` and not too small near
its points, and it meets the disc `D` in `c D` points. -/
structure IsBoxCurve (c : (ℂ → ℂ × ℂ) → ℤ) : Prop extends IsHolomorphicCycle J U ν y v where
  ae_mem_support : ∀ᵐ t ∂ν, y t ∈ S
  integral_le : ∫ t, ‖v t‖ ^ 2 ∂ν ≤ K
  exists_le (p : ℂ × ℂ) (r : ℝ) : p ∈ U → p ∈ S → 0 < r → ∃ p' ∈ ball p r, ∀ᶠ s in 𝓝[>] (0 : ℝ),
    s ^ 2 ≤ K * ∫ t in y ⁻¹' ball p' s, ‖v t‖ ^ 2 ∂ν
  hasDiscIntegral (D : ℂ → ℂ × ℂ) : ContDiff ℝ ∞ D → MapsTo D (closedBall 0 1) U →
    (∀ z, ‖z‖ = 1 → D z ∉ S) → HasDiscIntegral J U S ν y v D (c D)

end EmbeddedContact
