/-
The normal discs of a holomorphic curve in charts, with uniform bounds.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.BoundedMaps
import Canon.Lemmas.EmbeddedContact.Nearby.GraphEquation
import Canon.Lemmas.FloerApplications.Taubes.Surface.Coordinates

/-!
# Normal discs in charts

A punctured holomorphic curve in a symplectisation is not compact, but near a puncture it converges
to a cylinder over a closed orbit.  So finitely many coordinates of the surface and charts of the
manifold suffice to describe the curve and its normal discs with uniform bounds.

## Main definitions

* `EmbeddedContact.normalDerivInChart`: the derivative along the curve and its normal discs, read in
  a chart.
* `EmbeddedContact.IsNormalBox`: uniform bounds over a part of the surface.
* `EmbeddedContact.framedLoop c θ u B`: a periodic linear equation in a turning frame.
-/

universe u

open Complex FarFloer.Taubes Metric Set
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
  (E : TangentBundle (𝓡 3) M → M) (v : Parametrisation M) (e : v.Domain → ℝ × Space)
  (Y : v.Domain → ℂ)

/-- The point of `M` in the disc normal to the curve at `z` with the coordinate `w`, and the
derivative `normalDeriv` there, both in the chart at `x₀`. -/
def normalDerivInChart (x₀ : M) (z : v.Domain) (w : ℂ) :
    Space × (ℂ × ℂ →L[ℝ] ℝ × Space) :=
  let x := ((constantMove α J E v e w).map z).2
  (extChartAt (𝓡 3) x₀ x, (lineChange x x₀ x).comp (normalDeriv α J E v e Y z w))

/-- Over the part of the punctured surface with the coordinates `κ ζ`, for `ζ` in `Ω`, the normal
discs of radius `r` lie in a compact part of the chart at `x₀`. There the derivatives along the
curve and its discs are invertible, and with their inverses and all their derivatives they are
bounded. -/
structure IsNormalBox (r : ℝ) (x₀ : M) (κ : ℂ → v.Domain) (Ω : Set ℂ) : Prop where
  exists_isCoordinate : ∃ b, IsCoordinate v Y κ b Ω ∧ IsBoundedMap Ω {0}ᶜ b
  contMDiffAt {ζ w : ℂ} : ζ ∈ Ω → ‖w‖ < r → ContMDiffAt (𝓡 3).tangent (𝓡 3) ∞ E
    ⟨(v.map (κ ζ)).2, (frameSection α J v e (fun _ => w) () (κ ζ)).2⟩
  mem_source {ζ w : ℂ} : ζ ∈ Ω → ‖w‖ < r →
    ((constantMove α J E v e w).map (κ ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source
  isBoundedMap : IsBoundedMap (Ω ×ˢ ball 0 r)
    ((extChartAt (𝓡 3) x₀).target ×ˢ {L | L.IsInvertible}) fun x : ℂ × ℂ =>
      normalDerivInChart α J E v e Y x₀ (κ x.1) x.2

/-- The linear equation `w' = i B w`, `c` times as fast and from the time `θ` on, is the equation
`h' = i S h` for `w = u h` and these maps `S`. -/
def framedLoop (c θ : ℝ) (u : ℝ → ℂ) (B : ℝ → ℂ →L[ℝ] ℂ) (t : ℝ) : ℂ →L[ℝ] ℂ :=
  c • conj (u t) • (B (c * t + θ)).comp (u t • ContinuousLinearMap.id ℝ ℂ) +
    (I * conj (u t) * deriv u t) • ContinuousLinearMap.id ℝ ℂ

end EmbeddedContact
