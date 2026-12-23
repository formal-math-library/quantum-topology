/-
Riemann surfaces with changed coordinates.
-/
import Canon.Lemmas.BareCurves.Basic
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Changes of coordinates

Homeomorphisms of the plane, one for each chart of a Riemann surface, change its complex structure
if the charts followed by them are holomorphically compatible.

## Main definitions

* `BareCurves.CoordinateChange X`: such families of homeomorphisms.
* `BareCurves.CoordinateChange.Surface`: the surface with the new charts.
* `BareCurves.CoordinateChange.IsReal`: changes that respect an antiholomorphic involution.
-/

open Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace BareCurves

variable (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Homeomorphisms of the plane that turn the charts of `X` at its points into the charts of another
complex structure. -/
structure CoordinateChange where
  /-- The homeomorphism at a point. -/
  map : X → ℂ ≃ₜ ℂ
  differentiableOn : ∀ x y, DifferentiableOn ℂ
    (fun w => map y (chartAt ℂ y ((chartAt ℂ x).symm ((map x).symm w))))
    (map x '' ((chartAt ℂ x).symm ≫ₕ chartAt ℂ y).source)

namespace CoordinateChange

variable {X} (c : CoordinateChange X)

/-- The space `X` with the changed charts. -/
def Surface (_ : CoordinateChange X) : Type _ := X

instance : TopologicalSpace c.Surface := inferInstanceAs (TopologicalSpace X)

instance [CompactSpace X] : CompactSpace c.Surface := inferInstanceAs (CompactSpace X)

/-- The identity from `X` to the changed surface. -/
def toSurface : X ≃ₜ c.Surface := Homeomorph.refl X

/-- The changed chart at a point. -/
def chart (x : X) : OpenPartialHomeomorph c.Surface ℂ :=
  (chartAt ℂ x).transHomeomorph (c.map x)

theorem chart_apply (x y : X) : c.chart x (c.toSurface y) = c.map x (chartAt ℂ x y) := rfl

theorem chart_symm_apply (x : X) (w : ℂ) :
    (c.chart x).symm w = c.toSurface ((chartAt ℂ x).symm ((c.map x).symm w)) := rfl

theorem chart_source (x : X) : (c.chart x).source = (chartAt ℂ x).source := rfl

theorem chart_target (x : X) :
    (c.chart x).target = (c.map x).symm ⁻¹' (chartAt ℂ x).target := rfl

instance : ChartedSpace ℂ c.Surface where
  atlas := range c.chart
  chartAt := c.chart
  mem_chart_source x := mem_chart_source ℂ (show X from x)
  chart_mem_atlas x := mem_range_self x

theorem chartAt_eq (x : c.Surface) : chartAt ℂ x = c.chart x := rfl

instance [T2Space X] : RiemannSurface c.Surface where
  toIsManifold := by
    refine isManifold_of_contDiffOn 𝓘(ℂ) ω _ ?_
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    have h : ((c.chart x).symm ≫ₕ c.chart y).source =
        c.map x '' ((chartAt ℂ x).symm ≫ₕ chartAt ℂ y).source := by
      rw [Homeomorph.image_eq_preimage_symm]
      rfl
    have h1 : ContDiffOn ℂ ω (c.chart y ∘ (c.chart x).symm)
        ((c.chart x).symm ≫ₕ c.chart y).source := by
      rw [h]
      exact (c.differentiableOn x y).contDiffOn (h ▸ OpenPartialHomeomorph.open_source _)
    simpa using h1
  toT2Space := inferInstanceAs (T2Space X)

/-- The involution is a real structure also for the changed coordinates. -/
def IsReal (τ : X → X) : Prop := IsRealStructure (c.toSurface ∘ τ ∘ c.toSurface.symm)

end CoordinateChange

end BareCurves

end
