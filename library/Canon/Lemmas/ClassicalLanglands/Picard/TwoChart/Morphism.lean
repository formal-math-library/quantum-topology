import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Bundle

/-!
# Morphisms of bundles on two charts

A morphism is a linear map on each chart and on the overlap, commuting with restriction; it
induces a map of the two-term Čech complexes.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]

/-- A morphism of bundles on two charts. -/
structure Hom (L L' : C.Bundle R) where
  /-- The map on the first chart. -/
  map₀ : L.M₀ →ₗ[R ⊗[k] C.A₀] L'.M₀
  /-- The map on the second chart. -/
  map₁ : L.M₁ →ₗ[R ⊗[k] C.A₁] L'.M₁
  /-- The map on the overlap. -/
  map : L.M →ₗ[R ⊗[k] C.A] L'.M
  map_ι₀ : ∀ p, map (L.ι₀ p) = L'.ι₀ (map₀ p)
  map_ι₁ : ∀ p, map (L.ι₁ p) = L'.ι₁ (map₁ p)

namespace Hom

variable {L L' L'' : C.Bundle R} (f : Hom L L')

/-- The composite of two morphisms. -/
def comp (g : Hom L' L'') : Hom L L'' where
  map₀ := g.map₀.comp f.map₀
  map₁ := g.map₁.comp f.map₁
  map := g.map.comp f.map
  map_ι₀ p := by rw [LinearMap.comp_apply, f.map_ι₀, g.map_ι₀, LinearMap.comp_apply]
  map_ι₁ p := by rw [LinearMap.comp_apply, f.map_ι₁, g.map_ι₁, LinearMap.comp_apply]

/-- A morphism commutes with the differentials of the Čech complexes. -/
theorem cech_comp :
    (f.map.restrictScalars R).comp L.cech =
      L'.cech.comp ((f.map₀.restrictScalars R).prodMap (f.map₁.restrictScalars R)) := by
  refine LinearMap.ext fun p ↦ ?_
  simp [Bundle.cech, f.map_ι₀, f.map_ι₁]

/-- A morphism injective on the overlap is injective on the first chart. -/
theorem injective_map₀ (h : Function.Injective f.map) : Function.Injective f.map₀ :=
  fun p q hpq ↦ L.injective₀ (h (by rw [f.map_ι₀, f.map_ι₀, hpq]))

/-- A morphism injective on the overlap is injective on the second chart. -/
theorem injective_map₁ (h : Function.Injective f.map) : Function.Injective f.map₁ :=
  fun p q hpq ↦ L.injective₁ (h (by rw [f.map_ι₁, f.map_ι₁, hpq]))

end Hom

end ClassicalLanglands.Picard.TwoChartCurve.Bundle
