import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.LocalChart

/-!
# Duals and tensor products of bundles on two charts

The dual of a bundle and the tensor product of two bundles, formed on each chart.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  (L L' : C.Bundle R)

theorem isLocalChart₀ : IsLocalChart (C.res₀ R) (C.coord R) L.ι₀ where
  map_smul := L.map_smul₀
  injective := L.injective₀
  exists_pow := L.exists_pow₀
  exists_preimage := ⟨_, C.res₀_tmul_t R⟩
  exists_pow_ring := C.exists_pow_res₀ R

theorem isLocalChart₁ : IsLocalChart (C.res₁ R) (C.coord R)⁻¹ L.ι₁ where
  map_smul := L.map_smul₁
  injective := L.injective₁
  exists_pow := L.exists_pow₁
  exists_preimage := ⟨_, C.res₁_tmul_s R⟩
  exists_pow_ring := C.exists_pow_res₁ R

/-- The dual bundle. -/
noncomputable def dual : C.Bundle R :=
  let h₀ := L.isLocalChart₀.dual (C.res₀_injective R)
  let h₁ := L.isLocalChart₁.dual (C.res₁_injective R)
  { M₀ := Module.Dual (R ⊗[k] C.A₀) L.M₀
    M₁ := Module.Dual (R ⊗[k] C.A₁) L.M₁
    M := Module.Dual (R ⊗[k] C.A) L.M
    ι₀ := L.isLocalChart₀.dualMap
    ι₁ := L.isLocalChart₁.dualMap
    map_smul₀ := h₀.map_smul
    map_smul₁ := h₁.map_smul
    injective₀ := h₀.injective
    injective₁ := h₁.injective
    exists_pow₀ := h₀.exists_pow
    exists_pow₁ := h₁.exists_pow }

/-- The tensor product of two bundles. -/
noncomputable def tensor : C.Bundle R :=
  let h₀ := L.isLocalChart₀.tensor L'.isLocalChart₀
  let h₁ := L.isLocalChart₁.tensor L'.isLocalChart₁
  { M₀ := L.M₀ ⊗[R ⊗[k] C.A₀] L'.M₀
    M₁ := L.M₁ ⊗[R ⊗[k] C.A₁] L'.M₁
    M := L.M ⊗[R ⊗[k] C.A] L'.M
    ι₀ := L.isLocalChart₀.tensorMap L'.isLocalChart₀
    ι₁ := L.isLocalChart₁.tensorMap L'.isLocalChart₁
    map_smul₀ := h₀.map_smul
    map_smul₁ := h₁.map_smul
    injective₀ := h₀.injective
    injective₁ := h₁.injective
    exists_pow₀ := h₀.exists_pow
    exists_pow₁ := h₁.exists_pow }

end ClassicalLanglands.Picard.TwoChartCurve.Bundle
