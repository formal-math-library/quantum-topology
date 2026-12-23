import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Iso
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Operations

/-!
# The double dual of a bundle

The dual of bundles is contravariant in isomorphisms and a bundle is its own double dual.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]

/-- The transpose of an isomorphism. -/
noncomputable def Iso.dual {L L' : C.Bundle R} (e : Iso L L') : Iso L'.dual L.dual where
  equiv₀ := e.equiv₀.dualMap
  equiv₁ := e.equiv₁.dualMap
  equiv := e.equiv.dualMap
  equiv_ι₀ := fun (f : Module.Dual (R ⊗[k] C.A₀) L'.M₀) ↦ L.isLocalChart₀.hom_ext fun p ↦ by
    change L'.isLocalChart₀.dualMap f (e.equiv (L.ι₀ p)) =
      L.isLocalChart₀.dualMap (e.equiv₀.dualMap f) (L.ι₀ p)
    rw [e.equiv_ι₀, L'.isLocalChart₀.dualMap_apply, L.isLocalChart₀.dualMap_apply]
    rfl
  equiv_ι₁ := fun (f : Module.Dual (R ⊗[k] C.A₁) L'.M₁) ↦ L.isLocalChart₁.hom_ext fun p ↦ by
    change L'.isLocalChart₁.dualMap f (e.equiv (L.ι₁ p)) =
      L.isLocalChart₁.dualMap (e.equiv₁.dualMap f) (L.ι₁ p)
    rw [e.equiv_ι₁, L'.isLocalChart₁.dualMap_apply, L.isLocalChart₁.dualMap_apply]
    rfl

/-- A bundle is its double dual. -/
noncomputable def dualDualIso (L : C.Bundle R) : Iso L L.dual.dual where
  equiv₀ := Module.evalEquiv (R ⊗[k] C.A₀) L.M₀
  equiv₁ := Module.evalEquiv (R ⊗[k] C.A₁) L.M₁
  equiv := Module.evalEquiv (R ⊗[k] C.A) L.M
  equiv_ι₀ p := L.dual.isLocalChart₀.hom_ext fun (f : Module.Dual (R ⊗[k] C.A₀) L.M₀) ↦
    (L.isLocalChart₀.dualMap_apply f p).trans
      (L.dual.isLocalChart₀.dualMap_apply (Module.evalEquiv (R ⊗[k] C.A₀) L.M₀ p) f).symm
  equiv_ι₁ p := L.dual.isLocalChart₁.hom_ext fun (f : Module.Dual (R ⊗[k] C.A₁) L.M₁) ↦
    (L.isLocalChart₁.dualMap_apply f p).trans
      (L.dual.isLocalChart₁.dualMap_apply (Module.evalEquiv (R ⊗[k] C.A₁) L.M₁ p) f).symm

end ClassicalLanglands.Picard.TwoChartCurve.Bundle
