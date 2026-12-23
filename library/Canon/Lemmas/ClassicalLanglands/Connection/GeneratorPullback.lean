import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackSection
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine

/-!
# Pullback of a generator

The pullback of a generator of a quasi-coherent module over an open generates on the preimage,
and so on every open inside the preimage.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsGenerator.pullbackSection`,
  `AlgebraicGeometry.Scheme.Modules.IsGenerator.pullbackSection_of_le`.
-/

universe u

open CategoryTheory TopologicalSpace

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

open ClassicalLanglands.CurveBridge

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

/-- The pullback of a generator on an open generates on the preimage. -/
theorem IsGenerator.pullbackSection (g : X ⟶ Y) {L : Y.Modules} (hL : L.IsQuasicoherent)
    {U : Y.Opens} {e : Γ(L, U)} (he : IsGenerator L e) :
    IsGenerator ((pullback g).obj L)
      (Modules.pullbackSectionHom g L (le_refl (g ⁻¹ᵁ U)) e) := fun V hV => by
  have h := ((isGenerator_iff_isFrame.1 he).pullback g) V hV
  convert h.comp (Equiv.funUnique (Fin 1) Γ(X, V)).symm.bijective using 1
  funext r
  simp [frameMap]

/-- The pullback of a generator on an open generates on every open inside the preimage. -/
theorem IsGenerator.pullbackSection_of_le (g : X ⟶ Y) {L : Y.Modules} (hL : L.IsQuasicoherent)
    {U : Y.Opens} {e : Γ(L, U)} (he : IsGenerator L e) {V : X.Opens} (hV : V ≤ g ⁻¹ᵁ U) :
    IsGenerator ((pullback g).obj L) (Modules.pullbackSectionHom g L hV e) := by
  simpa only [res_pullbackSection] using (he.pullbackSection g hL).res hV

end AlgebraicGeometry.Scheme.Modules
