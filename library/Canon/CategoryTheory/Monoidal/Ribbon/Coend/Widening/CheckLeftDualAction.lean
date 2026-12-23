import Canon.CategoryTheory.Monoidal.Ribbon.Coend

universe v u

namespace HopfAlgebra.FDRep.CoendDualChecks

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]

/-- `∨X` of the print is `FDRep.dual X`: its space is `X*`, and `h ∈ H` acts on it by
`(h.ξ)(x) = ξ(γ(h).x)` for every `ξ ∈ X*` and `x ∈ X`, `γ` the antipode.
Regime: the source takes any `H`-module `X` and a Hopf algebra with invertible antipode; here `X`
is finite-dimensional and the antipode is not asked to be invertible.
See more: lyubashenko-invariants-mcg, §1.1, unnumbered (p. 3).
Catalogue: qt-def-left-and-right-dual-module-structures. -/
theorem dual_carrier_and_action (X : FDRep k H) :
    ((X.dual : FDRep k H) : Type u) = Module.Dual k X ∧
      ∀ (h : H) (ξ : Module.Dual k X) (x : X),
        (show Module.Dual k X from X.dual.ρ h ξ) x = ξ (X.ρ (antipode k h) x) :=
  ⟨rfl, fun _ _ _ => rfl⟩

/-- `X∨` of the print is `FDRep.dualInv X hS`: its space is `X*`, and `h ∈ H` acts on it by
`(h.ξ)(x) = ξ(γ⁻¹(h).x)`: for every `g` with `γ(g) = h`, `(h.ξ)(x) = ξ(g.x)`.
Regime: the source takes any `H`-module `X`; here `X` is finite-dimensional.
See more: lyubashenko-invariants-mcg, §1.1, unnumbered (p. 3).
Catalogue: qt-def-left-and-right-dual-module-structures. -/
theorem dualInv_carrier_and_action (X : FDRep k H)
    (hS : Function.Bijective (antipode k : H →ₗ[k] H)) :
    ((X.dualInv hS : FDRep k H) : Type u) = Module.Dual k X ∧
      ∀ (h g : H), antipode k g = h → ∀ (ξ : Module.Dual k X) (x : X),
        (show Module.Dual k X from (X.dualInv hS).ρ h ξ) x = ξ (X.ρ g x) := by
  refine ⟨rfl, fun h g hg ξ x => ?_⟩
  have hsymm : (antipodeEquiv hS).symm h = g :=
    (antipodeEquiv hS).symm_apply_eq.2 hg.symm
  show ξ (X.ρ ((antipodeEquiv hS).symm h) x) = ξ (X.ρ g x)
  rw [hsymm]

end HopfAlgebra.FDRep.CoendDualChecks
