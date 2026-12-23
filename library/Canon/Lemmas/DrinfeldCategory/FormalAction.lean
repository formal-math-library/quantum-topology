import Canon.DrinfeldCategory.Basic

/-!
# Topologically free modules given by series of endomorphisms

A Lie algebra homomorphism `ρ` from `g` to the power series of endomorphisms of a free `k`-module
`V` makes `V[[ℏ]]` a topologically free module of `g` whose action is `ρ`.
-/

universe u

attribute [local instance] LieRing.ofAssociativeRing

namespace TopologicallyFreeLieModule

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The module `V[[ℏ]]` on which every `x` in `g` acts by the power series `ρ x` of endomorphisms
of `V`, for a Lie algebra homomorphism `ρ`. -/
noncomputable def ofFormalAction (V : Type u) [AddCommGroup V] [Module k V] [Module.Free k V]
    (ρ : g →ₗ⁅k⁆ PowerSeries (Module.End k V)) : TopologicallyFreeLieModule k g where
  V := V
  toEnd := (FormalHom.Series.endEquiv (k := k) (V := V)).toAddEquiv.toAddMonoidHom.comp
    ρ.toLinearMap.toAddMonoidHom
  toEnd_smul c x := by
    change FormalHom.Series.endEquiv (ρ (c • x)) = _
    rw [map_smul, FormalHom.Series.endEquiv_smul]
    rfl
  toEnd_lie x y := by
    change FormalHom.Series.endEquiv (ρ ⁅x, y⁆) = FormalHom.Series.endEquiv (ρ x) *
      FormalHom.Series.endEquiv (ρ y) -
        FormalHom.Series.endEquiv (ρ y) * FormalHom.Series.endEquiv (ρ x)
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]

/-- The module with a given action of `g` has that action. -/
@[simp]
theorem ρ_ofFormalAction (V : Type u) [AddCommGroup V] [Module k V] [Module.Free k V]
    (ρ : g →ₗ⁅k⁆ PowerSeries (Module.End k V)) : (ofFormalAction V ρ).ρ = ρ := by
  ext1 x
  exact RingEquiv.symm_apply_apply _ _

theorem ρ_ofFormalAction_apply (V : Type u) [AddCommGroup V] [Module k V] [Module.Free k V]
    (ρ : g →ₗ⁅k⁆ PowerSeries (Module.End k V)) (x : g) : (ofFormalAction V ρ).ρ x = ρ x :=
  LieHom.congr_fun (ρ_ofFormalAction V ρ) x

end TopologicallyFreeLieModule
