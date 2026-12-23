import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra

namespace Bialgebra.ModuleAlgebra

/-- The encoding of the action of an `H`-module algebra (the field `act` of
`Bialgebra.ModuleAlgebra`, in `Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra`)
against the printed one. EGNO (Example 7.8.3(6)) give an `H`-module algebra as an algebra `A` in
`Rep(H)`, i.e. an `H`-module structure on `A`, over a field `k`, with `A` and `H`
finite-dimensional (Remark 7.8.2). The module encodes that action as an `R`-algebra map
`H →ₐ[R] Module.End R A` over a commutative semiring `R`, with no finiteness imposed. The two
agree: `R`-algebra maps `H →ₐ[R] Module.End R A` correspond bijectively to `H`-module structures
on `A` for which `R`, `H`, `A` form a scalar tower (`IsScalarTower R H A`), by
`Module.compHom` one way and `Algebra.lsmul` the other, with `h • a = f h a`.
Catalogue: qt-def-h-module-algebra. -/
theorem exists_equiv_module_isScalarTower (R H A : Type*) [CommSemiring R] [Semiring H]
    [Algebra R H] [Semiring A] [Algebra R A] :
    ∃ e : (H →ₐ[R] Module.End R A) ≃ {m : Module H A // @IsScalarTower R H A _ m.toSMul _},
      ∀ (f : H →ₐ[R] Module.End R A) (h : H) (a : A), (letI := (e f).1; h • a) = f h a := by
  refine ⟨
    { toFun := fun f => ⟨Module.compHom A f.toRingHom, ?_⟩
      invFun := fun m => letI := m.1; haveI := m.2; Algebra.lsmul R R A (A := H)
      left_inv := fun f => ?_
      right_inv := fun m => ?_ }, fun f h a => rfl⟩
  · let _ := Module.compHom A f.toRingHom
    exact ⟨fun r h a => by
      change f (r • h) a = r • f h a
      rw [map_smul, LinearMap.smul_apply]⟩
  · exact AlgHom.ext fun h => LinearMap.ext fun a => rfl
  · exact Subtype.ext (Module.ext' _ _ fun h a => rfl)

end Bialgebra.ModuleAlgebra
