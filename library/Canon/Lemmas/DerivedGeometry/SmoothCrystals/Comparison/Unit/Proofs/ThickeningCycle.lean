import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Unit.Proofs.Cycle

/-!
# The unit cycle at the thickenings

Transport of `1 ⊗ y` from the universal point to a point along its algebra map is `1 ⊗ y`: the
Taylor expansion of that map is trivial.  So the unit cycle at a thickening is `1 ⊗ y`.

## Main results

* `DerivedGeometry.SmoothCrystals.PointModels.crystalMap_fromUniversal_tmulCycle`;
* `DerivedGeometry.SmoothCrystals.PointModels.underCycle_thickening`;
* `DerivedGeometry.SmoothCrystals.PointModels.totalMap_underUnitHom_thickening`.
-/

noncomputable section

universe u

open CategoryTheory Opposite TensorProduct

namespace DerivedGeometry.SmoothCrystals.PointModels

open ClassicalPoint (UnderUniversal underPoints)

attribute [local instance] functionsModule

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]
  (Q : PointModels k R) {n : ℤ}
  {L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}
  (y : L.X (-n)) (hy : (L.d (-n) (-n + 1)).hom y = 0)

omit [CharZero k] in
/-- From the universal point to a point transport along the algebra map carries `1 ⊗ y` to
`1 ⊗ y`. -/
theorem crystalMap_fromUniversal_tmulCycle (w : ClassicalPoint k R) :
    DGModuleOver.Hom.apply ((Q.crystalAt L).map (ClassicalPoint.fromUniversal w))
        (Q.tmulCycle (ClassicalPoint.universal k R) y hy).1.val =
      (Q.tmulCycle w y hy).1.val := by
  refine (Q.crystalMap_tmulCycle (ClassicalPoint.fromUniversal w) y hy).trans (congrArg _ ?_)
  let one : operators k R R := ⟨1, (mem_operators k R R).2 ⟨0, fun _ _ => rfl⟩⟩
  have ht : (1 : w.alg) ⊗ₜ[R] one =
      taylor ((ClassicalPoint.fromUniversal w).toAlgHom.comp
        (IsScalarTower.toAlgHom k R (ClassicalPoint.universal k R).alg))
          (ClassicalPoint.fromUniversal w).finiteOrder :=
    eq_taylor _ _ fun r => (Algebra.algebraMap_eq_smul_one r).symm
  have hone : toDifferentialOperator k R one = 1 := rfl
  rw [transport_tmul, map_one, one_smul]
  change LinearMap.lTensor w.alg (actionMap (L.X (-n)) (mulOperator_smul _) y) (taylor _ _) = _
  refine (congrArg (LinearMap.lTensor w.alg (actionMap (L.X (-n)) (mulOperator_smul _) y))
    ht.symm).trans ?_
  rw [LinearMap.lTensor_tmul, actionMap_apply, hone, one_smul]

omit [CharZero k] in
/-- **The unit cycle at a thickening is `1 ⊗ y`.** -/
theorem underCycle_thickening (z : ClassicalPoint k R) (m : ℕ) :
    (Q.underCycle y hy (AsSmall.up.obj ((z.towerArrows ⋙ StructuredArrow.proj _ _).obj
        (AsSmall.up.obj (op m))))).1.val =
      (Q.tmulCycle (z.thickening (m - 1)) y hy).1.val :=
  Q.crystalMap_fromUniversal_tmulCycle y hy (z.thickening (m - 1))

omit [CharZero k] in
/-- The map from the shifted unit lies over `1 ⊗ y` at a thickening. -/
theorem totalMap_underUnitHom_thickening (z : ClassicalPoint k R) (m : ℕ) :
    (DGModule.Resolution.totalMap ((Q.underCrystal L).obj (AsSmall.up.obj
      ((z.towerArrows ⋙ StructuredArrow.proj _ _).obj
        (AsSmall.up.obj (op m))))).module).toLinearMap
      ((Q.underUnitHom y hy (AsSmall.up.obj ((z.towerArrows ⋙ StructuredArrow.proj _ _).obj
        (AsSmall.up.obj (op m))))).toLinearMap ((StrictModels.moduleAt Q.underStructureMap
          (Q.shiftedUnitModule (ClassicalPoint.universal k R) n)
          (AsSmall.up.obj ((z.towerArrows ⋙ StructuredArrow.proj _ _).obj
            (AsSmall.up.obj (op m))))).gen PUnit.unit).val) =
      (Q.tmulCycle (z.thickening (m - 1)) y hy).1.val :=
  (Q.totalMap_underUnitHom y hy _ PUnit.unit).trans (Q.underCycle_thickening y hy z m)

end DerivedGeometry.SmoothCrystals.PointModels

end
