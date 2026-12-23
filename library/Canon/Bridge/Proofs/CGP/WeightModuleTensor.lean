/-
The correspondence of the weight modules respects the tensor structures, braidings and twists.
-/
import Canon.Bridge.Proofs.CGP.WeightModule
import Canon.QuantumGroup.UnrolledBraiding
import Canon.QuantumGroup.UnrolledTwist
import Canon.Other.Proofs.QuantumGroup.Unrolled.Ribbon

/-!
# The correspondence of weight modules as a ribbon functor

The quotient map of algebras respects the coproduct, the counit and the antipode, and the two
R-matrices and twist operators are given by the same formulas.  So the functor
`CGP.Bridge.toOtherModule r` is monoidal with identities as structure maps, braided, and carries
the twist to the twist.

## Main results

* `CGP.Bridge.toOtherModuleMonoidal`, `CGP.Bridge.toOtherModuleBraided`: the structures.
* `CGP.Bridge.map_twist`: the twist goes to the twist.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open QuantumGroup UnrolledSl2
open scoped TensorProduct

namespace CGP.Bridge

variable {r : ℕ} [r.AtLeastTwo]

/-- The restricted action on a tensor product is the action through the coproduct. -/
theorem restrictedAction_tensor (X Y : WeightModuleB r) :
    restrictedAction (X ⊗ Y) =
      Canon.FinDimModule.tensorAction (toOtherObj X).obj (toOtherObj Y).obj := by
  ext1 <;>
    simp only [restrictedAction, Canon.UnrolledQuantumGroup.lift_E,
      Canon.UnrolledQuantumGroup.lift_F, Canon.UnrolledQuantumGroup.lift_H,
      Canon.UnrolledQuantumGroup.lift_K, Canon.UnrolledQuantumGroup.lift_Kinv] <;>
    refine TensorProduct.ext' fun x y => ?_
  all_goals
    change (Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map X.obj.ρ Y.obj.ρ))
      (comulAlgHom _) (x ⊗ₜ y) = (Module.endTensorEndAlgHom.comp
        (Algebra.TensorProduct.map (restrictedAction X) (restrictedAction Y)))
          (Coalgebra.comul (R := ℂ) _) (x ⊗ₜ y)
    simp [restrictedAction, Module.endTensorEndAlgHom_apply]

/-- The restricted action on the trivial module is the action through the counit. -/
theorem restrictedAction_unit :
    restrictedAction (𝟙_ (WeightModuleB r)) = (Algebra.ofId ℂ (Module.End ℂ ℂ)).comp
      (Bialgebra.counitAlgHom ℂ (Canon.UnrolledQuantumGroup.Carrier r)) := by
  refine AlgHom.ext fun a => ?_
  obtain ⟨b, rfl⟩ := restrictedMap_surjective a
  have h : (Bialgebra.counitAlgHom ℂ (Canon.UnrolledQuantumGroup.Carrier r)).comp
      (restrictedMap r) = (counitAlgHom : UnrolledSl2 ℂ (rootQ r) →ₐ[ℂ] ℂ) := by
    apply UnrolledSl2.hom_ext <;> simp
  rw [restrictedAction_restrictedMap]
  exact congrArg (algebraMap ℂ (Module.End ℂ ℂ)) (DFunLike.congr_fun h b).symm

/-- The tensorator of the functor: the identity of the space. -/
def tensorComparison (X Y : WeightModuleB r) :
    toOtherObj X ⊗ toOtherObj Y ≅ toOtherObj (X ⊗ Y) :=
  ObjectProperty.isoMk _ <| Canon.FinDimModule.isoMk (Iso.refl _) fun h =>
    LinearMap.ext fun t => (LinearMap.congr_fun
      (DFunLike.congr_fun (restrictedAction_tensor X Y) h) t).symm

/-- The unit comparison of the functor: the identity of the space. -/
def unitComparison : 𝟙_ (Canon.UnrolledWeightModule r) ≅ toOtherObj (𝟙_ (WeightModuleB r)) :=
  ObjectProperty.isoMk _ <| Canon.FinDimModule.isoMk (Iso.refl _) fun h =>
    LinearMap.ext fun t => (LinearMap.congr_fun
      (DFunLike.congr_fun restrictedAction_unit h) t).symm

/-- Morphisms of modules over the quotient algebra are equal when their linear maps are. -/
theorem otherHom_ext {X Y : Canon.UnrolledWeightModule r} {f g : X ⟶ Y}
    (h : f.hom.hom.hom.hom = g.hom.hom.hom.hom) : f = g :=
  ObjectProperty.hom_ext _ (Canon.FinDimModule.hom_ext (FGModuleCat.hom_ext h))

variable (r) in
/-- The functor is monoidal, with identities as structure maps. -/
def toOtherCoreMonoidal : (toOtherModule r).CoreMonoidal where
  εIso := unitComparison
  μIso := tensorComparison
  μIso_hom_natural_left {_ _} _ _ := otherHom_ext (TensorProduct.ext' fun _ _ => rfl)
  μIso_hom_natural_right {_ _} _ _ := otherHom_ext (TensorProduct.ext' fun _ _ => rfl)
  associativity _ _ _ := otherHom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  left_unitality _ := otherHom_ext (TensorProduct.ext' fun _ _ => rfl)
  right_unitality _ := otherHom_ext (TensorProduct.ext' fun _ _ => rfl)

instance toOtherModuleMonoidal : (toOtherModule r).Monoidal :=
  (toOtherCoreMonoidal r).toMonoidal

omit [r.AtLeastTwo] in
/-- The product of the factorial brackets in the two indexings. -/
theorem prod_qBracket_eq_qBraceFactorial (n : ℕ) :
    ∏ j ∈ Finset.range n, Canon.qBracket r (j + 1 : ℕ) = CGP.qBraceFactorial r n := by
  rw [CGP.qBraceFactorial]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (Nat.le_add_left 1 n), ih]
    rfl

omit [r.AtLeastTwo] in
/-- The two coefficient sequences of the R-matrix agree. -/
theorem rMatrixCoeff_eq (n : ℕ) :
    Canon.UnrolledQuantumGroup.rMatrixCoeff r n =
      CGP.qBrace r 1 ^ (2 * n) / CGP.qBraceFactorial r n * CGP.qPow r (n * (n - 1) / 2) := by
  rw [Canon.UnrolledQuantumGroup.rMatrixCoeff, prod_qBracket_eq_qBraceFactorial]
  rfl

/-- The two R-matrices agree. -/
theorem rMatrixAction_eq (X Y : WeightModuleB r) :
    Canon.UnrolledQuantumGroup.rMatrixAction (toOtherObj X).obj (toOtherObj Y).obj =
      WeightModuleB.rMatrix X Y := by
  have hP : Canon.FinDimModule.pairAction (toOtherObj X).obj (toOtherObj Y).obj
      (Canon.UnrolledQuantumGroup.rMatrixSum r) = ∑ n ∈ Finset.range r,
        (CGP.qBrace r 1 ^ (2 * n) / CGP.qBraceFactorial r n * CGP.qPow r (n * (n - 1) / 2)) •
          TensorProduct.map (X.obj.ρ UnrolledSl2.E ^ n) (Y.obj.ρ UnrolledSl2.F ^ n) := by
    rw [Canon.UnrolledQuantumGroup.rMatrixSum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, rMatrixCoeff_eq]
    refine congrArg _ (TensorProduct.ext' fun x y => ?_)
    change (Module.endTensorEndAlgHom.comp
        (Algebra.TensorProduct.map (restrictedAction X) (restrictedAction Y))) _ (x ⊗ₜ y) = _
    simp [restrictedAction, Module.endTensorEndAlgHom_apply, map_pow]
    rfl
  have hQ : Canon.UnrolledQuantumGroup.qPowHH (toOtherObj X).obj (toOtherObj Y).obj =
      ∑ μ : (X.obj.ρ UnrolledSl2.H).Eigenvalues, ∑ ν : (Y.obj.ρ UnrolledSl2.H).Eigenvalues,
        CGP.qPow r (μ * ν / 2) •
          TensorProduct.map (Module.End.eigenProj (X.obj.ρ UnrolledSl2.H) μ)
            (Module.End.eigenProj (Y.obj.ρ UnrolledSl2.H) ν) := by
    refine Module.End.ext_tmul_of_iSup_eigenspace X.iSup_eigenspace Y.iSup_eigenspace
      fun μ ν v w hv hw => ?_
    refine (Canon.UnrolledQuantumGroup.qPowHH_tmul (μ := μ) (ν := ν) ?_ ?_).trans
      (Module.End.spectralFun₂_apply_tmul _ _ (fun a b => CGP.qPow r (a * b / 2)) hv hw).symm
    · refine Canon.UnrolledQuantumGroup.mem_weightSpace.2 ?_
      change restrictedAction X _ v = _
      rw [← restrictedMap_H, restrictedAction_restrictedMap]
      exact hv
    · refine Canon.UnrolledQuantumGroup.mem_weightSpace.2 ?_
      change restrictedAction Y _ w = _
      rw [← restrictedMap_H, restrictedAction_restrictedMap]
      exact hw
  exact congrArg₂ (· * ·) hQ hP

instance toOtherModuleBraided : (toOtherModule r).Braided where
  braided X Y := otherHom_ext (TensorProduct.ext' fun x y =>
    (congrArg (TensorProduct.comm ℂ X.obj.V Y.obj.V)
      (LinearMap.congr_fun (rMatrixAction_eq X Y) (x ⊗ₜ y))).symm)

/-- The restricted action of an antipode image. -/
theorem antipode_restrictedMap (a : UnrolledSl2 ℂ (rootQ r)) :
    HopfAlgebra.antipode ℂ (restrictedMap r a) = restrictedMap r (HopfAlgebra.antipode ℂ a) := by
  have h : (Canon.UnrolledQuantumGroup.antipodeHom r).comp (restrictedMap r) =
      (AlgHom.op (restrictedMap r)).comp antipodeAlgHom := by
    apply UnrolledSl2.hom_ext <;>
      simp [Canon.UnrolledQuantumGroup.antipodeHom, AlgHom.op]
  exact congrArg MulOpposite.unop (DFunLike.congr_fun h a)

/-- The two twist operators agree. -/
theorem twistOperator_eq (X : WeightModuleB r) :
    Canon.UnrolledQuantumGroup.twistOperator (toOtherObj X).obj =
      WeightModuleB.ribbonOperator X := by
  have hN : Canon.UnrolledQuantumGroup.qPowNegHalfSq (toOtherObj X).obj =
      Module.End.spectralFun (X.obj.ρ UnrolledSl2.H) (fun μ => CGP.qPow r (-μ ^ 2 / 2)) := by
    refine Module.End.ext_of_iSup_eigenspace X.iSup_eigenspace fun μ v hv => ?_
    refine Eq.trans ?_ (Module.End.spectralFun_apply_of_apply_eq_smul _ _ hv).symm
    refine (Canon.UnrolledQuantumGroup.qPowNegHalfSq_apply (μ := μ) ?_).trans ?_
    · refine Canon.UnrolledQuantumGroup.mem_weightSpace.2 ?_
      change restrictedAction X _ v = _
      rw [← restrictedMap_H, restrictedAction_restrictedMap]
      exact hv
    · rw [← neg_div]
      rfl
  have h : ∀ a, restrictedAction X (restrictedMap r a) = X.obj.ρ a :=
    restrictedAction_restrictedMap X
  unfold Canon.UnrolledQuantumGroup.twistOperator WeightModuleB.ribbonOperator
  change restrictedAction X _ * _ = _
  rw [← restrictedMap_K, ← map_pow (restrictedMap r), h, map_pow]
  refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
  rw [rMatrixCoeff_eq, hN]
  refine congrArg _ ?_
  change restrictedAction X _ * _ * restrictedAction X _ = _
  rw [← restrictedMap_F, ← restrictedMap_E, ← map_pow (restrictedMap r),
    ← map_pow (restrictedMap r), antipode_restrictedMap, h, h, map_pow (X.obj.ρ) UnrolledSl2.E n]

/-- The functor carries the twist to the twist. -/
theorem map_twist (X : WeightModuleB r) :
    (toOtherModule r).map ((WeightModuleB.twist r).hom.app X) =
      (Canon.RibbonCategory.twist ((toOtherModule r).obj X)).hom := by
  refine otherHom_ext (LinearMap.ext fun x => ?_)
  change (WeightModuleB.ribbonOperatorEquiv X).symm x =
    (LinearEquiv.ofBijective (Canon.UnrolledQuantumGroup.twistOperator (toOtherObj X).obj) _).symm x
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  change _ = WeightModuleB.ribbonOperator X _
  rw [← twistOperator_eq]
  exact (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective
    (Canon.UnrolledQuantumGroup.twistOperator (toOtherObj X).obj) _) x).symm

end CGP.Bridge
