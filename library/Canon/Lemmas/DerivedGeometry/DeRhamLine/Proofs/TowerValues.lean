import Canon.Bridge.Proofs.InfinityCat.Sifted.UliftSifted
import Canon.Lemmas.DerivedGeometry.DGModule.GeneratorValues
import Canon.Lemmas.DerivedGeometry.DGModule.StrictModels
import Canon.Lemmas.DerivedGeometry.DeRhamLine.TowerMaps

/-!
# The values over the tower of thickenings

For a module `M` at a point `y` the last coefficient maps the values of `M` over the thickening
of order `i + 1` to those over the algebra of `y`.  Over each stage these maps identify the values
with a finite power, and after the exponential map they identify the maps out of the free module
on countably many generators at `y` with the countable power, the `i`-th component being the
`i`-th value divided by `i!`.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.pointValues y M`: the values over the algebra of the point.
* `DerivedGeometry.DeRhamLine.towerTheta y M i`: the last coefficient.
* `DerivedGeometry.DeRhamLine.isWeakEquivalence_pi_towerTheta`: the stages.
* `DerivedGeometry.DeRhamLine.isWeakEquivalence_pi_expHom_towerTheta`: the countable power.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial Limits

namespace SSet.Ulift

/-- Lifting a map into a product keeps lifting against monomorphisms. -/
theorem rlp_pi_lift_map {ι : Type} {X : SSet.{u}} {Y : ι → SSet.{u}} (f : ∀ i, X ⟶ Y i)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (Pi.lift f)) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (Pi.lift fun i => uliftFunctor.{u + 1}.map (f i)) := by
  have : PreservesLimitsOfSize.{0, 0} uliftFunctor.{u + 1, u} :=
    inferInstanceAs (PreservesLimitsOfSize.{0, 0}
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{u + 1, u}))
  rw [← map_lift_piComparison]
  exact MorphismProperty.comp_mem _ _ _ ((rlp_monomorphisms_map_iff.{u + 1} _).2 h)
    fun _ _ _ _ => inferInstance

end SSet.Ulift

namespace DerivedGeometry.DeRhamLine

open DGModule (mapSpace valueSpace valueSet generatorValue levelHom theta)

variable {k : Type u} [Field k] [CharZero k] (y : (finitePoints k).FullSubcategory)
  (M : SemifreeModule ((pointsModel k).obj y.obj).1.obj)

/-- The projection from the resolution of the algebra of the point. -/
abbrev pointProj : ((pointsModel k).obj y.obj).1 ⟶ CommDGAlgCat.ofAlgebra k y.obj.alg :=
  resolutionProj (CommDGAlgCat.ofAlgebra k y.obj.alg)

/-- The projection from the resolution of the algebra of a thickening. -/
abbrev stageProj (n : ℕ) :
    towerAlgebra y n ⟶ CommDGAlgCat.ofAlgebra k (Thickening k y.obj.alg n) :=
  resolutionProj (CommDGAlgCat.ofAlgebra k (Thickening k y.obj.alg n))

/-- The projection from the resolution of the algebra of a thickening is compatible with that of
the point. -/
theorem towerStructureMap_stageProj (n : ℕ) :
    (towerStructureMap y).app (towerStage n) ≫ stageProj y n =
      pointProj y ≫ thickeningInclHom k y.obj.alg n :=
  resolutionMap_proj ((pointsAlgebra k).map (LinePoint.toThickening y.obj n))

/-- The projection from the resolution of a point is onto. -/
theorem surjective_pointsModelProj (B : Type u) [CommRing B] [Algebra k B] :
    Function.Surjective (resolutionProj (CommDGAlgCat.ofAlgebra k B)).hom.toAlgHom :=
  surjective_resolutionProj _ fun _ hm _ hc => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne hc

/-- The values of a module over the algebra of the point. -/
abbrev pointValues : SSet.{u + 1} :=
  SSet.uliftFunctor.{u + 1, u}.obj
    (valueSpace (M.baseChange (pointProj y).hom) ⋙ forget AddCommGrpCat.{u})

/-- The values over the algebra of the point form a Kan complex. -/
theorem kanComplex_pointValues : SSet.KanComplex (pointValues y M) :=
  (SSet.Ulift.kanComplex_iff _).2 DGModule.kanComplex_mapSpace

/-- The unit has zero differential over a thickening. -/
theorem differential_unitAt (n : ℕ) (l : (unitAt y n).basis) :
    (unitAt y n).differential l = 0 :=
  Finsupp.ext fun _ => map_zero ((towerStructureMap y).app (towerStage n)).hom.toAlgHom

/-- The generators have zero differential over the diagram. -/
theorem differential_generatorModule_moduleAt (z : TowerIndex.{u})
    (l : (StrictModels.moduleAt (towerStructureMap y) (generatorModule y) z).basis) :
    (StrictModels.moduleAt (towerStructureMap y) (generatorModule y) z).differential l = 0 :=
  Finsupp.ext fun _ => map_zero ((towerStructureMap y).app z).hom.toAlgHom

/-- The value of a map out of the unit over a thickening. -/
abbrev stageValue (n : ℕ) :
    mapSpace (unitAt y n) (StrictModels.moduleAt (towerStructureMap y) M (towerStage n)) ⟶
      valueSpace (StrictModels.moduleAt (towerStructureMap y) M (towerStage n)) :=
  generatorValue _ (differential_unitAt y n) PUnit.unit rfl

/-- A coefficient of the values over a thickening. -/
abbrev stageTheta (n : ℕ) (i : Fin n) :
    valueSpace (StrictModels.moduleAt (towerStructureMap y) M (towerStage n)) ⟶
      valueSpace (M.baseChange (pointProj y).hom) :=
  theta M (stageProj y n) (towerStructureMap_stageProj y n) (thickeningBasis k y.obj.alg n) i

/-- The last coefficient of the values of maps out of the unit over a thickening. -/
def towerTheta (i : ℕ) :
    (StrictModels.valueDiagram (towerStructureMap y)
        (SemifreeModule.unit ((pointsModel k).obj y.obj).1.obj) M).obj (towerStage (i + 1)) ⟶
      pointValues y M :=
  SSet.uliftFunctor.{u + 1, u}.map
    (Functor.whiskerRight (stageValue y M (i + 1) ≫ stageTheta y M (i + 1) (Fin.last i))
      (forget AddCommGrpCat.{u}))

omit [CharZero k] in
/-- The coefficients of a projection of thickenings. -/
theorem thickeningCoeff_proj {n m : ℕ} (h : n ≤ m) {i : ℕ} (hi : i < n)
    (x : Thickening k y.obj.alg m) :
    Thickening.coeff k y.obj.alg n i (Thickening.proj k y.obj.alg h x) =
      Thickening.coeff k y.obj.alg m i x := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  refine Eq.trans ?_ (Thickening.coeff_mk (hi.trans_le h) p).symm
  refine (congrArg (Thickening.coeff k y.obj.alg n i) ?_).trans (Thickening.coeff_mk hi p)
  exact (AdjoinRoot.lift_mk (by
    rw [Polynomial.eval₂_X_pow]
    exact pow_eq_zero_of_le h Thickening.eps_pow) p).trans (AdjoinRoot.aeval_eq p)

/-- The transition of the tower from a stage to a lower one. -/
abbrev stageTransition {n m : ℕ} (h : n ≤ m) :
    (towerStage m : TowerIndex.{u}) ⟶ towerStage n :=
  WithInitial.incl.map (AsSmall.up.map (homOfLE h).op)

/-- The value of a transition followed by a last coefficient. -/
theorem valueDiagram_map_towerTheta {m : ℕ} (i : Fin m) :
    (StrictModels.valueDiagram (towerStructureMap y)
        (SemifreeModule.unit ((pointsModel k).obj y.obj).1.obj) M).map
          (stageTransition (i.2 : i.1 + 1 ≤ m)) ≫ towerTheta y M i =
      SSet.uliftFunctor.{u + 1, u}.map
        (Functor.whiskerRight (stageValue y M m ≫ stageTheta y M m i)
          (forget AddCommGrpCat.{u})) := by
  have hle : i.1 + 1 ≤ m := i.2
  let χ₀ := ((towerModel y).map (stageTransition hle)).hom
  have h₀ := StrictModels.app_comp_map (towerStructureMap y) (stageTransition hle)
  have e₁ := StrictModels.pushMapSpace_generatorValue M PUnit.unit χ₀ h₀
    (differential_unitAt y m) (differential_unitAt y (i.1 + 1)) rfl
  let χ : CommDGAlgCat.ofAlgebra k (Thickening k y.obj.alg m) ⟶
      CommDGAlgCat.ofAlgebra k (Thickening k y.obj.alg (i.1 + 1)) :=
    (pointsAlgebra k).map (LinePoint.thickeningMap y.obj hle)
  have e₂ := DGModule.valueChange_theta M (stageProj y m) (towerStructureMap_stageProj y m)
    (thickeningBasis k y.obj.alg m) (thickeningBasis k y.obj.alg (i.1 + 1)) χ
    (Fin.castLE hle) (fun j x => thickeningCoeff_proj y hle j.2 x)
    (stageProj y (i.1 + 1)) (towerStructureMap_stageProj y (i.1 + 1)) χ₀ h₀
    ((pointsAlgebra k).map_comp (LinePoint.toThickening y.obj m)
        (LinePoint.thickeningMap y.obj hle) |>.symm.trans
      (congrArg (pointsAlgebra k).map (LinePoint.toThickening_comp y.obj hle)))
    (resolutionMap_proj χ) (Fin.last i.1)
  refine ((SSet.uliftFunctor.{u + 1, u}).map_comp _ _).symm.trans ?_
  refine congrArg (SSet.uliftFunctor.{u + 1, u}).map
    ((Functor.whiskerRight_comp _ _ _).symm.trans ?_)
  refine congrArg (fun F => Functor.whiskerRight F (forget AddCommGrpCat.{u})) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (stageValue y M m ≫ ·) e₂)

/-- The values of maps out of the unit are those of the maps. -/
theorem rlp_stageValue (n : ℕ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (Functor.whiskerRight (stageValue y M n) (forget AddCommGrpCat.{u})) := by
  have hb : ∀ d, Function.Bijective ((stageValue y M n).app d) := fun d =>
    (Function.Bijective.of_comp_iff' (f := fun v (_ : (unitAt y n).basis) => v)
      ⟨fun _ _ e => congrFun e PUnit.unit, fun w => ⟨w PUnit.unit, funext fun _ => rfl⟩⟩ _).1
      (DGModule.bijective_generatorValue (differential_unitAt y n) (fun _ => rfl) d)
  have : ∀ d, IsIso ((Functor.whiskerRight (stageValue y M n)
      (forget AddCommGrpCat.{u})).app d) := fun d => (isIso_iff_bijective _).2 (hb d)
  have := NatIso.isIso_of_isIso_app
    (Functor.whiskerRight (stageValue y M n) (forget AddCommGrpCat.{u}))
  exact fun _ _ _ _ => inferInstance

/-- **Over a stage the last coefficients identify the values with a finite power.** -/
theorem isWeakEquivalence_pi_towerTheta (m : ℕ) :
    HigherCat.IsWeakEquivalence (Pi.lift fun i : Fin m =>
      (StrictModels.valueDiagram (towerStructureMap y)
          (SemifreeModule.unit ((pointsModel k).obj y.obj).1.obj) M).map
            (stageTransition (i.2 : i.1 + 1 ≤ m)) ≫ towerTheta y M i) := by
  refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms ?_
  rw [funext fun i : Fin m => valueDiagram_map_towerTheta y M i]
  refine SSet.Ulift.rlp_pi_lift_map _ ?_
  rw [show (Pi.lift fun i : Fin m => Functor.whiskerRight (stageValue y M m ≫ stageTheta y M m i)
      (forget AddCommGrpCat.{u})) = Functor.whiskerRight (stageValue y M m)
        (forget AddCommGrpCat.{u}) ≫ Pi.lift fun i => valueSet (stageTheta y M m i) from
    Pi.hom_ext _ _ fun i => by
      rw [Pi.lift_π, Category.assoc, Pi.lift_π]
      rfl]
  exact MorphismProperty.comp_mem _ _ _ (rlp_stageValue y M m)
    (DGModule.rlp_pi_theta M (stageProj y m) (towerStructureMap_stageProj y m)
      (thickeningBasis k y.obj.alg m) (surjective_pointsModelProj _)
      (resolutionProj_exists_primitive _))

omit [CharZero k] in
/-- The base change to the front of the diagram is onto on values. -/
theorem surjective_valuePush_of_eq_id {S : CommDGAlgCat.{u} k} (N : SemifreeModule S.obj)
    {f : S ⟶ S} (hf : f = 𝟙 S) (d : SimplexCategoryᵒᵖ) :
    Function.Surjective ((DGModule.valuePush N f).app d) := by
  subst hf
  refine (DGModule.bijective_valueTransform (DGModule.pushLevel N (𝟙 S))
    (fun d {_} hx => DGModule.pushLevel_mem (𝟙 S) d hx) (DGModule.pushLevel_d (𝟙 S))
    (DGModule.pushLevel_natural (𝟙 S)) (fun d => ?_) (fun d x hx => ?_) d).2
  all_goals
    have e : ∀ x, DGModule.pushLevel N (𝟙 S) d x = x := fun x => Finsupp.ext fun i =>
      congrArg (fun h : (tensorForms S).obj d ⟶ (tensorForms S).obj d =>
        h.hom.toAlgHom ((show N.basis →₀ _ from x) i)) (CommDGAlgCat.tensorMap_id)
  · exact (funext e : (DGModule.pushLevel N (𝟙 S) d : _ → _) = id) ▸ Function.bijective_id
  · exact e x ▸ hx

/-- The structure map at the front followed by the projection is the projection. -/
theorem towerStructureMap_star_pointProj :
    (towerStructureMap y).app WithInitial.star ≫ pointProj y = pointProj y :=
  (congrArg (· ≫ pointProj y) (towerStructureMap_star y)).trans (Category.id_comp _)

/-- The value at a generator of a map out of the generators, over the algebra of the point and
divided by a factorial. -/
def expComponent (i : ℕ) :
    mapSpace (StrictModels.moduleAt (towerStructureMap y) (generatorModule y) WithInitial.star)
        (StrictModels.moduleAt (towerStructureMap y) M WithInitial.star) ⟶
      valueSpace (M.baseChange (pointProj y).hom) :=
  generatorValue _ (differential_generatorModule_moduleAt y WithInitial.star) (ULift.up i) rfl ≫
    DGModule.valueChange M (f := (towerStructureMap y).app WithInitial.star) (pointProj y)
        (towerStructureMap_star_pointProj y) ≫
      DGModule.valueScalar (M.baseChange (pointProj y).hom) (invFactorial k y.obj.alg i)
        (CommDGAlgCat.mem_degreeZeroDeg_zero _) rfl

/-- The components together are a trivial fibration. -/
theorem rlp_pi_expComponent :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (Pi.lift fun i : ℕ => Functor.whiskerRight (expComponent y M i)
        (forget AddCommGrpCat.{u})) := by
  let F (i : ℕ) := Functor.whiskerRight (generatorValue
    (StrictModels.moduleAt (towerStructureMap y) M WithInitial.star)
    (differential_generatorModule_moduleAt y WithInitial.star) (ULift.up i) rfl)
    (forget AddCommGrpCat.{u})
  let G (i : ℕ) := valueSet (DGModule.valueChange M
    (f := (towerStructureMap y).app WithInitial.star) (pointProj y)
        (towerStructureMap_star_pointProj y) ≫
      DGModule.valueScalar (M.baseChange (pointProj y).hom) (invFactorial k y.obj.alg i)
        (CommDGAlgCat.mem_degreeZeroDeg_zero _) rfl)
  rw [show (Pi.lift fun i : ℕ => Functor.whiskerRight (expComponent y M i)
      (forget AddCommGrpCat.{u})) = Pi.lift F ≫ Limits.Pi.map G from
    Pi.hom_ext _ _ fun i => by
      rw [Pi.lift_π, Category.assoc, Pi.map_π, ← Category.assoc, Pi.lift_π]
      rfl]
  refine MorphismProperty.comp_mem _ _ _ (SSet.rlp_pi_lift_of_bijective F fun d => ?_)
    fun _ _ j hj => ?_
  · have h := DGModule.bijective_generatorValue
      (Y := StrictModels.moduleAt (towerStructureMap y) M WithInitial.star)
      (differential_generatorModule_moduleAt y WithInitial.star) (fun _ => rfl) d
    exact ((Equiv.arrowCongr Equiv.ulift (Equiv.refl _)).bijective).comp h
  · have : ∀ i, HasLiftingProperty j (G i) := fun i =>
      MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u}).rlp _ _
        (DGModule.rlp_valueChange (surjective_pointsModelProj _)
          (resolutionProj_exists_primitive _) M (towerStructureMap_star_pointProj y))
        (DGModule.rlp_valueSet_of_bijective (bijective_valueScalar_inv_factorial _ i)) j hj
    infer_instance

/-- **The exponential map followed by the last coefficient is the value at a generator divided
by the factorial.** -/
theorem expHom_stageTheta (i : ℕ) {d : SimplexCategoryᵒᵖ}
    (x : DGModule.LevelHom
      (StrictModels.moduleAt (towerStructureMap y) (generatorModule y) WithInitial.star)
      (StrictModels.moduleAt (towerStructureMap y) M WithInitial.star) d) :
    (stageTheta y M (i + 1) (Fin.last i)).app d ((stageValue y M (i + 1)).app d
        (levelHom (expHom y (i + 1)) d ≫ StrictModels.pushLevelHom
          ((towerModel y).map (WithInitial.starInitial.to (towerStage (i + 1)))).hom
          (StrictModels.app_comp_map (towerStructureMap y) _) x)) =
      (expComponent y M i).app d x := by
  let φ₀ := (towerStructureMap y).app WithInitial.star
  let χ₀ := ((towerModel y).map (WithInitial.starInitial.to (towerStage (i + 1)))).hom
  have h₀ : φ₀ ≫ χ₀ = (towerStructureMap y).app (towerStage (i + 1)) :=
    StrictModels.app_comp_map (towerStructureMap y) _
  have hG := differential_generatorModule_moduleAt y (towerStage (i + 1))
  choose τ hτ using fun j : Fin (i + 1) => surjective_valuePush_of_eq_id M
    (towerStructureMap_star y) d ((generatorValue _
      (differential_generatorModule_moduleAt y WithInitial.star) (ULift.up (j : ℕ)) rfl).app d x)
  have hpush : ∀ j : Fin (i + 1),
      (generatorValue _ hG (ULift.up (j : ℕ)) rfl).app d (StrictModels.pushLevelHom χ₀ h₀ x) =
        (DGModule.valuePush M ((towerStructureMap y).app (towerStage (i + 1)))).app d (τ j) :=
    fun j => (congrArg (fun F => F.app d x) (StrictModels.pushMapSpace_generatorValue M
      (ULift.up (j : ℕ)) χ₀ h₀ (differential_generatorModule_moduleAt y WithInitial.star) hG
      rfl)).trans ((congrArg (fun v => (DGModule.valueChange M χ₀ h₀).app d v) (hτ j).symm).trans
        (congrArg (fun F => F.app d (τ j)) (DGModule.valuePush_valueChange M χ₀ h₀)))
  have hexp := DGModule.generatorValue_levelHom_comp hG (differential_unitAt y (i + 1))
    PUnit.unit rfl (expHom y (i + 1)) (fun j : Fin (i + 1) => ULift.up (j : ℕ)) (fun _ => rfl)
    (towerCycle y (i + 1)) (towerCycle_mem y (i + 1)) (d_towerCycle y (i + 1))
    (expHom_gen y (i + 1) PUnit.unit)
    (StrictModels.pushLevelHom χ₀ h₀ x)
  refine (congrArg (fun v => (stageTheta y M (i + 1) (Fin.last i)).app d v)
    (hexp.trans (Finset.sum_congr rfl fun j _ => congrArg _ (hpush j)))).trans ?_
  refine (theta_sum_exp M (stageProj y (i + 1)) (towerStructureMap_stageProj y (i + 1))
    (towerCycle y (i + 1)) (towerCycle_mem y (i + 1)) (d_towerCycle y (i + 1))
    (resolutionProj_towerCycle y (i + 1)) τ (Fin.last i)).trans ?_
  refine congrArg (fun v => (DGModule.valueScalar (M.baseChange (pointProj y).hom)
    (invFactorial k y.obj.alg i) (CommDGAlgCat.mem_degreeZeroDeg_zero _) rfl).app d v) ?_
  exact (congrArg (fun F => F.app d (τ (Fin.last i)))
    (DGModule.valuePush_valueChange M (pointProj y) (towerStructureMap_star_pointProj y))).symm.trans
      (congrArg (fun v => (DGModule.valueChange M (pointProj y)
        (towerStructureMap_star_pointProj y)).app d v) (hτ (Fin.last i)))

/-- **After the exponential maps the last coefficients identify the maps out of the generators at
the point with the countable power.** -/
theorem isWeakEquivalence_pi_expHom_towerTheta
    (c : ∀ n, (StrictModels.valueDiagram (towerStructureMap y) (generatorModule y) M).obj
        (towerStage n) ⟶
      (StrictModels.valueDiagram (towerStructureMap y)
        (SemifreeModule.unit ((pointsModel k).obj y.obj).1.obj) M).obj (towerStage n))
    (hc : ∀ n (d : SimplexCategoryᵒᵖ) (x : ((StrictModels.valueDiagram (towerStructureMap y)
        (generatorModule y) M).obj (towerStage n)).obj d),
      (((c n).app d x).down : DGModule.LevelHom (unitAt y n)
          (StrictModels.moduleAt (towerStructureMap y) M (towerStage n)) d) =
        levelHom (expHom y n) d ≫ (show DGModule.LevelHom (generatorsAt y n)
          (StrictModels.moduleAt (towerStructureMap y) M (towerStage n)) d from x.down)) :
    HigherCat.IsWeakEquivalence (Pi.lift fun i : ℕ =>
      (StrictModels.valueDiagram (towerStructureMap y) (generatorModule y) M).map
          (WithInitial.starInitial.to (towerStage (i + 1))) ≫ c (i + 1) ≫ towerTheta y M i) := by
  refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms ?_
  have e : ∀ i : ℕ, (StrictModels.valueDiagram (towerStructureMap y) (generatorModule y) M).map
      (WithInitial.starInitial.to (towerStage (i + 1))) ≫ c (i + 1) ≫ towerTheta y M i =
    SSet.uliftFunctor.{u + 1, u}.map (Functor.whiskerRight (expComponent y M i)
      (forget AddCommGrpCat.{u})) := fun i => by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine congrArg ULift.up ?_
    refine (congrArg (fun v => (stageTheta y M (i + 1) (Fin.last i)).app d
      ((stageValue y M (i + 1)).app d v)) (hc (i + 1) d _)).trans ?_
    exact expHom_stageTheta y M i x.down
  rw [funext e]
  exact SSet.Ulift.rlp_pi_lift_map _ (rlp_pi_expComponent y M)

end DerivedGeometry.DeRhamLine

end
