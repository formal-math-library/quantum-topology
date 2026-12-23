import Canon.Lemmas.DerivedGeometry.DGModule.Shift
import Canon.Lemmas.DerivedGeometry.DGModule.StrictModuleMaps
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Generators
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Tower.Diagram

/-!
# The coordinate cycles over a point and its thickenings, and the exponential maps

Along a point and its thickenings the coordinate cycles of the crystal, pushed from the point,
are compatible.  Lifts to the models of the monomials in the differences give maps from the base
changes of the shifted unit to those of the free module on exponents; followed by the cycles they
send the generator to a class over `1 ⊗ y`.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.PointModels.crystalAt Q L`: the crystal of one complex;
* `DerivedGeometry.SmoothCrystals.PointModels.towerCycles`: the pushed coordinate cycles;
* `DerivedGeometry.SmoothCrystals.PointModels.monomialCycle`: lifts of the monomials;
* `DerivedGeometry.SmoothCrystals.PointModels.expHom`: the maps, with
  `DerivedGeometry.SmoothCrystals.PointModels.totalMap_cyclesHom_expValue`.
-/

noncomputable section

universe u

open CategoryTheory Opposite

namespace DerivedGeometry

attribute [local instance] DerivedGeometry.SmoothCrystals.fintypeBoundedExponent

/-- The natural map given by cycles has the maps given by them as components. -/
theorem StrictModels.cyclesTransformation_app {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    {J : Type (u + 1)} [SmallCategory J] {P : J ⥤ DGModulePair k}
    (φ : (Functor.const J).obj R ⟶ (P ⋙ DGModulePair.toAlgebra k) ⋙ inducedFunctor _)
    {ι : Type u} {deg : ι → ℤ}
    (v : ∀ j : J, ι → {z : (P.obj j).module.Homog // (P.obj j).module.d z.val = 0})
    (hv : ∀ j i, (v j i).1.degree = deg i)
    (hnat : ∀ {j j' : J} (g : j ⟶ j') (i : ι),
      DGModuleOver.Hom.apply (P.map g) (v j i).1.val = (v j' i).1.val) (j : J) :
    (cyclesTransformation φ v hv hnat).app j = SemifreeTuples.oneHom
      (R := (P.obj j).alg) (M := moduleAt φ (SemifreeModule.free R.obj deg) j)
      (N := DGModule.Resolution.total (P.obj j).module)
      (DGModulePair.cyclesHom (P.obj j) (φ.app j).hom (v j) (hv j)) :=
  InducedCategory.hom_ext (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl)

namespace SmoothCrystals.PointModels

open ClassicalPoint (TowerIndex)

attribute [local instance] functionsModule

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (Q : PointModels k R)

/-- The index of the member `m` of the tower. -/
abbrev towerStage (m : ℕ) : TowerIndex.{u} :=
  WithInitial.incl.obj (AsSmall.up.obj (op m))

/-- The shifted unit over the model of a point. -/
abbrev shiftedUnitModule (z : ClassicalPoint k R) (n : ℤ) :
    SemifreeModule (Q.alg.obj z).1.obj :=
  (SemifreeModule.unit (Q.alg.obj z).1.obj).shift n

/-- The free module on exponents over the model of a point, in one degree. -/
abbrev exponentModule (z : ClassicalPoint k R) (σ : Type u) (n : ℤ) :
    SemifreeModule (Q.alg.obj z).1.obj :=
  SemifreeModule.free (Q.alg.obj z).1.obj fun _ : σ →₀ ℕ => n

section Lifts

variable {Q}

/-- An element of the algebra of a point lifts to a cycle of degree zero of its model. -/
theorem exists_modelCycle (hQ : Q.IsResolved) (w : ClassicalPoint k R) (b : w.alg) :
    ∃ a ∈ (Q.alg.obj w).1.obj.deg 0,
      (Q.alg.obj w).1.obj.d a = 0 ∧ (Q.aug w).toAlgHom a = b := by
  obtain ⟨a, ha, hab⟩ := hQ.surjective w 0 b (CommDGAlgCat.mem_degreeZeroDeg_zero b)
  have hd : (Q.aug w).toAlgHom ((Q.alg.obj w).1.obj.d a) = 0 :=
    ((Q.aug w).map_d a).trans rfl
  obtain ⟨c, hc, hc₀, hdc⟩ := hQ.acyclic_kernel w 0 ((Q.alg.obj w).1.obj.d a)
    ((Q.alg.obj w).1.obj.d_mem ha) hd ((Q.alg.obj w).1.obj.d_d a)
  exact ⟨a - c, sub_mem ha hc, (map_sub _ a c).trans (sub_eq_zero.2 hdc.symm),
    (map_sub _ a c).trans ((congrArg (_ - ·) hc₀).trans ((sub_zero _).trans hab))⟩

variable {σ : Type u} [Algebra (MvPolynomial σ k) R]

variable (σ) in
/-- A cycle of degree zero of the model of a thickening over a monomial in the differences. -/
def monomialCycle (hQ : Q.IsResolved) (z : ClassicalPoint k R) (N : ℕ) (d : σ →₀ ℕ) :
    (Q.alg.obj (z.thickening N)).1.obj.carrier :=
  (exists_modelCycle hQ (z.thickening N) (z.thickeningMonomial σ N d)).choose

/-- It has degree zero. -/
theorem monomialCycle_mem (hQ : Q.IsResolved) (z : ClassicalPoint k R) (N : ℕ) (d : σ →₀ ℕ) :
    monomialCycle σ hQ z N d ∈ (Q.alg.obj (z.thickening N)).1.obj.deg 0 :=
  (exists_modelCycle hQ _ _).choose_spec.1

/-- It is a cycle. -/
theorem d_monomialCycle (hQ : Q.IsResolved) (z : ClassicalPoint k R) (N : ℕ) (d : σ →₀ ℕ) :
    (Q.alg.obj (z.thickening N)).1.obj.d (monomialCycle σ hQ z N d) = 0 :=
  (exists_modelCycle hQ _ _).choose_spec.2.1

/-- It lies over the monomial. -/
theorem aug_monomialCycle (hQ : Q.IsResolved) (z : ClassicalPoint k R) (N : ℕ) (d : σ →₀ ℕ) :
    (Q.aug (z.thickening N)).toAlgHom (monomialCycle σ hQ z N d) =
      z.thickeningMonomial σ N d :=
  (exists_modelCycle hQ _ _).choose_spec.2.2

variable [Finite σ] (hQ : Q.IsResolved) (z : ClassicalPoint k R) (n : ℤ)

variable (σ) in
/-- The exponential series in the generators over the member `m` of the tower. -/
def expValue (m : ℕ) :
    (StrictModels.moduleAt (Q.towerStructureMap z) (Q.exponentModule z σ n)
      (towerStage m)).toDGModule.carrier :=
  ∑ d : BoundedExponent σ (m - 1), Finsupp.single d.1 (monomialCycle σ hQ z (m - 1) d.1)

/-- It has degree `n`. -/
theorem expValue_mem (m : ℕ) :
    expValue σ hQ z n m ∈ (StrictModels.moduleAt (Q.towerStructureMap z) (Q.exponentModule z σ n)
      (towerStage m)).toDGModule.deg n :=
  sum_mem fun d _ => (StrictModels.moduleAt (Q.towerStructureMap z) (Q.exponentModule z σ n)
    (towerStage m)).single_mem (monomialCycle_mem hQ z (m - 1) d.1) (zero_add n)

/-- It is a cycle. -/
theorem d_expValue (m : ℕ) :
    (StrictModels.moduleAt (Q.towerStructureMap z) (Q.exponentModule z σ n)
      (towerStage m)).toDGModule.d (expValue σ hQ z n m) = 0 := by
  refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun d _ => ?_)
  refine (SemifreeModule.extendD_single _ _ _).trans ?_
  rw [show (StrictModels.moduleAt (Q.towerStructureMap z) (Q.exponentModule z σ n)
      (towerStage m)).differential d.1 = 0 from Finsupp.ext fun _ =>
        map_zero ((Q.towerStructureMap z).app (towerStage m)).hom.toAlgHom, smul_zero, add_zero]
  exact (congrArg (Finsupp.single _) (d_monomialCycle hQ z (m - 1) d.1)).trans
    (Finsupp.single_zero _)

omit [Finite σ] [Algebra (MvPolynomial σ k) R] in
/-- The generator of the base change of a shifted unit is a cycle. -/
theorem differential_shiftedUnit (j : TowerIndex.{u})
    (i : (StrictModels.moduleAt (Q.towerStructureMap z) (Q.shiftedUnitModule z n) j).basis) :
    (StrictModels.moduleAt (Q.towerStructureMap z) (Q.shiftedUnitModule z n) j).differential i =
      0 := by
  have h : (Q.shiftedUnitModule z n).differential i = 0 := by
    show (n.negOnePow : ℤ) • (SemifreeModule.unit (Q.alg.obj z).1.obj).suspend n 0 = 0
    rw [map_zero, smul_zero]
  exact (congrArg (Finsupp.mapRange ((Q.towerStructureMap z).app j).hom.toAlgHom
    (map_zero _)) h).trans Finsupp.mapRange_zero

variable (σ) in
/-- The map sending the generator of the shifted unit to the exponential series. -/
def expHom (m : ℕ) :
    (StrictModels.moduleAt (Q.towerStructureMap z) (Q.shiftedUnitModule z n)
        (towerStage m)).toDGModule ⟶
      (StrictModels.moduleAt (Q.towerStructureMap z) (Q.exponentModule z σ n)
        (towerStage m)).toDGModule :=
  (StrictModels.moduleAt (Q.towerStructureMap z) (Q.shiftedUnitModule z n) (towerStage m)).lift
    (fun _ => expValue σ hQ z n m)
    (fun _ => Eq.mp (congrArg (fun t => expValue σ hQ z n m ∈ (StrictModels.moduleAt
      (Q.towerStructureMap z) (Q.exponentModule z σ n) (towerStage m)).toDGModule.deg t)
        (zero_add n).symm) (expValue_mem hQ z n m))
    fun i => (d_expValue hQ z n m).trans ((congrArg _ (differential_shiftedUnit z n _ i)).trans
      (map_zero _)).symm

/-- The value of the map on the generator. -/
theorem expHom_gen (m : ℕ) (i : (StrictModels.moduleAt (Q.towerStructureMap z)
    (Q.shiftedUnitModule z n) (towerStage m)).basis) :
    (expHom σ hQ z n m).toLinearMap ((StrictModels.moduleAt (Q.towerStructureMap z)
      (Q.shiftedUnitModule z n) (towerStage m)).gen i).val = expValue σ hQ z n m :=
  (StrictModels.moduleAt (Q.towerStructureMap z) (Q.shiftedUnitModule z n)
    (towerStage m)).lift_gen _ _ _ i

end Lifts

section Cycles

variable [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- The crystal of one complex, at all points. -/
abbrev crystalAt (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    ClassicalPoint k R ⥤ DGModulePair k :=
  CategoryTheory.Prod.sectL (ClassicalPoint k R) L ⋙ Q.crystal

variable {σ : Type u} [Algebra (MvPolynomial σ k) R] [IsScalarTower k (MvPolynomial σ k) R]
  [Algebra.FormallyEtale (MvPolynomial σ k) R]
  {L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} {n : ℤ}
  (z : ClassicalPoint k R) (y : L.X (-n)) (hy : (L.d (-n) (-n + 1)).hom y = 0)

variable (σ) in
/-- The coordinate cycles, pushed along the diagram of the point and its thickenings. -/
def towerCycles (j : TowerIndex.{u}) (d : σ →₀ ℕ) :
    {v : ((z.towerDiagram ⋙ Q.crystalAt L).obj j).module.Homog //
      ((z.towerDiagram ⋙ Q.crystalAt L).obj j).module.d v.val = 0} :=
  DGModulePair.mapCycle ((z.towerDiagram ⋙ Q.crystalAt L).map (WithInitial.starInitial.to j))
    (Q.coordinateCycle σ z y hy d)

/-- They have the degree of `y`. -/
theorem towerCycles_degree (j : TowerIndex.{u}) (d : σ →₀ ℕ) :
    (Q.towerCycles σ z y hy j d).1.degree = n :=
  rfl

/-- They are compatible along the diagram. -/
theorem apply_towerCycles {i j : TowerIndex.{u}} (g : i ⟶ j) (d : σ →₀ ℕ) :
    DGModuleOver.Hom.apply ((z.towerDiagram ⋙ Q.crystalAt L).map g)
        (Q.towerCycles σ z y hy i d).1.val = (Q.towerCycles σ z y hy j d).1.val := by
  let P := z.towerDiagram ⋙ Q.crystalAt L
  refine Eq.trans ?_ (congrArg (fun f : P.obj WithInitial.star ⟶ P.obj j =>
    DGModuleOver.Hom.apply f (Q.coordinateCycle σ z y hy d).1.val)
    ((P.map_comp _ _).symm.trans (congrArg P.map (WithInitial.starInitial.to_comp g))))
  rfl

/-- At the point they are the coordinate cycles. -/
theorem towerCycles_star :
    Q.towerCycles σ z y hy WithInitial.star = Q.coordinateCycle σ z y hy := by
  funext d
  have h : (z.towerDiagram ⋙ Q.crystalAt L).map (WithInitial.starInitial.to WithInitial.star) =
      𝟙 ((z.towerDiagram ⋙ Q.crystalAt L).obj WithInitial.star) := by
    rw [show WithInitial.starInitial.to (WithInitial.star : TowerIndex.{u}) = 𝟙 _ from
      WithInitial.starInitial.hom_ext _ _]
    exact (z.towerDiagram ⋙ Q.crystalAt L).map_id _
  rw [towerCycles, h]
  exact Subtype.ext (DGModule.Homog.ext rfl rfl)

variable [Finite σ] {Q}

/-- **The exponential series followed by the cycles lies over `1 ⊗ y`.** -/
theorem totalMap_cyclesHom_expValue (hQ : Q.IsResolved) (m : ℕ) :
    (DGModule.Resolution.totalMap
        ((z.towerDiagram ⋙ Q.crystalAt L).obj (towerStage m)).module).toLinearMap
      ((DGModulePair.cyclesHom ((z.towerDiagram ⋙ Q.crystalAt L).obj (towerStage m))
          ((Q.towerStructureMap z).app (towerStage m)).hom
          (Q.towerCycles σ z y hy (towerStage m))
          (Q.towerCycles_degree z y hy (towerStage m))).toLinearMap (expValue σ hQ z n m)) =
      (Q.tmulCycle (z.thickening (m - 1)) y hy).1.val := by
  let X := (z.towerDiagram ⋙ Q.crystalAt L).obj (towerStage.{u} m)
  let t := DGModule.Resolution.totalMap X.module
  let h := DGModulePair.cyclesHom X ((Q.towerStructureMap z).app (towerStage m)).hom
    (Q.towerCycles σ z y hy (towerStage m)) (Q.towerCycles_degree z y hy (towerStage m))
  let ψ : (Q.alg.obj z).1.obj ⟶ X.alg.1.obj :=
    ((Q.towerStructureMap z).app (towerStage m)).hom
  let G := (Q.exponentModule z σ n).baseChange ψ
  have lin : ∀ {A : DGAlgCat.{u} k} {M N : DGModule A} (f : M ⟶ N) (a : A.carrier)
      (x : M.carrier), f.toLinearMap (a • x) = a • f.toLinearMap x :=
    fun f a x => f.toLinearMap.map_smul a x
  have term : ∀ d : BoundedExponent σ (m - 1),
      t.toLinearMap (h.toLinearMap (Finsupp.single d.1 (monomialCycle σ hQ z (m - 1) d.1))) =
        (show X.alg.1.obj.carrier from monomialCycle σ hQ z (m - 1) d.1) •
          (Q.towerCycles σ z y hy (towerStage m) d.1).1.val := fun d => by
    let c : X.alg.1.obj.carrier := monomialCycle σ hQ z (m - 1) d.1
    have hs : (Finsupp.single d.1 c : G.toDGModule.carrier) = c • (G.gen d.1).val :=
      ((Finsupp.smul_single _ _ _).trans (congrArg (Finsupp.single _) (mul_one _))).symm
    refine (congrArg (fun x => t.toLinearMap (h.toLinearMap x)) hs).trans ?_
    refine (congrArg t.toLinearMap ((lin h _ _).trans
      (congrArg (_ • ·) (DGModulePair.cyclesHom_gen _ _ _ _ d.1)))).trans ?_
    exact (lin t _ _).trans (congrArg (_ • ·) (DGModulePair.totalMap_cycleGen _))
  refine (congrArg t.toLinearMap (map_sum h.toLinearMap _ _)).trans ((map_sum _ _ _).trans ?_)
  refine (Finset.sum_congr rfl fun d _ => term d).trans ?_
  refine Eq.trans ?_ (Q.thickening_cycle_eq_sum σ z (m - 1) y hy
    (fun d => monomialCycle σ hQ z (m - 1) d.1)
    fun d => aug_monomialCycle hQ z (m - 1) d.1).symm
  rfl

end Cycles

end SmoothCrystals.PointModels

end DerivedGeometry

end
