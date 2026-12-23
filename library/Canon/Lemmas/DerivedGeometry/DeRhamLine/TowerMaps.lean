import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.DeRhamLine.CrystalMaps
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ThickeningValues
import Canon.Lemmas.DerivedGeometry.DeRhamLine.TowerModel

/-!
# The exponential maps over the thickenings

Over the resolutions of the thickenings of a point `y` the free module on generators indexed by
the natural numbers receives, from the unit, the exponential series of `e`: lifts of the cycles
`eʲ/j!` times the generators.  It is the comparison of the unit with the free crystal there.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.towerCycle y n j`: the lifts;
* `DerivedGeometry.DeRhamLine.generatorModule y`: the free module on countably many generators;
* `DerivedGeometry.DeRhamLine.expHom y n`: the maps, with
  `DerivedGeometry.DeRhamLine.expHom_gen`.
-/

noncomputable section

universe u

open CategoryTheory Opposite

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] [CharZero k]

/-- An element of an algebra in degree zero lifts to a cycle of degree zero of the resolution. -/
theorem exists_resolutionCycle (B : Type u) [CommRing B] [Algebra k B] (b : B) :
    ∃ x ∈ (semifreeResolution (CommDGAlgCat.ofAlgebra k B)).obj.deg 0,
      (semifreeResolution (CommDGAlgCat.ofAlgebra k B)).obj.d x = 0 ∧
        (resolutionProj (CommDGAlgCat.ofAlgebra k B)).hom.toAlgHom x = b := by
  obtain ⟨x, hx, hxb⟩ := CellExtension.Factorization.exists_proj_eq
    (fromGround (CommDGAlgCat.ofAlgebra k B))
    (fun m hm c hc => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne hc) 0 b
    (CommDGAlgCat.mem_degreeZeroDeg_zero _)
  refine ⟨x, hx, ?_, hxb⟩
  exact CellExtension.eq_zero_of_neg
    (E := CellExtension.Factorization.extension (fromGround (CommDGAlgCat.ofAlgebra k B)))
    groundAlgebra_deg_eq_zero (0 - 1) (by omega) _
    ((semifreeResolution (CommDGAlgCat.ofAlgebra k B)).obj.d_mem hx)

variable (y : (finitePoints k).FullSubcategory)

/-- The index of a thickening in the index of the tower with `y` in front. -/
abbrev towerStage (n : ℕ) : TowerIndex.{u} :=
  WithInitial.incl.obj (AsSmall.up.obj (op n))

/-- The resolution of a thickening. -/
abbrev towerAlgebra (n : ℕ) : CommDGAlgCat.{u} k :=
  ((towerModel y).obj (towerStage n)).1

/-- A cycle of degree zero over `eʲ/j!` in the resolution of a thickening. -/
def towerCycle (n : ℕ) (j : Fin n) : (towerAlgebra y n).obj.carrier :=
  (exists_resolutionCycle (k := k) (Thickening k y.obj.alg n)
    (algebraMap y.obj.alg (Thickening k y.obj.alg n) (invFactorial k y.obj.alg j) *
      Thickening.eps k y.obj.alg n ^ (j : ℕ))).choose

/-- It has degree zero. -/
theorem towerCycle_mem (n : ℕ) (j : Fin n) :
    towerCycle y n j ∈ (towerAlgebra y n).obj.deg 0 :=
  (exists_resolutionCycle _ _).choose_spec.1

/-- It is a cycle. -/
theorem d_towerCycle (n : ℕ) (j : Fin n) :
    (towerAlgebra y n).obj.d (towerCycle y n j) = 0 :=
  (exists_resolutionCycle _ _).choose_spec.2.1

/-- It lies over `eʲ/j!`. -/
theorem resolutionProj_towerCycle (n : ℕ) (j : Fin n) :
    (resolutionProj (CommDGAlgCat.ofAlgebra k (Thickening k y.obj.alg n))).hom.toAlgHom
        (towerCycle y n j) =
      algebraMap y.obj.alg (Thickening k y.obj.alg n) (invFactorial k y.obj.alg j) *
        Thickening.eps k y.obj.alg n ^ (j : ℕ) :=
  (exists_resolutionCycle _ _).choose_spec.2.2

/-- The free module on generators indexed by the natural numbers at a point. -/
abbrev generatorModule : SemifreeModule ((pointsModel k).obj y.obj).1.obj :=
  freeModule ((pointsModel k).obj y.obj).1 (ULift.{u} ℕ)

/-- The base change of the generators to the resolution of a thickening. -/
abbrev generatorsAt (n : ℕ) : SemifreeModule (towerAlgebra y n).obj :=
  StrictModels.moduleAt (towerStructureMap y) (generatorModule y) (towerStage n)

/-- The base change of the unit to the resolution of a thickening. -/
abbrev unitAt (n : ℕ) : SemifreeModule (towerAlgebra y n).obj :=
  StrictModels.moduleAt (towerStructureMap y)
    (SemifreeModule.unit ((pointsModel k).obj y.obj).1.obj) (towerStage n)

/-- The exponential series in the generators. -/
def expValue (n : ℕ) : (generatorsAt y n).toDGModule.carrier :=
  ∑ j : Fin n, Finsupp.single (ULift.up (j : ℕ)) (towerCycle y n j)

/-- It has degree zero. -/
theorem expValue_mem (n : ℕ) : expValue y n ∈ (generatorsAt y n).toDGModule.deg 0 :=
  sum_mem fun j _ => (generatorsAt y n).single_mem (towerCycle_mem y n j) (zero_add 0)

/-- It is a cycle. -/
theorem d_expValue (n : ℕ) : (generatorsAt y n).toDGModule.d (expValue y n) = 0 := by
  refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun j _ => ?_)
  refine (SemifreeModule.extendD_single _ _ _).trans ?_
  rw [show (generatorsAt y n).differential (ULift.up (j : ℕ)) = 0 from
    Finsupp.ext fun _ => map_zero ((towerStructureMap y).app (towerStage n)).hom.toAlgHom,
    smul_zero, add_zero]
  exact (congrArg (Finsupp.single _) (d_towerCycle y n j)).trans (Finsupp.single_zero _)

/-- The map sending the generator of the unit to the exponential series. -/
def expHom (n : ℕ) : (unitAt y n).toDGModule ⟶ (generatorsAt y n).toDGModule :=
  (unitAt y n).lift (N := (generatorsAt y n).toDGModule) (fun _ => expValue y n)
    (fun _ => expValue_mem y n)
    fun i => (d_expValue y n).trans ((congrArg _ (show (unitAt y n).differential i = 0 from
      Finsupp.ext fun _ => map_zero ((towerStructureMap y).app (towerStage n)).hom.toAlgHom)).trans
        (map_zero _)).symm

/-- The value of the map on the generator. -/
theorem expHom_gen (n : ℕ) (i : (unitAt y n).basis) :
    (expHom y n).toLinearMap ((unitAt y n).gen i).val = expValue y n :=
  (unitAt y n).lift_gen (N := (generatorsAt y n).toDGModule) _ _ _ i

end DerivedGeometry.DeRhamLine
