import Canon.CobordismGeneral.Values.Proofs.Cap.Supplies
import Canon.CobordismProgram.DomainWall.Proofs.Configuration
import Canon.CobordismProgram.Host.Proofs.Classes.PairBoxes
import Canon.CobordismProgram.Host.Proofs.Instances.ExchangeUnit
import Canon.CobordismProgram.Host.Proofs.Instances.FirstFamily
import Canon.CobordismProgram.Host.Proofs.Instances.Reflection
import Canon.CobordismProgram.Host.Proofs.Instances.Steps

/-!
# The values of theories on the collared configurations

The level models in the band are a host, and the pullback along the arctangent carries what is
proved there to the collared bordisms: on the first family the chosen components are those of the
universal caps on the corner, every theory is forced into them on it, and on every later family
every theory with adjoints is forced into the units.

## Main definitions

* `CobordismProgram.Wall.collarPairOldMap j k`: the old data of the configurations.
* `CobordismProgram.Wall.collarCap j`: the cap, the corner of the first one.

## Main results

* `CobordismProgram.Wall.classesOver_collarPairOldMap_zero`
* `CobordismProgram.Wall.mk_mem_classesOver_collarPairOldMap_minimum`
* `CobordismProgram.Wall.mk_mem_classesOver_collarPairOldMap`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
open Canon (mapSpace)
open CobordismLow.Local (Sub part part_mono pointClasses classesOver insertParam)
open CobordismGeneral.Generation (cubeOld cubeCorner cubeCorner_le_old framingSimplices)
open CobordismGeneral.Values (coordinateFraming boundaryUnitClasses presentedCaps cubeAll)
open CobordismProgram.Collar (collarFiltration monotone_collarFiltration collarHost toCollar
  bandFiltration monotone_bandFiltration toCollar_naturality)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Wall

attribute [local instance] Collar.collarHost

/-- **The old data of the configuration of index `k + 1`**, pulled back to collared bordisms. -/
def collarPairOldMap (j k : ℕ) :
    (part (cubeOld j)).toDiagram ⋙ tensorRight (framingSimplices (k + 1) (j + 1)) ⟶
      (collarFiltration (j + 1) (k + 1)).toDiagram :=
  Host.pairOldMap j k ≫ toCollar (j + 1) (k + 1)

/-- **The cap**: the corner of the first configuration at the framing by the first vector. -/
def collarCap (j : ℕ) : (part (cubeCorner j)).toDiagram ⟶ (collarFiltration (j + 1) 1).toDiagram :=
  Sub.homOfLE (part_mono (cubeCorner_le_old j)) ≫
    insertParam _ (coordinateFraming (Nat.le_add_left 1 j)) ≫ collarPairOldMap j 0

variable [Host.IsConstantHost] {j : ℕ}

/-- **The first family sees the universal caps on the corner.** -/
theorem classesOver_collarPairOldMap_zero (hj : 0 < j)
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}
    (hC : IsSymmetricMonoidalComplete C) :
    classesOver (collarPairOldMap j 0)
        (pointClasses (boundaryUnitClasses hC) (framingSimplices 1 (j + 1))) =
      classesOver (collarCap j)
        (presentedCaps (B := (part (cubeCorner j)).toDiagram) hC
          (cubeAll Local.pairCorner j)) := by
  refine (Local.classesOver_comp (Host.pairOldMap j 0) (toCollar (j + 1) 1) _).trans
    ((congrArg (classesOver (toCollar (j + 1) 1))
      (Host.classesOver_boundaryUnitClasses_eq_caps hj hC (Host.pairOldMap j 0)
        (Host.hasRegularBoxes_pairOldMap j 0))).trans
      (Local.classesOver_comp _ (toCollar (j + 1) 1) _).symm)

/-- **Every theory is forced into them on the first family.** -/
theorem mk_mem_classesOver_collarPairOldMap_minimum (hj : 0 < j)
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (z : (mapSpace (collarFiltration (j + 1) 2).toDiagram (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk z ∈ classesOver
      (collarPairOldMap j 0 ≫ Sub.homOfLE (monotone_collarFiltration (Nat.le_succ 1)))
      (pointClasses (boundaryUnitClasses hC) (framingSimplices 1 (j + 1))) := by
  have h := Host.mk_mem_classesOver_boundaryUnitClasses_minimum hj hC (Host.pairOldMap j 0)
    (Host.classesOver_unitClasses_eq_univ_pairOldMap hC hd.2 _)
    ((mapSpace.precomp (toCollar (j + 1) 2) (Local.model C)).app _ z)
  have e : collarPairOldMap j 0 ≫ Sub.homOfLE (monotone_collarFiltration (Nat.le_succ 1)) =
      (Host.pairOldMap j 0 ≫ Sub.homOfLE (Host.monotone_filtration (Nat.le_succ 1))) ≫
        toCollar (j + 1) 2 :=
    (Category.assoc _ _ _).trans ((congrArg (Host.pairOldMap j 0 ≫ ·)
      (toCollar_naturality (n := j + 1) (Nat.le_succ 1)).symm).trans (Category.assoc _ _ _).symm)
  rw [e]
  exact (congrArg (SSet.π₀.mk z ∈ ·) (Local.classesOver_comp _ (toCollar (j + 1) 2) _)).mpr
    ((Local.mk_mem_classesOver (α := toCollar (j + 1) 2)).2 h)

/-- **On the later families every theory is forced into the units.** -/
theorem mk_mem_classesOver_collarPairOldMap
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ j + 1)
    (z : (mapSpace (collarFiltration (j + 2) (k + 1)).toDiagram (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk z ∈ classesOver (collarPairOldMap (j + 1) k)
      (pointClasses (boundaryUnitClasses hC) (framingSimplices (k + 1) (j + 2))) := by
  have h := Host.mk_mem_classesOver_boundaryUnitClasses_of_standardMembers hC
    (Host.pairOldMap (j + 1)) (Host.classesOver_pairOldMap_eq_univ_exchange j C hC hd)
    (Host.exists_reflection_of_pairFamilies _
      (Host.pairOldMap_ι (j + 1) (j + 1) (Nat.le_succ (j + 2))))
    k hk hkn ((mapSpace.precomp (toCollar (j + 2) (k + 1)) (Local.model C)).app _ z)
  exact (congrArg (SSet.π₀.mk z ∈ ·) (Local.classesOver_comp _ (toCollar (j + 2) (k + 1)) _)).mpr
    ((Local.mk_mem_classesOver (α := toCollar (j + 2) (k + 1))).2 h)

end CobordismProgram.Wall
