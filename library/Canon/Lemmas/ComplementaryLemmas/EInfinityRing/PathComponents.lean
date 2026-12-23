import Canon.AlgebraicTopology.Spectrum.EInfinityRing.FilledRing
import Canon.Lemmas.Topology.CubeLifts

/-!
# Path components of filled `E∞` ring spaces

## Main results

* `ComplementaryLemmas.EInfinityRing.FilledRing.hasCubeLifts_proj`: the map `p : E → A` of a filled ring
  lifts cubes, so it is a weak equivalence (`FilledRing.isPiBijective_proj`).
* `ComplementaryLemmas.EInfinityRing.onPathComponents_pi0Add`, `onPathComponents_pi0Mul`: maps of `E∞` ring
  spaces respect the operations on path components.
-/

universe u

open DeltaGeneratedQuillen
open scoped Topology

namespace ComplementaryLemmas.EInfinityRing

variable {P : Operad.EInfinityPair.{u}} {A B : EInfinityRingSpace P}

/-- The map of a filled ring to its base lifts cubes. -/
theorem FilledRing.hasCubeLifts_proj (E : FilledRing A) : HasCubeLifts E.proj.toContinuousMap :=
  fun _ b c h => ⟨E.fill b c fun s => (h s).symm, E.fill_boundary b c _,
    ContinuousMap.ext (E.proj_fill b c _)⟩

/-- The map of a filled ring to its base is bijective on path components and homotopy groups. -/
theorem FilledRing.isPiBijective_proj (E : FilledRing A) : IsPiBijective E.proj.toContinuousMap :=
  isPiBijective_of_hasCubeLifts E.hasCubeLifts_proj

/-- Maps of `E∞` ring spaces respect addition on path components. -/
theorem onPathComponents_pi0Add (f : EInfinityRingSpace.Hom A B) (x y : ZerothHomotopy A.carrier) :
    f.toContinuousMap.onPathComponents (A.pi0Add x y) =
      B.pi0Add (f.toContinuousMap.onPathComponents x) (f.toContinuousMap.onPathComponents y) := by
  induction x with | mk x => ?_
  induction y with | mk y => ?_
  refine congrArg ZerothHomotopy.mk ((f.isHom_add _ _).trans (congrArg _ (funext fun i => ?_)))
  fin_cases i <;> rfl

/-- Maps of `E∞` ring spaces respect multiplication on path components. -/
theorem onPathComponents_pi0Mul (f : EInfinityRingSpace.Hom A B) (x y : ZerothHomotopy A.carrier) :
    f.toContinuousMap.onPathComponents (A.pi0Mul x y) =
      B.pi0Mul (f.toContinuousMap.onPathComponents x) (f.toContinuousMap.onPathComponents y) := by
  induction x with | mk x => ?_
  induction y with | mk y => ?_
  refine congrArg ZerothHomotopy.mk ((f.isHom_mul _ _).trans (congrArg _ (funext fun i => ?_)))
  fin_cases i <;> rfl

end ComplementaryLemmas.EInfinityRing
