import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Topology.Instances.AddCircle.Real

open CategoryTheory Simplicial

noncomputable section

/-- The fundamental 1-simplex of the standard circle `S¹ = [0,1]/(0∼1)` (`UnitAddCircle`):
`Δ¹ ≅ [0,1]` (`stdSimplexHomeomorphUnitInterval`, the last coordinate) followed by the quotient
map `[0,1] → S¹`.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, §B, p. 40, prose.
Catalogue: qt-not-standard-oriented-circle-and-fundamental-cycle. -/
def UnitAddCircle.fundamentalSimplex : C(stdSimplex ℝ (Fin 2), UnitAddCircle) :=
  ⟨fun p => ((stdSimplexHomeomorphUnitInterval p : ℝ) : UnitAddCircle),
    (AddCircle.continuous_mk' 1).comp
      (continuous_subtype_val.comp stdSimplexHomeomorphUnitInterval.continuous)⟩

/-- The fundamental cycle `s ∈ C₁(S¹)`: the fundamental simplex as a singular 1-simplex.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, §B, p. 40, prose.
Catalogue: qt-not-standard-oriented-circle-and-fundamental-cycle. -/
def UnitAddCircle.fundamentalCycle :
    (TopCat.toSSet.obj (TopCat.of UnitAddCircle)).obj (.op ⦋1⦌) :=
  (TopCat.toSSetObjEquiv _ _).symm UnitAddCircle.fundamentalSimplex
