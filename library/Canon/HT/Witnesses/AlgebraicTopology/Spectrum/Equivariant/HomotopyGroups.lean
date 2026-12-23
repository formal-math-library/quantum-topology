import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups.Sanity
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity

universe w u

open CategoryTheory OnePoint Topology CoordinateFree CoordinateFree.GPrespectrum

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups

section Smash

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

end Smash

section Sphere

variable {G : Type w} [Group G] [TopologicalSpace G]
  {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

variable (𝒰 : GUniverse G U)

variable [DiscreteTopology G]

end Sphere

section Sign

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

variable {P : Type u} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

variable [IsUniverse P]

end Sign

section Models

/-- The unit representative is not the constant (zero) representative: it sends
`(0, 1) ∈ S^σ ∧ S¹` to a finite point of `S^{1+σ}`. -/
theorem unitRep_ne_base :
    unitRep.toFun (.some 0, fun _ => .some 1) ≠ signSphere.base regLevel :=
  OnePoint.coe_ne_infty _

/-- The pairing is not the constant one: `(0, 0) ↦ (0, 0)`, a finite point. -/
theorem signSuspPairing_ne_base :
    signSuspPairing.map regLevel (.some 0, .some 0) ≠
      (suspSphere signRealUniverse).base regLevel :=
  OnePoint.coe_ne_infty _

/-- The unit representative read on the cube frame `((S¹)¹ × S¹, (fat wedge) × S¹)` (`A = S¹`,
`B = ∅`, `C₂` acting trivially on `A`): `(p, (c, y)) ↦ unitRep (p, c)`, the composite
`S^σ ∧ S¹ ∧ S¹₊ → S^σ ∧ S¹ → S^{1+σ}` of the projection with the identity. -/
def unitCubeMap : C(OnePoint ↥(regLevel.1 ⊓ trivLine.1ᗮ) × ((Fin 1 → OnePoint ℝ) × OnePoint ℝ),
    signSphere.space regLevel) :=
  unitRep.toFun.comp ⟨fun x => (x.1, x.2.1), by fun_prop⟩

theorem unitCubeMap_cube (p : OnePoint ↥(regLevel.1 ⊓ trivLine.1ᗮ))
    (c : Fin 1 → OnePoint ℝ) (y : OnePoint ℝ) (h : c 0 = ∞) :
    unitCubeMap (p, (c, y)) = signSphere.base regLevel :=
  unitRep.map_base p c ⟨0, h⟩

/-- The loop of `unitCubeMap` (old model, `B = ∅`) at `½` is finite at `p = 0`; not `unitPinch`'s
function. -/
theorem unitPinch_ne_base (c : Fin 1 → OnePoint ℝ) (y : OnePoint ℝ) :
    loopOf 0 unitCubeMap (fun p c y h => unitCubeMap_cube p c y h) (.some 0, (c, y)) halfI ≠
      signSphere.base regLevel := by
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 circleQuot_halfI_ne_infty
  change unitRep.toFun (.some 0, Function.update c 0 (circleQuot halfI)) ≠ _
  rw [← hx]
  exact OnePoint.coe_ne_infty _

end Models

end HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups
