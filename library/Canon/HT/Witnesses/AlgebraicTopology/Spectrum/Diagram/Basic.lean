import Canon.AlgebraicTopology.Spectrum.Diagram.Basic
import Canon.AlgebraicTopology.Spectrum.Diagram.Basic.Sanity

open CategoryTheory OnePoint MatrixGroupSpectrum DiagramSpectrum.Sanity

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Diagram.Basic

/-- **Inhabitant.** The Euclidean plane `ℝ² = EuclideanSpace ℝ (Fin 2)` as an object of the
category `I` of finite-dimensional real inner product spaces (MMSS, Example 4.4). -/
def euclideanPlane : LinearIsometryEquivCat.{0} := ⟨EuclideanSpace ℝ (Fin 2)⟩

/-- `ℝ²` is not the unit `{0}` of `I`: it has dimension `2`. -/
theorem finrank_euclideanPlane : Module.finrank ℝ euclideanPlane.carrier = 2 :=
  finrank_euclideanSpace_fin

/-- **Inhabitant.** The sphere symmetric spectrum `S` as an `S_{S¹}`-module (MMSS,
Example 4.3): level `n` is `OnePoint (PUnit × ℝⁿ) ≅ Sⁿ`, `Σₙ` permutes coordinates,
`σ(w, t) = (w, t)`. -/
def sphereSpectrum : SmashPowModule (∞ : sphere 1) := suspModule PUnit

/-- The structure maps of `S` are not trivial: `σ((), 2) = (2) ≠ ∗` in level `1`. -/
theorem sphereSpectrum_σ_ne_base :
    sphereSpectrum.σ 0 ((PUnit.unit, (Fin.elim0 : Fin 0 → ℝ)) : OnePoint _)
      ((fun _ => (2 : ℝ) : Fin 1 → ℝ) : sphere 1) ≠ sphereSpectrum.base 1 :=
  coe_ne_infty _

/-- The `Σ₂`-action on level `2` of `S` is not trivial: the transposition swaps `(1, 0)` and
`(0, 1)`. -/
theorem sphereSpectrum_act_swap :
    sphereSpectrum.act 2 (Equiv.swap 0 1) (OnePoint.some (PUnit.unit, ![(1 : ℝ), 0])) =
      OnePoint.some (PUnit.unit, ![(0 : ℝ), 1]) := by
  refine congrArg OnePoint.some (Prod.ext rfl (funext fun i => ?_))
  fin_cases i <;> rfl

/-- The reflection `(v, w) ↦ (-v, w)` of `Σ^ℝ S = S¹ ∧ S`, a degree `-1` self-map of the
suspension spectrum of `S¹` as a map of `S_{S¹}`-modules (see `suspHom_neg_nondegenerate`). -/
def reflectionHom : SmashPowModule.Hom (suspModule ℝ) (suspModule ℝ) :=
  suspHom (Homeomorph.neg ℝ)

/-- **Inhabitant.** The sphere `N`-space `N_S(0, -) = F_0 S⁰` (MMSS, Example 4.1): level `n` is
`S⁰ ∧ Sⁿ ≅ Sⁿ` with the trivial group `N(n) = {1}` acting. -/
def sphereNatSpace : MatrixGroupSpace.{0} natGroup := indexHomSpace natGroup 0

/-- Level `1` of the sphere `N`-space is the circle `S¹`. -/
theorem sphereNatSpace_one : Nonempty (sphereNatSpace.X 1 ≃ sphere 1) :=
  natIndexHom_zero_one_equiv

end HT.Witnesses.AlgebraicTopology.Spectrum.Diagram.Basic

