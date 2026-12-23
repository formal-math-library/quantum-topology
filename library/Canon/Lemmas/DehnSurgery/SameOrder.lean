/-
Homeomorphic surgeries on a knot of the 3-sphere have the same numerator up to sign.
-/
import Canon.Lemmas.Manifold3.SurgeryHomology

/-!
# The numerators of two homeomorphic surgeries

The first homology of the surgery of slope `p / q` on a knot of the 3-sphere, measured in a
zero-framed tube, is cyclic of order `|p|`.

## Main results

* `Manifold3.IsOrientedDehnSurgery.natAbs_eq_of_homeomorph`
-/

noncomputable section

open Metric
open scoped Manifold ContDiff

namespace Manifold3

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {p q p' q' : Fin 1 → ℤ}
  {oY oY' : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}

/-- Two surgeries along one zero-framed tube of a knot of the 3-sphere whose results are
homeomorphic have coefficients with numerators equal up to sign. -/
theorem IsOrientedDehnSurgery.natAbs_eq_of_homeomorph (h : IsOrientedDehnSurgery oY T p q oM)
    (h' : IsOrientedDehnSurgery oY' T p' q' oM') (hT : T.IsZeroFramed) (e : M ≃ₜ M') :
    (p 0).natAbs = (p' 0).natAbs := by
  have := h.pathConnectedSpace_of_sphere
  obtain ⟨x⟩ : Nonempty M := PathConnectedSpace.nonempty
  have hk := T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0
  have hbij : Function.Bijective (FundamentalGroup.map (e : C(M, M')) x) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv).fullyFaithfulFunctor
      |>.map_bijective _ _
  have hc := h.card_abelianization hk x
  rw [Nat.card_congr (MulEquiv.abelianizationCongr (MulEquiv.ofBijective _ hbij)).toEquiv,
    h'.card_abelianization hk _] at hc
  simpa using hc.symm

end Manifold3
