/-
Proof that filling a puncture kills exactly the normal closure of the small circle.
-/
import Canon.Export.Manifold.KerMapComplCentre.Statements
import Canon.Bridge.Proofs.Export.Manifold.CentreLoopKernel
import Canon.Lemmas.Export.Manifold.LoopWords
import Mathlib.Analysis.Complex.Isometry

/-!
# Filling a puncture, proved

The small circle dies in the disc it bounds, and a loop which dies in the filled surface is, by
small pieces, a product of conjugates of the circle.
-/

noncomputable section

universe u

namespace Export.Manifold

section

-- the statement's path to the ring of complex numbers
attribute [local instance 0] CommCStarAlgebra.toNormedCommRing

open FundamentalGroup

/-- The kernel of filling a puncture is the normal closure of the small circle.

Route: `Export.ker_concatMap_compl_centre`, the argument of `Canon.ker_map_compl_centre` redone
from plane charts alone (no separation axiom): `Canon.tie_mem_normalClosure_circle` for loops
near the puncture, `Canon.exists_nhds_loops_nullhomotopic` for those away from it, glued by
`Canon.exists_perm_extending`. -/
theorem ker_map_compl_centre_proved {S : Type u} [TopologicalSpace S]
    (hS : ∀ z : S, ∃ U : Set S, IsOpen U ∧ z ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 2)))
    {φ : ℂ → S} (hφ : Topology.IsOpenEmbedding φ) [PathConnectedSpace ({φ 0}ᶜ : Set S)]
    {x b : ({φ 0}ᶜ : Set S)} (hb : (b : S) = φ 1) (w : Path x b) (l : Path b b)
    (hl : ∀ t : unitInterval,
      (l t : S) = φ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t : ℝ) : ℂ)))) :
    (Concat.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({φ 0}ᶜ : Set S), S))
        (rfl : (x : S) = (x : S))).ker =
      Subgroup.normalClosure {Concat.mk (w.trans (l.trans w.symm))} := by
  rw [Export.concatMk_tie_assoc]
  exact Export.ker_concatMap_compl_centre
    (Export.hasPlaneCharts_of_nhds Complex.orthonormalBasisOneI.repr.symm.toHomeomorph hS)
    hφ hb w l fun t => (hl t).trans (congrArg φ (Export.coe_circle_exp_two_pi t).symm)

end

end Export.Manifold

end
