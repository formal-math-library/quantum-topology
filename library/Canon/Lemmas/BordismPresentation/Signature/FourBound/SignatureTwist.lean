/-
A manifold of signature one, and the signature of twisted spheres.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Ball
import Canon.Lemmas.BordismPresentation.Signature.FourBound.SignatureCover
import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Classes of signature zero

The complex projective plane is connected and has signature one, and twisted spheres have
signature zero: with one further class the latter can generate only if that class has non-zero
signature.

## Main results

* `BordismPresentation.Signature.exists_connected_signatureHom_eq_one`
* `BordismPresentation.Signature.Filling.twistClasses_le_ker_signatureHom`
-/

open scoped Manifold ContDiff
open BordismB (ClosedOrientedManifold BordismGroup)

noncomputable section

namespace BordismPresentation.Signature

/-- A connected closed oriented 4-manifold of signature one. -/
theorem exists_connected_signatureHom_eq_one :
    ∃ M : ClosedOrientedManifold 4,
      ConnectedSpace M.carrier ∧ signatureHom (BordismGroup.mk M) = 1 := by
  let M : ClosedOrientedManifold 4 :=
    { carrier := Kirby.ProjectivePlane, orientation := Kirby.ProjectivePlane.orientation }
  refine ⟨M, ?_, (signatureHom_mk M).trans
    (eq_signature M Kirby.ProjectivePlane.isSignature_orientation).symm⟩
  have hrank : 1 < Module.rank ℝ (Fin 3 → ℂ) := by
    rw [← Module.finrank_eq_rank, Module.finrank_pi_fintype]
    norm_num
  have : ConnectedSpace { v : Fin 3 → ℂ // v ≠ 0 } :=
    Subtype.connectedSpace (isConnected_compl_singleton_of_one_lt_rank hrank 0)
  exact Kirby.ProjectivePlane.surjective_mk.connectedSpace Kirby.ProjectivePlane.continuous_mk

/-- Twisted spheres have signature zero. -/
theorem Filling.twistClasses_le_ker_signatureHom : Filling.twistClasses ≤ signatureHom.ker := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨φ, hφ, rfl⟩
  have : Nonempty (ClosedOrientedManifold.sphere 3).carrier :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : ContractibleSpace Filling.ball.carrier :=
    inferInstanceAs (ContractibleSpace (EuclideanSpace ℝ (Fin 4)))
  have : ContractibleSpace (Filling.ball.map φ hφ).carrier :=
    inferInstanceAs (ContractibleSpace (EuclideanSpace ℝ (Fin 4)))
  exact Filling.ball.signatureHom_delta_eq_zero (Filling.ball.map φ hφ)

end BordismPresentation.Signature
