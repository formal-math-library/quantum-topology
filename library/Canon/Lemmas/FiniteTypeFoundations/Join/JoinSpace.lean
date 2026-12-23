import Canon.FiniteTypeFoundations.LMOFunctor.Symmetrized
import Canon.Jacobi.Stack
import Canon.Lemmas.Jacobi.Join
import Canon.Lemmas.Jacobi.Wheeling.StrutGlue

/-!
# Joining the pieces of a skeleton, on spaces of diagrams

Joining intervals end to end, and closing some of the joined components to circles, sends the
class of a diagram to the class of the joined diagram.

## Main definitions and results

* `FiniteTypeFoundations.joinSpace`: short for `Jacobi.TangleSpace.join`.
* `FiniteTypeFoundations.closeStrands_joinSpace`: closing after joining.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

variable {k : Type*} [CommRing k] {S T : Type} {κT : T → SiteKind} {κ : S → SiteKind}
  {c : S → List T}

variable (k) in
/-- `Jacobi.TangleSpace.join`, with the skeletons read from the joining. -/
abbrev joinSpace (hc : IsJoining κT κ c) : TangleSpace k κT →ₗ[k] TangleSpace k κ :=
  TangleSpace.join k κT κ c hc

/-- Joining sends the class of a diagram to the class of the joined diagram. -/
@[simp]
theorem joinSpace_of (hc : IsJoining κT κ c) (D : TangleDiagram T) :
    joinSpace k hc (TangleSpace.of k κT D) = TangleSpace.of k κ (D.join c hc.toIsCutting) :=
  TangleSpace.lift_of _ _ _ _ _ _ D

/-- Closing strands before or after joining gives the same result. -/
theorem closeStrands_joinSpace {κT' : T → SiteKind} {κ' : S → SiteKind}
    (hT : ∀ t, κT' t = κT t ∨ (κT t = SiteKind.interval ∧ κT' t = SiteKind.circle))
    (hS : ∀ s, κ' s = κ s ∨ (κ s = SiteKind.interval ∧ κ' s = SiteKind.circle))
    (hc : IsJoining κT κ c) (hc' : IsJoining κT' κ' c) (x : TangleSpace k κT) :
    TangleSpace.closeStrands k κ κ' hS (joinSpace k hc x) =
      joinSpace k hc' (TangleSpace.closeStrands k κT κT' hT x) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D => simp

end FiniteTypeFoundations

end
