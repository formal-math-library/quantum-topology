/-
Co-orientable taut foliations obstruct L-spaces.
-/
import Canon.HeegaardFloer.LSpaceConjecture.Proofs.SpecialCases
import Canon.HeegaardFloer.LSpaceConjecture.Statements
import Canon.Lemmas.FurtherProofs.TautFoliation.Proofs.ContactPairNotLSpace
import Canon.Lemmas.FurtherProofs.TautFoliation.Proofs.LSpacePair

/-!
# Co-orientable taut foliations obstruct L-spaces

Near a co-orientable taut foliation of a rational homology three-sphere there are contact structures
of both signs, and the differential of one one-form is positive on both.  The Reeb flows of the
contact forms give two Heegaard diagrams, in which the contact forms measure areas.  By these areas
a generator of the first diagram is a cycle and one of the second is a cocycle, and the Floer
homology is larger than that of an L-space.

## Main results

* `HeegaardFloer.not_isLSpace_of_isTaut_proved`
-/

open FurtherProofs.TautFoliation Topology.Pseudogroup
open scoped Manifold ContDiff

namespace HeegaardFloer

universe u

attribute [local instance high] CommSemiring.toSemiring CommRing.toCommSemiring in
/-- **Co-orientable taut foliations obstruct L-spaces.**  A closed, connected, orientable
three-manifold with finite first homology and a co-orientable taut foliation has hat Heegaard Floer
homology, each of dimension greater than `|H₁(Y; ℤ)|`, and is not an L-space.

Route: the published proof of Ozsváth and Szabó, extended by Bowden and by Kazez and Roberts to
foliations of little smoothness, takes from Eliashberg and Thurston contact structures near the
foliation, fills them by a closed symplectic four-manifold, and uses that its invariants do not
vanish. Here `exists_isContactPair` gives contact forms of both signs, and no four-manifold is used.
Their Reeb fields are changed to flows with common small discs (`IsContactPair.exists_discPair`).
The flows give two Heegaard diagrams with several basepoints. The integrals of the contact forms
along orbits make one generator a cycle and one a cocycle (`RimField.TwoFlows.not_isLSpace`), which
is impossible for an L-space (`not_isLSpace_of_rims`). The bound for the dimension follows from
`exists_and_forall_lt_and_not_isLSpace`. -/
theorem not_isLSpace_of_isTaut_proved (Y : Type u) [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hor : Manifold.IsOrientableB (𝓡 3) Y) (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (F : CodimensionFoliation 3 1 Y) (hco : IsCoorientable F) (htaut : IsTaut (𝓡 3) F) :
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V), IsHatHomology Y V) ∧
      (∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V], IsHatHomology Y V →
        Manifold3.firstHomologyOrder Y < Module.finrank (ZMod 2) V) ∧
      ¬ IsLSpace Y := by
  refine FloerTheory.LSpaceConjecture.exists_and_forall_lt_and_not_isLSpace Y hor hY fun hL => ?_
  obtain ⟨N, _, _, _, _, _, _, o, β, α, α', h, hN⟩ :=
    exists_isContactPair_of_isLSpace hor hY hco htaut hL
  exact h.not_isLSpace hN

end HeegaardFloer
