/-
The odd steps of `Y`-equivalence to the 3-sphere.
-/
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.Proofs.Reduction
import Canon.FurtherTheorems.HomologySphereFiltration.Proofs.NextDegree
import Canon.FurtherTheorems.HomologySphereFiltration.Statements

/-!
# The odd steps of `Y`-equivalence to the 3-sphere: proof

Punctured, the manifolds that are `Y_k`-equivalent to the 3-sphere are homology cylinders over the
disc.  For those, equivalence in an odd degree, three or more, is equivalence in the next degree.
-/

open Manifold Manifold3 Metric

namespace FurtherTheorems.HomologySphereFiltration

/-- Proof of `ydEquivalent_sphere_of_ydEquivalent_sphere`.

Route: the source takes the theorem from Habiro's calculus of claspers.  A homology sphere is read
as a homology cylinder over the disc, `step_of_yTerm_subset`.  There a surgery along a connected
clasper with an odd number of nodes is, modulo the next degree, an integral combination of surgeries
along trees whose leaves are clasped in pairs or stand alone, `exists_isFrameForm_of_isYkSurgery`.
The number of leaves of such a tree is odd, so one of them stands alone, and this makes the surgery
trivial modulo the next degree, `tree_mem_trivialClasses_of_odd`.  Departure: the moves of claspers
are carried out on pure braids whose strands run through the leaves; trees are commutators there. -/
theorem ydEquivalent_sphere_of_ydEquivalent_sphere_proved (d : ℕ) (hd : 1 < d) :
    (∀ M : OrientedManifold.{0} (𝓡 3), IsIntegralHomologySphere (𝓡 3) M.carrier →
      YdEquivalent (2 * d - 1) M ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphereOrientation 3⟩ →
      YdEquivalent (2 * d) M ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphereOrientation 3⟩) ∧
    Nat.card (Quot fun M N : {M : OrientedManifold.{0} (𝓡 3) //
      IsIntegralHomologySphere (𝓡 3) M.carrier ∧ YdEquivalent (2 * d - 1) M
        ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphereOrientation 3⟩} =>
      YdEquivalent (2 * d) M.1 N.1) = 1 := by
  refine step_of_yTerm_subset fun x hx => ?_
  have h := yEquivalent_succ_of_odd ⟨2 * d - 1, by omega⟩
    ((PNat.coe_lt_coe _ _).1 (show 1 < 2 * d - 1 by omega))
    ⟨d - 1, show 2 * d - 1 = 2 * (d - 1) + 1 by omega⟩ hx
  exact (show 2 * d - 1 + 1 = 2 * d by omega) ▸ h

end FurtherTheorems.HomologySphereFiltration
