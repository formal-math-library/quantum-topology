/-
The Dijkgraaf–Witten state sum of a triangulation as a sum over principal bundles.
-/
import Canon.FiniteGauge.Action
import Canon.Lemmas.FiniteGauge.Evaluation

/-!
# The Dijkgraaf–Witten state sum as a sum over principal bundles

For a finite group `Γ`, a circle-valued `3`-cocycle `ω` of `Γ` and a triangulated space with an
orientation of the triangulation, the state sum over flat colourings is the sum over the
isomorphism classes of principal `Γ`-bundles of the characteristic class evaluated on the
fundamental class, divided by the number of automorphisms.  The flat colourings classify the
bundles with chosen points over the vertices, each bundle has `#Γ ^ v` such choices, and the
weight of a colouring is the evaluation of the characteristic class of its bundle.

* `FiniteGauge.dijkgraafWitten_eq_twistedPartitionFunction_orientation`: the state sum is the
  twisted partition function of the oriented triangulation; `…₃` is the form for a cocycle given
  as a function of three arguments.

The sum over the classes of bundles with the characteristic class in place of the action is
`FiniteGauge.dijkgraafWitten_eq_finsum_isoClass`.
-/

universe u v

open CategoryTheory AlgebraicTopology

namespace FiniteGauge

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The Dijkgraaf–Witten state sum of an oriented triangulation, for a `3`-cocycle given as a
function of three arguments, is the partition function of the twisted gauge theory, where the
actions are taken on the fundamental class of the triangulation. -/
theorem dijkgraafWitten_eq_twistedPartitionFunction_orientation₃ [Finite Γ]
    (T : TriangulationB X) (o : T.Orientation 3) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) :
    T.dijkgraafWitten o ω =
      twistedPartitionFunction (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf o :=
  dijkgraafWitten_eq_finsum_isoClass T o hω _ fun _ => rfl

/-- The Dijkgraaf–Witten state sum of an oriented triangulation is the partition function of
the twisted gauge theory, where the actions are taken on the fundamental class of the
triangulation. -/
theorem dijkgraafWitten_eq_twistedPartitionFunction_orientation [Finite Γ]
    (T : TriangulationB X) (o : T.Orientation 3) {ω : (Fin 3 → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) :
    T.dijkgraafWitten o (fun a b c => ω ![a, b, c]) = twistedPartitionFunction ω hω o := by
  have h : (fun g : Fin 3 → Γ => ω ![g 0, g 1, g 2]) = ω := by
    funext g
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [dijkgraafWitten_eq_twistedPartitionFunction_orientation₃ T o hω.isMulCocycle₃B]
  congr 1

end FiniteGauge
