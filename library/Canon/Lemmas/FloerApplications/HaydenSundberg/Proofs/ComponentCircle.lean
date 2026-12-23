/-
Each component alone of the placed cores has commutative group.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairFraming
import Canon.Lemmas.FloerApplications.HaydenSundberg.RoundCircleGroup
import Canon.Lemmas.FloerApplications.HaydenSundberg.SplitKilling

/-!
# The components of the placed cores

A link in the class of either pair of placed cores is isotopic to two round circles, so each of
its components alone is a round circle up to isotopy and its complement has commutative group.

## Main results

* `FarFloer.HaydenSundberg.fundamentalGroup_complementOf_singleton_comm_of_isRoundedBy`.
-/

open Set Knot Knot.PolygonChain Kirby.DualHandles
open scoped Manifold

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- **A component of the placed cores has commutative group**: in the complement of either
component alone of a link in the class of either pair of placed cores, loops commute. -/
theorem fundamentalGroup_complementOf_singleton_comm_of_isRoundedBy {L : Link 𝓘(ℝ, E3) E3 2}
    (hL : IsRoundedBy (polyLink 2 (200000 : ℝ)⁻¹ bandMovedCores) L ∨
      IsRoundedBy (polyLink 2 (200000 : ℝ)⁻¹ archMovedTriangles) L) (i : Fin 2)
    (a : L.complementOf {i}) (g g' : FundamentalGroup (L.complementOf {i}) a) :
    g * g' = g' * g := by
  obtain ⟨C, R, M, hR, hM, hiso⟩ := exists_roundPair_isotopicB (L := L) (by rwa [one_div])
  suffices key : ∀ U, (L.component i).complementOf Finset.univ = U →
      ∀ (a : U) (g g' : FundamentalGroup U a), g * g' = g' * g from
    key _ (complementOf_component L i) a g g'
  rintro U rfl a g g'
  refine fundamentalGroup_complementOf_comm_of_isotopicB (c := C i) hR (hiso.component i) ?_
    a g g'
  ext v
  rw [← hM i]
  simp only [Link.carrier, mem_iUnion, Fin.exists_fin_one]
  exact Iff.rfl

end FarFloer.HaydenSundberg

end
