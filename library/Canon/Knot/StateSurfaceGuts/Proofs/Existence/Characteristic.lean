/-
A characteristic submanifold exists once some fibred submanifold absorbs all the others.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Normal
import Canon.Lemmas.FurtherTheory.Manifold3.FibredComponents
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# A characteristic submanifold exists

A characteristic submanifold exists as soon as one fibred submanifold absorbs every other one, and
this may be tested on the normal ones.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_isCharacteristicSubmanifold_of_engulfing`: existence from
  normal position and engulfing.
-/

open Set Topology Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- **A characteristic submanifold exists** when fibred submanifolds can be made normal against
the discs and one fibred submanifold engulfs all the normal ones. -/
theorem DiscSystem.exists_isCharacteristicSubmanifold_of_engulfing {X : Type} [TopologicalSpace X]
    [T2Space X] {P : Set X} (hX : IsPared P)
    (hP : IsIncompressiblePair P) {m : ℕ} {D : DiscSystem P m} {C₀ : Set X}
    (h₀ : D.IsNormalFibred C₀)
    (hnormal : ∀ C', IsFibredSubmanifold P C' →
      ∃ h, KeepsSet P h ∧ D.IsNormalFibred (h 1 '' C'))
    (hengulf : ∀ C', D.IsNormalFibred C' → ∃ h, KeepsSet P h ∧ h 1 '' C' ⊆ C₀) :
    ∃ C, IsCharacteristicSubmanifold P C := by
  have := hX.connectedSpace
  have := TopManifold.IsTopologicalManifold.locallyPathConnectedSpace hX.isManifold
  refine exists_isCharacteristicSubmanifold_of_absorbing hP h₀.isFibred fun C' hC' => ?_
  obtain ⟨g, hg, hgn⟩ := hnormal C' hC'
  obtain ⟨h, hh, hhC⟩ := hengulf _ hgn
  exact isIsotopicInto_trans (hg.isIsotopicInto subset_rfl) (hh.isIsotopicInto hhC)

end SkeinStructure.Guts

end
