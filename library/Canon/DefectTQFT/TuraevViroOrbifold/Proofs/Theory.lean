/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.Inv.Invariance
import Canon.Lemmas.DefectTQFT.TrivialRT.Functor.Theory

/-!
# The Euler-completed trivial Reshetikhin–Turaev theory exists

The state sums do not see isomorphisms relative to the ends, so they form transfer maps, and
these give the theory.

## Main results

* `DefectTQFT.exists_isStateSumTransfer`: the state sums form transfer maps;
* `DefectTQFT.exists_trivialRTTheory`: the theory exists.
-/

open CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

variable {k : Type u} [Field k]

/-- The state sums form transfer maps. -/
theorem exists_isStateSumTransfer : ∃ K : TransferMaps k, IsStateSumTransfer K :=
  exists_isStateSumTransfer_of_isoRelEnds fun hW hW' h _ _ d d' =>
    stateSumMap_eq_of_isoRelEnds hW hW' h d d'

/-- **The trivial theory exists.** -/
theorem exists_trivialRTTheory :
    ∃ (Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k) (_ : Z.Braided),
      Prebordism.IsTrivialRTTheory Z :=
  let ⟨_, hK⟩ := exists_isStateSumTransfer (k := k)
  exists_trivialRTTheory_of_transfer hK

end DefectTQFT

end
