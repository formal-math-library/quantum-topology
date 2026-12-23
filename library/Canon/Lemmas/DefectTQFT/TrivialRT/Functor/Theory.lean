/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.UnionValid
import Canon.Lemmas.DefectTQFT.TrivialRT.Functor.Monoidal
import Canon.Lemmas.DefectTQFT.TrivialRT.Functor.Spaces
import Canon.Lemmas.DefectTQFT.TrivialRT.Functor.Transfer
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.StateSum
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.EndRenumber
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.TensorSum
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.Union

/-!
# The trivial theory exists

The state sums of decorated bordisms form a braided monoidal functor on their category, if they
are invariant under isomorphisms relative to the ends.

## Main results

* `DefectTQFT.exists_isStateSumTransfer_of_isoRelEnds`: the transfer maps from this invariance;
* `DefectTQFT.exists_trivialRTTheory_of_transfer`: the theory from transfer maps.
-/

open CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

open Prebordism

variable {k : Type u} [Field k]

/-- The state sums form transfer maps, given their invariance under isomorphisms relative to the
ends. -/
theorem exists_isStateSumTransfer_of_isoRelEnds
    (hinv : ∀ {M N : DefectObj (trivialRTData k)} {W W' : Prebordism M N}, W.IsDecorated →
      W'.IsDecorated → W.IsoRelEnds W' → ∀ {μ : ObjectMarking M.complex}
        {ν : ObjectMarking N.complex} (d : Decoration W.complex W.inMap W.outMap μ ν)
        (d' : Decoration W'.complex W'.inMap W'.outMap μ ν), d.stateSumMap = d'.stateSumMap) :
    ∃ K : TransferMaps k, IsStateSumTransfer K :=
  exists_isStateSumTransfer_of hinv
    (fun hW hV _ _ hr hr' hmid hcap hc hi ho _ _ _ d d' dU =>
      stateSumMap_union_of hinv hW hV hr hr' hmid hcap hc hi ho d d' dU)
    (fun hW hV _ _ _ _ _ _ d d' dT _ _ _ _ _ _ h h' =>
      stateSum_tensor_of hinv hW hV d d' dT h h')
    (fun hf hN _ _ _ _ _ hb d d' => stateSum_renumber hf hN hb d d')

/-- **The trivial theory exists**, given transfer maps that are the state sums. -/
theorem exists_trivialRTTheory_of_transfer {K : TransferMaps k} (hK : IsStateSumTransfer K) :
    ∃ (Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k) (_ : Z.Braided),
      IsTrivialRTTheory Z := by
  have hmark := fun X : DefectObj (trivialRTData k) => nonempty_objectMarking X
  obtain ⟨Z, ι, hinj, hrange, hmap⟩ := exists_functor_of_transfer hK hmark
  obtain ⟨hZ, hε, hμ⟩ := exists_braided_of_transfer hK hmark hinj hrange hmap
  refine ⟨Z, hZ, ι, hinj, fun X μ W d hW => ?_, fun X Y μ ν W d z => ?_, hε, hμ⟩
  · rw [hrange, ← hW, hK.map_eq X X μ μ W d]
  · rw [hmap X Y _ μ ν z, hK.map_eq X Y μ ν W d]

end DefectTQFT

end
