/-
Lemmas only: preimages under invariant maps as invariant subsets.
-/
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Preimages under invariant maps

The preimage of a set under a map invariant under an action is an invariant subset, on which the
group acts continuously when it does on the whole space.

* `MulAction.preimageSubMulAction`, `MulAction.preimageIncl`, `MulAction.preimageMap`.
-/

open Set

namespace MulAction

variable {G E X : Type*} [Group G] [MulAction G E] {p : E → X}

/-- The preimage of a set under an invariant map, as an invariant subset. -/
def preimageSubMulAction (hp : ∀ (g : G) (e : E), p (g • e) = p e) (s : Set X) :
    SubMulAction G E :=
  ⟨p ⁻¹' s, fun g e h => by rwa [mem_preimage, hp]⟩

variable [TopologicalSpace E] [ContinuousConstSMul G E]
  (hp : ∀ (g : G) (e : E), p (g • e) = p e) (s : Set X)

instance continuousConstSMul_preimageSubMulAction :
    ContinuousConstSMul G (preimageSubMulAction hp s) :=
  ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩

/-- The inclusion of a preimage. -/
def preimageIncl : C(preimageSubMulAction hp s, E) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of the preimage of a subset into that of a set. -/
def preimageMap {t : Set X} (h : s ⊆ t) :
    C(preimageSubMulAction hp s, preimageSubMulAction hp t) :=
  ⟨fun x => ⟨x.1, h x.2⟩, continuous_subtype_val.subtype_mk _⟩

end MulAction
