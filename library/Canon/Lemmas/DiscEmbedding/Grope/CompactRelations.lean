import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Relations of loops live on compact sets

An equality of loops in a space holds already in every subspace containing the loops and the
compact image of one homotopy.  So relations in the complement of the discs survive finger moves
made in thin neighbourhoods of arcs which these compact sets miss.

## Main results

* `DiscEmbedding.inclusionHom`: the homomorphism of an inclusion.
* `DiscEmbedding.exists_isCompact_inclusionHom_eq`: an equality of loops holds on a compact set.
-/

open Set
open FundamentalGroup (fromPath)

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M]

/-- The homomorphism of fundamental groups of an inclusion of subspaces. -/
noncomputable def inclusionHom {T S : Set M} (h : T ⊆ S) (y : T) :
    FundamentalGroup T y →* FundamentalGroup S (inclusion h y) :=
  FundamentalGroup.map (ContinuousMap.inclusion h) y

theorem inclusionHom_comp {T S R : Set M} (h : T ⊆ S) (h' : S ⊆ R) (y : T)
    (a : FundamentalGroup T y) :
    inclusionHom h' (inclusion h y) (inclusionHom h y a) = inclusionHom (h.trans h') y a := by
  induction a using Quotient.inductionOn with | h p => ?_
  rfl

/-- An equality in `S` of two loops of `T` holds in `T` with a compact subset of `S` added. -/
theorem exists_isCompact_inclusionHom_eq {T S : Set M} (h : T ⊆ S) (y : T)
    {a b : FundamentalGroup T y} (hab : inclusionHom h y a = inclusionHom h y b) :
    ∃ K, IsCompact K ∧ K ⊆ S ∧ ∀ (R : Set M) (hR : T ⊆ R), K ⊆ R →
      inclusionHom hR y a = inclusionHom hR y b := by
  induction a using Quotient.inductionOn with | h p => ?_
  induction b using Quotient.inductionOn with | h q => ?_
  obtain ⟨H⟩ := Path.Homotopic.Quotient.exact hab
  refine ⟨range fun x => ((H x : S) : M), isCompact_range (by fun_prop), ?_, fun R hR hK => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (H x).2
  · refine Path.Homotopic.Quotient.eq.2 ⟨
      { toFun := fun x => ⟨((H x : S) : M), hK ⟨x, rfl⟩⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun t => Subtype.ext ((congrArg Subtype.val (H.map_zero_left t)).trans rfl)
        map_one_left := fun t => Subtype.ext ((congrArg Subtype.val (H.map_one_left t)).trans rfl)
        prop' := fun s t ht => Subtype.ext ((congrArg Subtype.val (H.prop' s t ht)).trans rfl) }⟩

end DiscEmbedding
