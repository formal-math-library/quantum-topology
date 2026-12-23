import Canon.Lemmas.DiscEmbedding.Grope.CompactRelations
import Canon.Lemmas.DiscEmbedding.Good.CommutatorKer

/-!
# Loops in one component

A subspace which swallows every connected piece of a larger space through its base point has the
same fundamental group there.  So membership in the commutator subgroup of a kernel may be read in
one component.

## Main results

* `DiscEmbedding.bijective_inclusionHom_of_swallows`.
* `DiscEmbedding.mem_commutator_ker_of_swallows`.
-/

open Set
open FundamentalGroup (fromPath)
open scoped commutatorElement unitInterval

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] {S R Y Z : Set M}

/-- A subspace which contains every connected set of `R` through the base point has the group of
`R` there. -/
theorem bijective_inclusionHom_of_swallows (h : S ⊆ R) (y : S)
    (hS : ∀ C ⊆ R, IsPreconnected C → (y : M) ∈ C → C ⊆ S) :
    Function.Bijective (inclusionHom h y) := by
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · induction a using Quotient.inductionOn with | h p => ?_
    induction b using Quotient.inductionOn with | h q => ?_
    obtain ⟨H⟩ := Path.Homotopic.Quotient.exact hab
    have hH : ∀ x, ((H x : R) : M) ∈ S := fun x =>
      hS _ (range_subset_iff.2 fun x => (H x).2) (isPreconnected_range (by fun_prop))
        ⟨(0, 0), by simp; rfl⟩ (mem_range_self x)
    exact Path.Homotopic.Quotient.eq.2 ⟨
      { toFun := fun x => ⟨((H x : R) : M), hH x⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun t => Subtype.ext ((congrArg Subtype.val (H.map_zero_left t)).trans rfl)
        map_one_left := fun t => Subtype.ext ((congrArg Subtype.val (H.map_one_left t)).trans rfl)
        prop' := fun s t ht => Subtype.ext ((congrArg Subtype.val (H.prop' s t ht)).trans rfl) }⟩
  · induction b using Quotient.inductionOn with | h p => ?_
    have hp : ∀ t, ((p t : R) : M) ∈ S := fun t =>
      hS _ (range_subset_iff.2 fun t => (p t).2) (isPreconnected_range (by fun_prop))
        ⟨0, by simp⟩ (mem_range_self t)
    exact ⟨fromPath (Path.Homotopic.Quotient.mk
      { toFun := fun t => ⟨((p t : R) : M), hp t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) }),
      congrArg fromPath (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))⟩

/-- In a subspace `S ⊆ Z` which swallows connected sets of `R` through the base point, `Z` doing
the same in `Y`, the commutator subgroup of the kernel is that of the component. -/
theorem mem_commutator_ker_of_swallows (hSR : S ⊆ R) (hSZ : S ⊆ Z) (hRY : R ⊆ Y) (hZY : Z ⊆ Y)
    (y : S) (hS : ∀ C ⊆ R, IsPreconnected C → (y : M) ∈ C → C ⊆ S)
    (hZ : ∀ C ⊆ Y, IsPreconnected C → (y : M) ∈ C → C ⊆ Z) {g : FundamentalGroup S y}
    (hg : inclusionHom hSR y g ∈
      ⁅(inclusionHom hRY (inclusion hSR y)).ker, (inclusionHom hRY (inclusion hSR y)).ker⁆) :
    g ∈ ⁅(inclusionHom hSZ y).ker, (inclusionHom hSZ y).ker⁆ := by
  have hb := bijective_inclusionHom_of_swallows hSR y hS
  have hle : (inclusionHom hRY (inclusion hSR y)).ker ≤
      (inclusionHom hSZ y).ker.map (inclusionHom hSR y) := by
    intro a ha
    obtain ⟨b, rfl⟩ := hb.2 a
    refine Subgroup.mem_map_of_mem _ (MonoidHom.mem_ker.2 ?_)
    refine (bijective_inclusionHom_of_swallows hZY (inclusion hSZ y) hZ).1 ?_
    rw [map_one, inclusionHom_comp]
    exact (inclusionHom_comp hSR hRY y b).symm.trans ha
  rw [← Subgroup.mem_map_iff_mem hb.1, Subgroup.map_commutator]
  exact Subgroup.commutator_mono hle hle hg

end DiscEmbedding
