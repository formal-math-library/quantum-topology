/-
Finitely many plumbings can be listed.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyPlan
import Mathlib.Data.Set.Finite.Basic

/-!
# Lists of plumbings

Finitely many plumbings, none its own reversal, form a list of plumbings: reversal is then a
map of the index set without fixed index.

## Main results

* `DiscEmbedding.CopyInput.exists_plumbingList`.
-/

namespace DiscEmbedding

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E]

/-- **Finitely many plumbings, none its own reversal, can be listed.** -/
theorem CopyInput.exists_plumbingList (A : CopyInput G E) (hfin : A.pairs.Finite)
    (hne : ∀ s ∈ A.pairs, revSite s ≠ s) : Nonempty (PlumbingList A) := by
  classical
  have := hfin.fintype
  let e := (Fintype.equivFin A.pairs).symm
  have hrev : ∀ s ∈ A.pairs, revSite s ∈ A.pairs := fun ⟨k, x, k', y, g, b⟩ hs =>
    A.rev_mem k x k' y g b hs
  refine ⟨{
    n := Fintype.card A.pairs
    site := fun i => (e i).1
    rev := fun i => e.symm ⟨revSite (e i).1, hrev _ (e i).2⟩
    site_mem := fun i => (e i).2
    surj := fun s hs => ⟨e.symm ⟨s, hs⟩, by rw [Equiv.apply_symm_apply]⟩
    site_inj := Subtype.val_injective.comp e.injective
    site_rev := fun i => by rw [Equiv.apply_symm_apply]
    rev_ne := fun i h => hne _ (e i).2 ?_ }⟩
  have h' := congrArg (fun j => (e j).1) h
  beta_reduce at h'
  rwa [Equiv.apply_symm_apply] at h'

end DiscEmbedding
