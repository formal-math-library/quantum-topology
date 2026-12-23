import Canon.CobordismLow.Structured.Proofs.Cuts.Chain
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.PreorderExhaustion

/-!
# The cut chains with a shrinkable condition form a contractible nerve

They are exhausted by the chains over the ends of finitely many of them, and over finitely many
ends every chain is joined to one chain of atoms.  This is what inserting cuts in one direction
needs: the chains of cuts which are regular and leave slabs with a condition monotone in the slab
satisfy the hypothesis.

## Main results

* `CobordismLow.Cuts.isContractible_nerve`.
-/

open CategoryTheory Canon

namespace CobordismLow.Cuts

variable {V : Set CutChain} {OK : ℚ × ℚ → Prop}

/-- The nerve of a nonempty set of cut chains with a shrinkable condition is weakly
contractible. -/
theorem isContractible_nerve (hV : IsShrinkable V OK) (hne : V.Nonempty) :
    IsContractibleSSet (nerve V) := by
  classical
  have : Nonempty V := hne.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat V
  let E : ℕ → Finset ℚ := fun N => (Finset.range (N + 1)).biUnion fun k => (e k).1.ends
  let G : ℕ → Set V := fun N => {S | S.1.ends ⊆ E N}
  have hE : Monotone E := fun M N h =>
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.succ_le_succ h))
  have hG : Monotone G := fun M N h S hS => Finset.Subset.trans hS (hE h)
  have hmem : ∀ N k, k ≤ N → e k ∈ G N := fun N k h =>
    Finset.subset_biUnion_of_mem (fun j => (e j).1.ends) (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  refine isContractible_nerve_of_exhaustion hG (fun S => ?_) (p₀ := e 0) (hmem 0 0 le_rfl)
    fun N => ?_
  · obtain ⟨k, rfl⟩ := he S
    exact ⟨k, hmem k k le_rfl⟩
  let toFunctor : (Over V (E N) →o Over V (E N)) → (G N ⥤ G (N + 1)) := fun g =>
    Monotone.functor (f := fun x : G N =>
      (⟨⟨(g ⟨x.1.1, x.1.2, x.2⟩).1, (g ⟨x.1.1, x.1.2, x.2⟩).2.1⟩,
        Finset.Subset.trans (g ⟨x.1.1, x.1.2, x.2⟩).2.2 (hE N.le_succ)⟩ : G (N + 1)))
      fun x y h => g.monotone (a := ⟨x.1.1, x.1.2, x.2⟩) (b := ⟨y.1.1, y.1.2, y.2⟩) h
  have key : ∀ {g g' : Over V (E N) →o Over V (E N)}, Relation.EqvGen Comparable g g' →
      Relation.EqvGen HasNatTrans (toFunctor g) (toFunctor g') := by
    intro g g' h
    induction h with
    | rel x y h =>
      exact Relation.EqvGen.rel _ _ ⟨{
        app := fun f => homOfLE (h ⟨f.1.1, f.1.2, f.2⟩)
        naturality := fun _ _ _ => Subsingleton.elim _ _ }⟩
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'
  exact key (exists_zigzag_const hV ⟨(e 0).1, (e 0).2, hmem N 0 (Nat.zero_le N)⟩)

end CobordismLow.Cuts
