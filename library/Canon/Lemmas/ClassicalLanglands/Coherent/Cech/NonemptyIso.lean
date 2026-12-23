import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.FinsetComplex

/-!
# Ordered complexes depend only on the nonempty subsets

Two systems on the finite subsets of a finite linear order which are isomorphic on the nonempty
subsets, naturally in them, have isomorphic ordered complexes.

## Main results

* `CategoryTheory.FinsetComplex.isoOfNonempty`
-/

universe w v u

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.FinsetComplex

variable {ι : Type w} [LinearOrder ι] [Fintype ι] {C : Type u} [Category.{v} C] [Preadditive C]
  [HasFiniteProducts C] {G G' : Finset ι ⥤ C}
  (α : ∀ s : Finset ι, s.Nonempty → (G.obj s ≅ G'.obj s))

omit [LinearOrder ι] [Preadditive C] in
/-- The component in one degree of the isomorphism. -/
def isoOfNonemptyX (n : ℕ) : obj G n ≅ obj G' n :=
  Limits.Pi.mapIso fun s => α s.1 (Finset.card_pos.1 (by rw [s.2]; exact n.succ_pos))

omit [LinearOrder ι] in
theorem isoOfNonemptyX_hom_proj {n : ℕ} {s : Finset ι} (hs : s.card = n + 1) (h : s.Nonempty) :
    (isoOfNonemptyX α n).hom ≫ proj G' n s = proj G n s ≫ (α s h).hom := by
  simp [isoOfNonemptyX, proj, hs]

/-- Systems isomorphic on the nonempty subsets have isomorphic complexes. -/
def isoOfNonempty (hα : ∀ ⦃s t : Finset ι⦄ (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t),
    trans G h ≫ (α t ht).hom = (α s hs).hom ≫ trans G' h) : complex G ≅ complex G' :=
  HomologicalComplex.Hom.isoOfComponents (isoOfNonemptyX α) fun n m hnm => by
    obtain rfl : n + 1 = m := hnm
    rw [complex_d, complex_d]
    refine hom_ext G' fun t ht => ?_
    have ht' : t.Nonempty := Finset.card_pos.1 (by rw [ht]; exact Nat.succ_pos _)
    change (((isoOfNonemptyX α n).hom : obj G n ⟶ obj G' n) ≫ d G' n) ≫ proj G' (n + 1) t =
      (d G n ≫ ((isoOfNonemptyX α (n + 1)).hom : obj G (n + 1) ⟶ obj G' (n + 1))) ≫
        proj G' (n + 1) t
    rw [Category.assoc, Category.assoc, d_proj G' n ht, isoOfNonemptyX_hom_proj α ht ht',
      ← Category.assoc, d_proj G n ht, Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hcard : (t.erase i).card = n + 1 := by rw [Finset.card_erase_of_mem hi, ht]; rfl
    have hs : (t.erase i).Nonempty := Finset.card_pos.1 (by rw [hcard]; exact Nat.succ_pos _)
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, ← Category.assoc,
      isoOfNonemptyX_hom_proj α hcard hs, Category.assoc, Category.assoc, hα hs ht']

end CategoryTheory.FinsetComplex

end
