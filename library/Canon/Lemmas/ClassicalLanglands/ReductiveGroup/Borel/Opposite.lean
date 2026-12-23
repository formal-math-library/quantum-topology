import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.PositiveSystem

/-!
# Opposite bases

The negatives of the positive roots of a base are the positive roots of another base, whose simple
roots are the negatives of the simple roots.

## Main results

* `RootPairing.Base.mem_support_iff_height`: the simple roots are the roots of height one.
* `RootPairing.Base.exists_opposite`: the opposite base.
-/

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} [Finite ι]
  (b : P.Base)

/-- The simple roots are the roots of height one. -/
theorem mem_support_iff_height {i : ι} : i ∈ b.support ↔ b.height i = 1 := by
  refine ⟨height_one_of_mem_support, fun h ↦ Finset.mem_coe.1 ?_⟩
  rw [b.support_eq_indecomposables]
  refine ⟨b.isPos_iff.2 (by omega), fun j hj m hm hs ↦ ?_⟩
  have := b.height_add hs
  simp only [Set.mem_ofPred_eq, isPos_iff] at hj hm
  omega

/-- **The opposite base**: its positive and its simple roots are the negatives of those of the
given base. -/
theorem exists_opposite [P.IsReduced] :
    ∃ b' : P.Base, (∀ i, b'.IsPos i ↔ ¬ b.IsPos i) ∧
      ∀ i, i ∈ b'.support ↔ P.reflectionPerm i i ∈ b.support := by
  have hneg (i : ι) : b.height (P.reflectionPerm i i) = -b.height i :=
    b.height_reflectionPerm_self i
  have hroot (i : ι) : P.root (P.reflectionPerm i i) = -P.root i := by
    rw [root_reflectionPerm, reflection_apply_self]
  obtain ⟨b', hb'⟩ := exists_base_isPos_iff (P := P) (S := {i | ¬ b.IsPos i})
    (fun i hi j hj m h ↦ by
      have := b.height_add h
      simp only [Set.mem_ofPred_eq, isPos_iff, not_lt] at hi hj ⊢
      omega)
    (fun i ↦ by
      have := b.height_ne_zero i
      simp only [Set.mem_ofPred_eq, isPos_iff, hneg]
      omega)
  replace hb' (i : ι) : b'.IsPos i ↔ ¬ b.IsPos i := hb' i
  refine ⟨b', hb', fun i ↦ ?_⟩
  rw [b.mem_support_iff_height, hneg, ← Finset.mem_coe, b'.support_eq_indecomposables]
  constructor
  · rintro ⟨hi, hdec⟩
    have hi' : ¬ b.IsPos i := (hb' i).1 hi
    by_contra h
    have hpos : b.IsPos (P.reflectionPerm i i) := (IsPos.neg_iff_not b i).2 hi'
    have hn : P.reflectionPerm i i ∉ P.indecomposables {i | b.IsPos i} := by
      rwa [← b.support_eq_indecomposables, Finset.mem_coe, b.mem_support_iff_height, hneg]
    simp only [indecomposables, Set.mem_ofPred_eq, hpos, true_and, not_forall, not_not] at hn
    obtain ⟨j, hj, m, hm, hs⟩ := hn
    refine hdec (P.reflectionPerm j j) ((hb' _).2 fun h' ↦ (IsPos.neg_iff_not b j).1 h' hj)
      (P.reflectionPerm m m) ((hb' _).2 fun h' ↦ (IsPos.neg_iff_not b m).1 h' hm) ?_
    rw [hroot, hroot, ← neg_add, ← hs, hroot, neg_neg]
  · intro h
    refine ⟨(hb' i).2 (by rw [isPos_iff]; omega), fun j hj m hm hs ↦ ?_⟩
    have := b.height_add hs
    have := b.height_ne_zero j
    have := b.height_ne_zero m
    simp only [Set.mem_ofPred_eq, hb', isPos_iff] at hj hm
    omega

end RootPairing.Base
