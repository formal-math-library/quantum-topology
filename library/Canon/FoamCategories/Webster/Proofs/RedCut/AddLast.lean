/-
A strand at the right end modulo the cut ideal.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.Strands

/-!
# Adding a last strand modulo the cut ideal

A strand added at the right end takes a black first strand to one and a dot on a red strand to one,
so it descends to the quotients by the cut ideals.

## Main definitions

* `FloerLinks.Webster.RedCut.cutAddLast`: the map of the quotients.

## Main statements

* `FloerLinks.Webster.RedCut.addLast_mem_cutIdeal`: the ideal goes into the ideal.
-/

noncomputable section

universe u v

open Canon.KLR Canon.KLR.SizeAlgebra
open scoped Classical

namespace FloerLinks.Webster.RedCut

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {red : Set I} {n : ℕ}

/-- The dot on a red strand with a strand added at the right is a multiple of that dot. -/
theorem addLast_redDots (c r : I) :
    ∃ y, addLast P n c (redDots P n r) = redDots P (n + 1) r * y := by
  refine ⟨∑ t : List.Vector I n, if r ∈ t.1 then E P (t.1 ++ [c]) else 0, ?_⟩
  conv_lhs => rw [← mul_one (redDots P n r), ← sum_E, Finset.mul_sum, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [redDots_mul_E]
  split_ifs with hr
  · have hlt : t.1.idxOf r < n := by simpa [t.2] using List.idxOf_lt_length_of_mem hr
    rw [redDots_mul_E, List.idxOf_append_of_mem hr, map_mul, addLast_E c t.2, addLast_apply,
      addStrand_X hlt, mul_assoc, colour_mul_E, if_pos (by simp [t.2])]
  · rw [X_eq_zero ((List.idxOf_eq_length hr).trans t.2).ge, zero_mul, map_zero, mul_zero]

/-- **A strand added at the right end keeps the cut ideal.** -/
theorem addLast_mem_cutIdeal (c : I) {r : SizeAlgebra P n} (hr : r ∈ cutIdeal P red n) :
    addLast P n c r ∈ cutIdeal P red (n + 1) := by
  refine cutIdeal_induction (motive := fun r => addLast P n c r ∈ cutIdeal P red (n + 1))
    ?_ ?_ ?_ hr
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy
    rw [map_add]; exact add_mem hx hy
  · intro u g hg s
    rw [map_mul, map_mul]
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_)
    obtain rfl | ⟨r, hr, rfl⟩ := hg
    · rw [addLast_apply]
      exact Ideal.mul_mem_right _ _ (cyclotomicIdeal_le_cutIdeal
        (addStrand_mem_cyclotomicIdeal bottom_mem_cyclotomicIdeal))
    · obtain ⟨y, hy⟩ := addLast_redDots (P := P) (n := n) c r
      rw [hy]
      exact Ideal.mul_mem_right _ _
        (mem_cutIdeal_of_generator (Set.mem_insert_of_mem _ ⟨r, hr, rfl⟩))

variable (P red n) in
/-- The strand of colour `c` added at the right end, modulo the cut ideals. -/
def cutAddLast (c : I) : CutAlgebra P red n →ₙ+* CutAlgebra P red (n + 1) where
  toFun := Submodule.liftQ ((cutIdeal P red n).restrictScalars k)
    (((Ideal.Quotient.mkₐ k (cutIdeal P red (n + 1))).toLinearMap ∘ₗ
      LinearMap.mulRight k (colour P n c)) ∘ₗ (addStrand P n).toLinearMap)
    fun r hr => (Ideal.Quotient.eq_zero_iff_mem.2 (addLast_mem_cutIdeal c hr))
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' a b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    show cutMap P red (n + 1) (addLast P n c (a * b)) =
      cutMap P red (n + 1) (addLast P n c a) * cutMap P red (n + 1) (addLast P n c b)
    rw [map_mul, map_mul]

/-- The added strand on a class. -/
theorem cutAddLast_cutMap (c : I) (r : SizeAlgebra P n) :
    cutAddLast P red n c (cutMap P red n r) = cutMap P red (n + 1) (addLast P n c r) :=
  rfl

end FloerLinks.Webster.RedCut

end
