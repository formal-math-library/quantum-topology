/-
The quotient by the cut ideal turned upside down.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.Ideal

/-!
# Diagrams modulo the cut ideal turned upside down

The reflection of the diagrams fixes the generators of the cut ideal, hence the quotient is
isomorphic to its opposite by a map that fixes every sequence idempotent.

## Main statements

* `FloerLinks.Webster.RedCut.exists_cutFlip`: the isomorphism.
-/

noncomputable section

universe u v

open Canon.KLR Canon.KLR.SizeAlgebra MulOpposite
open scoped Classical

namespace FloerLinks.Webster.RedCut

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {red : Set I} {n : ℕ}

omit [Fintype I] in
/-- The reflection fixes the dot on a red strand. -/
theorem reflect_redDots (r : I) : reflect P n (redDots P n r) = redDots P n r := funext fun ν => by
  rw [reflect_apply, redDots, map_sum, Finset.unop_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, unop_mul, reflection_x, reflection_e, unop_op, unop_op, x_mul_e]

/-- The reflection keeps the cut ideal. -/
theorem reflect_mem_cutIdeal {r : SizeAlgebra P n} (hr : r ∈ cutIdeal P red n) :
    reflect P n r ∈ cutIdeal P red n := by
  refine cutIdeal_induction (motive := fun r => reflect P n r ∈ cutIdeal P red n) ?_ ?_ ?_ hr
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy
    rw [map_add]; exact add_mem hx hy
  · intro u g hg s
    have hfix : reflect P n g = g := by
      obtain rfl | ⟨r, -, rfl⟩ := hg
      exacts [reflect_bottom _, reflect_redDots r]
    rw [reflect_mul, reflect_mul, hfix]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (mem_cutIdeal_of_generator hg))

variable (P red n) in
/-- The reflection of the quotient, as a map to the opposite ring. -/
def cutFlip : CutAlgebra P red n →+* (CutAlgebra P red n)ᵐᵒᵖ :=
  Ideal.Quotient.lift (cutIdeal P red n)
    { toFun := fun r => op (cutMap P red n (reflect P n r))
      map_one' := by rw [reflect_one, cutMap_one, op_one]
      map_mul' := fun r s => by rw [reflect_mul, map_mul, op_mul]
      map_zero' := by rw [map_zero, map_zero, op_zero]
      map_add' := fun r s => by rw [map_add, map_add, op_add] }
    fun r hr => congrArg op (cutMap_eq_zero.2 (reflect_mem_cutIdeal hr))

/-- The reflection on a class. -/
theorem cutFlip_cutMap (r : SizeAlgebra P n) :
    cutFlip P red n (cutMap P red n r) = op (cutMap P red n (reflect P n r)) :=
  Ideal.Quotient.lift_mk _ _ _

/-- The reflection of the quotient is its own inverse. -/
theorem cutFlip_cutFlip (a : CutAlgebra P red n) :
    (cutFlip P red n (cutFlip P red n a).unop).unop = a := by
  obtain ⟨r, rfl⟩ := cutMap_surjective a
  rw [cutFlip_cutMap, unop_op, cutFlip_cutMap, reflect_reflect, unop_op]

/-- The reflection fixes the idempotent of any set of sequences. -/
theorem cutFlip_cornerIdem (O : Set (List I)) :
    cutFlip P red n (cutMap P red n (cornerIdem P n O)) =
      op (cutMap P red n (cornerIdem P n O)) := by
  rw [cutFlip_cutMap, reflect_cornerIdem]

variable (P red n) in
/-- **The quotient turned upside down**: an isomorphism with the opposite ring that fixes the
sequences and is its own inverse. -/
theorem exists_cutFlip : ∃ φ : CutAlgebra P red n ≃+* (CutAlgebra P red n)ᵐᵒᵖ,
    (∀ l : List I, φ (cutMap P red n (E P l)) = op (cutMap P red n (E P l))) ∧
    (∀ O : Set (List I), φ (cutMap P red n (cornerIdem P n O)) =
      op (cutMap P red n (cornerIdem P n O))) ∧
    ∀ a, (φ (φ a).unop).unop = a :=
  ⟨{ cutFlip P red n with
      invFun := fun a => (cutFlip P red n a.unop).unop
      left_inv := cutFlip_cutFlip
      right_inv := fun a => unop_injective (cutFlip_cutFlip a.unop) },
    fun l => (cutFlip_cutMap (E P l)).trans (by rw [reflect_E]),
    cutFlip_cornerIdem, cutFlip_cutFlip⟩

end FloerLinks.Webster.RedCut

end
