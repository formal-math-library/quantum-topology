/-
The product of two kernels for two lists of strings, one after the other.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Norm

/-!
# The kernel of a disjoint union

The strings of a first surface are listed before those of a second one. The kernel of the disjoint
union is the product of the kernels, with the sign for moving the second kernel past the states of
the incoming strings of the first surface.

## Main definitions and results

* `ComplementaryLemmas.Clifford.IsJoin`: the strings of the first surface come first.
* `ComplementaryLemmas.Clifford.join`: the kernel of the disjoint union.
* `ComplementaryLemmas.Clifford.act_join_first`, `ComplementaryLemmas.Clifford.act_join_second`: the
  multiplications at the strings of the two surfaces.
-/

open Finset

noncomputable section

namespace ComplementaryLemmas.Clifford

section Order

variable {I I₁ I₂ : Type*} [Fintype I] [LinearOrder I] [Fintype I₁] [LinearOrder I₁] [Fintype I₂]
  [LinearOrder I₂]

/-- The list `I` consists of the list `I₁` and, after it, the list `I₂`. -/
structure IsJoin (e : I₁ ⊕ I₂ ≃ I) : Prop where
  inl_lt : ∀ i k, e (.inl i) < e (.inl k) ↔ i < k
  inr_lt : ∀ i k, e (.inr i) < e (.inr k) ↔ i < k
  lt : ∀ i k, e (.inl i) < e (.inr k)

variable {e : I₁ ⊕ I₂ ≃ I}

/-- The parities of the strings of the first list. -/
def left (e : I₁ ⊕ I₂ ≃ I) (x : I → ZMod 2) : I₁ → ZMod 2 := fun i => x (e (.inl i))

/-- The parities of the strings of the second list. -/
def right (e : I₁ ⊕ I₂ ≃ I) (x : I → ZMod 2) : I₂ → ZMod 2 := fun i => x (e (.inr i))

theorem IsJoin.after_inl (he : IsJoin e) (i : I₁) (x : I → ZMod 2) :
    after (e (.inl i)) x = after i (left e x) + ∑ k, right e x k := by
  rw [after, after, sum_filter, sum_filter, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp only [he.inl_lt, he.lt, if_true]
  rfl

theorem IsJoin.after_inr (he : IsJoin e) (i : I₂) (x : I → ZMod 2) :
    after (e (.inr i)) x = after i (right e x) := by
  rw [after, after, sum_filter, sum_filter, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp only [he.inr_lt, (he.lt _ _).not_gt, if_false, sum_const_zero, zero_add]
  rfl

omit [Fintype I] [Fintype I₁] [Fintype I₂] [LinearOrder I₂] in
theorem left_add_inl (x : I → ZMod 2) (i : I₁) :
    left e (x + Pi.single (e (.inl i)) 1) = left e x + Pi.single i 1 := funext fun k => by
  simp [left, Pi.single_apply]

omit [Fintype I] [Fintype I₁] [LinearOrder I₁] [Fintype I₂] [LinearOrder I₂] in
theorem right_add_inl (x : I → ZMod 2) (i : I₁) :
    right e (x + Pi.single (e (.inl i)) 1) = right e x := funext fun k => by
  simp [right]

omit [Fintype I] [Fintype I₁] [LinearOrder I₁] [Fintype I₂] [LinearOrder I₂] in
theorem left_add_inr (x : I → ZMod 2) (i : I₂) :
    left e (x + Pi.single (e (.inr i)) 1) = left e x := funext fun k => by
  simp [left]

omit [Fintype I] [Fintype I₁] [LinearOrder I₁] [Fintype I₂] in
theorem right_add_inr (x : I → ZMod 2) (i : I₂) :
    right e (x + Pi.single (e (.inr i)) 1) = right e x + Pi.single i 1 := funext fun k => by
  simp [right, Pi.single_apply]

end Order

variable {I I₁ I₂ J J₁ J₂ : Type*} [Fintype I] [LinearOrder I] [Fintype I₁] [LinearOrder I₁]
  [Fintype I₂] [LinearOrder I₂] [Fintype J] [LinearOrder J] [Fintype J₁] [LinearOrder J₁]
  [Fintype J₂] [LinearOrder J₂] (e : I₁ ⊕ I₂ ≃ I) (f : J₁ ⊕ J₂ ≃ J) (δ : ZMod 2)

/-- The product of two kernels, with the sign for moving the second one, of degree `δ`, past the
incoming states of the first one. -/
def join (K₁ : Kernel I₁ J₁) (K₂ : Kernel I₂ J₂) : Kernel I J := fun z =>
  sgn (δ * ∑ i, left e z.1 i) * K₁ (left e z.1, left f z.2) * K₂ (right e z.1, right f z.2)

/-- The sign of the outgoing states of the second surface. -/
def secondSign (K : Kernel I J) : Kernel I J := fun z => sgn (∑ j, right f z.2 j) * K z

variable {e f δ} {K₁ : Kernel I₁ J₁} {K₂ : Kernel I₂ J₂}

omit [Fintype J] [LinearOrder J] [Fintype J₁] [LinearOrder J₁] [LinearOrder J₂] in
theorem actIn_join_inl (he : IsJoin e) (h : ∀ x y, K₂ (x, y) ≠ 0 → ∑ i, x i + ∑ j, y j = δ) (i : I₁)
    (c : Bool) :
    actIn (e (.inl i)) c (join e f δ K₁ K₂) = secondSign f (join e f δ (actIn i c K₁) K₂) := by
  funext ⟨x, y⟩
  rw [actIn_apply, join, secondSign, join, he.after_inl, left_add_inl, right_add_inl, actIn_apply]
  by_cases h0 : K₂ (right e x, right f y) = 0
  · rw [h0, mul_zero, mul_zero, mul_zero, mul_zero]
  · have h1 := h _ _ h0
    have h2 : ∑ k, (left e x + Pi.single i 1 : I₁ → ZMod 2) k = ∑ k, left e x k + 1 := by
      simp [sum_add_distrib]
    have h3 : x (e (.inl i)) = left e x i := rfl
    rw [h2, h3, ← h1]
    simp only [sgn_add, mul_add, add_mul, mul_one]
    have h4 := sgn_mul_self (∑ k, right e x k)
    linear_combination (sgn (after i (left e x)) * sgn (if c then 0 else left e x i) *
      sgn ((∑ i, right e x i) * ∑ i, left e x i) * sgn ((∑ j, right f y j) * ∑ i, left e x i) *
      sgn (∑ j, right f y j) * K₁ (left e x + Pi.single i 1, left f y) *
      K₂ (right e x, right f y)) * h4

omit [Fintype I] [LinearOrder I] [LinearOrder I₁] [Fintype I₂] [LinearOrder I₂] in
theorem actOut_join_inl (hf : IsJoin f) (j : J₁) (c : Bool) :
    actOut (f (.inl j)) c (join e f δ K₁ K₂) = secondSign f (join e f δ (actOut j c K₁) K₂) := by
  funext ⟨x, y⟩
  rw [actOut_apply, join, secondSign, join, hf.after_inl, left_add_inl, right_add_inl, actOut_apply]
  have h3 : y (f (.inl j)) = left f y j := rfl
  rw [h3]
  simp only [sgn_add]
  ring

omit [Fintype J] [LinearOrder J] [Fintype J₁] [LinearOrder J₁] [Fintype J₂] [LinearOrder J₂] in
theorem actIn_join_inr (he : IsJoin e) (i : I₂) (c : Bool) :
    actIn (e (.inr i)) c (join e f δ K₁ K₂) = join e f δ K₁ (actIn i c K₂) := by
  funext ⟨x, y⟩
  rw [actIn_apply, join, join, he.after_inr, left_add_inr, right_add_inr, actIn_apply]
  have h3 : x (e (.inr i)) = right e x i := rfl
  rw [h3]
  ring

omit [Fintype I] [LinearOrder I] [LinearOrder I₁] [Fintype I₂] [LinearOrder I₂] in
theorem actOut_join_inr (hf : IsJoin f) (j : J₂) (c : Bool) :
    actOut (f (.inr j)) c (join e f δ K₁ K₂) = join e f δ K₁ (actOut j c K₂) := by
  funext ⟨x, y⟩
  rw [actOut_apply, join, join, hf.after_inr, left_add_inr, right_add_inr, actOut_apply]
  have h3 : y (f (.inr j)) = right f y j := rfl
  rw [h3]
  ring

/-- The strings of the first surface. -/
def ofFirst (e : I₁ ⊕ I₂ ≃ I) (f : J₁ ⊕ J₂ ≃ J) : I₁ ⊕ J₁ → I ⊕ J :=
  Sum.map (fun i => e (.inl i)) fun j => f (.inl j)

/-- The strings of the second surface. -/
def ofSecond (e : I₁ ⊕ I₂ ≃ I) (f : J₁ ⊕ J₂ ≃ J) : I₂ ⊕ J₂ → I ⊕ J :=
  Sum.map (fun i => e (.inr i)) fun j => f (.inr j)

/-- The multiplications by `ξ` at the strings of the first surface. -/
theorem act_join_first (he : IsJoin e) (hf : IsJoin f)
    (h : ∀ x y, K₂ (x, y) ≠ 0 → ∑ i, x i + ∑ j, y j = δ) (s : I₁ ⊕ J₁) :
    leave (ofFirst e f s) (join e f δ K₁ K₂) = secondSign f (join e f δ (leave s K₁) K₂) ∧
      enter (ofFirst e f s) (join e f δ K₁ K₂) = secondSign f (join e f δ (enter s K₁) K₂) := by
  rcases s with i | j
  · exact ⟨actIn_join_inl he h i true, actIn_join_inl he h i false⟩
  · exact ⟨actOut_join_inl hf j false, actOut_join_inl hf j true⟩

/-- The multiplications by `ξ` at the strings of the second surface. -/
theorem act_join_second (he : IsJoin e) (hf : IsJoin f) (s : I₂ ⊕ J₂) :
    leave (ofSecond e f s) (join e f δ K₁ K₂) = join e f δ K₁ (leave s K₂) ∧
      enter (ofSecond e f s) (join e f δ K₁ K₂) = join e f δ K₁ (enter s K₂) := by
  rcases s with i | j
  · exact ⟨actIn_join_inr he i true, actIn_join_inr he i false⟩
  · exact ⟨actOut_join_inr hf j false, actOut_join_inr hf j true⟩

/-- The parities of the strings of two lists, one after the other. -/
def splitEquiv (e : I₁ ⊕ I₂ ≃ I) : (I → ZMod 2) ≃ (I₁ → ZMod 2) × (I₂ → ZMod 2) :=
  (e.symm.arrowCongr (.refl (ZMod 2))).trans (Equiv.sumArrowEquivProdArrow I₁ I₂ (ZMod 2))

/-- The norm of the product. -/
theorem norm_join : norm (join e f δ K₁ K₂) = norm K₁ * norm K₂ := by
  let E := ((splitEquiv e).prodCongr (splitEquiv f)).trans (Equiv.prodProdProdComm _ _ _ _)
  rw [norm, norm, norm, sum_mul_sum,
    ← Fintype.sum_prod_type' fun z w => K₁ z * K₁ z * (K₂ w * K₂ w),
    ← Equiv.sum_comp E]
  refine sum_congr rfl fun z _ => ?_
  change sgn _ * K₁ (left e z.1, left f z.2) * K₂ (right e z.1, right f z.2) *
    (sgn _ * K₁ (left e z.1, left f z.2) * K₂ (right e z.1, right f z.2)) =
    K₁ (left e z.1, left f z.2) * K₁ (left e z.1, left f z.2) *
      (K₂ (right e z.1, right f z.2) * K₂ (right e z.1, right f z.2))
  have h := sgn_mul_self (δ * ∑ i, left e z.1 i)
  linear_combination (K₁ (left e z.1, left f z.2) * K₁ (left e z.1, left f z.2) *
      (K₂ (right e z.1, right f z.2) * K₂ (right e z.1, right f z.2))) * h

end ComplementaryLemmas.Clifford
