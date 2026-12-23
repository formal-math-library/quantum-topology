import Canon.BorderedFloer.TypeDStructure

/-!
# The tensor power of an algebra over its ground ring

The ground ring of a bordered algebra is spanned by orthogonal idempotents with sum `1`.  A tensor
power of the algebra over it is the tensor power over the field with two elements in which an
idempotent may be moved from a factor to the next one.  In it every element is the class of exactly
one combination of tensors `a₀ ⊗ ⋯ ⊗ aₙ` with `aⱼ ∈ ιⱼ A ιⱼ₊₁`.

## Main results

* `BorderedFloer.GroundedDGA.isCompl_composableTensors`
* `BorderedFloer.TypeDStructure.iterate_mem_composableTensors`
-/

open Function PiTensorProduct Submodule
open scoped TensorProduct

noncomputable section

namespace BorderedFloer

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]

namespace GroundedDGA

variable (D : GroundedDGA A I) (n : ℕ)

/-- The relations of the tensor power over the ground ring: an idempotent on the right of a factor
may be moved to the left of the next one. -/
def groundRelations : Submodule (ZMod 2) (⨂[ZMod 2] _ : Fin (n + 1), A) :=
  span (ZMod 2) {x | ∃ (a : Fin (n + 1) → A) (j : Fin n) (i : I),
    x = tprod (ZMod 2) (update a j.castSucc (a j.castSucc * D.ι i)) -
      tprod (ZMod 2) (update a j.succ (D.ι i * a j.succ))}

/-- The span of the composable tensors: each factor ends with the idempotent with which the next
one begins. -/
def composableTensors : Submodule (ZMod 2) (⨂[ZMod 2] _ : Fin (n + 1), A) :=
  span (ZMod 2) {x | ∃ (a : Fin (n + 1) → A) (s : Fin (n + 2) → I),
    (∀ j, D.ι (s j.castSucc) * a j * D.ι (s j.succ) = a j) ∧ x = tprod (ZMod 2) a}

variable {D} in
theorem ι_mul_ι_self (i : I) : D.ι i * D.ι i = D.ι i := (D.ι_mul_ι i i).trans (if_pos rfl)

variable {D} in
theorem ι_mul_ι_of_ne {i j : I} (h : i ≠ j) : D.ι i * D.ι j = 0 := (D.ι_mul_ι i j).trans (if_neg h)

theorem groundRelations_sup_composableTensors :
    D.groundRelations n ⊔ D.composableTensors n = ⊤ := by
  refine top_le_iff.1 (span_tprod_eq_top.ge.trans (span_le.2 ?_))
  rintro _ ⟨a, rfl⟩
  have ha : a = fun j => ∑ p : I × I, D.ι p.1 * a j * D.ι p.2 := funext fun j => by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, D.sum_ι, mul_one, one_mul]
  rw [ha, MultilinearMap.map_sum]
  refine sum_mem fun f _ => ?_
  set b : Fin (n + 1) → A := fun j => D.ι (f j).1 * a j * D.ι (f j).2 with hb
  have hb1 : ∀ j, D.ι (f j).1 * b j = b j := fun j => by
    rw [hb]
    simp only [← mul_assoc, ι_mul_ι_self]
  have hb2 : ∀ j, b j * D.ι (f j).2 = b j := fun j => by
    rw [hb]
    simp only [mul_assoc, ι_mul_ι_self]
  by_cases h : ∀ j : Fin n, (f j.castSucc).2 = (f j.succ).1
  · have hs : ∀ j : Fin (n + 1), (Fin.snoc (fun j => (f j).1) (f (Fin.last n)).2 :
        Fin (n + 2) → I) j.succ = (f j).2 := fun j => by
      induction j using Fin.lastCases with
      | last => exact Fin.snoc_last _ _
      | cast j => exact (congrArg _ (Fin.succ_castSucc j)).trans ((Fin.snoc_castSucc _ _ _).trans
          (h j).symm)
    refine mem_sup_right (subset_span ⟨b, Fin.snoc (fun j => (f j).1) (f (Fin.last n)).2,
      fun j => ?_, rfl⟩)
    rw [hs, Fin.snoc_castSucc, hb1, hb2]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    refine mem_sup_left (subset_span ⟨b, j, (f j.castSucc).2, ?_⟩)
    rw [hb2, update_eq_self, ← hb1 j.succ, ← mul_assoc, ι_mul_ι_of_ne hj, zero_mul,
      MultilinearMap.map_update_zero, sub_zero]

theorem disjoint_composableTensors : Disjoint (D.groundRelations n) (D.composableTensors n) := by
  let P : (⨂[ZMod 2] _ : Fin (n + 1), A) →ₗ[ZMod 2] ⨂[ZMod 2] _ : Fin (n + 1), A :=
    ∑ s : Fin (n + 2) → I, PiTensorProduct.map fun j =>
      LinearMap.mulLeft (ZMod 2) (D.ι (s j.castSucc)) ∘ₗ LinearMap.mulRight _ (D.ι (s j.succ))
  have hP : ∀ a : Fin (n + 1) → A, P (tprod (ZMod 2) a) = ∑ s : Fin (n + 2) → I,
      tprod (ZMod 2) fun j => D.ι (s j.castSucc) * (a j * D.ι (s j.succ)) := fun a => by
    simp only [P, LinearMap.sum_apply, PiTensorProduct.map_tprod]
    rfl
  have h0 : ∀ x ∈ D.groundRelations n, P x = 0 := fun x hx => by
    refine span_le (p := LinearMap.ker P).2 ?_ hx
    rintro _ ⟨a, j, i, rfl⟩
    refine LinearMap.mem_ker.2 ((map_sub P _ _).trans (sub_eq_zero.2 ?_))
    rw [hP, hP]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hcd : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ).ne
    have hs : j.castSucc.succ = j.succ.castSucc := Fin.succ_castSucc j
    rcases eq_or_ne (s j.succ.castSucc) i with h | h
    · refine congrArg _ (funext fun k => ?_)
      rcases eq_or_ne k j.castSucc with rfl | hk
      · rw [update_self, update_of_ne hcd, hs, h, mul_assoc, ι_mul_ι_self]
      · rcases eq_or_ne k j.succ with rfl | hk'
        · rw [update_self, update_of_ne hcd.symm, h]
          simp only [← mul_assoc, ι_mul_ι_self]
        · rw [update_of_ne hk, update_of_ne hk']
    · rw [MultilinearMap.map_coord_zero _ j.castSucc, MultilinearMap.map_coord_zero _ j.succ]
      · rw [update_self, mul_assoc, ← mul_assoc, ι_mul_ι_of_ne h, zero_mul]
      · rw [update_self, hs, mul_assoc, ι_mul_ι_of_ne h.symm, mul_zero, mul_zero]
  have h1 : ∀ x ∈ D.composableTensors n, P x = x := fun x hx => by
    refine LinearMap.eqOn_span (g := LinearMap.id) ?_ hx
    rintro _ ⟨a, s, hs, rfl⟩
    refine (hP a).trans ((Finset.sum_eq_single s (fun t _ ht => ?_) fun h =>
      absurd (Finset.mem_univ s) h).trans ?_)
    · obtain ⟨r, hr⟩ := ne_iff.1 ht
      induction r using Fin.lastCases with
      | last =>
        refine MultilinearMap.map_coord_zero _ (Fin.last n) ?_
        rw [← hs, mul_assoc, Fin.succ_last, ι_mul_ι_of_ne hr.symm, mul_zero, mul_zero]
      | cast j =>
        refine MultilinearMap.map_coord_zero _ j ?_
        rw [← hs, mul_assoc, mul_assoc, ← mul_assoc, ι_mul_ι_of_ne hr, zero_mul]
    · exact congrArg _ (funext fun j => (mul_assoc _ _ _).symm.trans (hs j))
  exact disjoint_def.2 fun x hx hx' => (h1 x hx').symm.trans (h0 x hx)

/-- **The composable tensors are the tensor power over the ground ring.** -/
theorem isCompl_composableTensors : IsCompl (D.groundRelations n) (D.composableTensors n) :=
  ⟨D.disjoint_composableTensors n, codisjoint_iff.2 (D.groundRelations_sup_composableTensors n)⟩

end GroundedDGA

theorem TypeDStructure.iterate_mem_composableTensors {D : GroundedDGA A I} (N : TypeDStructure D)
    (n : ℕ) (x y : N.Gen) : N.iterate (n + 1) x y ∈ D.composableTensors n := by
  refine sum_mem fun w _ => ?_
  split_ifs with h
  · exact subset_span ⟨_, fun j => N.idem (w j), fun j => N.idem_mul_δ_mul_idem _ _, rfl⟩
  · exact zero_mem _

end BorderedFloer
