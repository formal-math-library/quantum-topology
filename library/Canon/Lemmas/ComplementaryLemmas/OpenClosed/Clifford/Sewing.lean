/-
The composite of two amplitudes of open strings with states in a Clifford algebra.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Kernel

/-!
# Sewing of kernels

Let `K₁` be the kernel of a surface with the strings `I` and `M`, and `K₂` that of a surface with
the strings `M` and `J`. The boundary of the sewn surface runs from string to string of the two
surfaces, and at a string of `M` it goes over to the other surface. If it always comes to a string
of `I` or of `J` in the end, the composite kernel is again the kernel of the sewn surface, with the
same norm. If not, the sewn surface has a boundary circle without strings, and the composite is
zero.

## Main definitions and results

* `ComplementaryLemmas.Clifford.glue`: the composite of two kernels.
* `ComplementaryLemmas.Clifford.follow`: the run of the boundary of the sewn surface.
* `ComplementaryLemmas.Clifford.exists_leave_glue`: the composite has the property of the kernel of the
  sewn surface.
* `ComplementaryLemmas.Clifford.glue_eq_zero`: the case of a boundary circle without strings.
-/

open Finset

noncomputable section

namespace ComplementaryLemmas.Clifford

variable {I J M : Type*} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
  [Fintype M] [LinearOrder M]

/-- The kernel of the composite of two linear maps. -/
def glue (K₁ : Kernel I M) (K₂ : Kernel M J) : Kernel I J :=
  fun z => ∑ y, K₁ (z.1, y) * K₂ (y, z.2)

section Acts

variable (K₁ : Kernel I M) (K₂ : Kernel M J)

omit [Fintype J] [LinearOrder J] in
theorem actIn_glue (i : I) (c : Bool) : actIn i c (glue K₁ K₂) = glue (actIn i c K₁) K₂ := by
  funext ⟨x, z⟩
  rw [actIn_apply, glue, glue, mul_sum]
  exact sum_congr rfl fun y _ => by rw [actIn_apply, mul_assoc]

omit [Fintype I] [LinearOrder I] in
theorem actOut_glue (j : J) (c : Bool) : actOut j c (glue K₁ K₂) = glue K₁ (actOut j c K₂) := by
  funext ⟨x, z⟩
  rw [actOut_apply, glue, glue, mul_sum]
  exact sum_congr rfl fun y _ => by rw [actOut_apply, mul_left_comm]

omit [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J] in
/-- Multiplication at a sewn string can be moved from the first to the second map. -/
theorem glue_actOut (k : M) (c : Bool) : glue (actOut k c K₁) K₂ = glue K₁ (actIn k c K₂) := by
  funext ⟨x, z⟩
  rw [glue, glue, ← Equiv.sum_comp (Equiv.addRight (Pi.single k (1 : ZMod 2)))]
  refine sum_congr rfl fun y _ => ?_
  rw [show Equiv.addRight (Pi.single k (1 : ZMod 2)) y = y + Pi.single k 1 from rfl, actOut_apply,
    actIn_apply, add_assoc y, ← Pi.single_add, add_self, Pi.single_zero, add_zero, after_add,
    after_single, if_neg (lt_irrefl k), add_zero, Pi.add_apply, Pi.single_eq_same, add_assoc (y k),
    add_self, add_zero, mul_assoc, mul_left_comm]

end Acts

section Follow

/-- The two copies of the sewn strings are exchanged. -/
def exchange (I J M : Type*) : Equiv.Perm ((I ⊕ M) ⊕ (M ⊕ J)) where
  toFun := Sum.elim (Sum.elim (fun i => .inl (.inl i)) fun k => .inr (.inl k))
    (Sum.elim (fun k => .inl (.inr k)) fun j => .inr (.inr j))
  invFun := Sum.elim (Sum.elim (fun i => .inl (.inl i)) fun k => .inr (.inl k))
    (Sum.elim (fun k => .inl (.inr k)) fun j => .inr (.inr j))
  left_inv := by rintro ((i | k) | k | j) <;> rfl
  right_inv := by rintro ((i | k) | k | j) <;> rfl

/-- The run of the boundary of the sewn surface: from a string to the next one on the same surface,
and from there over to the other surface if this string is sewn. -/
def follow (π₁ : Equiv.Perm (I ⊕ M)) (π₂ : Equiv.Perm (M ⊕ J)) :
    Equiv.Perm ((I ⊕ M) ⊕ (M ⊕ J)) :=
  (Equiv.sumCongr π₁ π₂).trans (exchange I J M)

/-- The strings of the sewn surface among those of the two surfaces. -/
def outer : I ⊕ J → (I ⊕ M) ⊕ (M ⊕ J) :=
  Sum.map Sum.inl Sum.inr

omit [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J] [Fintype M] [LinearOrder M] in
theorem outer_injective : Function.Injective (outer : I ⊕ J → (I ⊕ M) ⊕ (M ⊕ J)) :=
  Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inr_injective⟩

omit [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J] [Fintype M] [LinearOrder M] in
theorem notMem_range_outer (k : M) : (.inl (.inr k) : (I ⊕ M) ⊕ (M ⊕ J)) ∉ Set.range outer ∧
    (.inr (.inl k) : (I ⊕ M) ⊕ (M ⊕ J)) ∉ Set.range outer := by
  constructor
  · rintro ⟨i | j, h⟩
    · cases h
    · cases h
  · rintro ⟨i | j, h⟩
    · cases h
    · cases h

variable {π₁ : Equiv.Perm (I ⊕ M)} {π₂ : Equiv.Perm (M ⊕ J)} {K₁ : Kernel I M} {K₂ : Kernel M J}

/-- The composite with a multiplication by `ξ` at the end where the boundary leaves a string. -/
def leaveGlue (K₁ : Kernel I M) (K₂ : Kernel M J) : (I ⊕ M) ⊕ (M ⊕ J) → Kernel I J :=
  Sum.elim (fun s => glue (leave s K₁) K₂) fun s => glue K₁ (leave s K₂)

theorem leaveGlue_outer (s : I ⊕ J) : leaveGlue K₁ K₂ (outer s) = leave s (glue K₁ K₂) := by
  rcases s with i | j
  · exact (actIn_glue K₁ K₂ i true).symm
  · exact (actOut_glue K₁ K₂ j false).symm

/-- The run of the boundary does not change the composite with a multiplication. -/
theorem leaveGlue_eq (h₁ : ∀ s, leave s K₁ = enter (π₁ s) K₁)
    (h₂ : ∀ s, leave s K₂ = enter (π₂ s) K₂) (y : (I ⊕ M) ⊕ (M ⊕ J)) :
    (∃ t, follow π₁ π₂ y = outer t ∧ leaveGlue K₁ K₂ y = enter t (glue K₁ K₂)) ∨
      follow π₁ π₂ y ∉ Set.range outer ∧ leaveGlue K₁ K₂ y = leaveGlue K₁ K₂ (follow π₁ π₂ y) := by
  rcases y with s | s
  · have h3 : leaveGlue K₁ K₂ (.inl s) = glue (enter (π₁ s) K₁) K₂ :=
      congrArg (fun K => glue K K₂) (h₁ s)
    have h4 : follow π₁ π₂ (.inl s) = exchange I J M (.inl (π₁ s)) := rfl
    rw [h3, h4]
    rcases π₁ s with i | k
    · exact Or.inl ⟨.inl i, rfl, (actIn_glue K₁ K₂ i false).symm⟩
    · exact Or.inr ⟨(notMem_range_outer k).2, glue_actOut K₁ K₂ k true⟩
  · have h3 : leaveGlue K₁ K₂ (.inr s) = glue K₁ (enter (π₂ s) K₂) :=
      congrArg (fun K => glue K₁ K) (h₂ s)
    have h4 : follow π₁ π₂ (.inr s) = exchange I J M (.inr (π₂ s)) := rfl
    rw [h3, h4]
    rcases π₂ s with k | j
    · exact Or.inr ⟨(notMem_range_outer k).1, (glue_actOut K₁ K₂ k false).symm⟩
    · exact Or.inl ⟨.inr j, rfl, (actOut_glue K₁ K₂ j true).symm⟩

/-- A permutation of a finite set which starts in the set `T` returns to it. -/
theorem exists_return {Y : Type*} [Finite Y] (ρ : Equiv.Perm Y) {T : Set Y} {x : Y} (hx : x ∈ T)
    {P : Y → Prop} (h0 : P x) (hP : ∀ y, P y → ρ y ∉ T → P (ρ y)) : ∃ y, P y ∧ ρ y ∈ T := by
  by_contra! h
  have h1 : ∀ n : ℕ, P ((ρ ^ n) x) := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hP _ ih (h _ ih)
  have h2 := h _ (h1 (orderOf ρ - 1))
  rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (orderOf_pos ρ), pow_orderOf_eq_one]
    at h2
  exact h2 hx

/-- **The property of the kernel of the sewn surface.** The boundary of the sewn surface runs from
the string `s` to a string `t`, and multiplication by `ξ` where it leaves `s` agrees with that where
it enters `t`. A property which is kept on the way holds at the last string before `t`. -/
theorem exists_leave_glue (h₁ : ∀ s, leave s K₁ = enter (π₁ s) K₁)
    (h₂ : ∀ s, leave s K₂ = enter (π₂ s) K₂) (s : I ⊕ J) {P : (I ⊕ M) ⊕ (M ⊕ J) → Prop}
    (h0 : P (outer s)) (hP : ∀ y, P y → follow π₁ π₂ y ∉ Set.range outer → P (follow π₁ π₂ y)) :
    ∃ t y, P y ∧ follow π₁ π₂ y = outer t ∧ leave s (glue K₁ K₂) = enter t (glue K₁ K₂) := by
  obtain ⟨y, ⟨hy, hys⟩, hyT⟩ := exists_return (follow π₁ π₂) (Set.mem_range_self s)
    (P := fun y => P y ∧ leaveGlue K₁ K₂ y = leave s (glue K₁ K₂)) ⟨h0, leaveGlue_outer s⟩
    fun y hy hyT => ⟨hP y hy.1 hyT, by
      rcases leaveGlue_eq h₁ h₂ y with ⟨t, ht, -⟩ | ⟨-, h⟩
      · exact absurd ⟨t, ht.symm⟩ hyT
      · rw [← h, hy.2]⟩
  rcases leaveGlue_eq h₁ h₂ y with ⟨t, ht, h⟩ | ⟨h, -⟩
  · exact ⟨t, y, hy, ht, hys.symm.trans h⟩
  · exact absurd hyT h

omit [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J] in
theorem glue_neg (K₁ : Kernel I M) (K₂ : Kernel M J) : glue K₁ (-K₂) = -glue K₁ K₂ :=
  funext fun _ => (sum_congr rfl fun _ _ => mul_neg _ _).trans (sum_neg_distrib _)

/-- **A boundary circle without strings.** If the boundary of the sewn surface does not come from
some sewn string to a string of the sewn surface, the composite is zero. -/
theorem glue_eq_zero (h₁ : ∀ s, leave s K₁ = enter (π₁ s) K₁)
    (h₂ : ∀ s, leave s K₂ = enter (π₂ s) K₂) {y : (I ⊕ M) ⊕ (M ⊕ J)}
    (hy : ∀ n : ℕ, (follow π₁ π₂ ^ n) y ∉ Set.range outer) : glue K₁ K₂ = 0 := by
  -- a string at which the boundary goes over to the second surface
  obtain ⟨k, hk⟩ : ∃ k, ∀ n : ℕ, (follow π₁ π₂ ^ n) (.inr (.inl k)) ∉ Set.range outer := by
    rcases y with (i | k) | k | j
    · exact absurd ⟨.inl i, rfl⟩ (hy 0)
    · have h3 : follow π₁ π₂ (.inl (.inr k)) = exchange I J M (.inl (π₁ (.inr k))) := rfl
      have h4 := hy 1
      rw [pow_one, h3] at h4
      rcases h5 : π₁ (.inr k) with i | k'
      · exact absurd ⟨.inl i, by rw [h5]; rfl⟩ h4
      · refine ⟨k', fun n => ?_⟩
        have h6 := hy (n + 1)
        rwa [pow_succ, Equiv.Perm.mul_apply, h3, h5] at h6
    · exact ⟨k, hy⟩
    · exact absurd ⟨.inr j, rfl⟩ (hy 0)
  -- the composite with two multiplications, one of them at this string
  let F : (I ⊕ M) ⊕ (M ⊕ J) → Kernel I J := Sum.elim
    (fun s => -glue (leave s K₁) (actIn k true K₂)) fun s => glue K₁ (actIn k true (leave s K₂))
  have hF : F (.inr (.inl k)) = glue K₁ K₂ := congrArg (glue K₁) (actIn_self k K₂)
  have hstep : ∀ w, follow π₁ π₂ w ∉ Set.range outer →
      follow π₁ π₂ w ≠ .inr (.inl k) ∧ F w = F (follow π₁ π₂ w) ∨
      follow π₁ π₂ w = .inr (.inl k) ∧ F w = -glue K₁ K₂ := by
    intro w hw
    rcases w with s | s
    · have h3 : F (.inl s) = -glue (enter (π₁ s) K₁) (actIn k true K₂) :=
        congrArg (fun K => -glue K (actIn k true K₂)) (h₁ s)
      have h4 : follow π₁ π₂ (.inl s) = exchange I J M (.inl (π₁ s)) := rfl
      rw [h4] at hw ⊢
      rw [h3]
      generalize π₁ s = p at hw ⊢
      rcases p with i | k'
      · exact absurd ⟨.inl i, rfl⟩ hw
      · have h5 : -glue (enter (.inr k') K₁) (actIn k true K₂) =
            -glue K₁ (actIn k' true (actIn k true K₂)) := congrArg Neg.neg (glue_actOut _ _ _ _)
        rw [h5]
        by_cases hkk : k' = k
        · subst hkk
          exact Or.inr ⟨rfl, by rw [actIn_self]⟩
        · refine Or.inl ⟨fun e => hkk (Sum.inl_injective (Sum.inr_injective e)), ?_⟩
          rw [actIn_actIn fun e => absurd e hkk, glue_neg, neg_neg]
          rfl
    · have h3 : F (.inr s) = glue K₁ (actIn k true (enter (π₂ s) K₂)) :=
        congrArg (fun K => glue K₁ (actIn k true K)) (h₂ s)
      have h4 : follow π₁ π₂ (.inr s) = exchange I J M (.inr (π₂ s)) := rfl
      rw [h4] at hw ⊢
      rw [h3]
      generalize π₂ s = p at hw ⊢
      rcases p with k' | j
      · refine Or.inl ⟨Sum.inl_ne_inr, ?_⟩
        have h5 : actIn k true (enter (.inl k') K₂) = -actIn k' false (actIn k true K₂) :=
          actIn_actIn (fun _ => Bool.true_eq_false_eq_False) K₂
        rw [h5, glue_neg, ← glue_actOut]
        rfl
      · exact absurd ⟨.inr j, rfl⟩ hw
  obtain ⟨w, ⟨⟨n, rfl⟩, hw⟩, hwk⟩ := exists_return (follow π₁ π₂)
    (Set.mem_singleton (.inr (.inl k) : (I ⊕ M) ⊕ (M ⊕ J)))
    (P := fun w => (∃ n : ℕ, w = (follow π₁ π₂ ^ n) (.inr (.inl k))) ∧ F w = glue K₁ K₂)
    ⟨⟨0, rfl⟩, hF⟩ fun w hw hwk => by
      obtain ⟨⟨n, rfl⟩, hw⟩ := hw
      have h3 : follow π₁ π₂ ((follow π₁ π₂ ^ n) (.inr (.inl k))) =
          (follow π₁ π₂ ^ (n + 1)) (.inr (.inl k)) := by rw [pow_succ', Equiv.Perm.mul_apply]
      refine ⟨⟨n + 1, h3⟩, ?_⟩
      rcases hstep _ (h3 ▸ hk (n + 1)) with ⟨-, h4⟩ | ⟨h4, -⟩
      · rw [← h4, hw]
      · exact absurd h4 hwk
  have h3 : follow π₁ π₂ ((follow π₁ π₂ ^ n) (.inr (.inl k))) =
      (follow π₁ π₂ ^ (n + 1)) (.inr (.inl k)) := by rw [pow_succ', Equiv.Perm.mul_apply]
  rcases hstep _ (h3 ▸ hk (n + 1)) with ⟨h4, -⟩ | ⟨-, h4⟩
  · exact absurd hwk h4
  · exact self_eq_neg.1 (hw.symm.trans h4)

end Follow

end ComplementaryLemmas.Clifford
