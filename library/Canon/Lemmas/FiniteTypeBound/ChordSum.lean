/-
The operator of a word of chord ends, its invariance under rotation and the four-term relation.
-/
import Canon.Lemmas.FiniteTypeBound.GlOperators
import Mathlib.Data.List.Rotate
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Sums over indices of chords

A chord end is a pair of a chord and a side. A word of chord ends goes to the sum, over all ways
to give each chord a pair of indices, of the product of the operators of the matrix units, the
two sides of a chord reading its pair in the two orders. The invariance of the trace form under
commutators makes this sum cyclic and makes it satisfy the four-term relation.

## Main definitions

* `FiniteTypeBound.chordSum`: the operator of a word of chord ends.
* `FiniteTypeBound.IsProper`: each end of each chord stands in the word once.
-/

noncomputable section

namespace FiniteTypeBound

variable {κ κ' ι : Type*}

/-- The pair of indices read at a chord end. -/
def endValue (φ : κ → ι × ι) (x : κ × Bool) : ι × ι := cond x.2 (φ x.1).swap (φ x.1)

/-- The same list of chord ends with the two ends of the chords of a set exchanged. -/
def flipEnd (S : κ → Bool) (x : κ × Bool) : κ × Bool := (x.1, xor (S x.1) x.2)

/-- Each end of each chord stands in the word exactly once. -/
def IsProper [DecidableEq κ] (h : List (κ × Bool)) : Prop := ∀ x, h.count x = 1

/-- Being proper depends on the word up to a permutation. -/
theorem IsProper.perm [DecidableEq κ] {h h' : List (κ × Bool)} (hh : IsProper h)
    (hp : h.Perm h') : IsProper h' := fun x => hp.count_eq x ▸ hh x

/-- A proper word has no repeated end. -/
theorem IsProper.nodup [DecidableEq κ] {h : List (κ × Bool)} (hh : IsProper h) : h.Nodup :=
  List.nodup_iff_count_le_one.mpr fun x => (hh x).le

/-- Two words without repeated ends and with the same chords differ by exchanging the ends of
some chords. -/
theorem exists_flipEnd [DecidableEq κ] {h h' : List (κ × Bool)} (hh : h.Nodup) (hh' : h'.Nodup)
    (heq : h.map Prod.fst = h'.map Prod.fst) : ∃ S : κ → Bool, h' = h.map (flipEnd S) := by
  induction h generalizing h' with
  | nil => exact ⟨fun _ => false, by simpa using heq.symm⟩
  | cons x l ih =>
    rcases h' with - | ⟨y, l'⟩
    · simp at heq
    obtain ⟨a, s⟩ := x
    obtain ⟨a', s'⟩ := y
    simp only [List.map_cons, List.cons.injEq] at heq
    obtain ⟨rfl, heq⟩ := heq
    rw [List.nodup_cons] at hh hh'
    obtain ⟨S, rfl⟩ := ih hh.2 hh'.2 heq
    by_cases ha : a ∈ l.map Prod.fst
    · obtain ⟨⟨a', t⟩, hx, rfl⟩ := List.mem_map.mp ha
      refine ⟨S, ?_⟩
      have ht : t ≠ s := fun h => hh.1 (h ▸ hx)
      have ht' : xor (S a') t ≠ s' := fun h => hh'.1 (by
        rw [← h]
        exact List.mem_map.mpr ⟨(a', t), hx, rfl⟩)
      simp only [List.map_cons, flipEnd, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
      revert ht ht'
      cases s <;> cases t <;> cases s' <;> cases S a' <;> simp
    · refine ⟨Function.update S a (xor s s'), ?_⟩
      simp only [List.map_cons, List.cons.injEq, flipEnd, Function.update_self, Prod.mk.injEq,
        true_and]
      refine ⟨by cases s <;> cases s' <;> rfl, List.map_congr_left fun z hz => ?_⟩
      have hz' : z.1 ≠ a := fun h => ha (h ▸ List.mem_map_of_mem hz)
      simp only [flipEnd, Function.update_of_ne hz']

/-- A sum over all assignments vanishes when it vanishes for the variation at one chord. -/
theorem sum_eq_zero_of_update [Fintype κ] [DecidableEq κ] {V M : Type*} [Fintype V] [Nonempty V]
    [AddCommMonoid M] (G : (κ → V) → M) (c : κ)
    (h : ∀ φ, ∑ v, G (Function.update φ c v) = 0) : ∑ φ, G φ = 0 := by
  rw [← (Equiv.funSplitAt c V).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  refine (Finset.sum_congr rfl fun v _ => ?_).trans
    (h ((Equiv.funSplitAt c V).symm (Classical.arbitrary V, r)))
  congr 1
  funext d
  by_cases hd : d = c
  · subst hd
    simp
  · simp [hd]

/-- The products of the operators of a list, with the commutator with `T` taken at the members of
one class only. -/
def classBracket {α R : Type*} [Ring R] (T : R) (p : α → Bool) (val : α → R) : List α → R
  | [] => 0
  | x :: l => (if p x then ⁅T, val x⁆ else 0) * (l.map val).prod
      + val x * classBracket T p val l

section ClassBracket

variable {α R : Type*} [Ring R] (T : R) (p : α → Bool) (val : α → R)

/-- The class bracket of a concatenation. -/
theorem classBracket_append (l l' : List α) :
    classBracket T p val (l ++ l')
      = classBracket T p val l * (l'.map val).prod
        + (l.map val).prod * classBracket T p val l' := by
  induction l with
  | nil => simp [classBracket]
  | cons x l ih =>
    simp only [List.cons_append, classBracket, ih, List.map_cons, List.prod_cons, List.map_append,
      List.prod_append, add_mul, mul_add, mul_assoc]
    abel

/-- The class bracket vanishes on a list without members of the class. -/
theorem classBracket_eq_zero {l : List α} (h : ∀ x ∈ l, p x = false) :
    classBracket T p val l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [classBracket, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp [h x List.mem_cons_self]

/-- With all members in the class, the class bracket is the commutator with the product. -/
theorem classBracket_true (l : List α) :
    classBracket T (fun _ => true) val l = ⁅T, (l.map val).prod⁆ := by
  induction l with
  | nil => simp [classBracket, Ring.lie_def]
  | cons x l ih =>
    simp only [classBracket, if_pos, ih, Ring.lie_def, List.map_cons, List.prod_cons, sub_mul,
      mul_sub, mul_assoc]
    abel

/-- The class brackets of a partition into classes add up to the commutator. -/
theorem sum_classBracket [Fintype κ] [DecidableEq κ] (cls : α → κ) (l : List α) :
    ∑ c, classBracket T (fun x => cls x == c) val l = ⁅T, (l.map val).prod⁆ := by
  rw [← classBracket_true T val]
  induction l with
  | nil => simp [classBracket]
  | cons x l ih =>
    simp only [classBracket, beq_iff_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    simp [Finset.sum_ite_eq]

end ClassBracket

variable [Fintype ι] [DecidableEq ι]

/-- The matrix unit at a pair of indices. -/
def unitMatrix (v : ι × ι) : Matrix ι ι ℚ := Matrix.single v.1 v.2 1

/-- The operator of the matrix unit at a pair of indices. -/
def unitEnd (v : ι × ι) : Module.End ℚ (MvPolynomial (ι × ι) ℚ) := glEnd (unitMatrix v)

omit [Fintype ι] in
/-- The product of two matrix units. -/
theorem unitMatrix_mul [Fintype ι] (u v : ι × ι) :
    unitMatrix u * unitMatrix v = if u.2 = v.1 then unitMatrix (u.1, v.2) else 0 := by
  by_cases h : u.2 = v.1
  · simp [unitMatrix, h]
  · simp [unitMatrix, h, Matrix.single_mul_single_of_ne]

/-- The trace form is invariant: summed over dual pairs of matrix units, a bracket at one side
cancels the bracket at the other. -/
theorem sum_bilinear_bracket_unit {M : Type*} [AddCommGroup M] [Module ℚ M]
    (G : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ →ₗ[ℚ] M) (u : ι × ι) :
    ∑ v, (G ⁅unitMatrix u, unitMatrix v⁆ (unitMatrix v.swap)
      + G (unitMatrix v) ⁅unitMatrix u, unitMatrix v.swap⁆) = 0 := by
  obtain ⟨a, b⟩ := u
  have hl : ∀ (P : Prop) [Decidable P] (X Y : Matrix ι ι ℚ),
      G (if P then X else 0) Y = if P then G X Y else 0 := fun P _ X Y => by
    split_ifs <;> simp
  have hr : ∀ (P : Prop) [Decidable P] (X Y : Matrix ι ι ℚ),
      G Y (if P then X else 0) = if P then G Y X else 0 := fun P _ X Y => by
    split_ifs <;> simp
  simp only [Ring.lie_def, unitMatrix_mul, map_sub, LinearMap.sub_apply, hl, hr,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Fintype.sum_prod_type, Prod.swap_prod_mk]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.mem_univ, if_true]
  abel

/-- The trace form is invariant, for the operators of matrix units between given operators. -/
theorem sum_bracket_unitEnd (A B C : Module.End ℚ (MvPolynomial (ι × ι) ℚ)) (u : ι × ι) :
    ∑ v, (A * ⁅unitEnd u, unitEnd v⁆ * B * unitEnd v.swap * C
      + A * unitEnd v * B * ⁅unitEnd u, unitEnd v.swap⁆ * C) = 0 := by
  have := sum_bilinear_bracket_unit (LinearMap.mk₂ ℚ (fun X Y => A * glEnd X * B * glEnd Y * C)
    (fun _ _ _ => by simp only [map_add, mul_add, add_mul])
    (fun _ _ _ => by simp only [map_smul, mul_smul_comm, smul_mul_assoc])
    (fun _ _ _ => by simp only [map_add, mul_add, add_mul])
    (fun _ _ _ => by simp only [map_smul, mul_smul_comm, smul_mul_assoc])) u
  simpa [glEnd_lie, unitEnd] using this

/-- The operator read at a chord end. -/
def endOp (φ : κ → ι × ι) (x : κ × Bool) : Module.End ℚ (MvPolynomial (ι × ι) ℚ) :=
  unitEnd (endValue φ x)

/-- The operators read at the two ends of a chord, the sum over its pairs of indices being taken,
are invariant under brackets with a matrix unit. -/
theorem sum_bracket_endOp (A B C : Module.End ℚ (MvPolynomial (ι × ι) ℚ)) (u : ι × ι) (s : Bool) :
    ∑ v, (A * ⁅unitEnd u, unitEnd (cond s v.swap v)⁆ * B * unitEnd (cond s v v.swap) * C
      + A * unitEnd (cond s v.swap v) * B * ⁅unitEnd u, unitEnd (cond s v v.swap)⁆ * C) = 0 := by
  cases s
  · exact sum_bracket_unitEnd A B C u
  · rw [← (Equiv.prodComm ι ι).sum_comp]
    simpa using sum_bracket_unitEnd A B C u

variable [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

/-- The operator of a word of chord ends: the sum over all ways to give each chord a pair of
indices of the product of the matrix units read at the ends. -/
def chordSum (h : List (κ × Bool)) : Module.End ℚ (MvPolynomial (ι × ι) ℚ) :=
  ∑ φ : κ → ι × ι, (h.map (endOp φ)).prod

/-- Renaming the chords by a bijection does not change the operator of a word. -/
theorem chordSum_map_equiv (e : κ ≃ κ') (h : List (κ × Bool)) :
    chordSum (ι := ι) (h.map (Prod.map e id)) = chordSum h := by
  refine (Equiv.sum_comp (e.arrowCongr (Equiv.refl (ι × ι)))
    fun φ => ((h.map (Prod.map e id)).map (endOp φ)).prod).symm.trans ?_
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hv : endOp (e.arrowCongr (Equiv.refl (ι × ι)) φ) ∘ Prod.map e id = endOp φ := by
    funext x
    simp only [Function.comp_apply, endOp, endValue, Equiv.arrowCongr_apply, Prod.map_fst,
      Prod.map_snd, id_eq, Equiv.coe_refl, Equiv.symm_apply_apply]
  rw [List.map_map, hv]

/-- Exchanging the ends of some chords does not change the operator of a word. -/
theorem chordSum_map_flipEnd (S : κ → Bool) (h : List (κ × Bool)) :
    chordSum (ι := ι) (h.map (flipEnd S)) = chordSum h := by
  let E : (κ → ι × ι) ≃ (κ → ι × ι) := Equiv.piCongrRight fun a =>
    cond (S a) (Equiv.prodComm ι ι) (Equiv.refl (ι × ι))
  have hv : ∀ φ, endOp φ ∘ flipEnd S = endOp (E φ) := by
    intro φ
    funext ⟨a, s⟩
    simp only [Function.comp_apply, endOp, endValue, flipEnd, E, Equiv.piCongrRight_apply,
      Pi.map_apply]
    congr 1
    cases S a <;> cases s <;> rfl
  refine (Finset.sum_congr rfl fun φ _ => ?_).trans
    (Equiv.sum_comp E fun φ => (h.map (endOp φ)).prod)
  rw [List.map_map, hv]

/-- The operator of a proper word depends only on the chord of each end. -/
theorem chordSum_congr {h h' : List (κ × Bool)} (hh : h.Nodup) (hh' : h'.Nodup)
    (heq : h.map Prod.fst = h'.map Prod.fst) : chordSum (ι := ι) h = chordSum h' := by
  obtain ⟨S, rfl⟩ := exists_flipEnd hh hh' heq
  rw [chordSum_map_flipEnd]

variable [Nonempty ι]

/-- The four-term relation for the operators of words: the end `x` of one chord moves across the
two ends of the chord `a`. -/
theorem chordSum_fourTerm (P Q R : List (κ × Bool)) (x : κ × Bool) (a : κ) (s : Bool)
    (hx : x.1 ≠ a) (hP : ∀ y ∈ P, y.1 ≠ a) (hQ : ∀ y ∈ Q, y.1 ≠ a) (hR : ∀ y ∈ R, y.1 ≠ a) :
    chordSum (ι := ι) (P ++ x :: (a, s) :: (Q ++ (a, !s) :: R))
      - chordSum (P ++ (a, s) :: x :: (Q ++ (a, !s) :: R))
      + chordSum (P ++ (a, s) :: (Q ++ x :: (a, !s) :: R))
      - chordSum (P ++ (a, s) :: (Q ++ (a, !s) :: x :: R)) = 0 := by
  unfold chordSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine sum_eq_zero_of_update _ a fun φ => ?_
  have hcongr : ∀ v, ∀ L : List (κ × Bool), (∀ y ∈ L, y.1 ≠ a) →
      L.map (endOp (Function.update φ a v)) = L.map (endOp φ) := fun v L hL =>
    List.map_congr_left fun y hy => by simp [endOp, endValue, hL y hy]
  refine (Finset.sum_congr rfl fun v _ => ?_).trans (sum_bracket_endOp (P.map (endOp φ)).prod
    (Q.map (endOp φ)).prod (R.map (endOp φ)).prod (endValue φ x) s)
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, hcongr v P hP,
    hcongr v Q hQ, hcongr v R hR]
  have hxv : endOp (Function.update φ a v) x = unitEnd (endValue φ x) := by
    simp [endOp, endValue, hx]
  have h1 : endOp (Function.update φ a v) (a, s) = unitEnd (cond s v.swap v) := by
    simp [endOp, endValue]
  have h2 : endOp (Function.update φ a v) (a, !s) = unitEnd (cond s v v.swap) := by
    cases s <;> simp [endOp, endValue]
  rw [hxv, h1, h2]
  simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
  abel

omit [Fintype κ] in
/-- A word of distinct ends in which both ends of a chord occur splits at them. -/
theorem exists_split_ends {R : List (κ × Bool)} (hR : R.Nodup) {c : κ} (h₀ : (c, false) ∈ R)
    (h₁ : (c, true) ∈ R) :
    ∃ (t : Bool) (A B C : List (κ × Bool)), R = A ++ (c, t) :: (B ++ (c, !t) :: C) ∧
      (∀ y ∈ A, y.1 ≠ c) ∧ (∀ y ∈ B, y.1 ≠ c) ∧ ∀ y ∈ C, y.1 ≠ c := by
  have key : ∀ t : Bool, (c, t) ∈ R → ∀ L L', R = L ++ (c, t) :: L' → (c, !t) ∈ L' →
      ∃ (t : Bool) (A B C : List (κ × Bool)), R = A ++ (c, t) :: (B ++ (c, !t) :: C) ∧
        (∀ y ∈ A, y.1 ≠ c) ∧ (∀ y ∈ B, y.1 ≠ c) ∧ ∀ y ∈ C, y.1 ≠ c := by
    intro t _ A L' hL hmem
    obtain ⟨B, C, rfl⟩ := List.append_of_mem hmem
    refine ⟨t, A, B, C, hL, ?_⟩
    rw [hL] at hR
    have h₁ := (List.nodup_cons.mp (List.nodup_middle.mp hR)).1
    rw [show A ++ (c, t) :: (B ++ (c, !t) :: C) = (A ++ (c, t) :: B) ++ (c, !t) :: C by simp] at hR
    have h₂ := (List.nodup_cons.mp (List.nodup_middle.mp hR)).1
    simp only [List.mem_append, List.mem_cons, not_or] at h₁ h₂
    refine ⟨?_, ?_, ?_⟩ <;>
    · rintro ⟨d, u⟩ hy rfl
      cases t <;> cases u <;> simp_all
  obtain ⟨A, L', hL⟩ := List.append_of_mem h₀
  by_cases h : (c, true) ∈ L'
  · exact key false h₀ A L' hL h
  · obtain ⟨B, C, rfl⟩ : ∃ B C, A = B ++ (c, true) :: C := by
      refine List.append_of_mem ?_
      rw [hL] at h₁
      simpa [h] using h₁
    exact key true h₁ B (C ++ (c, false) :: L') (by simp [hL]) (by simp)

/-- The operator of a proper word does not change when the first end is moved to the back. -/
theorem chordSum_rotate_one {x : κ × Bool} {R : List (κ × Bool)} (h : IsProper (x :: R)) :
    chordSum (ι := ι) (R ++ [x]) = chordSum (x :: R) := by
  obtain ⟨a, s⟩ := x
  have hnd : R.Nodup ∧ (a, s) ∉ R := ⟨(List.nodup_cons.mp h.nodup).2, (List.nodup_cons.mp h.nodup).1⟩
  have hmem : ∀ y, y ≠ (a, s) → y ∈ R := fun y hy => by
    have := List.count_pos_iff.mp (lt_of_lt_of_eq Nat.zero_lt_one (h y).symm)
    simpa [hy] using this
  symm
  rw [← sub_eq_zero]
  unfold chordSum
  rw [← Finset.sum_sub_distrib]
  have hlie : ∀ φ : κ → ι × ι, (((a, s) :: R).map (endOp φ)).prod - ((R ++ [(a, s)]).map (endOp φ)).prod
      = ∑ c, classBracket (endOp φ (a, s)) (fun y => y.1 == c) (endOp φ) R := fun φ => by
    rw [sum_classBracket, Ring.lie_def]
    simp
  rw [Finset.sum_congr rfl fun φ _ => hlie φ, Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c = a
  · subst hc
    obtain ⟨A, B, hR⟩ := List.append_of_mem (hmem (c, !s) (by simp))
    have hno : ∀ y ∈ A ++ B, y.1 ≠ c := by
      intro y hy hyc
      have h₁ := hR ▸ hnd.1
      have h₂ := hR ▸ hnd.2
      have h₃ := (List.nodup_cons.mp (List.nodup_middle.mp h₁)).1
      have h₄ : (c, s) ∉ A ++ B := fun h' => h₂ (by
        simp only [List.mem_append, List.mem_cons] at h' ⊢
        tauto)
      have hy' : y = (c, s) ∨ y = (c, !s) := by
        obtain ⟨d, t⟩ := y
        cases s <;> cases t <;> simp_all
      rcases hy' with rfl | rfl
      · exact h₄ hy
      · exact h₃ hy
    refine sum_eq_zero_of_update _ c fun φ => ?_
    have hcongr : ∀ v, ∀ L : List (κ × Bool), (∀ y ∈ L, y.1 ≠ c) →
        L.map (endOp (Function.update φ c v)) = L.map (endOp φ) := fun v L hL =>
      List.map_congr_left fun y hy => by simp [endOp, endValue, hL y hy]
    have hA : ∀ y ∈ A, y.1 ≠ c := fun y hy => hno y (List.mem_append_left _ hy)
    have hB : ∀ y ∈ B, y.1 ≠ c := fun y hy => hno y (List.mem_append_right _ hy)
    have hterm : ∀ v, classBracket (endOp (Function.update φ c v) (c, s)) (fun y => y.1 == c)
        (endOp (Function.update φ c v)) R
          = (A.map (endOp φ)).prod * ⁅unitEnd (cond s v.swap v), unitEnd (cond s v v.swap)⁆
            * (B.map (endOp φ)).prod := by
      intro v
      rw [hR, classBracket_append, classBracket, classBracket_eq_zero _ _ _ fun y hy => by
        simpa using hA y hy, classBracket_eq_zero _ _ _ fun y hy => by simpa using hB y hy]
      cases s <;> simp [endOp, endValue, hcongr v A hA, hcongr v B hB, mul_assoc]
    rw [Finset.sum_congr rfl fun v _ => hterm v]
    have hanti : ∀ S : Module.End ℚ (MvPolynomial (ι × ι) ℚ), S = -S → S = 0 := fun S hS => by
      have h2 : (2 : ℚ) • S = 0 := by
        rw [two_smul]
        nth_rewrite 2 [hS]
        exact add_neg_cancel S
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    refine hanti _ ?_
    conv_lhs => rw [← (Equiv.prodComm ι ι).sum_comp]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases s <;> simp [Ring.lie_def, mul_sub, sub_mul]
  · obtain ⟨t, A, B, C, hR, hA, hB, hC⟩ :=
      exists_split_ends hnd.1 (hmem (c, false) (by simp [hc])) (hmem (c, true) (by simp [hc]))
    refine sum_eq_zero_of_update _ c fun φ => ?_
    have hcongr : ∀ v, ∀ L : List (κ × Bool), (∀ y ∈ L, y.1 ≠ c) →
        L.map (endOp (Function.update φ c v)) = L.map (endOp φ) := fun v L hL =>
      List.map_congr_left fun y hy => by simp [endOp, endValue, hL y hy]
    refine (Finset.sum_congr rfl fun v _ => ?_).trans (sum_bracket_endOp (A.map (endOp φ)).prod
      (B.map (endOp φ)).prod (C.map (endOp φ)).prod (endValue φ (a, s)) t)
    have h0 : endOp (Function.update φ c v) (a, s) = unitEnd (endValue φ (a, s)) := by
      simp [endOp, endValue, Ne.symm hc]
    have h1 : endOp (Function.update φ c v) (c, t) = unitEnd (cond t v.swap v) := by
      simp [endOp, endValue]
    have h2 : endOp (Function.update φ c v) (c, !t) = unitEnd (cond t v v.swap) := by
      cases t <;> simp [endOp, endValue]
    rw [hR, classBracket_append, classBracket, classBracket_append, classBracket,
      classBracket_eq_zero _ _ _ fun y hy => by simpa using hA y hy,
      classBracket_eq_zero _ _ _ fun y hy => by simpa using hB y hy,
      classBracket_eq_zero _ _ _ fun y hy => by simpa using hC y hy]
    simp [h0, h1, h2, hcongr v A hA, hcongr v B hB, hcongr v C hC, mul_assoc, mul_add]

/-- The operator of a proper word does not change when the word is rotated. -/
theorem chordSum_rotate {h : List (κ × Bool)} (hh : IsProper h) (n : ℕ) :
    chordSum (ι := ι) (h.rotate n) = chordSum h := by
  induction n generalizing h with
  | zero => rw [List.rotate_zero]
  | succ n ih =>
    rcases h with - | ⟨x, R⟩
    · simp
    · rw [List.rotate_cons_succ, ih (hh.perm (List.perm_append_singleton x R).symm),
        chordSum_rotate_one hh]

end FiniteTypeBound

end
