/-
The number of noncrossing partitions, and of the left divisors of the dual Garside element.
-/
import Canon.Lemmas.Braid.DualSimplesPartition
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Noncrossing partitions and left divisors of `δ`

The noncrossing partitions of `n` points are counted by the Catalan number, and so are the left
divisors of `δ` in the monoid that the band generators generate in the braid group on `n` strands.

## Main results

* `Checks.NoncrossingCount.card_noncrossingPartition`
* `Checks.NoncrossingCount.ncard_leftDivisors_dualGarside`
-/

noncomputable section

namespace Checks.NoncrossingCount

variable {n k l : ℕ}

open scoped Classical in
/-- The last point of the block of `i`. -/
def last (p : Setoid (Fin n)) (i : Fin n) : Fin n :=
  (Finset.univ.filter fun j => p i j).max' ⟨i, by simp⟩

/-- A point lies in one block with the last point of its block. -/
theorem rel_last (p : Setoid (Fin n)) (i : Fin n) : p i (last p i) := by
  classical
  exact (Finset.mem_filter.1 (Finset.max'_mem (Finset.univ.filter fun j => p i j) _)).2

/-- No point of the block of `i` comes after the last one. -/
theorem le_last {p : Setoid (Fin n)} {i j : Fin n} (h : p i j) : j ≤ last p i := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

/-- The point `m` is the last one of the block of `i` exactly when it lies in the block and no point
of the block comes after it. -/
theorem last_eq_iff {p : Setoid (Fin n)} {i m : Fin n} :
    last p i = m ↔ p i m ∧ ∀ j, p i j → j ≤ m := by
  refine ⟨?_, fun h => le_antisymm (h.2 _ (rel_last p i)) (le_last h.1)⟩
  rintro rfl
  exact ⟨rel_last p i, fun j => le_last⟩

/-- Two blocks with the same last point are the same block. -/
theorem last_eq_last {p : Setoid (Fin n)} {i j : Fin n} : last p i = last p j ↔ p i j := by
  refine ⟨fun h => p.trans (rel_last p i) (h ▸ p.symm (rel_last p j)), fun h => ?_⟩
  exact last_eq_iff.2 ⟨p.trans h (rel_last p j), fun m hm => le_last (p.trans (p.symm h) hm)⟩

/-- The points of the first of two partitions, behind a new first point. -/
def inl (l : ℕ) (i : Fin k) : Fin (k + l + 1) :=
  (i.castAdd l).succ

/-- The points of the second of two partitions. -/
def inr (k : ℕ) (j : Fin l) : Fin (k + l + 1) :=
  (j.natAdd k).succ

/-- The last point of each block of the partition `glue p q`. -/
def label (p : Setoid (Fin k)) (q : Setoid (Fin l)) : Fin (k + l + 1) → ℕ :=
  Fin.cases k (Fin.addCases (fun i => inl l (last p i)) fun j => inr k (last q j))

/-- The block of the new first point ends at `k`. -/
theorem label_zero (p : Setoid (Fin k)) (q : Setoid (Fin l)) : label p q 0 = k :=
  rfl

/-- The block of a point of the first partition ends at the same point as before. -/
theorem label_inl (p : Setoid (Fin k)) (q : Setoid (Fin l)) (i : Fin k) :
    label p q (inl l i) = inl l (last p i) := by
  simp [label, inl]

/-- The block of a point of the second partition ends at the same point as before. -/
theorem label_inr (p : Setoid (Fin k)) (q : Setoid (Fin l)) (j : Fin l) :
    label p q (inr k j) = inr k (last q j) := by
  simp [label, inr]

/-- Every point is the new one or a point of one of the two partitions. -/
theorem cases_inl_inr {motive : Fin (k + l + 1) → Prop} (zero : motive 0)
    (left : ∀ i, motive (inl l i)) (right : ∀ j, motive (inr k j)) (x) : motive x :=
  Fin.cases zero (Fin.addCases left right) x

/-- Two partitions side by side behind a new first point, which joins the block of the last point
of the first partition. -/
def glue (p : Setoid (Fin k)) (q : Setoid (Fin l)) : Setoid (Fin (k + l + 1)) :=
  Setoid.ker (label p q)

/-- The points of the first partition are moved by one. -/
theorem val_inl (i : Fin k) : (inl l i : ℕ) = i + 1 := by
  simp [inl]

/-- The points of the second partition are moved by `k + 1`. -/
theorem val_inr (j : Fin l) : (inr k j : ℕ) = k + j + 1 := by
  simp [inr]

/-- A noncrossing partition is glued from the parts before and after the last point of the block of
its first point. -/
theorem glue_comap {r : Setoid (Fin (k + l + 1))} (hr : r.IsNoncrossing)
    (hk : (last r 0 : ℕ) = k) : glue (r.comap (inl l)) (r.comap (inr k)) = r := by
  have h : ∀ x, label (r.comap (inl l)) (r.comap (inr k)) x = last r x := by
    refine cases_inl_inr hk.symm (fun i => ?_) fun j => ?_
    · rw [label_inl, Fin.val_inj, eq_comm, last_eq_iff]
      refine ⟨rel_last (r.comap (inl l)) i, cases_inl_inr (fun _ => Fin.zero_le _) (fun j hj => ?_)
        fun j hj => ?_⟩
      · have := le_last (p := r.comap (inl l)) (i := i) (j := j) hj
        rw [Fin.le_def, val_inl, val_inl]
        omega
      · exfalso
        have h₀ : ¬ r 0 (inr k j) := fun h => by
          have := le_last h
          rw [Fin.le_def, hk, val_inr] at this
          omega
        rcases eq_or_ne (inl l i) (last r 0) with h | h
        · exact h₀ (r.trans (rel_last r 0) (h ▸ hj))
        · refine h₀ (r.trans (hr 0 (inl l i) (last r 0) (inr k j) ?_ ?_ ?_ (rel_last r 0) hj) hj)
          · rw [Fin.lt_def, val_inl]
            exact Nat.succ_pos _
          · refine lt_of_le_of_ne ?_ h
            rw [Fin.le_def, val_inl, hk]
            exact i.2
          · rw [Fin.lt_def, hk, val_inr]
            omega
    · rw [label_inr, Fin.val_inj, eq_comm, last_eq_iff]
      refine ⟨rel_last (r.comap (inr k)) j, cases_inl_inr (fun _ => Fin.zero_le _) (fun i _ => ?_)
        fun i hi => ?_⟩
      · rw [Fin.le_def, val_inl, val_inr]
        omega
      · have := le_last (p := r.comap (inr k)) (i := j) (j := i) hi
        rw [Fin.le_def, val_inr, val_inr]
        omega
  refine Setoid.ext fun x y => ?_
  rw [glue, Setoid.ker_def, h, h, Fin.val_inj, last_eq_last]

/-- The partition `glue p q` restricts to `p` on the points of the first partition. -/
theorem comap_inl_glue (p : Setoid (Fin k)) (q : Setoid (Fin l)) :
    (glue p q).comap (inl l) = p := by
  refine Setoid.ext fun i j => ?_
  rw [Setoid.comap_rel, glue, Setoid.ker_def, label_inl, label_inl, ← last_eq_last, val_inl,
    val_inl, Nat.add_right_cancel_iff, Fin.val_inj]

/-- The partition `glue p q` restricts to `q` on the points of the second partition. -/
theorem comap_inr_glue (p : Setoid (Fin k)) (q : Setoid (Fin l)) :
    (glue p q).comap (inr k) = q := by
  refine Setoid.ext fun i j => ?_
  rw [Setoid.comap_rel, glue, Setoid.ker_def, label_inr, label_inr, ← last_eq_last, val_inr,
    val_inr, Nat.add_right_cancel_iff, Nat.add_left_cancel_iff, Fin.val_inj]

/-- In `glue p q` the block of the first point ends at `k`. -/
theorem last_glue (p : Setoid (Fin k)) (q : Setoid (Fin l)) : (last (glue p q) 0 : ℕ) = k := by
  have h : last (glue p q) 0 = ⟨k, by omega⟩ := by
    refine last_eq_iff.2 ⟨?_, cases_inl_inr (fun _ => Fin.zero_le _) (fun i _ => ?_) fun j hj => ?_⟩
    · have : ∀ x : Fin (k + l + 1), (x : ℕ) = k → label p q x = k := by
        refine cases_inl_inr (fun _ => rfl) (fun i hi => ?_) fun j hj => ?_
        · have := le_last (p.refl i)
          rw [val_inl] at hi
          rw [label_inl, val_inl]
          omega
        · rw [val_inr] at hj
          omega
      exact (this ⟨k, by omega⟩ rfl).symm
    · rw [Fin.le_def, val_inl]
      exact i.2
    · rw [glue, Setoid.ker_def, label_zero, label_inr, val_inr] at hj
      omega
  rw [h]

/-- Two noncrossing partitions side by side, joined to a new first point, are noncrossing. -/
theorem isNoncrossing_glue {p : Setoid (Fin k)} {q : Setoid (Fin l)} (hp : p.IsNoncrossing)
    (hq : q.IsNoncrossing) : (glue p q).IsNoncrossing := by
  have hcases : ∀ x : Fin (k + l + 1), x = 0 ∨ (∃ i, x = inl l i) ∨ ∃ j, x = inr k j :=
    cases_inl_inr (by simp) (by simp) (by simp)
  intro a b c d hab hbc hcd (hac : label p q a = label p q c) (hbd : label p q b = label p q d)
  change label p q a = label p q b
  rcases hcases a with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases hcases b with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    rcases hcases c with rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
    rcases hcases d with rfl | ⟨d, rfl⟩ | ⟨d, rfl⟩ <;>
    simp only [label_zero, label_inl, label_inr, Fin.lt_def, val_inl, val_inr,
      Fin.val_zero] at * <;>
    try omega
  · have hbd' : p b d := last_eq_last.1 (by omega)
    have hbc' : p b c := by
      rcases eq_or_ne d (last p c) with h | h
      · exact p.trans hbd' (h ▸ p.symm (rel_last p c))
      · exact hp b c d (last p c) (by omega) (by omega) (by omega) hbd' (rel_last p c)
    exact hac.trans (by rw [last_eq_last.2 hbc'])
  · rw [last_eq_last.2 (hp a b c d (by omega) (by omega) (by omega) (last_eq_last.1 (by omega))
      (last_eq_last.1 (by omega)))]
  · rw [last_eq_last.2 (hq a b c d (by omega) (by omega) (by omega) (last_eq_last.1 (by omega))
      (last_eq_last.1 (by omega)))]

/-- A noncrossing partition stays noncrossing when it is restricted to some of the points in their
order. -/
theorem isNoncrossing_comap {r : Setoid (Fin n)} (hr : r.IsNoncrossing) {f : Fin k → Fin n}
    (hf : StrictMono f) : (r.comap f).IsNoncrossing :=
  fun _ _ _ _ hab hbc hcd => hr _ _ _ _ (hf hab) (hf hbc) (hf hcd)

/-- The noncrossing partitions of `k + l + 1` points in which the block of the first point ends
at `k` are the pairs of noncrossing partitions of `k` and of `l` points. -/
def glueEquiv (k l : ℕ) : {r : NoncrossingPartition (k + l + 1) // (last r.1 0 : ℕ) = k} ≃
    NoncrossingPartition k × NoncrossingPartition l where
  toFun r := (⟨r.1.1.comap (inl l), isNoncrossing_comap r.1.2 fun i j h => by
      rw [Fin.lt_def, val_inl, val_inl]
      exact Nat.succ_lt_succ h⟩,
    ⟨r.1.1.comap (inr k), isNoncrossing_comap r.1.2 fun i j h => by
      rw [Fin.lt_def, val_inr, val_inr]
      omega⟩)
  invFun p := ⟨⟨glue p.1.1 p.2.1, isNoncrossing_glue p.1.2 p.2.2⟩, last_glue _ _⟩
  left_inv r := Subtype.ext (Subtype.ext (glue_comap r.1.2 r.2))
  right_inv _ := Prod.ext (Subtype.ext (comap_inl_glue _ _)) (Subtype.ext (comap_inr_glue _ _))

/-- A finite set has finitely many partitions. -/
theorem finite_setoid (n : ℕ) : Finite (Setoid (Fin n)) :=
  Finite.of_injective (fun r x y => r x y) fun _ _ h =>
    Setoid.ext fun x y => iff_of_eq (congrFun (congrFun h x) y)

/-- **The noncrossing partitions of `n` points are counted by the Catalan number.** -/
theorem card_noncrossingPartition (n : ℕ) : Nat.card (NoncrossingPartition n) = catalan n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · have : Subsingleton (Setoid (Fin 0)) := ⟨fun _ _ => Setoid.ext fun x => x.elim0⟩
      have : Nonempty (NoncrossingPartition 0) := ⟨⟨⊤, fun a => a.elim0⟩⟩
      rw [catalan_zero, Nat.card_eq_one_iff_unique]
      exact ⟨inferInstance, inferInstance⟩
    · have hcard (k l : ℕ) (h : k + l = n) :
          Nat.card {r : NoncrossingPartition (n + 1) // (last r.1 0 : ℕ) = k} =
            catalan k * catalan l := by
        subst h
        rw [Nat.card_congr (glueEquiv k l), Nat.card_prod, ih k (by omega), ih l (by omega)]
      have := finite_setoid (n + 1)
      rw [catalan_succ, ← Nat.card_congr (Equiv.sigmaFiberEquiv
        fun r : NoncrossingPartition (n + 1) => last r.1 0), Nat.card_sigma]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hcard k (n - k) (by omega)]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun r => Fin.ext_iff)

/-- **The left divisors of `δ` are counted by the Catalan number**: in the monoid generated by the
band generators of the braid group on `n` strands, `δ` has `(2n)! / (n! (n + 1)!)` left divisors. -/
theorem ncard_leftDivisors_dualGarside (n : ℕ) :
    {x | x ∈ Braid.bandSubmonoid n ∧
      ∃ y ∈ Braid.bandSubmonoid n, x * y = Braid.dualGarside n}.ncard = catalan n := by
  have h : {x | x ∈ Braid.bandSubmonoid n ∧
      ∃ y ∈ Braid.bandSubmonoid n, x * y = Braid.dualGarside n} =
        Garside.simples (Braid.bandGenerators n) (Braid.dualGarside n) := by
    refine Set.ext fun x => and_congr_right fun _ =>
      ⟨?_, fun hx => ⟨_, hx, mul_inv_cancel_left _ _⟩⟩
    rintro ⟨y, hy, hxy⟩
    rw [← hxy, inv_mul_cancel_left]
    exact hy
  rw [h]
  rcases n with _ | n
  · have := Braid.BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
    rw [catalan_zero, Set.ncard_eq_one]
    exact ⟨1, Set.eq_singleton_iff_unique_mem.2
      ⟨⟨one_mem _, by rw [Subsingleton.elim (1⁻¹ * _) 1]; exact one_mem _⟩,
        fun _ _ => Subsingleton.elim _ _⟩⟩
  · obtain ⟨e, -⟩ := Braid.DualSimples.exists_equiv_noncrossingPartition n.succ_pos
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, card_noncrossingPartition]

end Checks.NoncrossingCount

end
