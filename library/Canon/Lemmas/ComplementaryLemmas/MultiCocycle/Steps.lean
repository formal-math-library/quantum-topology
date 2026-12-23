import Canon.Lemmas.ComplementaryLemmas.MultiCocycle.Basic

/-!
# The values of a cocycle at successive vertices

A cocycle in several pairs of vertices of a simplex is determined by its values at pairs of
successive vertices.

## Main results

* `ComplementaryLemmas.MultiCocycle.eq_sum_steps`, `ComplementaryLemmas.MultiCocycle.ext_steps`
-/

universe u

open Function

namespace ComplementaryLemmas.MultiCocycle

variable {A : Type u} [AddCommGroup A] {V : Type} {n k : ℕ}

/-- A cocycle in one pair of vertices is the sum of its values at the successive vertices between
them. -/
theorem eq_sum_of_add {f : Fin (k + 1) → Fin (k + 1) → A} (hf : ∀ x y z, f x z = f x y + f y z)
    {a b : Fin (k + 1)} (h : a ≤ b) :
    f a b = ∑ j : Fin k, if a ≤ j.castSucc ∧ j.succ ≤ b then f j.castSucc j.succ else 0 := by
  have h0 (x) : f x x = 0 := by simpa using hf x x x
  induction b using Fin.induction with
  | zero =>
    obtain rfl : a = 0 := Fin.le_zero_iff.1 h
    rw [h0]
    exact (Finset.sum_eq_zero fun j _ => if_neg fun hj => Fin.not_lt_zero _
      (lt_of_lt_of_le j.castSucc_lt_succ hj.2)).symm
  | succ i ih =>
    rcases h.eq_or_lt with rfl | h
    · rw [h0]
      exact (Finset.sum_eq_zero fun j _ => if_neg fun hj =>
        (lt_of_lt_of_le j.castSucc_lt_succ hj.2).not_ge hj.1).symm
    · have h' : a ≤ i.castSucc := Fin.le_castSucc_iff.2 h
      have hi : f i.castSucc i.succ = ∑ j, if j = i then f j.castSucc j.succ else 0 := by simp
      rw [hf a i.castSucc i.succ, ih h', hi, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : (a ≤ j.castSucc ∧ j.succ ≤ i.succ) ↔
          (a ≤ j.castSucc ∧ j.succ ≤ i.castSucc) ∨ j = i := by
        simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h' ⊢
        omega
      by_cases hj : j = i
      · rw [if_pos hj, if_pos (e.2 (Or.inr hj)), if_neg, zero_add]
        rw [hj]
        exact fun h => (lt_of_lt_of_le i.castSucc_lt_succ h.2).false
      · rw [if_neg hj, add_zero]
        exact if_congr (by rw [e, or_iff_left hj]) rfl rfl

/-- The cocycle in the other pairs of vertices, for a given first pair. -/
def withFirst (c : MultiCocycle A V (n + 1)) (q : V × V) : MultiCocycle A V n :=
  ⟨fun p => c.1 (Fin.cons q p), fun i p x y z => by
    simp only [Fin.cons_update]
    exact c.2 i.succ _ _ _ _⟩

/-- A cocycle in several pairs of vertices is the sum of its values at the pairs of successive
vertices between them. -/
theorem eq_sum_steps (c : MultiCocycle A (Fin (k + 1)) n) {p : Fin n → Fin (k + 1) × Fin (k + 1)}
    (hp : ∀ i, (p i).1 ≤ (p i).2) :
    c.1 p = ∑ τ : Fin n → Fin k, if ∀ i, (p i).1 ≤ (τ i).castSucc ∧ (τ i).succ ≤ (p i).2 then
      c.1 fun i => ((τ i).castSucc, (τ i).succ) else 0 := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique, if_pos fun i => i.elim0]
    exact congrArg c.1 (Subsingleton.elim _ _)
  | succ n ih =>
    have h1 (q : Fin (k + 1) × Fin (k + 1)) :=
      ih (withFirst c q) (p := Fin.tail p) fun i => hp i.succ
    have h2 := eq_sum_of_add (f := fun x y => c.1 (Fin.cons (x, y) (Fin.tail p))) (fun x y z => by
      have h := c.2 0 p x y z
      rw [← Fin.cons_self_tail p] at h
      simpa only [Fin.update_cons_zero] using h) (hp 0)
    change c.1 (Fin.cons (p 0) (Fin.tail p)) = _ at h2
    rw [Fin.cons_self_tail] at h2
    rw [h2, ← (Fin.consEquiv fun _ => Fin k).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show c.1 (Fin.cons (j.castSucc, j.succ) (Fin.tail p)) = _ from h1 _]
    have hc (τ : Fin n → Fin k) : (∀ i : Fin (n + 1),
        (p i).1 ≤ ((Fin.cons j τ : Fin (n + 1) → Fin k) i).castSucc ∧
          ((Fin.cons j τ : Fin (n + 1) → Fin k) i).succ ≤ (p i).2) ↔
        ((p 0).1 ≤ j.castSucc ∧ j.succ ≤ (p 0).2) ∧
          ∀ i, (Fin.tail p i).1 ≤ (τ i).castSucc ∧ (τ i).succ ≤ (Fin.tail p i).2 :=
      Fin.forall_fin_succ
    have he (τ : Fin n → Fin k) : (withFirst c (j.castSucc, j.succ)).1
        (fun i => ((τ i).castSucc, (τ i).succ)) = c.1 fun i =>
          (((Fin.cons j τ : Fin (n + 1) → Fin k) i).castSucc,
            ((Fin.cons j τ : Fin (n + 1) → Fin k) i).succ) :=
      congrArg c.1 (funext fun i => by cases i using Fin.cases <;> rfl)
    simp only [Fin.consEquiv_apply, hc, he]
    split_ifs with h
    · simp only [h, and_self, true_and]
    · simp only [h, false_and, if_false, Finset.sum_const_zero]

/-- A cocycle in several pairs of vertices is determined by its values at pairs of successive
vertices. -/
theorem ext_steps {c d : MultiCocycle A (Fin (k + 1)) n}
    (h : ∀ τ : Fin n → Fin k, c.1 (fun i => ((τ i).castSucc, (τ i).succ)) =
      d.1 fun i => ((τ i).castSucc, (τ i).succ)) : c = d := by
  suffices key : ∀ (s : Finset (Fin n)) (p : Fin n → Fin (k + 1) × Fin (k + 1)),
      (∀ i ∉ s, (p i).1 = 0) → c.1 p = d.1 p from
    Subtype.ext (funext fun p => key Finset.univ p fun i hi => absurd (Finset.mem_univ i) hi)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro p hp
    have hp' (i) : (p i).1 ≤ (p i).2 := (hp i (Finset.notMem_empty i)).trans_le (Fin.zero_le _)
    rw [eq_sum_steps c hp', eq_sum_steps d hp']
    simp only [h]
  | insert i s _ ih =>
    intro p hp
    have hu (y) : c.1 (update p i (0, y)) = d.1 (update p i (0, y)) := ih _ fun j hj => by
      rcases eq_or_ne j i with rfl | hji
      · rw [update_self]
      · rw [update_of_ne hji]
        exact hp j fun hm => (Finset.mem_insert.1 hm).elim hji hj
    have hc := c.2 i p 0 (p i).1 (p i).2
    have hd := d.2 i p 0 (p i).1 (p i).2
    rw [hu, hu, hd, Prod.mk.eta, update_eq_self] at hc
    exact (add_left_cancel hc).symm

end ComplementaryLemmas.MultiCocycle
