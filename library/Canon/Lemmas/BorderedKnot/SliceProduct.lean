/-
The product of pure elements of the algebra of a slice of a bordered knot diagram.
-/
import Canon.Lemmas.BorderedKnot.SliceStates

/-!
# Products of pure elements

A pure element of the algebra of a slice is fixed by its two states, the doubled weight of its
monomial in the `U_t`, and the set of exterior generators `C_j` dividing it.  The product of two
pure elements is a pure element or zero (`none`): weights add, the exterior sets are united when
they are disjoint, and the result is dropped when its weight vanishes.  The product is
associative, because vanishing weights form an ideal, and the partial derivatives in the exterior
generators satisfy the Leibniz rule.

## Main results

* `BorderedKnot.SlicePure.mulOption_assoc`: associativity.
* `BorderedKnot.SlicePure.deriv_mul_left`, `BorderedKnot.SlicePure.deriv_mul_right`,
  `BorderedKnot.SlicePure.deriv_mul_both`: the Leibniz rule, one exterior generator at a time.
* `BorderedKnot.SlicePure.deriv_comm`: the partial derivatives commute.
-/

namespace BorderedKnot

open SliceState

/-- The data of a pure element: its left and right states, the doubled weight of its monomial and
the exterior generators dividing it. -/
structure SlicePure where
  /-- The left state. -/
  left : Finset ℕ
  /-- The right state. -/
  right : Finset ℕ
  /-- The doubled weight of the monomial part. -/
  weight : ℕ → ℕ
  /-- The exterior generators dividing the element. -/
  gens : Finset ℕ

namespace SlicePure

open Classical in
/-- The element itself, unless its weight vanishes. -/
noncomputable def keep (m : ℕ) (p : SlicePure) : Option SlicePure :=
  if Vanishes m p.left p.right p.weight then none else some p

open Classical in
/-- The product of two pure elements. -/
noncomputable def mul (m : ℕ) (p q : SlicePure) : Option SlicePure :=
  if p.right = q.left ∧ Disjoint p.gens q.gens then
    keep m ⟨p.left, q.right, fun t => p.weight t + q.weight t, p.gens ∪ q.gens⟩
  else none

/-- The doubled weight with one full turn more at `j`. -/
def raise (j : ℕ) (W : ℕ → ℕ) : ℕ → ℕ :=
  fun t => W t + if t = j then 2 else 0

open Classical in
/-- The derivative in the exterior generator `C_j`. -/
noncomputable def deriv (m j : ℕ) (p : SlicePure) : Option SlicePure :=
  if j ∈ p.gens then keep m ⟨p.left, p.right, raise j p.weight, p.gens.erase j⟩ else none

/-- The states have the same size inside the slice, and the weight is at least the minimal
weight between them. -/
structure IsPure (m : ℕ) (p : SlicePure) : Prop where
  left_le : ∀ a ∈ p.left, a ≤ m
  right_le : ∀ a ∈ p.right, a ≤ m
  card_eq : p.left.card = p.right.card
  min_le : ∀ t, |countFrom p.left t - countFrom p.right t| ≤ p.weight t

variable {m : ℕ} {p q r : SlicePure}

/-- Admissibility is kept by raising the weight. -/
theorem IsPure.raise (hp : IsPure m p) (j : ℕ) (J : Finset ℕ) :
    IsPure m ⟨p.left, p.right, SlicePure.raise j p.weight, J⟩ where
  left_le := hp.left_le
  right_le := hp.right_le
  card_eq := hp.card_eq
  min_le t := (hp.min_le t).trans (by simp only [SlicePure.raise]; push_cast; split <;> omega)

/-- Admissibility is kept by composing. -/
theorem IsPure.comp (hp : IsPure m p) (hq : IsPure m q) (h : p.right = q.left) (J : Finset ℕ) :
    IsPure m ⟨p.left, q.right, fun t => p.weight t + q.weight t, J⟩ where
  left_le := hp.left_le
  right_le := hq.right_le
  card_eq := hp.card_eq.trans (h ▸ hq.card_eq)
  min_le t := by
    refine (abs_sub_le _ (countFrom p.right t) _).trans ?_
    have h1 := hp.min_le t
    have h2 := h ▸ hq.min_le t
    push_cast
    exact add_le_add h1 h2

/-- A composite with a vanishing first factor vanishes. -/
theorem vanishes_comp_left (hp : IsPure m p) (hq : IsPure m q) (h : p.right = q.left)
    (hv : Vanishes m p.left p.right p.weight) :
    Vanishes m p.left q.right fun t => p.weight t + q.weight t :=
  hv.add_right hp.left_le hp.right_le hp.card_eq hp.min_le (h ▸ hq.min_le)

/-- A composite with a vanishing second factor vanishes. -/
theorem vanishes_comp_right (hp : IsPure m p) (hq : IsPure m q) (h : p.right = q.left)
    (hv : Vanishes m q.left q.right q.weight) :
    Vanishes m p.left q.right fun t => p.weight t + q.weight t :=
  hv.add_left hq.left_le hq.right_le hq.card_eq (h ▸ hp.min_le) hq.min_le

/-- A product is admissible. -/
theorem IsPure.of_mul (hp : IsPure m p) (hq : IsPure m q) (h : mul m p q = some r) :
    IsPure m r := by
  classical
  unfold mul keep at h
  split_ifs at h with h1 h2
  cases h
  exact hp.comp hq h1.1 _

/-- The product is associative on admissible elements. -/
theorem mulOption_assoc (hp : IsPure m p) (hq : IsPure m q) (hr : IsPure m r) :
    (mul m p q).bind (fun u => mul m u r) = (mul m q r).bind (fun u => mul m p u) := by
  classical
  unfold mul keep
  by_cases hpq : p.right = q.left
  · by_cases hqr : q.right = r.left
    · have hpqr := hp.comp hq hpq p.gens
      have hqr' := hq.comp hr hqr q.gens
      have v1 := vanishes_comp_left hpqr hr hqr
      have v2 := vanishes_comp_right hp hqr' hpq
      have hadd : (fun t => p.weight t + q.weight t + r.weight t) =
          fun t => p.weight t + (q.weight t + r.weight t) := funext fun t => add_assoc _ _ _
      simp only at v1 v2
      rw [hadd] at v1
      simp only [hpq, hqr, true_and]
      by_cases d1 : Disjoint p.gens q.gens <;> by_cases d2 : Disjoint q.gens r.gens <;>
        by_cases n1 : Vanishes m p.left r.left (fun t => p.weight t + q.weight t) <;>
        by_cases n2 : Vanishes m q.left r.right (fun t => q.weight t + r.weight t) <;>
        by_cases n : Vanishes m p.left r.right (fun t => p.weight t + (q.weight t + r.weight t)) <;>
        by_cases d3 : Disjoint p.gens r.gens <;>
        simp_all [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.union_assoc]
    · simp only [hqr, false_and, if_false, Option.bind_none]
      split_ifs <;> simp [hqr]
  · simp only [hpq, false_and, if_false, Option.bind_none]
    split_ifs <;> simp [hpq]

/-- The partial derivatives commute. -/
theorem deriv_comm (hp : IsPure m p) (i j : ℕ) :
    (deriv m i p).bind (deriv m j) = (deriv m j p).bind (deriv m i) := by
  classical
  by_cases hij : i = j
  · subst hij; rfl
  have hw : raise j (raise i p.weight) = raise i (raise j p.weight) :=
    funext fun t => add_right_comm _ _ _
  have mono : ∀ (a b : ℕ), Vanishes m p.left p.right (raise a p.weight) →
      Vanishes m p.left p.right (raise b (raise a p.weight)) := by
    intro a b h
    have := h.add_right (z := p.right) (W' := fun t => if t = b then 2 else 0)
      hp.left_le hp.right_le hp.card_eq (hp.raise a p.gens).min_le
      (fun t => by simp; split <;> omega)
    exact this
  unfold deriv keep
  by_cases hi : i ∈ p.gens <;> by_cases hj : j ∈ p.gens <;>
    by_cases n1 : Vanishes m p.left p.right (raise i p.weight) <;>
    by_cases n2 : Vanishes m p.left p.right (raise j p.weight) <;>
    simp [hi, hj, n1, n2, hij, Ne.symm hij, Finset.erase_right_comm, hw]
  · exact hw ▸ mono i j n1
  · exact mono j i n2

/-- Leibniz rule at a generator of the first factor alone. -/
theorem deriv_mul_left (hp : IsPure m p) (hq : IsPure m q) {j : ℕ} (hj : j ∈ p.gens)
    (hj' : j ∉ q.gens) :
    (mul m p q).bind (deriv m j) = (deriv m j p).bind (fun u => mul m u q) := by
  classical
  unfold mul deriv keep
  by_cases h : p.right = q.left
  · have hd : Disjoint (p.gens.erase j) q.gens ↔ Disjoint p.gens q.gens := by
      conv_rhs => rw [← Finset.insert_erase hj, Finset.disjoint_insert_left]
      simp [hj']
    have hw : (fun t => raise j p.weight t + q.weight t) =
        raise j fun t => p.weight t + q.weight t := funext fun t => add_right_comm _ _ _
    have v1 := vanishes_comp_left (hp.raise j p.gens) hq h
    have v2 : Vanishes m p.left q.right (fun t => p.weight t + q.weight t) →
        Vanishes m p.left q.right (raise j fun t => p.weight t + q.weight t) := fun hv =>
      hv.add_right (z := q.right) (W' := fun t => if t = j then 2 else 0)
        hp.left_le hq.right_le (hp.comp hq h p.gens).card_eq (hp.comp hq h p.gens).min_le
        (fun t => by simp; split <;> omega)
    simp only at v1
    rw [hw] at v1
    by_cases d : Disjoint p.gens q.gens <;>
      by_cases n1 : Vanishes m p.left p.right (raise j p.weight) <;>
      by_cases n : Vanishes m p.left q.right (fun t => p.weight t + q.weight t) <;>
      by_cases n' : Vanishes m p.left q.right (raise j fun t => p.weight t + q.weight t) <;>
      simp_all [Finset.erase_union_distrib]
  · simp only [h, false_and, if_false, Option.bind_none, hj, if_true]
    split_ifs <;> simp [h]

/-- Leibniz rule at a generator of the second factor alone. -/
theorem deriv_mul_right (hp : IsPure m p) (hq : IsPure m q) {j : ℕ} (hj : j ∉ p.gens)
    (hj' : j ∈ q.gens) :
    (mul m p q).bind (deriv m j) = (deriv m j q).bind (fun u => mul m p u) := by
  classical
  unfold mul deriv keep
  by_cases h : p.right = q.left
  · have hd : Disjoint p.gens (q.gens.erase j) ↔ Disjoint p.gens q.gens := by
      conv_rhs => rw [← Finset.insert_erase hj', Finset.disjoint_insert_right]
      simp [hj]
    have hw : (fun t => p.weight t + raise j q.weight t) =
        raise j fun t => p.weight t + q.weight t := funext fun t => (add_assoc _ _ _).symm
    have v1 := vanishes_comp_right hp (hq.raise j q.gens) h
    have v2 : Vanishes m p.left q.right (fun t => p.weight t + q.weight t) →
        Vanishes m p.left q.right (raise j fun t => p.weight t + q.weight t) := fun hv =>
      hv.add_right (z := q.right) (W' := fun t => if t = j then 2 else 0)
        hp.left_le hq.right_le (hp.comp hq h p.gens).card_eq (hp.comp hq h p.gens).min_le
        (fun t => by simp; split <;> omega)
    simp only at v1
    rw [hw] at v1
    by_cases d : Disjoint p.gens q.gens <;>
      by_cases n1 : Vanishes m q.left q.right (raise j q.weight) <;>
      by_cases n : Vanishes m p.left q.right (fun t => p.weight t + q.weight t) <;>
      by_cases n' : Vanishes m p.left q.right (raise j fun t => p.weight t + q.weight t) <;>
      simp_all [Finset.erase_union_distrib]
  · simp only [h, false_and, if_false, Option.bind_none, hj', if_true]
    split_ifs <;> simp [h]

/-- At a generator of both factors the two terms of the Leibniz rule agree, so they cancel in
characteristic two; the product itself is zero. -/
theorem deriv_mul_both {j : ℕ} (hj : j ∈ p.gens) (hj' : j ∈ q.gens) (hp : IsPure m p)
    (hq : IsPure m q) :
    mul m p q = none ∧
      (deriv m j p).bind (fun u => mul m u q) = (deriv m j q).bind (fun u => mul m p u) := by
  classical
  have hnd : ¬ Disjoint p.gens q.gens := fun h => Finset.disjoint_left.1 h hj hj'
  refine ⟨if_neg (by simp [hnd]), ?_⟩
  unfold mul deriv keep
  by_cases h : p.right = q.left
  · have hd : Disjoint (p.gens.erase j) q.gens ↔ Disjoint p.gens (q.gens.erase j) :=
      Finset.disjoint_erase_comm
    have he : p.gens.erase j ∪ q.gens = p.gens ∪ q.gens.erase j := by
      ext a; simp only [Finset.mem_union, Finset.mem_erase]; grind
    have hw : (fun t => raise j p.weight t + q.weight t) =
        fun t => p.weight t + raise j q.weight t := funext fun t => by simp [raise]; omega
    have v1 := vanishes_comp_left (hp.raise j p.gens) hq h
    have v2 := vanishes_comp_right hp (hq.raise j q.gens) h
    simp only at v1 v2
    rw [hw] at v1
    by_cases d : Disjoint p.gens (q.gens.erase j) <;>
      by_cases n1 : Vanishes m p.left p.right (raise j p.weight) <;>
      by_cases n2 : Vanishes m q.left q.right (raise j q.weight) <;>
      by_cases n : Vanishes m p.left q.right (fun t => p.weight t + raise j q.weight t) <;>
      simp_all
  · simp only [hj, hj', if_true]
    split_ifs <;> simp [h]

end SlicePure

end BorderedKnot
