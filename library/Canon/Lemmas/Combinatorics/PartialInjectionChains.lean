import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Iterate

/-!
# The chains of an injective partial map

A relation on a finite type in which every element has at most one successor and at most one
predecessor decomposes the type into finitely many sequences, each either open or closed up to a
cycle.

## Main results

* `PartialInjection.exists_chains`: the decomposition.
-/

namespace PartialInjection

variable {E : Type*} (r : E → E → Prop)

open scoped Classical in
/-- The successor of an element, or the element itself if it has none. -/
noncomputable def step (x : E) : E :=
  if h : ∃ y, r x y then h.choose else x

variable {r}

/-- An element that has a successor is related to its step. -/
theorem rel_step {x : E} (h : ∃ y, r x y) : r x (step r x) := by
  rw [step, dif_pos h]
  exact h.choose_spec

/-- The place where the sequence from `b` stops: it has no successor, or the next element is
`b`. -/
def Stops (b : E) (j : ℕ) : Prop :=
  (¬∃ y, r ((step r)^[j] b) y) ∨ (step r)^[j + 1] b = b

/-- As long as the sequence from `b` does not stop, each term is related to the next. -/
theorem rel_iterate_of_not_stops {b : E} {i : ℕ} (h : ¬Stops (r := r) b i) :
    r ((step r)^[i] b) ((step r)^[i + 1] b) := by
  rw [Function.iterate_succ_apply']
  exact rel_step (not_not.1 fun h' ↦ h (Or.inl h'))

/-- If two terms of a sequence that has not stopped agree, the sequence returns to its first
term. -/
theorem iterate_eq_of_eq (hp : ∀ x y z, r x z → r y z → x = y) {b : E} :
    ∀ i d, (∀ k < i + d, ¬Stops (r := r) b k) → (step r)^[i] b = (step r)^[i + d] b →
      b = (step r)^[d] b
  | 0, d, _, h => by simpa using h
  | i + 1, d, hk, h => by
    refine iterate_eq_of_eq hp i d (fun k hk' ↦ hk k (by omega)) ?_
    have h1 := rel_iterate_of_not_stops (hk i (by omega))
    have h2 := rel_iterate_of_not_stops (hk (i + d) (by omega))
    rw [h, show i + 1 + d = i + d + 1 by omega] at h1
    exact hp _ _ _ h1 h2

/-- The sequence from every element stops. -/
theorem exists_stops [Finite E] (hp : ∀ x y z, r x z → r y z → x = y) (b : E) :
    ∃ j, Stops (r := r) b j := by
  by_contra h
  push Not at h
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ ↦ (step r)^[k] b
  have key : ∀ i j, i < j → (step r)^[i] b = (step r)^[j] b → False := by
    intro i j hlt he
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exact h d (Or.inr (iterate_eq_of_eq hp i (d + 1) (fun k _ ↦ h k)
      (by rw [← Nat.add_assoc]; exact he)).symm)
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact key i j h' hij
  · exact key j i h' hij.symm

open scoped Classical in
/-- **The chains of an injective partial map**: the type is a disjoint union of finitely many
finite sequences along which the relation is the successor relation; the last term of a closed
sequence is moreover related to its first. -/
theorem exists_chains {E : Type} [Finite E] (r : E → E → Prop)
    (hs : ∀ x y z, r x y → r x z → y = z) (hp : ∀ x y z, r x z → r y z → x = y) :
    ∃ (K : Type) (_ : Finite K) (cyc : K → Prop) (N : K → ℕ) (φ : (Σ k, Fin (N k)) ≃ E),
      (∀ k, 0 < N k) ∧
        ∀ x y, r (φ x) (φ y) ↔ x.1 = y.1 ∧ ((y.2 : ℕ) = x.2 + 1 ∨
          cyc x.1 ∧ (x.2 : ℕ) + 1 = N x.1 ∧ (y.2 : ℕ) = 0) := by
  let s : Setoid E := Relation.EqvGen.setoid r
  let K := Quotient s
  have hbase : ∀ k : K, ∃ b, Quotient.mk s b = k ∧
      ((∃ x, Quotient.mk s x = k ∧ ¬∃ z, r z x) → ¬∃ z, r z b) := by
    intro k
    by_cases h : ∃ x, Quotient.mk s x = k ∧ ¬∃ z, r z x
    · obtain ⟨x, hx, hx'⟩ := h
      exact ⟨x, hx, fun _ ↦ hx'⟩
    · obtain ⟨x, hx⟩ := Quotient.exists_rep k
      exact ⟨x, hx, fun h' ↦ absurd h' h⟩
  choose b hbk hbs using hbase
  let L : K → ℕ := fun k ↦ Nat.find (exists_stops hp (b k))
  let t : K → ℕ → E := fun k i ↦ (step r)^[i] (b k)
  have hrel : ∀ k i, i < L k → r (t k i) (t k (i + 1)) := fun k i hi ↦
    rel_iterate_of_not_stops (Nat.find_min (exists_stops hp (b k)) hi)
  let cyc : K → Prop := fun k ↦ r (t k (L k)) (b k)
  have hlast : ∀ k y, r (t k (L k)) y → y = b k ∧ cyc k := by
    intro k y hy
    rcases Nat.find_spec (exists_stops hp (b k)) with h | h
    · exact absurd ⟨y, hy⟩ h
    · have hb : t k (L k + 1) = b k := h
      have h' : r (t k (L k)) (t k (L k + 1)) := by
        rw [show t k (L k + 1) = step r (t k (L k)) from Function.iterate_succ_apply' _ _ _]
        exact rel_step ⟨y, hy⟩
      rw [hb] at h'
      exact ⟨hs _ _ _ hy h', h'⟩
  have hclass : ∀ k i, i ≤ L k → Quotient.mk s (t k i) = k := by
    intro k i
    induction i with
    | zero => exact fun _ ↦ hbk k
    | succ i ih =>
      exact fun hi ↦ (Quotient.sound (Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ (hrel k i hi)))).trans (ih (Nat.le_of_succ_le hi))
  have hdist : ∀ k i j, i ≤ L k → j ≤ L k → t k i = t k j → i = j := by
    have aux : ∀ k i j, i < j → j ≤ L k → t k i ≠ t k j := by
      intro k i j hlt hj he
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      refine Nat.find_min (exists_stops hp (b k)) (m := d)
        (lt_of_lt_of_le (show d < i + d + 1 by omega) hj) (Or.inr ?_)
      exact (iterate_eq_of_eq hp i (d + 1)
        (fun l hl ↦ Nat.find_min (exists_stops hp (b k))
          (lt_of_lt_of_le (show l < i + d + 1 by omega) hj))
        (by rw [← Nat.add_assoc]; exact he)).symm
    intro k i j hi hj he
    rcases lt_trichotomy i j with h | h | h
    · exact absurd he (aux k i j h hj)
    · exact h
    · exact absurd he.symm (aux k j i h hi)
  have hpredb : ∀ k x, r x (b k) → x = t k (L k) := by
    intro k x hx
    suffices h : ∃ y, r (t k (L k)) y by
      obtain ⟨y, hy⟩ := h
      exact hp _ _ _ hx (hlast k y hy).2
    by_contra hno
    have hall : ∀ y, Quotient.mk s y = k → ∃ z, r z y := fun y hy ↦
      not_not.1 fun h ↦ hbs k ⟨y, hy, h⟩ ⟨x, hx⟩
    let g : E → E := step fun u v ↦ r v u
    have hg : ∀ m, r (g^[m + 1] (b k)) (g^[m] (b k)) ∧ Quotient.mk s (g^[m] (b k)) = k := by
      intro m
      induction m with
      | zero => exact ⟨rel_step (r := fun u v ↦ r v u) ⟨x, hx⟩, hbk k⟩
      | succ m ih =>
        have hc : Quotient.mk s (g^[m + 1] (b k)) = k :=
          (Quotient.sound (Relation.EqvGen.rel _ _ ih.1)).trans ih.2
        refine ⟨?_, hc⟩
        rw [Function.iterate_succ_apply' g (m + 1)]
        exact rel_step (r := fun u v ↦ r v u) (hall _ hc)
    have hns : ∀ m, ¬Stops (r := fun u v ↦ r v u) (b k) m ∨ g^[m + 1] (b k) = b k := fun m ↦ by
      by_cases h : g^[m + 1] (b k) = b k
      · exact Or.inr h
      · exact Or.inl fun h' ↦ h'.elim (fun h'' ↦ h'' ⟨_, (hg m).1⟩) h
    obtain ⟨j, hj⟩ := exists_stops (r := fun u v ↦ r v u)
      (fun a c z ha hc ↦ hs z a c ha hc) (b k)
    have hback : g^[j + 1] (b k) = b k := (hns j).elim (fun h ↦ absurd hj h) id
    have hfw : ∀ m i, m + i = j + 1 → i ≤ L k → g^[m] (b k) = t k i := by
      intro m i hmi hi
      induction i generalizing m with
      | zero => rw [show m = j + 1 by omega]; exact hback
      | succ i ih =>
        have h1 := (hg m).1
        rw [ih (m + 1) (by omega) (Nat.le_of_succ_le hi)] at h1
        exact hs _ _ _ h1 (hrel k i hi)
    rcases Nat.lt_or_ge (L k) (j + 1) with h | h
    · have h1 := (hg (j - L k)).1
      rw [hfw (j - L k + 1) (L k) (by omega) le_rfl] at h1
      exact hno ⟨_, h1⟩
    · have h0 : t k 0 = t k (j + 1) := hfw 0 (j + 1) (by omega) h
      have := hdist k 0 (j + 1) (Nat.zero_le _) h h0
      omega
  have hclosed : ∀ x y, r x y → ∀ k, ((∃ i ≤ L k, x = t k i) ↔ ∃ i ≤ L k, y = t k i) := by
    intro x y hxy k
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i (L k) with h | h
      · exact ⟨i + 1, h, hs _ _ _ hxy (hrel k i h)⟩
      · rw [show i = L k by omega] at hxy
        exact ⟨0, Nat.zero_le _, (hlast k y hxy).1⟩
    · rintro ⟨i, hi, rfl⟩
      rcases i with _ | i
      · exact ⟨L k, le_rfl, hpredb k x hxy⟩
      · exact ⟨i, Nat.le_of_succ_le hi, hp _ _ _ hxy (hrel k i hi)⟩
  have hmem : ∀ x, ∃ i ≤ L (Quotient.mk s x), x = t (Quotient.mk s x) i := by
    intro x
    have h : ∀ u v, Relation.EqvGen r u v → ∀ k,
        ((∃ i ≤ L k, u = t k i) ↔ ∃ i ≤ L k, v = t k i) := by
      intro u v huv
      induction huv with
      | rel _ _ h => exact hclosed _ _ h
      | refl _ => exact fun _ ↦ Iff.rfl
      | symm _ _ _ ih => exact fun k ↦ (ih k).symm
      | trans _ _ _ _ _ ih ih' => exact fun k ↦ (ih k).trans (ih' k)
    exact (h (b (Quotient.mk s x)) x (Quotient.exact (hbk _)) _).1 ⟨0, Nat.zero_le _, rfl⟩
  let ψ : (Σ k : K, Fin (L k + 1)) → E := fun z ↦ t z.1 z.2
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨k, i⟩ ⟨k', i'⟩ h
      have hk : k = k' := ((hclass k i (Nat.le_of_lt_succ i.2)).symm.trans
        (congrArg (Quotient.mk s) h)).trans (hclass k' i' (Nat.le_of_lt_succ i'.2))
      subst hk
      rw [Fin.ext (hdist k i i' (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ i'.2) h)]
    · intro x
      obtain ⟨i, hi, hx⟩ := hmem x
      exact ⟨⟨_, ⟨i, Nat.lt_succ_of_le hi⟩⟩, hx.symm⟩
  refine ⟨K, inferInstance, cyc, fun k ↦ L k + 1, Equiv.ofBijective ψ hψ,
    fun k ↦ Nat.succ_pos _, ?_⟩
  rintro ⟨k, i⟩ ⟨k', i'⟩
  constructor
  · intro h
    have hk : k = k' := ((hclass k i (Nat.le_of_lt_succ i.2)).symm.trans
      (Quotient.sound (Relation.EqvGen.rel _ _ h))).trans (hclass k' i' (Nat.le_of_lt_succ i'.2))
    subst hk
    refine ⟨rfl, ?_⟩
    rcases Nat.lt_or_ge (i : ℕ) (L k) with hi | hi
    · exact Or.inl (hdist k i' (i + 1) (Nat.le_of_lt_succ i'.2) hi
        (hs _ _ _ h (hrel k i hi)))
    · have hiL : (i : ℕ) = L k := le_antisymm (Nat.le_of_lt_succ i.2) hi
      have h' : r (t k (L k)) (t k i') := hiL ▸ h
      refine Or.inr ⟨(hlast k _ h').2, by simp [hiL], ?_⟩
      exact hdist k i' 0 (Nat.le_of_lt_succ i'.2) (Nat.zero_le _) (hlast k _ h').1
  · rintro ⟨rfl : k = k', h | ⟨hc, hi, hi'⟩⟩
    · have hi : (i : ℕ) < L k := by
        have := i'.2
        simp only at h this ⊢
        omega
      have := hrel k i hi
      rw [← h] at this
      exact this
    · have hi0 : (i : ℕ) = L k := by simpa using hi
      show r (t k i) (t k i')
      rw [hi0, show (i' : ℕ) = 0 from hi']
      exact hc

end PartialInjection
