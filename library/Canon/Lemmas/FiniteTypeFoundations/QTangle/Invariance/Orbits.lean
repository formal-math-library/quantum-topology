import Mathlib.Data.List.Rotate
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Iterate
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic

/-!
# Orbits of an injective partial map

A finite set is cut by an injective partial map into chains, each from an element without
predecessor to one without successor, and cycles. Every element lies on one of them, and two that
share an element agree up to the beginning of a cycle.

## Main results

* `FiniteTypeFoundations.exists_isOrbit`: an orbit through every element.
* `FiniteTypeFoundations.IsOrbit.sameLegs`: orbits with a common element agree.
-/

namespace FiniteTypeFoundations

variable {α : Type*} (f : α → Option α) (S : Finset α)

/-- The `n`-th iterate of a partial map. -/
def partialIterate : ℕ → α → Option α
  | 0, a => some a
  | n + 1, a => (partialIterate n a).bind f

/-- The partial map is injective on `S` and stays in it. -/
structure IsPartialInjection : Prop where
  /-- The values are in `S`. -/
  mem : ∀ a ∈ S, ∀ b, f a = some b → b ∈ S
  /-- A value has one argument at most. -/
  inj : ∀ a ∈ S, ∀ a' ∈ S, ∀ b, f a = some b → f a' = some b → a = a'

/-- The list `w` is a cycle, or a chain that cannot be continued at either end. -/
structure IsOrbit (closed : Bool) (w : List α) : Prop where
  /-- There is an element. -/
  ne_nil : w ≠ []
  /-- The elements are different. -/
  nodup : w.Nodup
  /-- The elements are in `S`. -/
  subset : ∀ a ∈ w, a ∈ S
  /-- A chain begins at an element without predecessor and ends at one without successor. -/
  chain : closed = false → (∀ a ∈ S, f a ≠ some (w.head ne_nil)) ∧
    w.map f = w.tail.map some ++ [none]
  /-- A cycle closes up. -/
  cycle : closed = true → w.map f = (w.rotate 1).map some

variable {f S}

theorem partialIterate_add (m n : ℕ) (a : α) :
    partialIterate f (m + n) a = (partialIterate f m a).bind (partialIterate f n) := by
  induction n with
  | zero => simp [partialIterate]
  | succ n ih => rw [← Nat.add_assoc, partialIterate, ih, Option.bind_assoc]; rfl

theorem partialIterate_one (a : α) : partialIterate f 1 a = f a := rfl

theorem partialIterate_succ' (n : ℕ) (a : α) :
    partialIterate f (n + 1) a = (f a).bind (partialIterate f n) := by
  rw [Nat.add_comm, partialIterate_add, partialIterate_one]

theorem IsPartialInjection.mem_iterate (h : IsPartialInjection f S) {a : α} (ha : a ∈ S) :
    ∀ {n : ℕ} {b : α}, partialIterate f n a = some b → b ∈ S := by
  intro n
  induction n with
  | zero => rintro b ⟨⟩; exact ha
  | succ n ih =>
    intro b hb
    obtain ⟨c, hc, hcb⟩ := Option.bind_eq_some_iff.mp hb
    exact h.mem c (ih hc) b hcb

theorem IsPartialInjection.inj_iterate (h : IsPartialInjection f S) {a a' : α} (ha : a ∈ S)
    (ha' : a' ∈ S) : ∀ {n : ℕ} {b : α}, partialIterate f n a = some b →
      partialIterate f n a' = some b → a = a' := by
  intro n
  induction n with
  | zero => rintro b ⟨⟩ h'; exact (Option.some.inj h').symm
  | succ n ih =>
    intro b hb hb'
    obtain ⟨c, hc, hcb⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨c', hc', hcb'⟩ := Option.bind_eq_some_iff.mp hb'
    obtain rfl := h.inj c (h.mem_iterate ha hc) c' (h.mem_iterate ha' hc') b hcb hcb'
    exact ih hc hc'

/-- An element comes back or the chain from it ends. -/
theorem IsPartialInjection.iterate_eq_none_or_return (h : IsPartialInjection f S) {a : α}
    (ha : a ∈ S) :
    (∃ n, partialIterate f n a = none) ∨ ∃ p, 0 < p ∧ partialIterate f p a = some a := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hsome, hne⟩ := hcon
  choose g hg using fun n => Option.ne_none_iff_exists'.mp (hsome n)
  obtain ⟨i, -, j, -, hij, he⟩ :=
    (Set.infinite_univ (α := ℕ)).exists_ne_map_eq_of_mapsTo (f := g) (t := (S : Set α))
      (fun n _ => h.mem_iterate ha (hg n)) S.finite_toSet
  have key : ∀ {i j : ℕ}, i < j → g i = g j → False := by
    intro i j hlt he
    obtain ⟨p, rfl⟩ : ∃ p, j = p + i := ⟨j - i, by omega⟩
    have h1 := hg (p + i)
    rw [partialIterate_add, hg p, Option.bind_some, ← he] at h1
    exact hne p (by omega)
      ((hg p).trans (congrArg some (h.inj_iterate ha (h.mem_iterate ha (hg p)) (hg i) h1).symm))
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact key hlt he
  · exact key hlt he.symm

variable {closed closed' : Bool} {w w' : List α}

theorem IsOrbit.map_getElem (h : IsOrbit f S closed w) (i : ℕ) (hi : i + 1 < w.length) :
    f w[i] = some w[i + 1] := by
  have e : (w.map f)[i]? = some (some w[i + 1]) := by
    cases closed
    · rw [(h.chain rfl).2, List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_eq_getElem hi]
    · rw [h.cycle rfl, List.getElem?_map, List.getElem?_rotate (by omega)]
      simp [Nat.mod_eq_of_lt hi, List.getElem?_eq_getElem hi]
  simpa [List.getElem?_eq_getElem (show i < w.length by omega)] using e

theorem IsOrbit.map_getLast (h : IsOrbit f S closed w) :
    f (w.getLast h.ne_nil) = if closed then some (w.head h.ne_nil) else none := by
  have hl := List.length_pos_iff.mpr h.ne_nil
  have e : (w.map f)[w.length - 1]? = some (if closed then some (w.head h.ne_nil) else none) := by
    cases closed
    · rw [(h.chain rfl).2, List.getElem?_append_right (by simp)]
      simp
    · rw [h.cycle rfl, List.getElem?_map, List.getElem?_rotate (by omega)]
      simp [show w.length - 1 + 1 = w.length by omega, List.getElem?_eq_getElem hl,
        List.head_eq_getElem]
  simpa [List.getLast_eq_getElem, List.getElem?_eq_getElem (show w.length - 1 < w.length by omega)]
    using e

/-- A cycle through its successor. -/
theorem IsOrbit.map_getElem_cycle (h : IsOrbit f S true w) (i : ℕ) (hi : i < w.length) :
    f w[i] = some (w[(i + 1) % w.length]'(Nat.mod_lt _ (by omega))) := by
  by_cases h1 : i + 1 < w.length
  · rw [h.map_getElem i h1]
    simp [Nat.mod_eq_of_lt h1]
  · obtain rfl : i = w.length - 1 := by omega
    have := h.map_getLast
    simp only [List.getLast_eq_getElem, List.head_eq_getElem, if_pos] at this
    rw [this]
    simp [show w.length - 1 + 1 = w.length by omega]

theorem IsOrbit.rotate (h : IsOrbit f S true w) (i : ℕ) : IsOrbit f S true (w.rotate i) := by
  refine ⟨by simp [h.ne_nil], List.nodup_rotate.mpr h.nodup,
    fun a ha => h.subset a (List.mem_rotate.mp ha), by simp, fun _ => ?_⟩
  rw [List.map_rotate, h.cycle rfl, List.rotate_rotate, ← List.map_rotate, List.rotate_rotate,
    Nat.add_comm]

/-- A chain begins where no element leads. -/
theorem IsOrbit.not_map_head (h : IsOrbit f S false w) {a : α} (ha : a ∈ S) :
    f a ≠ some (w.head h.ne_nil) :=
  (h.chain rfl).1 a ha

/-- Orbits of one kind with one beginning are equal. -/
theorem IsOrbit.eq_of_head_eq (h : IsOrbit f S closed w) (h' : IsOrbit f S closed w')
    (e : w.head h.ne_nil = w'.head h'.ne_nil) : w = w' := by
  have fwd : ∀ {v v' : List α} (hv : IsOrbit f S closed v) (hv' : IsOrbit f S closed v'),
      v.head hv.ne_nil = v'.head hv'.ne_nil → ∀ k (hk : k < v.length),
        ∃ hk' : k < v'.length, v[k] = v'[k] := by
    intro v v' hv hv' e k
    induction k with
    | zero =>
      intro hk
      exact ⟨List.length_pos_iff.mpr hv'.ne_nil,
        by rw [← List.head_eq_getElem hv.ne_nil, e, List.head_eq_getElem]⟩
    | succ k ih =>
      intro hk
      obtain ⟨hk', e'⟩ := ih (by omega)
      have h1 := hv.map_getElem k hk
      rw [e'] at h1
      rcases Nat.lt_or_ge (k + 1) v'.length with h2 | h2
      · exact ⟨h2, Option.some.inj (h1.symm.trans (hv'.map_getElem k h2))⟩
      · have h3 := hv'.map_getLast
        simp only [List.getLast_eq_getElem, show v'.length - 1 = k by omega] at h3
        rw [h1] at h3
        cases closed
        · simp at h3
        · simp only [if_pos, Option.some.injEq] at h3
          rw [← e, List.head_eq_getElem, hv.nodup.getElem_inj_iff] at h3
          omega
  refine List.ext_getElem ?_ fun k hk _ => (fwd h h' e k hk).2
  refine le_antisymm ?_ ?_ <;> by_contra hlt
  · exact absurd (fwd h h' e w'.length (by omega)).1 (by omega)
  · exact absurd (fwd h' h e.symm w.length (by omega)).1 (by omega)

/-- Two orbits that share an element have the same kind and the same elements in the same order. -/
theorem IsOrbit.sameLegs (hf : IsPartialInjection f S) (h : IsOrbit f S closed w)
    (h' : IsOrbit f S closed' w') {a : α} (ha : a ∈ w) (ha' : a ∈ w') :
    closed = closed' ∧ (closed = false → w = w') ∧ w.IsRotated w' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem ha'
  have back : ∀ {c : Bool} {v v' : List α}, (hv : IsOrbit f S c v) → (hv' : IsOrbit f S false v') →
      ∀ (q p : ℕ) (hp : p < v.length) (hq : q < v'.length), v[p] = v'[q] →
        c = false ∧ v.head hv.ne_nil = v'.head hv'.ne_nil := by
    intro c v v' hv hv' q
    induction q with
    | zero =>
      intro p hp hq e
      rw [← List.head_eq_getElem hv'.ne_nil] at e
      cases c
      · rcases p with _ | p
        · exact ⟨rfl, by rw [List.head_eq_getElem, e]⟩
        · exact absurd ((hv.map_getElem p hp).trans (congrArg some e))
            (hv'.not_map_head (hv.subset _ (List.getElem_mem _)))
      · have h1 := hv.map_getElem_cycle ((p + v.length - 1) % v.length) (Nat.mod_lt _ (by omega))
        have h2 : ((p + v.length - 1) % v.length + 1) % v.length = p := by
          rw [Nat.mod_add_mod, show p + v.length - 1 + 1 = p + v.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hp]
        simp only [h2, e] at h1
        exact absurd h1 (hv'.not_map_head (hv.subset _ (List.getElem_mem _)))
    | succ q ih =>
      intro p hp hq e
      have h2 := hv'.map_getElem q hq
      rw [← e] at h2
      cases c
      · rcases p with _ | p
        · rw [← List.head_eq_getElem hv.ne_nil] at h2
          exact absurd h2 (hv.not_map_head (hv'.subset _ (List.getElem_mem _)))
        · exact ih p (by omega) (by omega) (hf.inj _ (hv.subset _ (List.getElem_mem _)) _
            (hv'.subset _ (List.getElem_mem _)) _ (hv.map_getElem p hp) h2)
      · have h1 := hv.map_getElem_cycle ((p + v.length - 1) % v.length) (Nat.mod_lt _ (by omega))
        have h3 : ((p + v.length - 1) % v.length + 1) % v.length = p := by
          rw [Nat.mod_add_mod, show p + v.length - 1 + 1 = p + v.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hp]
        simp only [h3] at h1
        exact ih _ (Nat.mod_lt _ (by omega)) (by omega) (hf.inj _
          (hv.subset _ (List.getElem_mem _)) _ (hv'.subset _ (List.getElem_mem _)) _ h1 h2)
  cases closed' with
  | false =>
    obtain ⟨hc, hh⟩ := back h h' j i hi hj hj'.symm
    subst hc
    obtain rfl := h.eq_of_head_eq h' hh
    exact ⟨rfl, fun _ => rfl, List.IsRotated.refl _⟩
  | true =>
    cases closed with
    | false => exact absurd (back h' h i j hj hi hj').1 (by simp)
    | true =>
      refine ⟨rfl, by simp, ?_⟩
      have e := (h.rotate i).eq_of_head_eq (h'.rotate j) (by
        simp [List.head_eq_getElem, List.getElem_rotate, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj,
          hj'])
      exact (List.IsRotated.forall w i).symm.trans (e ▸ List.IsRotated.forall w' j)

/-- **An orbit runs through every element.** -/
theorem exists_isOrbit (hf : IsPartialInjection f S) {a : α} (ha : a ∈ S) :
    ∃ closed w, IsOrbit f S closed w ∧ a ∈ w := by
  classical
  have : Nonempty α := ⟨a⟩
  -- the elements met from `b` before the first failure are different
  have hnodup : ∀ {b : α} (hb : b ∈ S) (n : ℕ) (g : ℕ → α),
      (∀ i < n, partialIterate f i b = some (g i)) →
      (∀ p, 0 < p → p < n → g p ≠ b) → ((List.range n).map g).Nodup := by
    intro b hb n g hg hne
    refine List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    by_contra hij
    have key : ∀ {i j : ℕ}, i < j → j < n → g i = g j → False := by
      intro i j hlt hj e
      obtain ⟨p, rfl⟩ : ∃ p, j = p + i := ⟨j - i, by omega⟩
      have h1 := hg (p + i) hj
      rw [partialIterate_add, hg p (by omega), Option.bind_some, ← e] at h1
      exact hne p (by omega) (by omega) (hf.inj_iterate hb (hf.mem_iterate hb (hg p (by omega)))
        (hg i (by omega)) h1).symm
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact key hlt hj e
    · exact key hlt hi e.symm
  let hnext : ∀ {b : α} {n i : ℕ} (g : ℕ → α), (∀ i < n, partialIterate f i b = some (g i)) →
      i < n → partialIterate f (i + 1) b = f (g i) := fun g hg hi => by
    rw [partialIterate, hg _ hi]; rfl
  by_cases hret : ∃ p, 0 < p ∧ partialIterate f p a = some a
  · obtain ⟨hp, hpa⟩ := Nat.find_spec hret
    set p := Nat.find hret
    have hsome : ∀ i < p, ∃ b, partialIterate f i a = some b := fun i hi => by
      obtain ⟨q, hq⟩ : ∃ q, p = i + q := ⟨p - i, by omega⟩
      rw [hq, partialIterate_add] at hpa
      obtain ⟨b, hb, -⟩ := Option.bind_eq_some_iff.mp hpa
      exact ⟨b, hb⟩
    choose! g hg using hsome
    have hg0 : g 0 = a := (Option.some.inj (hg 0 hp)).symm
    refine ⟨true, (List.range p).map g, ⟨by simp; omega, hnodup ha p g hg fun q hq hqp e => ?_,
      fun b hb => ?_, by simp, fun _ => ?_⟩, List.mem_map.mpr ⟨0, List.mem_range.mpr hp, hg0⟩⟩
    · exact Nat.find_min hret hqp ⟨hq, (hg q hqp).trans (congrArg some e)⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      exact hf.mem_iterate ha (hg i (List.mem_range.mp hi))
    · refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_rotate, List.length_map,
        List.length_range]
      rw [← hnext g hg hi]
      rcases Nat.lt_or_ge (i + 1) p with h | h
      · rw [Nat.mod_eq_of_lt h, hg _ h]
      · rw [show i + 1 = p by omega, Nat.mod_self, hpa, hg0]
  · -- backwards to an element without predecessor
    have hhead : ∃ b ∈ S, (∃ n, partialIterate f n b = some a) ∧ ∀ c ∈ S, f c ≠ some b := by
      by_contra hcon
      push Not at hcon
      have hb : ∀ n, ∃ b ∈ S, partialIterate f n b = some a := by
        intro n
        induction n with
        | zero => exact ⟨a, ha, rfl⟩
        | succ n ih =>
          obtain ⟨b, hb, hba⟩ := ih
          obtain ⟨c, hc, hcb⟩ := hcon b hb ⟨n, hba⟩
          exact ⟨c, hc, by rw [partialIterate_succ', hcb]; exact hba⟩
      choose b hb hba using hb
      obtain ⟨i, -, j, -, hij, e⟩ :=
        Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := b) (t := (S : Set α))
          (fun n (_ : n ∈ (Set.univ : Set ℕ)) => hb n) S.finite_toSet
      have key : ∀ {i j : ℕ}, i < j → b i = b j → False := by
        intro i j hlt e
        obtain ⟨p, rfl⟩ : ∃ p, j = i + p := ⟨j - i, by omega⟩
        have h1 := hba (i + p)
        rw [partialIterate_add, ← e, hba i, Option.bind_some] at h1
        exact hret ⟨p, by omega, h1⟩
      rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
      · exact key hlt e
      · exact key hlt e.symm
    obtain ⟨b, hb, ⟨n, hn⟩, hpre⟩ := hhead
    have hnoret : ∀ p, 0 < p → partialIterate f p b ≠ some b := fun p hp e => by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      obtain ⟨c, hc, hcb⟩ := Option.bind_eq_some_iff.mp e
      exact hpre c (hf.mem_iterate hb hc) hcb
    have hend : ∃ m, partialIterate f m b = none := by
      rcases hf.iterate_eq_none_or_return hb with h | ⟨p, hp, e⟩
      · exact h
      · exact absurd e (hnoret p hp)
    have hm := Nat.find_spec hend
    set m := Nat.find hend
    have hsome : ∀ i < m, ∃ c, partialIterate f i b = some c := fun i hi =>
      Option.ne_none_iff_exists'.mp (Nat.find_min hend hi)
    choose! g hg using hsome
    have hnm : n < m := by
      by_contra hle
      obtain ⟨q, rfl⟩ : ∃ q, n = m + q := ⟨n - m, by omega⟩
      rw [partialIterate_add, hm] at hn
      simp at hn
    have hm0 : 0 < m := by omega
    have hg0 : g 0 = b := (Option.some.inj (hg 0 hm0)).symm
    refine ⟨false, (List.range m).map g, ⟨by simp; omega, hnodup hb m g hg fun q hq hqm e =>
      hnoret q hq ((hg q hqm).trans (congrArg some e)), fun c hc => ?_, fun _ => ⟨?_, ?_⟩,
      by simp⟩, List.mem_map.mpr ⟨n, List.mem_range.mpr hnm,
        Option.some.inj ((hg n hnm).symm.trans hn)⟩⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      exact hf.mem_iterate hb (hg i (List.mem_range.mp hi))
    · intro c hc
      simpa [List.head_eq_getElem, hg0] using hpre c hc
    · refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      rw [← hnext g hg hi]
      rcases Nat.lt_or_ge (i + 1) m with h | h
      · rw [List.getElem_append_left (by simp; omega)]
        simp [hg _ h]
      · rw [List.getElem_append_right (by simp; omega)]
        simpa [show i + 1 = m by omega] using hm

/-- The consecutive elements of an orbit. -/
theorem IsOrbit.isChain (h : IsOrbit f S closed w) : w.IsChain fun a b => f a = some b :=
  List.isChain_iff_getElem.mpr fun i hi => h.map_getElem i hi

/-- A list of successors that cannot be continued, or closes up, is an orbit. -/
theorem isOrbit_of_isChain (hne : w ≠ []) (hnd : w.Nodup) (hsub : ∀ a ∈ w, a ∈ S)
    (hc : w.IsChain fun a b => f a = some b)
    (hlast : f (w.getLast hne) = if closed then some (w.head hne) else none)
    (hhead : closed = false → ∀ a ∈ S, f a ≠ some (w.head hne)) : IsOrbit f S closed w := by
  have hl := List.length_pos_iff.mpr hne
  rw [List.getLast_eq_getElem] at hlast
  refine ⟨hne, hnd, hsub, fun hx => ⟨hhead hx, ?_⟩, fun hx => ?_⟩ <;> subst hx <;>
    refine List.ext_getElem (by simp <;> omega) fun i hi _ => ?_ <;>
    simp only [List.length_map] at hi
  · rcases Nat.lt_or_ge (i + 1) w.length with h | h
    · rw [List.getElem_append_left (by simp; omega)]
      simpa using List.isChain_iff_getElem.mp hc i h
    · rw [List.getElem_append_right (by simp; omega)]
      simpa [show i = w.length - 1 by omega] using hlast
  · simp only [List.getElem_map, List.getElem_rotate]
    rcases Nat.lt_or_ge (i + 1) w.length with h | h
    · simpa [Nat.mod_eq_of_lt h] using List.isChain_iff_getElem.mp hc i h
    · simp only [List.head_eq_getElem, if_pos] at hlast
      simp [show i = w.length - 1 by omega, show w.length - 1 + 1 = w.length by omega, hlast]

end FiniteTypeFoundations
