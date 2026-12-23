/-
The cells of a block of the Koszul complex around one point.
-/
import Canon.Lemmas.BorderedKnot.Duality.KoszulComplex
import Canon.Lemmas.BorderedKnot.Duality.KoszulLocal

/-!
# The cells of a block around one point

Fix a point `i` and a pair of a block.  A cell prescribes the weights and the exterior generators
of a pair at `i`, the rest being that of the fixed pair; it holds at most one pair, and one
exactly when there is a slot for it.  An arrow of the differential that changes something away
from `i` raises the level at `i`; the others join a cell to one of five neighbours.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.IsCell.unique`, `BorderedKnot.Duality.exists_cell`: cells and slots.
* `BorderedKnot.Duality.level_deriv`, `BorderedKnot.Duality.edge_or_level_lt`: the level.
* `BorderedKnot.Duality.kernel_eq_one_of_edge`: the five neighbours.
* `BorderedKnot.Duality.entry_dKoszul_eq_two`: an entry from two neighbours.
-/

namespace BorderedKnot.Duality

open SliceAlgebra PureElement SliceState

variable {m k : ℕ} {S : Finset ℕ} {x y : IdemState m k} {Z : ℕ → ℕ} {i β γ β' γ' : ℕ}
  {J J' J₁ J₁' : Finset ℕ} {p p₀ q r : DualElement m k S × PureElement m k S}

/-- The pair `q` has weights `β`, `γ` at `i` and exterior generators `J`, `J'`, and is otherwise
like `p₀`. -/
structure IsCell (p₀ : DualElement m k S × PureElement m k S) (i β γ : ℕ) (J J' : Finset ℕ)
    (q : DualElement m k S × PureElement m k S) : Prop where
  agree : ∀ t, t ≠ i → countFrom q.2.left.1 t = countFrom p₀.2.left.1 t
  weight_left : q.2.weight = Function.update p₀.2.weight i β
  weight_right : q.1.weight = Function.update p₀.1.weight i γ
  gens_left : q.2.gens = J
  gens_right : q.1.gens = J'

/-- A pair is its own cell. -/
theorem IsCell.self (p : DualElement m k S × PureElement m k S) (i : ℕ) :
    IsCell p i (p.2.weight i) (p.1.weight i) p.2.gens p.1.gens p :=
  ⟨fun _ _ => rfl, (Function.update_eq_self i _).symm, (Function.update_eq_self i _).symm, rfl,
    rfl⟩

/-- Cells may be read from any pair that agrees away from `i`. -/
theorem IsCell.rebase (h : IsCell p₀ i β' γ' J₁ J₁' p) :
    IsCell p i β γ J J' q ↔ IsCell p₀ i β γ J J' q := by
  have h1 : Function.update p.2.weight i β = Function.update p₀.2.weight i β := by
    rw [h.weight_left, Function.update_idem]
  have h2 : Function.update p.1.weight i γ = Function.update p₀.1.weight i γ := by
    rw [h.weight_right, Function.update_idem]
  refine ⟨fun g => ⟨fun t ht => (g.agree t ht).trans (h.agree t ht), g.weight_left.trans h1,
    g.weight_right.trans h2, g.gens_left, g.gens_right⟩, fun g => ⟨fun t ht =>
    (g.agree t ht).trans (h.agree t ht).symm, g.weight_left.trans h1.symm,
    g.weight_right.trans h2.symm, g.gens_left, g.gens_right⟩⟩

/-- The frame of a block at a point. -/
theorem blockFrame (x y : IdemState m k) (p : DualElement m k S × PureElement m k S) (hi : 1 ≤ i)
    (him : i ≤ m) :
    Frame m i p.2.left.1 y.1 x.compl.1 where
  one_le := hi
  le := him
  base_le := p.2.left.le
  right_le := y.le
  left_le := x.compl.le
  card_eq := p.2.left.card.trans y.card.symm
  card_compl := by
    have hk : k ≤ m + 1 := by
      have := Finset.card_le_card (Finset.mem_powersetCard.1 x.2).1
      rwa [x.card, Finset.card_range] at this
    rw [p.2.left.card, x.compl.card]
    omega

/-- The weight of a block pair to the right end. -/
theorem IsBlockPair.admits_left (h : IsBlockPair x y Z p) :
    Admits m p.2.left.1 y.1 p.2.weight :=
  h.right_eq ▸ p.2.admits

/-- The weight of a block pair to the left end. -/
theorem IsBlockPair.admits_right (h : IsBlockPair x y Z p) :
    Admits m p.2.left.compl.1 x.compl.1 p.1.weight := by
  have := p.1.admits.symm
  rwa [h.middle, h.left_eq] at this

/-- The middle states of two pairs of a block that agree away from `i` are equal when their
weights at `i` have the same parity. -/
theorem IsBlockPair.middle_eq (hp : IsBlockPair x y Z p) (hq : IsBlockPair x y Z q) (hi : 1 ≤ i)
    (him : i ≤ m) (hag : ∀ t, t ≠ i → countFrom q.2.left.1 t = countFrom p.2.left.1 t)
    (he : Even (q.2.weight i + p.2.weight i)) : q.2.left = p.2.left :=
  Subtype.ext ((blockFrame x y p hi him).slot_state_unique hag (fun _ _ => rfl) hq.admits_left
    hp.admits_left he)

/-- Pairs of a block with the same data are equal. -/
theorem IsBlockPair.ext_data (hp : IsBlockPair x y Z p) (hq : IsBlockPair x y Z q)
    (h1 : q.2.left = p.2.left) (h2 : q.2.weight = p.2.weight) (h3 : q.2.gens = p.2.gens)
    (h4 : q.1.weight = p.1.weight) (h5 : q.1.gens = p.1.gens) : q = p :=
  Prod.ext (PureElement.ext (hq.left_eq.trans hp.left_eq.symm)
    (by rw [hq.middle, hp.middle, h1]) h4 h5)
    (PureElement.ext h1 (hq.right_eq.trans hp.right_eq.symm) h2 h3)

/-- A cell holds at most one pair. -/
theorem IsCell.unique (hp : IsBlockPair x y Z p) (hq : IsBlockPair x y Z q) (hi : 1 ≤ i)
    (him : i ≤ m) (h : IsCell p₀ i β γ J J' p) (h' : IsCell p₀ i β γ J J' q) : q = p := by
  refine hp.ext_data hq (hp.middle_eq hq hi him
    (fun t ht => (h'.agree t ht).trans (h.agree t ht).symm) ?_)
    (h'.weight_left.trans h.weight_left.symm) (h'.gens_left.trans h.gens_left.symm)
    (h'.weight_right.trans h.weight_right.symm) (h'.gens_right.trans h.gens_right.symm)
  rw [h.weight_left, h'.weight_left, Function.update_self]
  exact ⟨β, rfl⟩

/-- A pair in a cell gives a slot. -/
theorem IsCell.slot (hq : IsBlockPair x y Z q) (h : IsCell p₀ i β γ J J' q) :
    Slot m i p₀.2.left.1 y.1 x.compl.1 p₀.2.weight p₀.1.weight β γ :=
  ⟨q.2.left.1, q.2.left.le, h.agree, h.weight_left ▸ hq.admits_left,
    h.weight_right ▸ hq.admits_right⟩

/-- A slot with admissible exterior generators gives a pair in its cell. -/
theorem exists_cell (hp : IsBlockPair x y Z p₀) (hi : 1 ≤ i) (him : i ≤ m)
    (h : Slot m i p₀.2.left.1 y.1 x.compl.1 p₀.2.weight p₀.1.weight β γ)
    (hJ : J ⊆ S ∩ Finset.Icc 1 m) (hJ' : J' ⊆ (Finset.Icc 1 m \ S) ∩ Finset.Icc 1 m)
    (hoff : ∀ t, t ≠ i → (t ∈ J ↔ t ∈ p₀.2.gens) ∧ (t ∈ J' ↔ t ∈ p₀.1.gens))
    (hon : β + (if i ∈ J then 2 else 0) + (γ + if i ∈ J' then 2 else 0) = Z i) :
    ∃ q, IsBlockPair x y Z q ∧ IsCell p₀ i β γ J J' q := by
  obtain ⟨w, hw, hag, h1, h2⟩ := h
  have hcard : w.card = k := by
    have := hag 0 (by omega)
    rw [countFrom_zero, countFrom_zero, p₀.2.left.card] at this
    omega
  let s : IdemState m k := ⟨w, Finset.mem_powersetCard.2 ⟨fun a ha => Finset.mem_range.2 (by
    have := hw a ha; omega), hcard⟩⟩
  let a : PureElement m k S := ⟨s, y, Function.update p₀.2.weight i β, J, h1.min_le, h1.parity,
    fun t ht => by simp [show t ≠ i by omega, p₀.2.support t ht], hJ, h1.not_vanishes⟩
  let η : DualElement m k S := ⟨x.compl, s.compl, Function.update p₀.1.weight i γ, J',
    h2.symm.min_le, h2.symm.parity,
    fun t ht => by simp [show t ≠ i by omega, p₀.1.support t ht], hJ', h2.symm.not_vanishes⟩
  refine ⟨(η, a), ⟨rfl, rfl, rfl, fun t => ?_⟩, hag, rfl, rfl, rfl, rfl⟩
  rcases eq_or_ne t i with rfl | ht
  · simp only [η, a, PureElement.totalWeight, Function.update_self]
    omega
  · simp only [η, a, PureElement.totalWeight, Function.update_of_ne ht, (hoff t ht).1,
      (hoff t ht).2]
    have := hp.weight_eq t
    simp only [PureElement.totalWeight] at this
    omega

/-- The level of a pair at `i`: it rises along every arrow that acts away from `i`. -/
def level (i : ℕ) (p : DualElement m k S × PureElement m k S) : ℕ :=
  3 * ∑ t ∈ (Finset.Icc 1 m).erase i, p.2.totalWeight t + (p.1.gens.erase i).card +
    (m - (p.2.gens.erase i).card)

/-- The five neighbours of `p` at `i`: a derivative on either side, a shift, an exterior
generator, a variable. -/
def IsEdge (i : ℕ) (q p : DualElement m k S × PureElement m k S) : Prop :=
  (i ∉ p.2.gens ∧ 2 ≤ p.2.weight i ∧
    IsCell p i (p.2.weight i - 2) (p.1.weight i) (insert i p.2.gens) p.1.gens q) ∨
  (i ∈ p.1.gens ∧ IsCell p i (p.2.weight i) (p.1.weight i + 2) p.2.gens (p.1.gens.erase i) q) ∨
  (1 ≤ p.2.weight i ∧ IsCell p i (p.2.weight i - 1) (p.1.weight i + 1) p.2.gens p.1.gens q) ∨
  (i ∈ p.2.gens ∧ IsCell p i (p.2.weight i) (p.1.weight i + 2) (p.2.gens.erase i) p.1.gens q) ∨
  (i ∉ p.1.gens ∧ 2 ≤ p.2.weight i ∧
    IsCell p i (p.2.weight i - 2) (p.1.weight i) p.2.gens (insert i p.1.gens) q)

/-- There are no more exterior generators away from `i` than points. -/
theorem card_erase_gens_le (a : PureElement m k S) (i : ℕ) : (a.gens.erase i).card ≤ m :=
  ((Finset.card_erase_le).trans (Finset.card_le_card fun _ h =>
    (Finset.mem_inter.1 (a.gens_subset h)).2)).trans_eq (by simp)

/-- The shape of a derivative. -/
theorem data_of_deriv {a a' : PureElement m k S} {j : ℕ} (h : deriv j a = some a') :
    j ∈ a.gens ∧ a'.left = a.left ∧ a'.right = a.right ∧
      a'.weight = SlicePure.raise j a.weight ∧ a'.gens = a.gens.erase j := by
  unfold deriv at h
  split at h
  · exact ⟨by assumption, data_of_ofData h⟩
  · cases h

/-- The level along a derivative of the value. -/
theorem level_deriv {η : DualElement m k S} {a a' : PureElement m k S} {j : ℕ}
    (h : deriv j a = some a') (hj : j ≠ i) : level i (η, a) < level i (η, a') := by
  obtain ⟨hm, -, -, -, hg⟩ := data_of_deriv h
  have ht : ∀ t, a'.totalWeight t = a.totalWeight t := (of_deriv_eq_some h).2.2
  have := card_erase_gens_le a i
  simp only [level, ht, hg, Finset.erase_right_comm (a := j) (b := i),
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hj, hm⟩)]
  have := Finset.card_pos.2 ⟨j, Finset.mem_erase.2 ⟨hj, hm⟩⟩
  omega

/-- The level along a derivative of the argument. -/
theorem level_deriv' {η η' : DualElement m k S} {a : PureElement m k S} {j : ℕ}
    (h : deriv j η = some η') (hj : j ≠ i) : level i (η', a) < level i (η, a) := by
  obtain ⟨hm, -, -, -, hg⟩ := data_of_deriv h
  simp only [level, hg, Finset.erase_right_comm (a := j) (b := i),
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hj, hm⟩)]
  have := Finset.card_pos.2 ⟨j, Finset.mem_erase.2 ⟨hj, hm⟩⟩
  omega

/-- An arrow either acts at `i` or raises the level. -/
theorem edge_or_level_lt (hi : 1 ≤ i) (h : kernel q p ≠ 0) :
    IsEdge i q p ∧ level i q = level i p ∨ level i q < level i p := by
  obtain ⟨η', a'⟩ := q
  obtain ⟨η, a⟩ := p
  rcases kernel_cases h with ⟨e, j, hj⟩ | ⟨e, j, hj⟩ | ⟨b, u, hb, hu, h1, h2⟩
  · simp only at e hj
    subst e
    rcases eq_or_ne j i with rfl | hne
    · obtain ⟨hm, el, -, hw, hg⟩ := data_of_deriv hj
      have hw' : a.weight j = a'.weight j + 2 := by simp [hw, SlicePure.raise]
      refine Or.inl ⟨Or.inl ⟨by simp [hg], (by show 2 ≤ a.weight j; omega),
        fun t _ => by simp [el], ?_,
        (Function.update_eq_self _ _).symm, by simp [hg, Finset.insert_erase hm], rfl⟩, ?_⟩
      · funext t
        rcases eq_or_ne t j with rfl | ht <;> simp [SlicePure.raise, *]
      · simp [level, hg, (of_deriv_eq_some hj).2.2]
    · exact Or.inr (level_deriv hj hne)
  · simp only at e hj
    subst e
    rcases eq_or_ne j i with rfl | hne
    · obtain ⟨hm, -, -, hw, hg⟩ := data_of_deriv hj
      refine Or.inl ⟨Or.inr (Or.inl ⟨hm, fun t _ => rfl, (Function.update_eq_self _ _).symm, ?_,
        rfl, hg⟩), ?_⟩
      · funext t
        rcases eq_or_ne t j with rfl | ht <;> simp [SlicePure.raise, *]
      · simp [level, hg]
    · exact Or.inr (level_deriv' hj hne)
  · simp only at h1 h2
    obtain ⟨-, hd1, -, -, hwη, hgη⟩ := of_mul_eq_some h1
    obtain ⟨hba, hd2, hal, -, hwa, hga⟩ := of_mul_eq_some h2
    obtain ⟨-, -, -, huW, huJ⟩ := data_of_partner hu
    obtain ⟨j, hj, hjm, hs⟩ := hb.shape
    have hT := totalWeight_mul h2
    rcases eq_or_ne j i with rfl | hne
    · have hag : ∀ t, t ≠ j → countFrom a'.left.1 t = countFrom a.left.1 t := fun t ht => by
        have hb' := b.min_le t
        rcases hs with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
          rw [e, Pi.single_eq_of_ne ht, Nat.cast_zero, abs_nonpos_iff, ← hal, hba] at hb' <;>
          omega
      have hlev : level j (η', a') = level j (η, a) := by
        have h0 : ∀ t, t ≠ j → b.totalWeight t = 0 := fun t ht => by
          rcases hs with ⟨e, g⟩ | ⟨e, g⟩ | ⟨e, g⟩ <;> simp [PureElement.totalWeight, e, g, ht]
        have e1 : η'.gens.erase j = η.gens.erase j := by
          rw [hgη, huJ]
          ext t
          rcases eq_or_ne t j with rfl | ht
          · simp
          · rcases hs with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e, ht]
        have e2 : a'.gens.erase j = a.gens.erase j := by
          rw [hga]
          ext t
          rcases eq_or_ne t j with rfl | ht
          · simp
          · rcases hs with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> simp [e, ht]
        have e3 : ∑ t ∈ (Finset.Icc 1 m).erase j, a'.totalWeight t =
            ∑ t ∈ (Finset.Icc 1 m).erase j, a.totalWeight t :=
          Finset.sum_congr rfl fun t ht => by rw [hT t, h0 t (Finset.mem_erase.1 ht).1, zero_add]
        simp only [level, e1, e2, e3]
      refine Or.inl ⟨?_, hlev⟩
      have hgb : ∀ c, (Finset.Icc 1 m).filter (fun t => (Pi.single j c : ℕ → ℕ) t = 2) =
          if c = 2 then {j} else ∅ := fun c => by
        ext t
        rcases eq_or_ne t j with rfl | ht <;> split <;> simp [*]
      rcases hs with ⟨e, g⟩ | ⟨e, g⟩ | ⟨e, g⟩
      · refine Or.inr (Or.inr (Or.inl ⟨by simp [hwa, e], hag, funext fun t => ?_,
          funext fun t => ?_, by simp [hga, g], by simp [hgη, huJ, e, hgb]⟩))
        all_goals
          rcases eq_or_ne t j with rfl | ht <;>
            simp [PureElement.totalWeight, *]
      · have hji : j ∈ u.gens := by rw [huJ, e, hgb, if_pos rfl]; simp
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨Finset.disjoint_right.1 hd1 hji,
          by simp [hwa, e], hag, funext fun t => ?_, funext fun t => ?_, by simp [hga, g], ?_⟩)))
        · rcases eq_or_ne t j with rfl | ht <;> simp [*]
        · rcases eq_or_ne t j with rfl | ht <;> simp [PureElement.totalWeight, *]
        · rw [hgη, huJ, e, hgb, if_pos rfl, Finset.union_comm, Finset.singleton_union]
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hga, g], hag, funext fun t => ?_,
          funext fun t => ?_, ?_, by simp [hgη, huJ, e]⟩)))
        · rcases eq_or_ne t j with rfl | ht <;> simp [*]
        · rcases eq_or_ne t j with rfl | ht <;> simp [PureElement.totalWeight, *]
        · have hj' : j ∉ a'.gens := Finset.disjoint_left.1 hd2 (by simp [g])
          rw [hga, g, Finset.singleton_union, Finset.erase_insert hj']
    · refine Or.inr ?_
      have hjmem : j ∈ (Finset.Icc 1 m).erase i :=
        Finset.mem_erase.2 ⟨hne, Finset.mem_Icc.2 ⟨hj, hjm⟩⟩
      have e1 : (η'.gens.erase i).card ≤ (η.gens.erase i).card + 1 := by
        have hu1 : u.gens.card ≤ 1 := by
          refine (Finset.card_le_card (t := {j}) fun t ht => ?_).trans_eq (Finset.card_singleton j)
          rw [huJ, Finset.mem_filter] at ht
          by_contra hne'
          rw [Finset.mem_singleton] at hne'
          rcases hs with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e, hne'] at ht
        have := Finset.card_union_le (η.gens.erase i) (u.gens.erase i)
        have := Finset.card_erase_le (s := u.gens) (a := i)
        rw [hgη, Finset.erase_union_distrib]
        omega
      have e2 : (a.gens.erase i).card ≤ (a'.gens.erase i).card + 1 := by
        have hb1 : b.gens.card ≤ 1 := by
          rcases hs with ⟨-, g⟩ | ⟨-, g⟩ | ⟨-, g⟩ <;> simp [g]
        have := Finset.card_union_le (b.gens.erase i) (a'.gens.erase i)
        have := Finset.card_erase_le (s := b.gens) (a := i)
        rw [hga, Finset.erase_union_distrib]
        omega
      have e3 : ∑ t ∈ (Finset.Icc 1 m).erase i, a'.totalWeight t + 1 ≤
          ∑ t ∈ (Finset.Icc 1 m).erase i, a.totalWeight t := by
        simp only [hT, Finset.sum_add_distrib]
        have h0 : 1 ≤ b.totalWeight j := by
          rcases hs with ⟨e, g⟩ | ⟨e, g⟩ | ⟨e, g⟩ <;> simp [PureElement.totalWeight, e, g]
        have := Finset.single_le_sum (f := fun t => b.totalWeight t) (fun _ _ => Nat.zero_le _)
          hjmem
        omega
      have := card_erase_gens_le a i
      have := card_erase_gens_le a' i
      simp only [level]
      omega

/-- The weight two at `i` from a state to itself, where one of the intervals at `i` is occupied. -/
theorem isAllowed_single_two {s : IdemState m k} (hi : 1 ≤ i) (him : i ≤ m)
    (h : ¬ (ind s.1 i = 0 ∧ ind s.1 (i - 1) = 0)) :
    IsAllowed m S s.1 s.1 (Pi.single i 2) ∅ := by
  refine ⟨fun t => by simp, fun t => ?_, fun t ht => Pi.single_eq_of_ne (by omega) _,
    Finset.empty_subset _, ?_⟩
  · rcases eq_or_ne t i with rfl | ht <;> simp [*]
  · rintro (hc | ⟨l, j, hlj, -, hl, hj, hrun⟩)
    · exact hc (Close.refl _)
    · have hji : j = i := by
        by_contra hne
        have := (hrun j hlj le_rfl).2
        simp [hne] at this
      have hli : l + 1 = i := by
        by_contra hne
        have := (hrun (l + 1) (by omega) hlj).2
        simp [hne] at this
      subst hji
      rw [mem_inter_iff_ind] at hl hj
      rw [show j - 1 = l by omega] at h
      have := ind_le_one s.1 j
      have := ind_le_one s.1 l
      omega

/-- The five neighbours have the entry one. -/
theorem kernel_eq_one_of_edge (hp : IsBlockPair x y Z p) (hq : IsBlockPair x y Z q) (hi : 1 ≤ i)
    (him : i ≤ m) (h : IsEdge i q p) : kernel q p = 1 := by
  obtain ⟨η', a'⟩ := q
  obtain ⟨η, a⟩ := p
  have hpl := hp.left_eq
  have hpm := hp.middle
  have hpr := hp.right_eq
  have hql := hq.left_eq
  have hqm := hq.middle
  have hqr := hq.right_eq
  simp only at hpl hpm hpr hql hqm hqr
  rcases h with ⟨hJ, h2, hc⟩ | ⟨hJ, hc⟩ | ⟨h1, hc⟩ | ⟨hJ, hc⟩ | ⟨hJ, h2, hc⟩ <;>
    obtain ⟨hag, hwa, hwη, hga, hgη⟩ := hc <;>
    simp only at hag hwa hwη hga hgη
  · dsimp only at h2
    have hs : a'.left = a.left := hp.middle_eq hq hi him hag (by
      have e : a'.weight i = a.weight i - 2 := by simp [hwa]
      show Even (a'.weight i + a.weight i)
      exact ⟨a.weight i - 1, by omega⟩)
    obtain rfl : η' = η := PureElement.ext (hql.trans hpl.symm) (by rw [hqm, hs, hpm])
      (by rw [hwη, Function.update_eq_self]) hgη
    refine kernel_deriv (j := i) ?_
    rw [deriv, if_pos (by simp [hga])]
    refine ofData_eq hs.symm (hpr.trans hqr.symm) (funext fun t => ?_)
      (by rw [hga, Finset.erase_insert hJ])
    rcases eq_or_ne t i with rfl | ht <;> simp [SlicePure.raise, *]
  · have hs : a'.left = a.left := hp.middle_eq hq hi him hag (by
      show Even (a'.weight i + a.weight i)
      exact ⟨a.weight i, by simp [hwa]⟩)
    obtain rfl : a' = a := PureElement.ext hs (hqr.trans hpr.symm)
      (by rw [hwa, Function.update_eq_self]) hga
    refine kernel_deriv' (j := i) ?_
    rw [deriv, if_pos hJ]
    refine ofData_eq (hql.trans hpl.symm) (hqm.trans hpm.symm) (funext fun t => ?_) hgη
    rcases eq_or_ne t i with rfl | ht <;> simp [SlicePure.raise, *]
  · -- a shift
    dsimp only at h1
    have c1 := countFrom_eq_succ_add_ind a.left.1 i
    have c2 := countFrom_pred a.left.1 hi
    have c1' := countFrom_eq_succ_add_ind a'.left.1 i
    have c2' := countFrom_pred a'.left.1 hi
    have := ind_le_one a.left.1 i
    have := ind_le_one a.left.1 (i - 1)
    have := ind_le_one a'.left.1 i
    have := ind_le_one a'.left.1 (i - 1)
    have o1 := hag (i + 1) (by omega)
    have o2 := hag (i - 1) (by omega)
    have par : countFrom a'.left.1 i ≠ countFrom a.left.1 i := fun e => by
      have p1 := a.parity i
      have p2 := a'.parity i
      rw [hpr] at p1
      rw [hqr, hwa, Function.update_self, e] at p2
      rw [Int.even_iff] at p1 p2
      omega
    have hx : ind a.left.1 (i - 1) + ind a.left.1 i = 1 := by omega
    have hon : countFrom a'.left.1 i = countFrom a.left.1 i + 1 - 2 * ind a.left.1 i := by omega
    have hA := isAllowed_single_one (S := S) hi him hx hag hon
    have hA' := isAllowed_single_one (S := Finset.Icc 1 m \ S) (x := a.left.compl)
      (y := a'.left.compl) hi him
      (by rw [a.left.ind_compl him, a.left.ind_compl (a := i - 1) (by omega)]; omega)
      (fun t ht => by rw [IdemState.countFrom_compl, IdemState.countFrom_compl, hag t ht])
      (by rw [IdemState.countFrom_compl, IdemState.countFrom_compl, a.left.ind_compl him]; omega)
    let b : PureElement m k S :=
      ⟨a.left, a'.left, Pi.single i 1, ∅, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2⟩
    let u : DualElement m k S := ⟨a.left.compl, a'.left.compl, Pi.single i 1, ∅, hA'.1, hA'.2.1,
      hA'.2.2.1, hA'.2.2.2.1, hA'.2.2.2.2⟩
    have hb : b.IsLetter := ⟨i, Or.inl (by simp [b, PureElement.totalWeight]),
      fun t ht => by simp [b, PureElement.totalWeight, ht]⟩
    have hu : b.partner = some u := partner_eq hb rfl rfl
      (funext fun t => by
        rcases eq_or_ne t i with rfl | ht <;> simp [b, u, PureElement.totalWeight, *])
      (by
        ext t
        rcases eq_or_ne t i with rfl | ht <;> simp [b, u, *])
    refine kernel_mul hb hu ?_ ?_
    · rw [mul, if_pos ⟨hpm, Finset.disjoint_empty_right _⟩]
      refine ofData_eq (hql.trans hpl.symm) hqm (funext fun t => ?_) (by simp [u, hgη])
      rcases eq_or_ne t i with rfl | ht <;> simp [u, *]
    · rw [mul, if_pos ⟨rfl, Finset.disjoint_empty_left _⟩]
      refine ofData_eq rfl (hpr.trans hqr.symm) (funext fun t => ?_) (by simp [b, hga])
      rcases eq_or_ne t i with rfl | ht
      · simp [b, hwa]; omega
      · simp [b, hwa, ht]
  · -- an exterior generator
    have hs : a'.left = a.left := hp.middle_eq hq hi him hag (by
      show Even (a'.weight i + a.weight i)
      exact ⟨a.weight i, by simp [hwa]⟩)
    have hiS : i ∈ S := (Finset.mem_inter.1 (a.gens_subset hJ)).1
    have hfree : ¬ (ind a.left.compl.1 i = 0 ∧ ind a.left.compl.1 (i - 1) = 0) := fun hh => by
      have := hq.admits_right.lt_two_of_free hi him (by rw [hs]; exact hh.1) (by
        rw [hs]; exact hh.2)
      simp [hwη] at this
    have hA := isAllowed_single_two (S := Finset.Icc 1 m \ S) hi him hfree
    let b : PureElement m k S :=
      { PureElement.idem (S := S) a.left with
        gens := {i}
        gens_subset := by simp [hiS, hi, him] }
    let u : DualElement m k S := ⟨a.left.compl, a.left.compl, Pi.single i 2, ∅, hA.1, hA.2.1,
      hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2⟩
    have hb : b.IsLetter := ⟨i, Or.inr (by simp [b, PureElement.totalWeight, PureElement.idem]),
      fun t ht => by simp [b, PureElement.totalWeight, PureElement.idem, ht]⟩
    have hu : b.partner = some u := partner_eq hb rfl rfl
      (funext fun t => by
        rcases eq_or_ne t i with rfl | ht <;>
          simp [b, u, PureElement.totalWeight, PureElement.idem, *])
      (by simp [b, u, PureElement.idem])
    refine kernel_mul hb hu ?_ ?_
    · rw [mul, if_pos ⟨hpm, Finset.disjoint_empty_right _⟩]
      refine ofData_eq (hql.trans hpl.symm) (by rw [hqm, hs]) (funext fun t => ?_)
        (by simp [u, hgη])
      rcases eq_or_ne t i with rfl | ht <;> simp [u, *]
    · rw [mul, if_pos ⟨hs.symm, by simp [b, hga]⟩]
      refine ofData_eq rfl (hpr.trans hqr.symm) (funext fun t => ?_) ?_
      · rcases eq_or_ne t i with rfl | ht <;> simp [b, PureElement.idem, *]
      · simp [b, hga, Finset.singleton_union, Finset.insert_erase hJ]
  · -- a variable
    dsimp only at h2
    have hs : a'.left = a.left := hp.middle_eq hq hi him hag (by
      have e : a'.weight i = a.weight i - 2 := by simp [hwa]
      show Even (a'.weight i + a.weight i)
      exact ⟨a.weight i - 1, by omega⟩)
    have hiS : i ∈ Finset.Icc 1 m \ S :=
      (Finset.mem_inter.1 (η'.gens_subset (by simp [hgη]))).1
    have hfree : ¬ (ind a.left.1 i = 0 ∧ ind a.left.1 (i - 1) = 0) := fun hh => by
      have := a.admits.lt_two_of_free hi him hh.1 hh.2
      omega
    have hA := isAllowed_single_two (S := S) hi him hfree
    let b : PureElement m k S := ⟨a.left, a.left, Pi.single i 2, ∅, hA.1, hA.2.1,
      hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2⟩
    let u : DualElement m k S :=
      { PureElement.idem (S := Finset.Icc 1 m \ S) a.left.compl with
        gens := {i}
        gens_subset := Finset.singleton_subset_iff.2 (Finset.mem_inter.2
          ⟨hiS, (Finset.mem_sdiff.1 hiS).1⟩) }
    have hb : b.IsLetter := ⟨i, Or.inr (by simp [b, PureElement.totalWeight]),
      fun t ht => by simp [b, PureElement.totalWeight, ht]⟩
    have hu : b.partner = some u := partner_eq hb rfl rfl
      (funext fun t => by
        rcases eq_or_ne t i with rfl | ht <;>
          simp [b, u, PureElement.totalWeight, PureElement.idem, *])
      (by
        ext t
        rcases eq_or_ne t i with rfl | ht <;> simp [b, u, *])
    refine kernel_mul hb hu ?_ ?_
    · rw [mul, if_pos ⟨hpm, by simp [u, hJ]⟩]
      refine ofData_eq (hql.trans hpl.symm) (by rw [hqm, hs]; rfl) (funext fun t => ?_) ?_
      · rcases eq_or_ne t i with rfl | ht <;> simp [u, PureElement.idem, *]
      · simp [u, hgη, Finset.union_comm η.gens]
    · rw [mul, if_pos ⟨hs.symm, Finset.disjoint_empty_left _⟩]
      refine ofData_eq rfl (hpr.trans hqr.symm) (funext fun t => ?_) (by simp [b, hga])
      rcases eq_or_ne t i with rfl | ht
      · simp [b, hwa]; omega
      · simp [b, hwa, ht]

open Classical in
/-- The value of `f` at a cell. -/
noncomputable def cellValue (x y : IdemState m k) (Z : ℕ → ℕ)
    (p₀ : DualElement m k S × PureElement m k S) (i β γ : ℕ) (J J' : Finset ℕ)
    (f : Koszul m k S) : ZMod 2 :=
  ∑ q ∈ (block x y Z).filter (IsCell p₀ i β γ J J'), entry f q

/-- A cell without a slot has the value zero. -/
theorem slot_of_cellValue_ne_zero {f : Koszul m k S}
    (h : cellValue x y Z p₀ i β γ J J' f ≠ 0) :
    Slot m i p₀.2.left.1 y.1 x.compl.1 p₀.2.weight p₀.1.weight β γ := by
  classical
  obtain ⟨q, hq, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_filter, mem_block] at hq
  exact hq.2.slot hq.1

/-- The value at a cell is the entry at its pair. -/
theorem cellValue_eq (hq : IsBlockPair x y Z q) (hi : 1 ≤ i) (him : i ≤ m)
    (h : IsCell p₀ i β γ J J' q) (f : Koszul m k S) :
    cellValue x y Z p₀ i β γ J J' f = entry f q := by
  classical
  rw [cellValue, Finset.sum_eq_single q (fun r hr hne => ?_) fun hn => ?_]
  · rw [Finset.mem_filter, mem_block] at hr
    exact absurd (IsCell.unique hq hr.1 hi him h hr.2) hne
  · exact absurd (Finset.mem_filter.2 ⟨mem_block.2 hq, h⟩) hn

/-- An entry of a differential at a pair above which `f` is concentrated is the sum over the
neighbours that remain, two at most. -/
theorem entry_dKoszul_eq_two {f : Koszul m k S} (hp : IsBlockPair x y Z p)
    (hf : InBlock x y Z f) (hi : 1 ≤ i) (him : i ≤ m)
    (hlow : ∀ q, entry f q ≠ 0 → level i p ≤ level i q) (P₁ P₂ : Prop)
    [Decidable P₁] [Decidable P₂] (β₁ γ₁ β₂ γ₂ : ℕ)
    (A₁ B₁ A₂ B₂ : Finset ℕ)
    (hback : ∀ q, IsEdge i q p →
      P₁ ∧ IsCell p i β₁ γ₁ A₁ B₁ q ∨ P₂ ∧ IsCell p i β₂ γ₂ A₂ B₂ q)
    (h1 : P₁ → ∀ q, IsCell p i β₁ γ₁ A₁ B₁ q → IsEdge i q p)
    (h2 : P₂ → ∀ q, IsCell p i β₂ γ₂ A₂ B₂ q → IsEdge i q p)
    (hne : P₁ → P₂ → β₁ ≠ β₂ ∨ A₁ ≠ A₂ ∨ B₁ ≠ B₂) :
    entry (dKoszul f) p = (if P₁ then cellValue x y Z p i β₁ γ₁ A₁ B₁ f else 0) +
      if P₂ then cellValue x y Z p i β₂ γ₂ A₂ B₂ f else 0 := by
  classical
  have hsum : ∀ (P : Prop) [Decidable P] (C : DualElement m k S × PureElement m k S → Prop),
      (if P then ∑ q ∈ (block x y Z).filter C, entry f q else 0) =
        ∑ q ∈ (block x y Z).filter (fun q => P ∧ C q), entry f q := fun P _ C => by
    by_cases hP : P <;> simp [hP]
  have hdisj : Disjoint ((block x y Z).filter fun q => P₁ ∧ IsCell p i β₁ γ₁ A₁ B₁ q)
      ((block x y Z).filter fun q => P₂ ∧ IsCell p i β₂ γ₂ A₂ B₂ q) := by
    refine Finset.disjoint_filter.2 fun q _ c1 c2 => ?_
    rcases hne c1.1 c2.1 with h | h | h
    · exact h (by simpa using congrFun (c1.2.weight_left.symm.trans c2.2.weight_left) i)
    · exact h (c1.2.gens_left.symm.trans c2.2.gens_left)
    · exact h (c1.2.gens_right.symm.trans c2.2.gens_right)
  rw [entry_dKoszul hf, cellValue, cellValue, hsum, hsum, ← Finset.sum_union hdisj,
    ← Finset.filter_or, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q hq => ?_
  split_ifs with hc
  · rw [kernel_eq_one_of_edge hp (mem_block.1 hq) hi him
      (hc.elim (fun h => h1 h.1 q h.2) fun h => h2 h.1 q h.2), mul_one]
  · by_contra h
    rcases edge_or_level_lt hi (right_ne_zero_of_mul h) with ⟨he, -⟩ | hlt
    · exact hc (hback q he)
    · have := hlow q (left_ne_zero_of_mul h)
      omega

end BorderedKnot.Duality
