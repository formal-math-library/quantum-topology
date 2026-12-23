/-
Tests for balanced orientation maps.
-/
import Canon.KhovanovRozansky.OrientationMap
import Canon.Topology.Knot.KhovanovRozansky.Cobordism
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Tests for `KhovanovRozansky.IsBalancedOrientationMap`

An orientation map is balanced exactly when its signs add up to zero.  A balanced orientation
map takes each sign on half of the set, so the set has an even number of elements, and every set
with an even number of elements has one.  The notion is unchanged when the two signs are
exchanged and when the set is relabelled.

Examples: the maps `(1, -1)` and `(1, -1, -1, 1)`, and the only map on the empty set.
Non-examples: the maps `(1, 1)` and `(-1, -1)`, any constant map on a non-empty set, and any map
on a set with three elements.
-/

namespace KhovanovRozansky

namespace OrientationMap

variable {I : Type*} [Fintype I]

/-- The fibre of an orientation map over `-1` is the complement of the fibre over `1`. -/
theorem card_fibre_neg_one (s : I → ℤˣ) :
    Fintype.card {i // s i = -1} = Fintype.card {i // ¬ s i = 1} :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [h])

/-- Property. A balanced orientation map takes the value `1` on half of the set and the value
`-1` on the other half. -/
theorem card_eq_two_mul (s : I → ℤˣ) (h : IsBalancedOrientationMap s) :
    Fintype.card I = 2 * Fintype.card {i // s i = 1} ∧
      Fintype.card I = 2 * Fintype.card {i // s i = -1} := by
  have h1 := Fintype.card_subtype_compl (fun i => s i = 1)
  have h2 := card_fibre_neg_one s
  have h3 : Fintype.card {i // s i = 1} ≤ Fintype.card I := Fintype.card_subtype_le _
  have h4 : Fintype.card {i // s i = 1} = Fintype.card {i // s i = -1} := h
  omega

/-- Property. An orientation map is balanced if and only if its signs add up to zero. -/
theorem isBalancedOrientationMap_iff_sum_eq_zero (s : I → ℤˣ) :
    IsBalancedOrientationMap s ↔ ∑ i, (s i : ℤ) = 0 := by
  have h1 := Fintype.card_subtype_compl (fun i => s i = 1)
  have h2 := card_fibre_neg_one s
  have h3 : Fintype.card {i // s i = 1} ≤ Fintype.card I := Fintype.card_subtype_le _
  have hsum : ∑ i, (s i : ℤ) =
      (Fintype.card {i // s i = 1} : ℤ) - (Fintype.card {i // ¬ s i = 1} : ℤ) := by
    have e : ∀ i, (s i : ℤ) = if s i = 1 then 1 else -1 := by
      intro i
      rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_ite, Fintype.card_subtype,
      Fintype.card_subtype]
    simp
    ring
  unfold IsBalancedOrientationMap
  rw [hsum]
  omega

/-- Property. Exchanging the two signs keeps an orientation map balanced. -/
theorem isBalancedOrientationMap_neg_iff (s : I → ℤˣ) :
    IsBalancedOrientationMap (fun i => -s i) ↔ IsBalancedOrientationMap s := by
  rw [isBalancedOrientationMap_iff_sum_eq_zero, isBalancedOrientationMap_iff_sum_eq_zero]
  simp [Finset.sum_neg_distrib]

/-- Property. Relabelling the set keeps an orientation map balanced. -/
theorem isBalancedOrientationMap_comp_equiv {J : Type*} [Fintype J] (e : J ≃ I) (s : I → ℤˣ) :
    IsBalancedOrientationMap (s ∘ e) ↔ IsBalancedOrientationMap s := by
  rw [isBalancedOrientationMap_iff_sum_eq_zero, isBalancedOrientationMap_iff_sum_eq_zero]
  exact (Equiv.sum_comp e fun i => (s i : ℤ)) ▸ Iff.rfl

/-- Property. A finite set has a balanced orientation map if and only if its number of elements
is even. -/
theorem exists_isBalancedOrientationMap_iff :
    (∃ s : I → ℤˣ, IsBalancedOrientationMap s) ↔ Even (Fintype.card I) := by
  constructor
  · rintro ⟨s, h⟩
    exact ⟨_, (card_eq_two_mul s h).1.trans (two_mul _)⟩
  · rintro ⟨k, hk⟩
    classical
    let e : I ≃ Fin (k + k) := (Fintype.equivFin I).trans (finCongr hk)
    refine ⟨fun i => if (e i : ℕ) < k then 1 else -1, ?_⟩
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    have h1 : Fintype.card {i // (if (e i : ℕ) < k then (1 : ℤˣ) else -1) = 1} = k := by
      have e1 : {i // (if (e i : ℕ) < k then (1 : ℤˣ) else -1) = 1} ≃
          {j : Fin (k + k) // (j : ℕ) < k} :=
        e.subtypeEquiv fun i => by
          by_cases h : (e i : ℕ) < k <;> simp [h, hne]
      rw [Fintype.card_congr e1, Fintype.card_subtype]
      have e2 : (Finset.univ.filter fun j : Fin (k + k) => (j : ℕ) < k) =
          (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb (Nat.le_add_right k k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply]
        constructor
        · intro hj
          exact ⟨⟨j, hj⟩, rfl⟩
        · rintro ⟨i, rfl⟩
          exact i.2
      rw [e2, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have h2 := card_fibre_neg_one (fun i => if (e i : ℕ) < k then (1 : ℤˣ) else -1)
    have h3 := Fintype.card_subtype_compl
      (fun i => (if (e i : ℕ) < k then (1 : ℤˣ) else -1) = 1)
    show Fintype.card {i // (if (e i : ℕ) < k then (1 : ℤˣ) else -1) = 1} =
      Fintype.card {i // (if (e i : ℕ) < k then (1 : ℤˣ) else -1) = -1}
    omega

/-- Example. On a set with two elements, the orientation map `(1, -1)` is balanced. -/
theorem isBalancedOrientationMap_pair :
    IsBalancedOrientationMap (![1, -1] : Fin 2 → ℤˣ) := by
  unfold IsBalancedOrientationMap
  decide

/-- Example. On a set with four elements, the orientation map `(1, -1, -1, 1)` is balanced. -/
theorem isBalancedOrientationMap_four :
    IsBalancedOrientationMap (![1, -1, -1, 1] : Fin 4 → ℤˣ) := by
  unfold IsBalancedOrientationMap
  decide

/-- Example. The only orientation map on the empty set is balanced. -/
theorem isBalancedOrientationMap_of_isEmpty [IsEmpty I] (s : I → ℤˣ) :
    IsBalancedOrientationMap s := by
  rw [isBalancedOrientationMap_iff_sum_eq_zero]
  simp

/-- Non-example. On a set with two elements, the orientation maps `(1, 1)` and `(-1, -1)` are
not balanced. -/
theorem not_isBalancedOrientationMap_const_pair :
    ¬ IsBalancedOrientationMap (![1, 1] : Fin 2 → ℤˣ) ∧
      ¬ IsBalancedOrientationMap (![-1, -1] : Fin 2 → ℤˣ) := by
  unfold IsBalancedOrientationMap
  decide

/-- Non-example. A constant orientation map is balanced only on the empty set. -/
theorem isBalancedOrientationMap_const_iff (u : ℤˣ) :
    IsBalancedOrientationMap (fun _ : I => u) ↔ IsEmpty I := by
  rw [isBalancedOrientationMap_iff_sum_eq_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_eq_zero, ← Fintype.card_eq_zero_iff]
  simp

/-- Non-example. No orientation map on a set with three elements is balanced. -/
theorem not_isBalancedOrientationMap_three (s : Fin 3 → ℤˣ) : ¬ IsBalancedOrientationMap s := by
  intro h
  have h1 := (exists_isBalancedOrientationMap_iff (I := Fin 3)).1 ⟨s, h⟩
  rw [Fintype.card_fin] at h1
  exact absurd h1 (by decide)

/-- Link. An orientation map on a finite set is balanced in the sense of this file if and only
if it is balanced in the sense used for the boundaries of tangle cobordisms, where the two
fibres are counted by `Nat.card`. -/
theorem isBalancedOrientationMap_iff_isBalanced {J : Type} [Fintype J] (s : J → ℤˣ) :
    IsBalancedOrientationMap s ↔ IsBalanced s := by
  unfold IsBalancedOrientationMap IsBalanced
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

end OrientationMap

end KhovanovRozansky
