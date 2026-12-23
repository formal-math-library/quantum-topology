/-
Parts with four ends that are added to a part of a diagram.
-/
import Canon.Lemmas.Diagram.FourEndShapes
import Canon.Lemmas.Diagram.LargestParts

/-!
# Growth by parts with four ends

A part of a prime diagram grows if parts with four ends are added to it, one after the other, so
that discs with at most eight ends arise.  Where growth comes to an end, several parts have to be
added at the same time; a shape says how they are joined.

## Main definitions

* `RefinedNotions.Extends`: a part with four ends is added.
* `RefinedNotions.ExtendsBySmall`: a part with four ends and at most two crossings is added.
* `RefinedNotions.IsShape`: several parts with four ends are joined to a part in a given way.

## Main results

* `Diagram.PD.IsPrime.exists_of_not_preconnected`: parts with at most ten ends that are not
  connected.
* `Diagram.PD.IsLargestPair.ncard_lt`: parts with four ends outside a largest part are small.
-/

open Diagram

namespace RefinedNotions

variable {D : PD} {S B X T Z : Set D.Crossing}

/-- A part with four ends and at most five crossings is added to a part outside of which there are
more than eleven crossings, so that a disc with at most eight ends arises. -/
def Extends (D : PD) (X Y : Set D.Crossing) : Prop :=
  11 < Xᶜ.ncard ∧ ∃ T, D.numOut T = 4 ∧ T.ncard ≤ 5 ∧ Disjoint X T ∧ Y = X ∪ T ∧
    D.IsDiscPart Y ∧ D.numOut Y ≤ 8

/-- A part with four ends and at most two crossings is added, so that a disc with at most eight ends
arises. -/
def ExtendsBySmall (D : PD) (X Y : Set D.Crossing) : Prop :=
  ∃ T, D.numOut T = 4 ∧ T.ncard ≤ 2 ∧ Disjoint X T ∧ Y = X ∪ T ∧ D.IsDiscPart Y ∧ D.numOut Y ≤ 8

/-- The parts `T 1`, `T 2`, … have four ends, and the list `E` says how they are joined to each
other and to the part `T 0`, and how many crossings they have: one arc leads from `T (i + 1)` to
each part with a number in `E[i].1`, and none to the other parts before it.  Discs cut out the first
parts together. -/
structure IsShape (D : PD) (E : List (List ℕ × ℕ)) (T : ℕ → Set D.Crossing) : Prop where
  /-- The parts have no crossing in common. -/
  disjoint {i j : ℕ} : j < i → i ≤ E.length → Disjoint (T j) (T i)
  /-- The parts have as many crossings as the list says. -/
  ncard_eq (i : ℕ) (hi : i < E.length) : (T (i + 1)).ncard = E[i].2
  /-- The parts have four ends. -/
  numOut_eq {i : ℕ} : i < E.length → D.numOut (T (i + 1)) = 4
  /-- The parts are joined as the list says. -/
  numOut_union (i : ℕ) (hi : i < E.length) (j : ℕ) : j ≤ i →
    D.numOut (T j ∪ T (i + 1)) + (if j ∈ E[i].1 then 2 else 0) = D.numOut (T j) + 4
  /-- Discs cut out the first parts together. -/
  isDiscPart (i : ℕ) : i ≤ E.length → D.IsDiscPart (⋃ j ≤ i, T j)

/-- A part with at most ten ends that is not connected is made of a part with four ends and a part
with four or six. -/
theorem _root_.Diagram.PD.IsPrime.exists_of_not_preconnected (hP : D.IsPrime) (h : D.numOut Z ≤ 10)
    (hZ : ¬((SimpleGraph.fromRel D.Adj).induce Z).Preconnected) :
    ∃ A A', A.Nonempty ∧ A'.Nonempty ∧ Disjoint A A' ∧ A ∪ A' = Z ∧
      (∀ d : D.Dart, d.1 ∈ A → (D.edge d).1 ∉ A') ∧ D.numOut A + D.numOut A' = D.numOut Z ∧
        D.numOut A = 4 := by
  rw [SimpleGraph.preconnected_iff_closed] at hZ
  push Not at hZ
  obtain ⟨K, hK, hne, hcl, hKZ⟩ := hZ
  have hne' : (Z \ K).Nonempty := Set.sdiff_nonempty.2 fun h => hKZ (hK.antisymm h)
  have h1 : ∀ d : D.Dart, d.1 ∈ K → (D.edge d).1 ∉ Z \ K := fun d hd hd' =>
    hd'.2 (hcl _ hd _ hd'.1 ((SimpleGraph.fromRel_adj _ _ _).2
      ⟨fun e => hd'.2 (e ▸ hd), Or.inl ⟨d.2, rfl⟩⟩))
  have h2 := PD.numOut_union h1 Set.disjoint_sdiff_right
  rw [Set.union_sdiff_cancel hK] at h2
  have h3 := hP.four_le_numOut hne (hne'.mono fun x hx => hx.2)
  have h4 := hP.four_le_numOut hne' (hne.mono fun x hx hx' => hx'.2 hx)
  obtain ⟨m, hm⟩ := D.even_numOut K
  obtain ⟨m', hm'⟩ := D.even_numOut (Z \ K)
  by_cases h5 : D.numOut K = 4
  · exact ⟨K, Z \ K, hne, hne', Set.disjoint_sdiff_right, Set.union_sdiff_cancel hK, h1, h2.symm,
      h5⟩
  · exact ⟨Z \ K, K, hne', hne, Set.disjoint_sdiff_left, Set.sdiff_union_of_subset hK,
      fun d hd hd' => h1 _ hd' (by rwa [D.edge_edge]), by omega, by omega⟩

/-- A part with four ends outside a largest part is smaller than the second one. -/
theorem _root_.Diagram.PD.IsLargestPair.ncard_lt (h : D.IsLargestPair S B) (hP : D.IsPrime)
    (hS : B.ncard + 1 < Sᶜ.ncard) (hT : T.Nonempty) (hST : Disjoint S T) (h4 : D.numOut T ≤ 4) :
    T.ncard < B.ncard := by
  have hTS : T ⊆ Sᶜ := Set.subset_compl_iff_disjoint_left.2 hST
  have hne : Sᶜ.Nonempty := hT.mono hTS
  have h0 := h.ncard_le_right T hST (fun h1 => by
    have h2 := h.numOut_left
    rw [← D.numOut_compl, ← h1] at h2
    omega) (by omega)
  obtain ⟨d, hd, hdS, hdT⟩ := (h.left.compl hne).exists_arc hTS hT
    (Set.sdiff_nonempty.2 fun h1 => by
      have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
      omega)
  have h1 := PD.numOut_insert hdT (hP.edge_fst_ne_self (ne_of_mem_of_not_mem hd hdT) _)
  have h2 := PD.numTo_pos_iff.2 (⟨(D.edge d).2, by rwa [Prod.mk.eta, D.edge_edge]⟩ :
    ∃ i, (D.edge ((D.edge d).1, i)).1 ∈ T)
  have h3 := Set.ncard_insert_of_notMem hdT
  have h5 := h.ncard_le_right (insert (D.edge d).1 T) (Set.disjoint_insert_right.2 ⟨hdS, hST⟩)
    (fun h5 => by
      rw [h5] at h3
      omega) (by omega)
  omega

/-- Sets of crossings that are joined by an arc are connected together. -/
theorem _root_.Diagram.PD.preconnected_union
    (hX : ((SimpleGraph.fromRel D.Adj).induce X).Preconnected)
    (hT : ((SimpleGraph.fromRel D.Adj).induce T).Preconnected) (hXT : Disjoint X T) {d : D.Dart}
    (hd : d.1 ∈ X) (hd' : (D.edge d).1 ∈ T) :
    ((SimpleGraph.fromRel D.Adj).induce (X ∪ T)).Preconnected := by
  have h1 := SimpleGraph.induce_pair_connected_of_adj ((SimpleGraph.fromRel_adj D.Adj _ _).2
    ⟨fun h : d.1 = (D.edge d).1 => Set.disjoint_left.1 hXT hd (h ▸ hd'), Or.inl ⟨d.2, rfl⟩⟩)
  have h2 := SimpleGraph.induce_union_connected hX h1.preconnected ⟨d.1, hd, Or.inl rfl⟩
  have h3 := SimpleGraph.induce_union_connected h2.preconnected hT ⟨_, Or.inr (Or.inr rfl), hd'⟩
  have h4 : X ∪ {d.1, (D.edge d).1} ∪ T = X ∪ T := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((h | rfl | rfl) | h) <;> tauto
    · tauto
  rw [← h4]
  exact h3.preconnected

end RefinedNotions
