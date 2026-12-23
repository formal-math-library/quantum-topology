/-
Parts of a prime knot diagram with six ends and at most ten crossings.
-/
import Canon.Lemmas.Diagram.EightEnds

/-!
# Parts of a prime knot diagram with six ends and at most ten crossings

Parts of a prime knot diagram with at most six ends and at most ten crossings can be taken apart by
single crossings and clasps, that is, two crossings with two arcs between them, so that there are
never more than eight ends.

If at most eight crossings are left, any choice will do: as long as there are at most eight ends
something comes off.  So parts with at most nine crossings can be taken apart.  If there are ten
crossings, the first one has to be chosen well.  Suppose that one cannot go on after any of them.
Then two neighbours on the rim always cut the part in two.  A smallest side that arises in this way
has at most four crossings, two of them on the rim, and the latter have no neighbours on the rim.
So all their other arcs lead to the remaining two crossings, and no arc is left that leads out of
the side.

## Main definition

* `Diagram.PD.Sheds`: a crossing or a clasp can be taken off a part so that at most eight ends are
  left.

## Main results

* `Diagram.PD.IsPrime.sheds_of_ncard_le_eight`: parts with at most eight ends and crossings.
* `Diagram.PD.IsPrime.exists_sheds`: parts with six ends and ten crossings.
* `Diagram.PD.IsPrime.induction_of_numOut_le_six`: what holds for a crossing and is kept if a
  crossing or a clasp is added holds for all parts with at most six ends and at most ten crossings.
-/

namespace Diagram

namespace PD

variable {D : PD} {X K L : Set D.Crossing} {c d : D.Crossing}

/-- As many arcs lead from one crossing to another one as back. -/
theorem numTo_singleton_comm (hcd : c ≠ d) (hloop : ∀ c i, (D.edge (c, i)).1 ≠ c) :
    D.numTo c {d} = D.numTo d {c} := by
  have h1 := numOut_insert (S := {d}) (c := c) (by simpa using hcd) (hloop c)
  have h2 := numOut_insert (S := {c}) (c := d) (by simpa using hcd.symm) (hloop d)
  rw [numOut_singleton (hloop d)] at h1
  rw [numOut_singleton (hloop c), Set.pair_comm] at h2
  lia

/-- Two connected sets of crossings with an arc between them make up a connected set. -/
theorem preconnected_induce_union (hK : ((SimpleGraph.fromRel D.Adj).induce K).Preconnected)
    (hL : ((SimpleGraph.fromRel D.Adj).induce L).Preconnected) {d : D.Dart} (hd : d.1 ∈ K)
    (hd' : (D.edge d).1 ∈ L) (hdK : (D.edge d).1 ≠ d.1) :
    ((SimpleGraph.fromRel D.Adj).induce (K ∪ L)).Preconnected :=
  (SimpleGraph.connected_induce_union hK hL hd hd' ((SimpleGraph.fromRel_adj _ _ _).2
    ⟨hdK.symm, Or.inl ⟨d.2, rfl⟩⟩)).preconnected

/-- No arc leads from a crossing to itself. -/
theorem numTo_sdiff_self (hloop : ∀ c i, (D.edge (c, i)).1 ≠ c) (c : D.Crossing)
    (X : Set D.Crossing) : D.numTo c (X \ {c}) = D.numTo c X := by
  rw [numTo, numTo]
  congr 1
  ext i
  exact and_iff_left (hloop c i)

/-- The rest of a part without one crossing on its rim is cut out by a disc if it is connected. -/
theorem IsDiscPart.sdiff_singleton (hX : D.IsDiscPart X) (hc : c ∈ X) (h : 0 < D.numTo c Xᶜ)
    (hne : (X \ {c}).Nonempty)
    (hin : ((SimpleGraph.fromRel D.Adj).induce (X \ {c})).Preconnected) :
    D.IsDiscPart (X \ {c}) := by
  refine ⟨hne, hin, ?_⟩
  rw [Set.compl_sdiff, Set.singleton_union]
  exact preconnected_induce_insert hX.outside (not_not.2 hc) (numTo_pos_iff.1 h)

/-- An arc leads from each piece of a part to the rest of it. -/
theorem IsDiscPart.exists_arc (hX : D.IsDiscPart X) (hK : K ⊆ X) (hne : K.Nonempty)
    (hL : (X \ K).Nonempty) : ∃ d : D.Dart, d.1 ∈ K ∧ (D.edge d).1 ∈ X \ K := by
  by_contra! h
  obtain ⟨x, hx, hxK⟩ := hL
  refine hxK ((SimpleGraph.preconnected_iff_closed.1 hX.inside K hK hne
    fun a ha b hb hab => by_contra fun hbK => ?_).ge hx)
  obtain ⟨i, rfl⟩ : D.Adj a b := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with h | h
    · exact h
    · exact D.adj_symm h
  exact h (a, i) ha ⟨hb, hbK⟩

/-- One or two crossings that make up a part with four ends can be taken off the part `X` so that at
most eight ends are left. -/
def Sheds (D : PD) (X : Set D.Crossing) : Prop :=
  ∃ U ⊆ X, U.Nonempty ∧ U.ncard ≤ 2 ∧ D.numOut U = 4 ∧ D.IsDiscPart (X \ U) ∧ D.numOut (X \ U) ≤ 8

/-- A single crossing is taken off. -/
theorem IsDiscPart.sheds (hX : D.IsDiscPart (X \ {c})) (h8 : D.numOut (X \ {c}) ≤ 8) (hc : c ∈ X)
    (hloop : ∀ c i, (D.edge (c, i)).1 ≠ c) : D.Sheds X :=
  ⟨{c}, Set.singleton_subset_iff.2 hc, Set.singleton_nonempty c, by simp,
    numOut_singleton (hloop c), hX, h8⟩

/-- Two crossings on the rim of a part with eight ends can be taken off if two arcs lead from one to
the other and the rest is connected. -/
theorem IsDiscPart.sheds_of_pair (hX : D.IsDiscPart X) (h8 : D.numOut X = 8)
    (hloop : ∀ c i, (D.edge (c, i)).1 ≠ c) (hc : c ∈ X) (hd : d ∈ X) (hcd : c ≠ d)
    (h2 : D.numTo c {d} = 2) (hc1 : D.numTo c Xᶜ = 1) (hd1 : D.numTo d Xᶜ = 1)
    (hne : (X \ {c, d}).Nonempty)
    (hin : ((SimpleGraph.fromRel D.Adj).induce (X \ {c, d})).Preconnected) : D.Sheds X := by
  have e1 : (X \ {d}) \ {c} = X \ {c, d} := by
    rw [Set.sdiff_sdiff, Set.union_singleton]
  have h3 := numOut_insert (S := {d}) (c := c) (by simpa using hcd) (hloop c)
  rw [numOut_singleton (hloop d)] at h3
  refine ⟨{c, d}, Set.insert_subset hc (Set.singleton_subset_iff.2 hd), Set.insert_nonempty _ _,
    (Set.ncard_pair hcd).le, by lia, ⟨hne, hin, ?_⟩, ?_⟩
  · rw [Set.compl_sdiff, Set.insert_union, Set.singleton_union]
    obtain ⟨i, hi⟩ := numTo_pos_iff.1 (by lia : 0 < D.numTo c Xᶜ)
    refine preconnected_induce_insert (preconnected_induce_insert hX.outside (not_not.2 hd)
      (numTo_pos_iff.1 (by omega))) (fun h => h.elim hcd fun h => h hc) ⟨i, Or.inr hi⟩
  · have h3 := numOut_sdiff_singleton hd (hloop d)
    have h4 := numOut_sdiff_singleton (X := X \ {d}) (c := c) ⟨hc, hcd⟩ (hloop c)
    have h5 := numTo_add_numTo_compl c X
    have h6 := numTo_add_numTo_compl d X
    have h7 := numTo_union (D := D) (Set.disjoint_sdiff_left (s := {d}) (t := X)) c
    rw [Set.sdiff_union_of_subset (Set.singleton_subset_iff.2 hd)] at h7
    rw [numTo_sdiff_self hloop] at h3 h4
    rw [e1] at h4
    lia

/-- Let a part with eight ends contain a part `K` with four ends and at most three crossings, from
which one arc leads to the rest.  Then something can be taken off. -/
theorem IsPrime.sheds_of_ncard_le_three (hP : D.IsPrime) (hX : D.IsDiscPart X)
    (h8 : D.numOut X = 8) (hloop : ∀ c i, (D.edge (c, i)).1 ≠ c) (hK : K ⊆ X)
    (hK4 : D.numOut K = 4) (h3 : K.ncard ≤ 3)
    (hin : ((SimpleGraph.fromRel D.Adj).induce (X \ K)).Preconnected) {a : D.Dart} (ha : a.1 ∈ K)
    (ha' : (D.edge a).1 ∈ X \ K) (huniq : ∀ d : D.Dart, d.1 ∈ K → (D.edge d).1 ∈ X \ K → d = a) :
    D.Sheds X := by
  have hto : ∀ u, D.numTo u K + D.numTo u (X \ K) + D.numTo u Xᶜ = 4 := fun u => by
    rw [← numTo_union Set.disjoint_sdiff_right, Set.union_sdiff_cancel hK, numTo_add_numTo_compl]
  have hz : ∀ u ∈ K, u ≠ a.1 → D.numTo u (X \ K) = 0 := fun u hu hua => by
    by_contra h
    obtain ⟨i, hi⟩ := numTo_pos_iff.1 (Nat.pos_of_ne_zero h)
    exact hua (congrArg Prod.fst (huniq (u, i) hu hi))
  by_cases hfree : ∃ u ∈ K, 2 ≤ D.numTo u Xᶜ
  · obtain ⟨u, hu, hu2⟩ := hfree
    have h1 := numOut_sdiff_singleton (hK hu) (hloop u)
    have h2 := numOut_sdiff_singleton hu (hloop u)
    have h4 := hto u
    rw [numTo_sdiff_self hloop] at h1 h2
    have h5 := numTo_add_numTo_compl u X
    have h6 : X \ {u} = (K \ {u}) ∪ (X \ K) := by
      ext c
      have h7 : c = u → c ∈ K := fun h => h ▸ hu
      have h8 : c ∈ K → c ∈ X := fun h => hK h
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union]
      tauto
    refine (hX.sdiff_singleton (hK hu) (by lia) ⟨_, h6.ge (Or.inr ha')⟩ ?_).sheds (by lia)
      (hK hu) hloop
    rw [h6]
    rcases (K \ {u}).eq_empty_or_nonempty with h | h
    · rwa [h, Set.empty_union]
    · have h7 := hP.four_le_numOut h ⟨u, fun h => h.2 rfl⟩
      have h8 : a.1 ≠ u := fun h => by
        have h9 : 0 < D.numTo u (X \ K) := numTo_pos_iff.2 ⟨a.2, h ▸ ha'⟩
        lia
      exact preconnected_induce_union (hP.preconnected_of_numOut_lt (by lia)) hin ⟨ha, h8⟩ ha'
        (hloop _ _)
  · push Not at hfree
    have hx : D.numTo a.1 (X \ K) ≤ 1 := (Set.ncard_le_one (Set.toFinite _)).2 fun i hi j hj => by
      have h1 := (huniq (a.1, i) ha hi).trans (huniq (a.1, j) ha hj).symm
      exact congrArg Prod.snd h1
    have hx4 := hto a.1
    have hxf := hfree a.1 ha
    have hself : ∀ c, D.numTo c {c} = 0 := fun c => by
      by_contra h
      obtain ⟨i, hi⟩ := numTo_pos_iff.1 (Nat.pos_of_ne_zero h)
      exact hloop c i hi
    have hsum : ∀ c, D.numTo c K = D.numTo c {a.1} + D.numTo c (K \ {a.1}) := fun c => by
      rw [← numTo_union Set.disjoint_sdiff_right,
        Set.union_sdiff_cancel (Set.singleton_subset_iff.2 ha)]
    have hsx := hsum a.1
    have hins := numOut_insert (S := K \ {a.1}) (c := a.1) (fun h => h.2 rfl) (hloop _)
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem ha, hK4] at hins
    rw [hself] at hsx
    have h1 : (K \ {a.1}).ncard ≤ 2 := by
      rw [Set.ncard_sdiff_singleton_of_mem ha]
      lia
    obtain h2 | h2 | h2 : (K \ {a.1}).ncard = 0 ∨ (K \ {a.1}).ncard = 1 ∨
        (K \ {a.1}).ncard = 2 := by lia
    · rw [Set.ncard_eq_zero] at h2
      have h4 : D.numTo a.1 (K \ {a.1}) = 0 := by simp [numTo, h2]
      lia
    · obtain ⟨y, hy⟩ := Set.ncard_eq_one.1 h2
      have hyK : y ∈ K \ {a.1} := hy.ge rfl
      have h5 := hto y
      have h6 := hz y hyK.1 hyK.2
      have h7 := hfree y hyK.1
      have h9 := hsum y
      rw [hy, hself, numTo_singleton_comm hyK.2 hloop] at h9
      rw [hy, numOut_singleton (hloop y)] at hins
      lia
    · obtain ⟨y, z, hyz, h⟩ := Set.ncard_eq_two.1 h2
      have hyK : y ∈ K \ {a.1} := h.ge (Or.inl rfl)
      have hzK : z ∈ K \ {a.1} := h.ge (Or.inr rfl)
      have hpair : ∀ c, D.numTo c (K \ {a.1}) = D.numTo c {y} + D.numTo c {z} := fun c => by
        rw [h, Set.insert_eq, numTo_union (by simpa using hyz)]
      have h5 := hto y
      have h6 := hz y hyK.1 hyK.2
      have h7 := hfree y hyK.1
      have h9 := hsum y
      have h5' := hto z
      have h6' := hz z hzK.1 hzK.2
      have h7' := hfree z hzK.1
      have h9' := hsum z
      have h10 := numOut_insert (S := {z}) (c := y) (by simpa using hyz) (hloop y)
      rw [hpair, hself, numTo_singleton_comm hyK.2 hloop] at h9
      rw [hpair, hself, numTo_singleton_comm hzK.2 hloop,
        numTo_singleton_comm hyz.symm hloop] at h9'
      rw [numOut_singleton (hloop z), ← h] at h10
      rw [hpair] at hsx hins
      have h11 : X \ {y, z} = {a.1} ∪ (X \ K) := by
        ext c
        rcases eq_or_ne c a.1 with rfl | hc
        · simp [← h, hK ha]
        · simp [← h, hc]
      refine hX.sheds_of_pair h8 hloop (hK hyK.1) (hK hzK.1) hyz (by lia) (by omega) (by lia)
        ⟨_, h11.ge (Or.inl rfl)⟩ ?_
      rw [h11]
      exact preconnected_induce_union (hP.isDiscPart_singleton _).inside hin rfl ha' (hloop _ _)

/-- A set of crossings out of which at most eight arcs lead is connected, or made up of two parts
with four ends. -/
theorem IsPrime.exists_sides (hP : D.IsPrime) (hX : D.numOut X ≤ 8) {y : D.Crossing} (hy : y ∉ X)
    (h : ¬ ((SimpleGraph.fromRel D.Adj).induce X).Preconnected) :
    ∃ K ⊆ X, K.Nonempty ∧ (X \ K).Nonempty ∧ D.numOut K = 4 ∧ D.numOut (X \ K) = 4 ∧
      ∀ d : D.Dart, d.1 ∈ K → (D.edge d).1 ∉ X \ K := by
  rw [SimpleGraph.preconnected_iff_closed] at h
  push Not at h
  obtain ⟨K, hK, hne, hcl, hKX⟩ := h
  have hL : (X \ K).Nonempty := Set.sdiff_nonempty.2 fun h => hKX (hK.antisymm h)
  have h0 : ∀ d : D.Dart, d.1 ∈ K → (D.edge d).1 ∉ X \ K := fun d hd hd' => hd'.2
    (hcl _ hd _ hd'.1 ((SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => hd'.2 (e ▸ hd),
      Or.inl ⟨d.2, rfl⟩⟩))
  have h1 := numOut_union h0 Set.disjoint_sdiff_right
  rw [Set.union_sdiff_cancel hK] at h1
  have h2 := hP.four_le_numOut hne ⟨y, fun h => hy (hK h)⟩
  have h3 := hP.four_le_numOut hL ⟨y, fun h => hy h.1⟩
  exact ⟨K, hK, hne, hL, by lia, by lia, h0⟩

/-- Let a crossing with two free ends cut a part with eight ends into two.  If one of the sides has
at most three crossings, then something can be taken off. -/
theorem IsPrime.sheds_of_sides (hP : D.IsPrime) (hX : D.IsDiscPart X) (h8 : D.numOut X = 8)
    (hloop : ∀ c i, (D.edge (c, i)).1 ≠ c) (hc : c ∈ X) (h2 : 2 ≤ D.numTo c Xᶜ)
    (hK : K ⊆ X \ {c}) (hne : K.Nonempty) (hL : ((X \ {c}) \ K).Nonempty) (hK4 : D.numOut K = 4)
    (hL4 : D.numOut ((X \ {c}) \ K) = 4)
    (hcl : ∀ d : D.Dart, d.1 ∈ K → (D.edge d).1 ∉ (X \ {c}) \ K) (h3 : K.ncard ≤ 3) :
    D.Sheds X := by
  set L := (X \ {c}) \ K with hLdef
  have hcK : c ∉ K := fun h => (hK h).2 rfl
  have hKX : K ⊆ X := fun x hx => (hK hx).1
  have hXK : X \ K = insert c L := by
    ext x
    rcases eq_or_ne x c with rfl | h
    · simp [hc, hcK]
    · simp [hLdef, h]
  -- an arc leads from the crossing to each side
  have key : ∀ A ⊆ X \ {c}, A.Nonempty →
      (∀ d : D.Dart, d.1 ∈ A → (D.edge d).1 ∉ (X \ {c}) \ A) → 0 < D.numTo c A := by
    intro A hA hne hcl
    obtain ⟨d, hd, hd'⟩ := hX.exists_arc (fun x hx => (hA hx).1) hne ⟨c, hc, fun h => (hA h).2 rfl⟩
    have h1 : (D.edge d).1 = c := by_contra fun h => hcl d hd ⟨⟨hd'.1, h⟩, hd'.2⟩
    exact numTo_pos_iff.2 ⟨(D.edge d).2, by rwa [← h1, Prod.mk.eta, D.edge_edge]⟩
  have hKc := key K hK hne hcl
  have hLc := key L Set.sdiff_subset hL fun d hd hd' => by
    rw [hLdef, Set.sdiff_sdiff_cancel_left hK] at hd'
    exact hcl _ hd' (by rwa [D.edge_edge])
  have hsum := numTo_union (D := D) (Set.disjoint_sdiff_right (s := K) (t := X \ {c})) c
  rw [Set.union_sdiff_cancel hK, numTo_sdiff_self hloop, ← hLdef] at hsum
  have h4 := numTo_add_numTo_compl c X
  obtain ⟨i, hi⟩ := numTo_pos_iff.1 hKc
  obtain ⟨j, hj⟩ := numTo_pos_iff.1 hLc
  refine hP.sheds_of_ncard_le_three hX h8 hloop hKX hK4 h3 ?_ (a := D.edge (c, i)) hi ?_
    fun d hd hd' => ?_
  · rw [hXK, ← Set.singleton_union]
    exact preconnected_induce_union (hP.isDiscPart_singleton c).inside
      (hP.preconnected_of_numOut_lt (by omega)) (d := (c, j)) rfl hj (hloop _ _)
  · rw [D.edge_edge]
    exact ⟨hc, hcK⟩
  · rw [hXK] at hd'
    have h5 : (D.edge d).1 = c := hd'.resolve_right (hcl d hd)
    have h6 : (D.edge d).2 = i := eq_of_numTo_le_one (c := c) (S := K) (by lia)
      (by rwa [← h5, Prod.mk.eta, D.edge_edge]) hi
    rw [← h5, ← h6, Prod.mk.eta, D.edge_edge]

/-- **Parts with at most eight ends and at most eight crossings.** -/
theorem IsPrime.sheds_of_ncard_le_eight (hP : D.IsPrime) (hk : D.numComponentsB = 1)
    (hX : D.IsDiscPart X) (hX' : Xᶜ.Nonempty) (h8 : D.numOut X ≤ 8) (h1 : 1 < X.ncard)
    (hn : X.ncard ≤ 8) : D.Sheds X := by
  obtain ⟨x, hx⟩ := hX.nonempty
  obtain ⟨y, hy⟩ := hX'
  have hloop := hP.edge_fst_ne_self fun h : x = y => hy (h ▸ hx)
  rcases h8.lt_or_eq with h | h8
  · obtain ⟨c, hc, -, h2, h3⟩ := hP.exists_isDiscPart_sdiff_singleton hX ⟨y, hy⟩ h h1
    exact h2.sheds h3 hc hloop
  by_cases hfree : ∃ c ∈ X, 2 ≤ D.numTo c Xᶜ
  · obtain ⟨c, hc, hc2⟩ := hfree
    obtain ⟨z, hz, hzc⟩ := (Set.one_lt_ncard_iff_nontrivial.1 h1).exists_ne c
    have h2 := numOut_sdiff_singleton hc (hloop c)
    rw [numTo_sdiff_self hloop] at h2
    have h3 := numTo_add_numTo_compl c X
    by_cases hcon : ((SimpleGraph.fromRel D.Adj).induce (X \ {c})).Preconnected
    · exact (hX.sdiff_singleton hc (by omega) ⟨z, hz, hzc⟩ hcon).sheds (by lia) hc hloop
    obtain ⟨K, hK, hne, hL, hK4, hL4, hcl⟩ := hP.exists_sides (by omega) (fun h => h.2 rfl) hcon
    have h4 := Set.ncard_sdiff_add_ncard_of_subset hK
    rw [Set.ncard_sdiff_singleton_of_mem hc] at h4
    by_cases h5 : K.ncard ≤ 3
    · exact hP.sheds_of_sides hX h8 hloop hc hc2 hK hne hL hK4 hL4 hcl h5
    · have h6 : (X \ {c}) \ ((X \ {c}) \ K) = K := Set.sdiff_sdiff_cancel_left hK
      refine hP.sheds_of_sides (K := (X \ {c}) \ K) hX h8 hloop hc hc2 Set.sdiff_subset hL
        (by rwa [h6]) hL4 (by rwa [h6]) (fun d hd hd' => ?_) (by lia)
      rw [h6] at hd'
      exact hcl _ hd' (by rwa [D.edge_edge])
  · push Not at hfree
    -- each crossing has one free end
    set F := {d : D.Dart | d.1 ∈ X ∧ (D.edge d).1 ∉ X} with hF
    have hinj : Set.InjOn (fun d : D.Dart => d.1) F := by
      rintro ⟨u, i⟩ ⟨hd, hd'⟩ ⟨u', j⟩ ⟨-, he'⟩ (rfl : u = u')
      exact Prod.ext rfl (eq_of_numTo_le_one (c := u) (S := Xᶜ) (Nat.lt_succ_iff.1 (hfree u hd)) hd'
        he')
    have himage : (fun d : D.Dart => d.1) '' F = X := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · rintro _ ⟨d, hd, rfl⟩
        exact hd.1
      · rw [hinj.ncard_image]
        exact hn.trans h8.ge
    obtain ⟨U, hU, hne, hU4, hXU, hXU8⟩ := hP.exists_four_ends hk hX ⟨y, hy⟩ h8.le h1 (by lia)
    rcases le_or_gt U.ncard 2 with h2 | h2
    · exact ⟨U, hU, hne, h2, hU4, hXU, hXU8⟩
    · obtain ⟨a, ha, ha'⟩ := hX.exists_arc hU hne hXU.nonempty
      have h3 : (F ∩ {d | d.1 ∈ U}).ncard = U.ncard := by
        rw [← (hinj.mono Set.inter_subset_left).ncard_image]
        congr 1
        ext u
        constructor
        · rintro ⟨d, hd, rfl⟩
          exact hd.2
        · intro hu
          obtain ⟨d, hd, rfl⟩ := himage.ge (hU hu)
          exact ⟨d, ⟨hd, hu⟩, rfl⟩
      have h4 : ∀ A : Set D.Dart, (∀ d ∈ A, d.1 ∈ U ∧ (D.edge d).1 ∈ X \ U) →
          A.ncard + U.ncard ≤ 4 := fun A hA => by
        rw [← h3, ← Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
        · refine (Set.ncard_le_ncard (Set.union_subset (fun d hd => ?_) fun d hd => ?_)
            (Set.toFinite _)).trans_eq hU4
          · exact ⟨(hA d hd).1, (hA d hd).2.2⟩
          · exact ⟨hd.2, fun h => hd.1.2 (hU h)⟩
        · exact Set.disjoint_left.2 fun d hd hd' => hd'.1.2 (hA d hd).2.1
      have h5 := h4 {a} (by rintro _ rfl; exact ⟨ha, ha'⟩)
      rw [Set.ncard_singleton] at h5
      refine hP.sheds_of_ncard_le_three hX h8 hloop hU hU4 (by lia) hXU.inside ha ha'
        fun d hd hd' => by_contra fun hda => ?_
      have h6 := h4 {d, a} (by rintro _ (rfl | rfl); exacts [⟨hd, hd'⟩, ⟨ha, ha'⟩])
      rw [Set.ncard_pair hda] at h6
      lia

/-- Two crossings `x` and `y` on the rim of the part `O`, with an arc between them, cut it in two;
`K` is one of the two sides. -/
structure IsSide (D : PD) (O : Set D.Crossing) (x y : D.Crossing) (K : Set D.Crossing) : Prop where
  /-- The first crossing belongs to the part. -/
  left_mem : x ∈ O
  /-- The second crossing belongs to the part. -/
  right_mem : y ∈ O
  /-- The crossings are different. -/
  ne : x ≠ y
  /-- The first crossing has one free end. -/
  numTo_left : D.numTo x Oᶜ = 1
  /-- The second crossing has one free end. -/
  numTo_right : D.numTo y Oᶜ = 1
  /-- An arc leads from one crossing to the other one. -/
  numTo_pos : 0 < D.numTo x {y}
  /-- The side lies in the part and does not contain the two crossings. -/
  subset : K ⊆ O \ {x, y}
  /-- The side has a crossing. -/
  nonempty : K.Nonempty
  /-- The other side has a crossing. -/
  nonempty_sdiff : ((O \ {x, y}) \ K).Nonempty
  /-- No arc leads from one side to the other one. -/
  notMem : ∀ d : D.Dart, d.1 ∈ K → (D.edge d).1 ∉ (O \ {x, y}) \ K

section IsSide

variable {O : Set D.Crossing} {x y : D.Crossing}

theorem IsSide.symm (h : D.IsSide O x y K) (hloop : ∀ c i, (D.edge (c, i)).1 ≠ c) :
    D.IsSide O y x K where
  left_mem := h.right_mem
  right_mem := h.left_mem
  ne := h.ne.symm
  numTo_left := h.numTo_right
  numTo_right := h.numTo_left
  numTo_pos := numTo_singleton_comm h.ne hloop ▸ h.numTo_pos
  subset := Set.pair_comm x y ▸ h.subset
  nonempty := h.nonempty
  nonempty_sdiff := Set.pair_comm x y ▸ h.nonempty_sdiff
  notMem := Set.pair_comm x y ▸ h.notMem

/-- The other side. -/
theorem IsSide.sdiff (h : D.IsSide O x y K) : D.IsSide O x y ((O \ {x, y}) \ K) where
  __ := h
  subset := Set.sdiff_subset
  nonempty := h.nonempty_sdiff
  nonempty_sdiff := by rw [Set.sdiff_sdiff_cancel_left h.subset]; exact h.nonempty
  notMem d hd hd' := by
    rw [Set.sdiff_sdiff_cancel_left h.subset] at hd'
    exact h.notMem _ hd' (by rwa [D.edge_edge])

end IsSide

/-- **Parts with six ends and ten crossings.** -/
theorem IsPrime.exists_sheds (hP : D.IsPrime) {O : Set D.Crossing} (hO : D.IsDiscPart O)
    (hO' : Oᶜ.Nonempty) (h6 : D.numOut O = 6) (h10 : O.ncard = 10)
    (hring : ∀ u ∈ O, D.numTo u Oᶜ ≤ 1) :
    ∃ c ∈ O, D.IsDiscPart (O \ {c}) ∧ D.numOut (O \ {c}) ≤ 8 ∧ D.Sheds (O \ {c}) := by
  obtain ⟨x₀, hx₀⟩ := hO.nonempty
  obtain ⟨y₀, hy₀⟩ := hO'
  have hloop := hP.edge_fst_ne_self fun h : x₀ = y₀ => hy₀ (h ▸ hx₀)
  by_contra! H
  have hout : ∀ x ∈ O, D.numTo x Oᶜ = 1 → D.numOut (O \ {x}) = 8 := fun x hx h1 => by
    have h2 := numOut_sdiff_singleton hx (hloop x)
    have h3 := numTo_add_numTo_compl x O
    rw [numTo_sdiff_self hloop] at h2
    lia
  -- after a crossing on the rim no second one can be taken off
  have hcut : ∀ x ∈ O, ∀ y ∈ O, y ≠ x → D.numTo x Oᶜ = 1 → 2 ≤ D.numTo y (O \ {x})ᶜ →
      0 < D.numTo y (O \ {x}) →
        ¬ ((SimpleGraph.fromRel D.Adj).induce ((O \ {x}) \ {y})).Preconnected := by
    intro x hx y hy hyx h1 h2 h3 hcon
    obtain ⟨i, hi⟩ := numTo_pos_iff.1 h3
    have hi' : (D.edge (y, i)).1 ∈ (O \ {x}) \ {y} := ⟨hi, hloop y i⟩
    have hy' : y ∈ O \ {x} := ⟨hy, hyx⟩
    have h4 : D.IsDiscPart (O \ {x}) := by
      refine hO.sdiff_singleton hx (by lia) ⟨y, hy'⟩ ?_
      have h5 := preconnected_induce_insert hcon (c := y) (fun h => h.2 rfl) ⟨i, hi'⟩
      rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hy'] at h5
    have h5 := numOut_sdiff_singleton hy' (hloop y)
    have h6 := numTo_add_numTo_compl y (O \ {x})
    rw [numTo_sdiff_self hloop, hout x hx h1] at h5
    have h7 := h4.sdiff_singleton hy' (by omega) ⟨_, hi'⟩ hcon
    exact H x hx h4 (hout x hx h1).le (h7.sheds (by lia) hy' hloop)
  have e2 : ∀ x y, (O \ {x}) \ {y} = O \ {x, y} := fun x y => by
    rw [Set.sdiff_sdiff, Set.union_singleton, Set.pair_comm]
  have hpair : ∀ {x y : D.Crossing}, x ∈ O → y ∈ O → x ≠ y → D.numTo x {y} ≤ 2 := by
    intro x y hx hy hxy
    have h1 := numOut_insert (S := {y}) (c := x) (by simpa using hxy) (hloop x)
    rw [numOut_singleton (hloop y)] at h1
    have h2 := hP.four_le_numOut (S := {x, y}) (Set.insert_nonempty _ _)
      ⟨y₀, by rintro (rfl | rfl) <;> exact hy₀ ‹_›⟩
    lia
  -- the arcs from a crossing on the rim
  have hsum : ∀ x ∈ O, ∀ y ∈ O, x ≠ y →
      D.numTo x {y} + D.numTo x (O \ {x, y}) + D.numTo x Oᶜ = 4 := by
    intro x hx y hy hxy
    have hy' : y ∈ O \ {x} := ⟨hy, hxy.symm⟩
    have h1 := numTo_union (D := D) (Set.disjoint_sdiff_right (s := {y}) (t := O \ {x})) x
    rw [Set.union_sdiff_cancel (Set.singleton_subset_iff.2 hy'), e2, numTo_sdiff_self hloop] at h1
    have h2 := numTo_add_numTo_compl x O
    omega
  have hfree : ∀ x ∈ O, ∀ y, D.numTo y (O \ {x})ᶜ = D.numTo y {x} + D.numTo y Oᶜ := fun x hx y => by
    rw [Set.compl_sdiff, numTo_union (by simpa using hx)]
  have hout2 : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → D.numTo x Oᶜ = 1 → D.numTo y Oᶜ = 1 →
      D.numOut (O \ {x, y}) + 2 * D.numTo x {y} = 10 := by
    intro x hx y hy hxy h1 h2
    have h3 := hfree x hx y
    have h4 := numTo_add_numTo_compl y (O \ {x})
    have h5 := numOut_sdiff_singleton (X := O \ {x}) ⟨hy, hxy.symm⟩ (hloop y)
    rw [numTo_sdiff_self hloop, hout x hx h1, e2] at h5
    rw [numTo_singleton_comm hxy hloop]
    lia
  have hside : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → D.numTo x Oᶜ = 1 → D.numTo y Oᶜ = 1 →
      0 < D.numTo x {y} → ∃ K, D.IsSide O x y K := by
    intro x hx y hy hxy h1 h2 h3
    have h4 := numTo_singleton_comm hxy hloop
    have h5 := hpair hx hy hxy
    have h6 := hfree x hx y
    have h7 := numTo_add_numTo_compl y (O \ {x})
    have h8 := hout2 x hx y hy hxy h1 h2
    have h9 := hcut x hx y hy hxy.symm h1 (by lia) (by lia)
    rw [e2] at h9
    obtain ⟨K, hK, hne, hL, -, -, hcl⟩ := hP.exists_sides (by lia) (fun h => hy₀ h.1) h9
    exact ⟨K, hx, hy, hxy, h1, h2, h3, hK, hne, hL, hcl⟩
  have hnum : ∀ {x y K}, D.IsSide O x y K → D.numOut K = 4 ∧ D.numTo x {y} = 1 ∧
      D.numTo x K + D.numTo x ((O \ {x, y}) \ K) = 2 := by
    intro x y K h
    have h1 := numOut_union h.notMem Set.disjoint_sdiff_right
    have h2 := numTo_union (D := D) (Set.disjoint_sdiff_right (s := K) (t := O \ {x, y})) x
    rw [Set.union_sdiff_cancel h.subset] at h1 h2
    have h3 := hP.four_le_numOut h.nonempty ⟨y₀, fun h' => hy₀ (h.subset h').1⟩
    have h4 := hP.four_le_numOut h.nonempty_sdiff ⟨y₀, fun h' => hy₀ h'.1.1⟩
    have h5 := hout2 x h.left_mem y h.right_mem h.ne h.numTo_left h.numTo_right
    have h6 := hsum x h.left_mem y h.right_mem h.ne
    have h7 := h.numTo_pos
    have h8 := h.numTo_left
    lia
  have hfour : ∀ {x y K}, D.IsSide O x y K → 0 < D.numTo y K →
      0 < D.numTo y ((O \ {x, y}) \ K) → 4 ≤ K.ncard := by
    intro x y K h hy hy'
    by_contra hlt
    have hyx : y ∈ O \ {x} := ⟨h.right_mem, h.ne.symm⟩
    have hyK : y ∉ K := fun h' => (h.subset h').2 (Or.inr rfl)
    obtain ⟨j, hj⟩ := numTo_pos_iff.1 hy'
    have h1 := (hnum h).1
    have h2 := (hnum h.sdiff).1
    have h3 : O \ {x} = insert y K ∪ ((O \ {x, y}) \ K) := by
      rw [Set.insert_union, Set.union_sdiff_cancel h.subset, ← e2, Set.insert_sdiff_singleton,
        Set.insert_eq_of_mem hyx]
    have h4 : D.IsDiscPart (O \ {x}) := by
      refine hO.sdiff_singleton h.left_mem (by rw [h.numTo_left]; exact one_pos) ⟨y, hyx⟩ ?_
      rw [h3]
      exact preconnected_induce_union (preconnected_induce_insert
        (hP.preconnected_of_numOut_lt (by omega)) hyK (numTo_pos_iff.1 hy))
        (hP.preconnected_of_numOut_lt (by lia)) (d := (y, j)) (Or.inl rfl) hj (hloop _ _)
    have h5 := hfree x h.left_mem y
    have h6 := numTo_singleton_comm h.ne hloop
    have h7 := h.numTo_pos
    have h8 := h.numTo_right
    refine H x h.left_mem h4 (hout x h.left_mem h.numTo_left).le (hP.sheds_of_sides (K := K) h4
      (hout x h.left_mem h.numTo_left) hloop hyx (by lia) ?_ h.nonempty ?_ h1 ?_ ?_ (by lia))
    all_goals rw [e2]
    exacts [h.subset, h.nonempty_sdiff, h2, h.notMem]
  -- what is cut off inside one side does not contain the two crossings
  have hother : ∀ {x y K}, D.IsSide O x y K → D.numTo x K + D.numTo y K ≤ 2 →
      ∀ {W M : Set D.Crossing}, (y ∈ W → 0 < D.numTo y K) → Disjoint W ((O \ {x, y}) \ K) →
        (∀ d : D.Dart, d.1 ∈ M → (D.edge d).1 ∉ (O \ W) \ M) →
          Disjoint M ((O \ {x, y}) \ K) → x ∉ M := by
    intro x y K h h2 W M hyW hW hM hML hx
    have h3 := hnum h
    have h4 := hnum (h.symm hloop)
    rw [Set.pair_comm] at h4
    have key : ∀ w ∈ M, D.numTo w ((O \ {x, y}) \ K) = 0 := fun w hw => by
      by_contra h5
      obtain ⟨i, hi⟩ := numTo_pos_iff.1 (Nat.pos_of_ne_zero h5)
      exact hM (w, i) hw ⟨⟨hi.1.1, Set.disjoint_right.1 hW hi⟩, Set.disjoint_right.1 hML hi⟩
    have h5 := key x hx
    obtain ⟨i, hi⟩ := numTo_pos_iff.1 h.numTo_pos
    have h6 : y ∈ M := by
      by_contra hyM
      refine hM (x, i) hx ?_
      rw [Set.mem_singleton_iff.1 hi]
      exact ⟨⟨h.right_mem, fun hy => by have := hyW hy; lia⟩, hyM⟩
    have h7 := key y h6
    lia
  have hchoose : ∀ {L T M : Set D.Crossing}, D.numOut L = 4 → L ⊆ T →
      (∀ d : D.Dart, d.1 ∈ M → (D.edge d).1 ∉ T \ M) → Disjoint M L ∨ Disjoint (T \ M) L := by
    intro L T M hL hLT hM
    rcases (M ∩ L).eq_empty_or_nonempty with h | h
    · exact Or.inl (Set.disjoint_iff_inter_eq_empty.2 h)
    refine Or.inr (Set.disjoint_right.2 fun a ha ha' => ha'.2 ?_)
    refine ((SimpleGraph.preconnected_iff_closed.1 (hP.preconnected_of_numOut_lt (S := L)
      (by omega)) (M ∩ L) Set.inter_subset_right h fun a ha b hb hab => ?_).ge ha).1
    obtain ⟨i, rfl⟩ : D.Adj a b := by
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with h | h
      · exact h
      · exact D.adj_symm h
    exact ⟨by_contra fun h => hM (a, i) ha.1 ⟨hLT hb, h⟩, hb⟩
  -- a smallest side
  obtain ⟨x, y, K, h, h2, hmin⟩ : ∃ x y K, D.IsSide O x y K ∧ D.numTo x K + D.numTo y K ≤ 2 ∧
      ∀ {x' y' K'}, D.IsSide O x' y' K' → K.ncard ≤ K'.ncard := by
    have hex : {K | ∃ x y, D.IsSide O x y K}.Nonempty := by
      by_contra hcon
      rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hcon
      set F := {d : D.Dart | d.1 ∈ O ∧ (D.edge d).1 ∉ O}
      have hF1 : ∀ d ∈ F, D.numTo d.1 Oᶜ = 1 := fun d hd => le_antisymm (hring _ hd.1)
        (numTo_pos_iff.2 ⟨d.2, hd.2⟩)
      set R := (fun d : D.Dart => d.1) '' F
      have hR : R.ncard = 6 := by
        rw [Set.InjOn.ncard_image]
        · exact h6
        · rintro ⟨u, i⟩ hd ⟨u', j⟩ he (rfl : u = u')
          exact Prod.ext rfl (eq_of_numTo_le_one (hF1 _ hd).le hd.2 he.2)
      have hRO : R ⊆ O := by
        rintro _ ⟨d, hd, rfl⟩
        exact hd.1
      have h1 := Set.ncard_sdiff_add_ncard_of_subset hRO
      have h3 : (R ×ˢ (Set.univ : Set (ZMod 4)) \ F).ncard ≤
          ((O \ R) ×ˢ (Set.univ : Set (ZMod 4))).ncard := by
        refine Set.ncard_le_ncard_of_injOn D.edge ?_ D.edgePerm.injective.injOn (Set.toFinite _)
        rintro ⟨u, i⟩ ⟨⟨hd, -⟩, hd'⟩
        have h4 : (D.edge (u, i)).1 ∈ O := not_not.1 fun h => hd' ⟨hRO hd, h⟩
        refine ⟨⟨h4, ?_⟩, trivial⟩
        rintro ⟨e, he, h5⟩
        obtain ⟨d, hd, rfl⟩ := hd
        obtain ⟨K, hK⟩ := hside d.1 hd.1 _ h4 (hloop _ _).symm (hF1 d hd) (h5 ▸ hF1 e he)
          (numTo_pos_iff.2 ⟨i, rfl⟩)
        exact hcon K ⟨_, _, hK⟩
      have h4 := Set.ncard_sdiff_add_ncard_of_subset
        (s := F) (t := R ×ˢ (Set.univ : Set (ZMod 4))) fun d hd => ⟨⟨d, hd, rfl⟩, trivial⟩
      rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card] at h3 h4
      have h5 : F.ncard = 6 := h6
      lia
    obtain ⟨K, ⟨x, y, h⟩, hmin⟩ := Set.exists_min_image _ Set.ncard (Set.toFinite _) hex
    replace hmin : ∀ {x' y' K'}, D.IsSide O x' y' K' → K.ncard ≤ K'.ncard :=
      fun h' => hmin _ ⟨_, _, h'⟩
    by_cases h2 : D.numTo x K + D.numTo y K ≤ 2
    · exact ⟨x, y, K, h, h2, hmin⟩
    have h3 := Set.ncard_sdiff_add_ncard_of_subset h.subset
    rw [← e2, Set.ncard_sdiff_singleton_of_mem (s := O \ {x}) ⟨h.right_mem, h.ne.symm⟩,
      Set.ncard_sdiff_singleton_of_mem h.left_mem, h10, e2] at h3
    have h4 := (hnum h).2.2
    have h5 := (hnum (h.symm hloop)).2.2
    rw [Set.pair_comm] at h5
    have h6 : 4 ≤ K.ncard := by
      obtain ⟨d, hd, hd'⟩ := hO.exists_arc (K := (O \ {x, y}) \ K) (fun u hu => hu.1.1)
        h.nonempty_sdiff ⟨x, h.left_mem, fun h' => h'.1.2 (Or.inl rfl)⟩
      have h7 : ∀ w, (D.edge d).1 = w → 0 < D.numTo w ((O \ {x, y}) \ K) := fun w hw =>
        numTo_pos_iff.2 ⟨(D.edge d).2, by rwa [← hw, Prod.mk.eta, D.edge_edge]⟩
      have h8 : 0 < D.numTo x ((O \ {x, y}) \ K) ∨ 0 < D.numTo y ((O \ {x, y}) \ K) := by
        by_contra! h8
        refine h.sdiff.notMem d hd ⟨⟨hd'.1, ?_⟩, hd'.2⟩
        rintro (h9 | h9)
        exacts [(h7 x h9).ne' (Nat.le_zero.1 h8.1), (h7 y h9).ne' (Nat.le_zero.1 h8.2)]
      rcases (by omega : 0 < D.numTo y K ∧ 0 < D.numTo y ((O \ {x, y}) \ K) ∨
        0 < D.numTo x K ∧ 0 < D.numTo x ((O \ {x, y}) \ K)) with h9 | h9
      · exact hfour h h9.1 h9.2
      · exact hfour (h.symm hloop) h9.1 (by rw [Set.pair_comm]; exact h9.2)
    exact ⟨x, y, _, h.sdiff, by lia, fun h' => by have := hmin h'; lia⟩
  -- its crossings on the rim have no neighbours on the rim
  have hinner : ∀ k ∈ K, D.numTo k Oᶜ = 1 → ∀ z ∈ O, D.numTo z Oᶜ = 1 → D.numTo k {z} = 0 := by
    intro k hk hk1 z hz hz1
    by_contra h3
    have hkz : k ≠ z := by
      rintro rfl
      obtain ⟨i, hi⟩ := numTo_pos_iff.1 (Nat.pos_of_ne_zero h3)
      exact hloop k i hi
    obtain ⟨i, hi⟩ := numTo_pos_iff.1 (Nat.pos_of_ne_zero h3)
    have hkO := h.subset hk
    have hzL : z ∉ (O \ {x, y}) \ K := fun h' => h.notMem (k, i) hk
      (by rwa [Set.mem_singleton_iff.1 hi])
    have hLT : (O \ {x, y}) \ K ⊆ O \ {k, z} := fun w hw => ⟨hw.1.1, by
      rintro (rfl | rfl)
      exacts [hw.2 hk, hzL hw]⟩
    obtain ⟨M, hM, hML⟩ : ∃ M, D.IsSide O k z M ∧ Disjoint M ((O \ {x, y}) \ K) := by
      obtain ⟨M, hM⟩ := hside k hkO.1 z hz hkz hk1 hz1 (Nat.pos_of_ne_zero h3)
      rcases hchoose (hnum h.sdiff).1 hLT hM.notMem with h4 | h4
      exacts [⟨M, hM, h4⟩, ⟨_, hM.sdiff, h4⟩]
    have hW : Disjoint {k, z} ((O \ {x, y}) \ K) :=
      Set.disjoint_right.2 fun w hw hw' => (hLT hw).2 hw'
    have hzK : 0 < D.numTo z K := numTo_pos_iff.2 ⟨(D.edge (k, i)).2, by
      rwa [← Set.mem_singleton_iff.1 hi, Prod.mk.eta, D.edge_edge]⟩
    have hxM : x ∉ M := by
      refine hother h h2 (W := {k, z}) ?_ hW hM.notMem hML
      rintro (rfl | rfl)
      exacts [((h.subset hk).2 (Or.inr rfl)).elim, hzK]
    have hyM : y ∉ M := by
      rw [Set.pair_comm x y] at hW hML
      refine hother (h.symm hloop) (by omega) (W := {k, z}) ?_ hW hM.notMem hML
      rintro (rfl | rfl)
      exacts [((h.subset hk).2 (Or.inl rfl)).elim, hzK]
    have h4 : M ⊆ K \ {k} := fun w hw => by
      refine ⟨by_contra fun hwK => Set.disjoint_left.1 hML hw ⟨⟨(hM.subset hw).1, ?_⟩, hwK⟩,
        fun hwk => (hM.subset hw).2 (Or.inl hwk)⟩
      rintro (rfl | rfl)
      exacts [hxM hw, hyM hw]
    have h5 := Set.ncard_le_ncard h4 (Set.toFinite _)
    rw [Set.ncard_sdiff_singleton_of_mem hk] at h5
    have h6 := hmin hM
    have h7 := h.nonempty.ncard_pos
    lia
  have hK4 : K.ncard ≤ 4 := by
    have h1 := hmin h.sdiff
    have h3 := Set.ncard_sdiff_add_ncard_of_subset h.subset
    rw [← e2, Set.ncard_sdiff_singleton_of_mem (s := O \ {x}) ⟨h.right_mem, h.ne.symm⟩,
      Set.ncard_sdiff_singleton_of_mem h.left_mem, h10, e2] at h3
    lia
  -- the arcs from the crossings of the smallest side
  have hto : ∀ u ∈ K, D.numTo u K + D.numTo u {x} + D.numTo u {y} + D.numTo u Oᶜ = 4 := by
    intro u hu
    have h1 := numTo_add_numTo_compl u O
    have h3 := numTo_union (D := D) (Set.disjoint_sdiff_right (s := {x, y}) (t := O)) u
    have h4 := numTo_union (D := D) (Set.disjoint_sdiff_right (s := K) (t := O \ {x, y})) u
    rw [Set.union_sdiff_cancel (Set.insert_subset h.left_mem (Set.singleton_subset_iff.2
      h.right_mem)), Set.insert_eq, numTo_union (by simpa using h.ne), ← Set.insert_eq] at h3
    rw [Set.union_sdiff_cancel h.subset] at h4
    have h5 : D.numTo u ((O \ {x, y}) \ K) = 0 := by
      by_contra h6
      obtain ⟨i, hi⟩ := numTo_pos_iff.1 (Nat.pos_of_ne_zero h6)
      exact h.notMem (u, i) hu hi
    lia
  obtain ⟨k, hk, k', hk', hkk, hk1, hk1'⟩ : ∃ k ∈ K, ∃ k' ∈ K, k ≠ k' ∧ D.numTo k Oᶜ = 1 ∧
      D.numTo k' Oᶜ = 1 := by
    set F := {d : D.Dart | d.1 ∈ K ∧ (D.edge d).1 ∉ O}
    have h1 : {d : D.Dart | d.1 ∈ K ∧ (D.edge d).1 ∉ K} ⊆ F ∪
        ((fun i => D.edge (x, i)) '' {i | (D.edge (x, i)).1 ∈ K} ∪
          (fun i => D.edge (y, i)) '' {i | (D.edge (y, i)).1 ∈ K}) := by
      rintro d ⟨hd, hd'⟩
      have h3 := h.notMem d hd
      have h4 : ∀ w, (D.edge d).1 = w → D.edge (w, (D.edge d).2) = d := fun w hw => by
        rw [← hw, Prod.mk.eta, D.edge_edge]
      by_cases hO : (D.edge d).1 ∈ O
      · rcases Classical.em ((D.edge d).1 ∈ ({x, y} : Set D.Crossing)) with h5 | h5
        · rcases h5 with h5 | h5
          · exact Or.inr (Or.inl ⟨(D.edge d).2, by rwa [Set.mem_ofPred_eq, h4 x h5], h4 x h5⟩)
          · exact Or.inr (Or.inr ⟨(D.edge d).2, by rwa [Set.mem_ofPred_eq, h4 y h5], h4 y h5⟩)
        · exact (h3 ⟨⟨hO, h5⟩, hd'⟩).elim
      · exact Or.inl ⟨hd, hO⟩
    have h3 := (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add_left ((Set.ncard_union_le _ _).trans (Nat.add_le_add (Set.ncard_image_le
        (Set.toFinite _)) (Set.ncard_image_le (Set.toFinite _)))) _))
    have h4 : 4 ≤ F.ncard + (D.numTo x K + D.numTo y K) := (hnum h).1.ge.trans h3
    obtain ⟨d, hd, e, he, hde⟩ := (Set.one_lt_ncard (Set.toFinite _)).1 (by omega : 1 < F.ncard)
    have h5 : ∀ d ∈ F, D.numTo d.1 Oᶜ = 1 := fun d hd => le_antisymm
      (hring _ (h.subset hd.1).1) (numTo_pos_iff.2 ⟨d.2, hd.2⟩)
    refine ⟨d.1, hd.1, e.1, he.1, fun hde' => hde ?_, h5 d hd, h5 e he⟩
    exact Prod.ext hde' (eq_of_numTo_le_one (h5 d hd).le hd.2 (by rw [hde']; exact he.2))
  have hself : ∀ u, D.numTo u {u} = 0 := fun u => by
    by_contra h
    obtain ⟨i, hi⟩ := numTo_pos_iff.1 (Nat.pos_of_ne_zero h)
    exact hloop u i hi
  have hkO := h.subset hk
  have hkO' := h.subset hk'
  have hkK : ({k, k'} : Set D.Crossing) ⊆ K := Set.insert_subset hk (Set.singleton_subset_iff.2 hk')
  have hrest : ∀ u, D.numTo u K = D.numTo u {k} + D.numTo u {k'} + D.numTo u (K \ {k, k'}) := by
    intro u
    have h1 := numTo_union (D := D) (Set.disjoint_sdiff_right (s := {k, k'}) (t := K)) u
    rwa [Set.union_sdiff_cancel hkK, Set.insert_eq, numTo_union (by simpa using hkk),
      ← Set.insert_eq] at h1
  obtain ⟨c, c', hcc, hc2, hcK⟩ : ∃ c c', c ≠ c' ∧ D.numTo k {c} = 2 ∧ K \ {k, k'} = {c, c'} := by
    have h1 := hto k hk
    rw [hinner k hk hk1 x h.left_mem h.numTo_left, hinner k hk hk1 y h.right_mem h.numTo_right,
      hrest, hself, hinner k hk hk1 k' hkO'.1 hk1', hk1] at h1
    have h3 := Set.ncard_sdiff_add_ncard_of_subset hkK
    rw [Set.ncard_pair hkk] at h3
    have h4 : ∀ c ∈ K \ {k, k'}, D.numTo k {c} ≤ 2 := fun c hc =>
      hpair hkO.1 (h.subset hc.1).1 fun h => hc.2 (Or.inl h.symm)
    obtain h5 | h5 | h5 : (K \ {k, k'}).ncard = 0 ∨ (K \ {k, k'}).ncard = 1 ∨
        (K \ {k, k'}).ncard = 2 := by lia
    · rw [Set.ncard_eq_zero] at h5
      rw [h5] at h1
      simp [numTo] at h1
    · obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 h5
      have h6 := h4 c (hc.ge rfl)
      rw [hc] at h1
      lia
    · obtain ⟨c, c', hcc, hc⟩ := Set.ncard_eq_two.1 h5
      have h6 := h4 c (hc.ge (Or.inl rfl))
      have h7 := h4 c' (hc.ge (Or.inr rfl))
      rw [hc, Set.insert_eq, numTo_union (by simpa using hcc)] at h1
      rcases (by lia : D.numTo k {c} = 2 ∨ D.numTo k {c'} = 2) with h8 | h8
      exacts [⟨c, c', hcc, h8, hc⟩, ⟨c', c, hcc.symm, h8, hc.trans (Set.pair_comm _ _)⟩]
  have hc : c ∈ K \ {k, k'} := hcK.ge (Or.inl rfl)
  have hc' : c' ∈ K \ {k, k'} := hcK.ge (Or.inr rfl)
  have hrest' : ∀ u, D.numTo u K =
      D.numTo u {k} + D.numTo u {k'} + (D.numTo u {c} + D.numTo u {c'}) := fun u => by
    rw [hrest, hcK, Set.insert_eq c, numTo_union (by simpa using hcc)]
  have hkx := hinner k hk hk1 x h.left_mem h.numTo_left
  have hky := hinner k hk hk1 y h.right_mem h.numTo_right
  have hkx' := hinner k' hk' hk1' x h.left_mem h.numTo_left
  have hky' := hinner k' hk' hk1' y h.right_mem h.numTo_right
  have hkk0 := hinner k hk hk1 k' hkO'.1 hk1'
  have t1 := hto k hk
  have t2 := hto k' hk'
  have t3 := hto c hc.1
  have t4 := hto c' hc'.1
  rw [hrest', hself] at t1 t2 t3 t4
  have s1 := numTo_singleton_comm hkk hloop
  have s2 : D.numTo k {c} = D.numTo c {k} :=
    numTo_singleton_comm (fun h => hc.2 (Or.inl h.symm)) hloop
  have s3 : D.numTo k {c'} = D.numTo c' {k} :=
    numTo_singleton_comm (fun h => hc'.2 (Or.inl h.symm)) hloop
  have s4 : D.numTo k' {c} = D.numTo c {k'} :=
    numTo_singleton_comm (fun h => hc.2 (Or.inr h.symm)) hloop
  have s5 : D.numTo k' {c'} = D.numTo c' {k'} :=
    numTo_singleton_comm (fun h => hc'.2 (Or.inr h.symm)) hloop
  have s6 := numTo_singleton_comm hcc hloop
  have hc0 : ∀ u ∈ K, 0 < D.numTo k {u} → D.numTo u Oᶜ = 0 := fun u hu h0 => by
    by_contra h1
    have h3 := hring u (h.subset hu).1
    exact h0.ne' (hinner k hk hk1 u (h.subset hu).1 (by lia))
  have u1 := hc0 c hc.1 (by lia)
  have u2 := hc0 c' hc'.1 (by lia)
  have hcO := h.subset hc.1
  have hcO' := h.subset hc'.1
  have hck : c ∈ O \ {k} := ⟨hcO.1, fun h => hc.2 (Or.inl h)⟩
  have v1 := hpair hkO'.1 hcO.1 fun h => hc.2 (Or.inr h.symm)
  have v2 := hpair hkO'.1 hcO'.1 fun h => hc'.2 (Or.inr h.symm)
  -- what is left without two of its crossings is connected
  obtain ⟨M, hM, ⟨m, hm⟩, hMcl, hML⟩ : ∃ M ⊆ O \ {k, c}, M.Nonempty ∧
      (∀ d : D.Dart, d.1 ∈ M → (D.edge d).1 ∉ (O \ {k, c}) \ M) ∧
        Disjoint M ((O \ {x, y}) \ K) := by
    have h3 := hfree k hkO.1 c
    have h4 := numTo_add_numTo_compl c (O \ {k})
    have h5 := hcut k hkO.1 c hcO.1 hck.2 hk1 (by lia) (by lia)
    have h6 := numOut_sdiff_singleton hck (hloop c)
    rw [numTo_sdiff_self hloop, hout k hkO.1 hk1, e2] at h6
    rw [e2] at h5
    obtain ⟨M, hM, hne, hne', -, -, hcl⟩ := hP.exists_sides (by lia) (fun h => hy₀ h.1) h5
    rcases hchoose (T := O \ {k, c}) (hnum h.sdiff).1 (fun w hw => ⟨hw.1.1, by
      rintro (rfl | rfl)
      exacts [hw.2 hk, hw.2 hc.1]⟩) hcl with h7 | h7
    · exact ⟨M, hM, hne, hcl, h7⟩
    · refine ⟨_, Set.sdiff_subset, hne', fun d hd hd' => ?_, h7⟩
      rw [Set.sdiff_sdiff_cancel_left hM] at hd'
      exact hcl _ hd' (by rwa [D.edge_edge])
  have hW : Disjoint {k, c} ((O \ {x, y}) \ K) := by
    rw [Set.disjoint_left]
    rintro _ (rfl | rfl) hw
    exacts [hw.2 hk, hw.2 hc.1]
  have hxM : x ∉ M := by
    refine hother h h2 (W := {k, c}) ?_ hW hMcl hML
    rintro (rfl | rfl)
    exacts [((h.subset hk).2 (Or.inr rfl)).elim, ((h.subset hc.1).2 (Or.inr rfl)).elim]
  have hyM : y ∉ M := by
    rw [Set.pair_comm x y] at hW hML
    refine hother (h.symm hloop) (by omega) (W := {k, c}) ?_ hW hMcl hML
    rintro (rfl | rfl)
    exacts [((h.subset hk).2 (Or.inl rfl)).elim, ((h.subset hc.1).2 (Or.inl rfl)).elim]
  have hcM : c' ∈ M := by
    have hmK : m ∈ K := by
      by_contra hmK
      refine Set.disjoint_left.1 hML hm ⟨⟨(hM hm).1, ?_⟩, hmK⟩
      rintro (rfl | rfl)
      exacts [hxM hm, hyM hm]
    rcases Classical.em (m ∈ ({k, k'} : Set D.Crossing)) with h3 | h3
    · obtain rfl : m = k' := h3.resolve_left fun h3 => (hM hm).2 (Or.inl h3)
      by_contra h4
      obtain ⟨i, hi⟩ := numTo_pos_iff.1 (by lia : 0 < D.numTo m {c'})
      refine hMcl (m, i) hm ?_
      rw [Set.mem_singleton_iff.1 hi]
      refine ⟨⟨hcO'.1, ?_⟩, h4⟩
      rintro (rfl | rfl)
      exacts [hc'.2 (Or.inl rfl), hcc rfl]
    · rcases hcK.le ⟨hmK, h3⟩ with rfl | rfl
      exacts [((hM hm).2 (Or.inr rfl)).elim, hm]
  have w1 : ∀ w ∈ O \ {k, c}, w ∉ M → D.numTo c' {w} = 0 := fun w hw hwM => by
    by_contra h0
    obtain ⟨i, hi⟩ := numTo_pos_iff.1 (Nat.pos_of_ne_zero h0)
    exact hMcl (c', i) hcM (by rw [Set.mem_singleton_iff.1 hi]; exact ⟨hw, hwM⟩)
  have w2 := w1 x ⟨h.left_mem, by
    rintro (rfl | rfl)
    exacts [hkO.2 (Or.inl rfl), hcO.2 (Or.inl rfl)]⟩ hxM
  have w3 := w1 y ⟨h.right_mem, by
    rintro (rfl | rfl)
    exacts [hkO.2 (Or.inr rfl), hcO.2 (Or.inr rfl)]⟩ hyM
  -- so no arc leads out of the smallest side
  obtain ⟨d, hd, hd'⟩ := hO.exists_arc (K := K) (fun u hu => (h.subset hu).1) h.nonempty
    ⟨x, h.left_mem, fun h' => (h.subset h').2 (Or.inl rfl)⟩
  have h3 : 0 < D.numTo d.1 {x} + D.numTo d.1 {y} := by
    rcases Classical.em ((D.edge d).1 ∈ ({x, y} : Set D.Crossing)) with h3 | h3
    · rcases h3 with h3 | h3
      exacts [Nat.add_pos_left (numTo_pos_iff.2 ⟨d.2, h3⟩) _,
        Nat.add_pos_right _ (numTo_pos_iff.2 ⟨d.2, h3⟩)]
    · exact (h.notMem d hd ⟨⟨hd'.1, h3⟩, hd'.2⟩).elim
  rcases Classical.em (d.1 ∈ ({k, k'} : Set D.Crossing)) with h4 | h4
  · rcases h4 with h4 | h4 <;> rw [h4] at h3 <;> lia
  · rcases hcK.le ⟨hd, h4⟩ with h4 | h4 <;> rw [h4] at h3 <;> lia

/-- **Parts with at most six ends and at most ten crossings** can be built up from one crossing by
single crossings and clasps, so that at most eight ends arise, and at most six from the tenth
crossing on.  With eleven crossings the same holds if one of them has two free ends. -/
theorem IsPrime.induction_of_numOut_le_six (hP : D.IsPrime) (hk : D.numComponentsB = 1)
    {p : Set D.Crossing → Prop} (single : ∀ c, p {c})
    (step : ∀ X U, D.IsDiscPart X → Xᶜ.Nonempty → D.numOut X ≤ 8 →
      (9 < X.ncard → D.numOut X ≤ 6 ∧ U.ncard = 1) → U ⊆ X → U.Nonempty → U.ncard ≤ 2 →
        D.numOut U = 4 → D.IsDiscPart (X \ U) → D.numOut (X \ U) ≤ 8 → p (X \ U) → p X)
    (hX : X.Nonempty) (hX' : Xᶜ.Nonempty) (h6 : D.numOut X ≤ 6)
    (hn : X.ncard ≤ 10 ∨ X.ncard = 11 ∧ ∃ c ∈ X, 2 ≤ D.numTo c Xᶜ) : p X := by
  have hloop : ∀ c i, (D.edge (c, i)).1 ≠ c := by
    obtain ⟨x, hx⟩ := hX
    obtain ⟨y, hy⟩ := hX'
    exact hP.edge_fst_ne_self fun h : x = y => hy (h ▸ hx)
  -- at most eight crossings
  have h8 : ∀ n, ∀ {X : Set D.Crossing}, D.IsDiscPart X → Xᶜ.Nonempty → D.numOut X ≤ 8 →
      X.ncard = n → (n ≤ 8 ∨ n ≤ 9 ∧ D.Sheds X) → p X := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro X hX hX' h8 hn hn'
      rcases Nat.lt_or_ge 1 X.ncard with h1 | h1
      · obtain ⟨U, hU, hne, hU2, hU4, hXU, hXU8⟩ : D.Sheds X :=
          hn'.elim (fun h => hP.sheds_of_ncard_le_eight hk hX hX' h8 h1 (hn.le.trans h)) And.right
        have h2 := Set.ncard_sdiff_add_ncard_of_subset hU
        have h3 := hne.ncard_pos
        exact step X U hX hX' h8 (by lia) hU hne hU2 hU4 hXU hXU8 (ih _ (by lia) hXU
          (hX'.mono (Set.compl_subset_compl.2 Set.sdiff_subset)) hXU8 rfl (by lia))
      · obtain ⟨c, rfl⟩ := Set.ncard_eq_one.1 (h1.antisymm hX.nonempty.ncard_pos)
        exact single c
  have hoff : ∀ {X : Set D.Crossing} {c}, D.IsDiscPart X → Xᶜ.Nonempty → D.numOut X ≤ 6 → c ∈ X →
      D.IsDiscPart (X \ {c}) → D.numOut (X \ {c}) ≤ 8 → p (X \ {c}) → p X :=
    fun hX hX' h6 hc hcX hc8 => step _ _ hX hX' (by lia) (fun _ => ⟨h6, Set.ncard_singleton _⟩)
      (Set.singleton_subset_iff.2 hc) (Set.singleton_nonempty _) (by simp)
      (numOut_singleton (hloop _)) hcX hc8
  have h9 : ∀ {X : Set D.Crossing}, X.Nonempty → Xᶜ.Nonempty → D.numOut X ≤ 6 → X.ncard ≤ 9 →
      p X := by
    intro X hX hX' h6 h9
    have hX := hP.isDiscPart_of_numOut_lt hX (by omega)
    refine h8 _ hX hX' (by lia) rfl ?_
    by_cases h1 : X.ncard ≤ 8
    · exact Or.inl h1
    · obtain ⟨c, hc, -, hcX, hc8⟩ := hP.exists_isDiscPart_sdiff_singleton hX hX' (by omega)
        (by lia)
      exact Or.inr ⟨h9, hcX.sheds hc8 hc hloop⟩
  have htwo : ∀ {X : Set D.Crossing} {c}, Xᶜ.Nonempty → D.numOut X ≤ 6 → 1 < X.ncard → c ∈ X →
      D.numOut X ≤ 2 * D.numTo c Xᶜ + 2 → ((X \ {c}).Nonempty → (X \ {c})ᶜ.Nonempty →
        D.numOut (X \ {c}) ≤ 6 → p (X \ {c})) → p X := by
    intro X c hX' h6 h1 hc h2 hp
    have h3 := numOut_sdiff_singleton hc (hloop c)
    have h4 := numTo_add_numTo_compl c X
    rw [numTo_sdiff_self hloop] at h3
    obtain ⟨z, hz, hzc⟩ := (Set.one_lt_ncard_iff_nontrivial.1 h1).exists_ne c
    exact hoff (hP.isDiscPart_of_numOut_lt ⟨c, hc⟩ (by lia)) hX' h6 hc
      (hP.isDiscPart_of_numOut_lt ⟨z, hz, hzc⟩ (by lia)) (by lia)
      (hp ⟨z, hz, hzc⟩ ⟨c, fun h => h.2 rfl⟩ (by lia))
  have h10 : ∀ {X : Set D.Crossing}, X.Nonempty → Xᶜ.Nonempty → D.numOut X ≤ 6 → X.ncard ≤ 10 →
      p X := by
    intro X hX hX' h6 h10
    rcases h10.lt_or_eq with h | h10
    · exact h9 hX hX' h6 (Nat.lt_succ_iff.1 h)
    by_cases h2 : ∃ c ∈ X, D.numOut X ≤ 2 * D.numTo c Xᶜ + 2
    · obtain ⟨c, hc, h2⟩ := h2
      refine htwo hX' h6 (by lia) hc h2 fun h3 h4 h5 => h9 h3 h4 h5 ?_
      rw [Set.ncard_sdiff_singleton_of_mem hc, h10]
    · push Not at h2
      have h3 := hP.four_le_numOut hX hX'
      obtain ⟨d, hd, hd'⟩ := Set.nonempty_of_ncard_ne_zero (show D.numOut X ≠ 0 by lia)
      have h4 := h2 d.1 hd
      have h5 : 0 < D.numTo d.1 Xᶜ := numTo_pos_iff.2 ⟨d.2, hd'⟩
      obtain ⟨m, hm⟩ := D.even_numOut X
      obtain ⟨c, hc, hcX, hc8, hs⟩ := hP.exists_sheds (hP.isDiscPart_of_numOut_lt hX (by lia)) hX'
        (by lia) h10 fun u hu => by have := h2 u hu; lia
      refine hoff (hP.isDiscPart_of_numOut_lt hX (by omega)) hX' h6 hc hcX hc8 (h8 9 hcX
        ⟨c, fun h => h.2 rfl⟩ hc8 ?_ (Or.inr ⟨le_rfl, hs⟩))
      rw [Set.ncard_sdiff_singleton_of_mem hc, h10]
  rcases hn with hn | ⟨hn, c, hc, h2⟩
  · exact h10 hX hX' h6 hn
  · refine htwo hX' h6 (by omega) hc (by lia) fun h3 h4 h5 => h10 h3 h4 h5 ?_
    rw [Set.ncard_sdiff_singleton_of_mem hc, hn]

end PD

end Diagram
