/-
Parts of a prime knot diagram with at most eight ends.
-/
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.Ring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Parts of a prime knot diagram with at most eight ends

From a part of a prime diagram with at most six ends a crossing can always be taken off so that at
most eight ends are left.  With eight ends this may fail: each of the crossings on the rim may have
one free end only.  Then the part is large.  For let no part with four ends, such as a crossing or
two crossings with two arcs between them, come off without more than eight ends arising.  No arc
leads from a free end straight across a crossing on the rim to another crossing on the rim, since
these two crossings would cut off a part with four ends.  So eight arcs lead from the rim to
crossings inside.  In a knot there is a ninth one, or else the rim would carry a component of its
own.  Hence at least three crossings lie inside, and there are eleven in all.  In the same way a
part with six or four ends has at least eight or six crossings if nothing comes off without more
ends arising.

## Main results

* `Diagram.PD.numTo`, `Diagram.PD.numTo_union`: the number of arcs from a crossing to a set of
  crossings.
* `Diagram.PD.IsPrime.exists_ssubset_of_opp`: two crossings on the rim, one straight ahead of the
  other, cut off a part with four ends.
* `Diagram.PD.IsPrime.five_mul_numOut_lt`: a part from which nothing comes off is large.
* `Diagram.PD.IsPrime.exists_four_ends`: from all smaller parts with at most eight ends a part with
  four ends comes off.
-/

namespace Diagram

namespace PD

variable {D : PD} {X S T : Set D.Crossing} {c : D.Crossing}

/-- The arcs from a crossing to two disjoint sets of crossings are counted one after the other. -/
theorem numTo_union (h : Disjoint S T) (c : D.Crossing) :
    D.numTo c (S ∪ T) = D.numTo c S + D.numTo c T := by
  rw [numTo, numTo, numTo, ← Set.ncard_union_eq]
  · rfl
  · exact Set.disjoint_left.2 fun i hi hi' => Set.disjoint_left.1 h hi hi'

/-- A crossing has four arcs. -/
theorem numTo_add_numTo_compl (c : D.Crossing) (S : Set D.Crossing) :
    D.numTo c S + D.numTo c Sᶜ = 4 := by
  rw [← numTo_union disjoint_compl_right, Set.union_compl_self, numTo]
  simp [Set.ncard_univ]

/-- Some arc leads from a crossing to a set if their number is positive. -/
theorem numTo_pos_iff : 0 < D.numTo c S ↔ ∃ i, (D.edge (c, i)).1 ∈ S :=
  Set.ncard_pos

/-- If at most one arc leads from a crossing to a set, then it leaves the crossing at one dart. -/
theorem eq_of_numTo_le_one (h : D.numTo c S ≤ 1) {k l : ZMod 4} (hk : (D.edge (c, k)).1 ∈ S)
    (hl : (D.edge (c, l)).1 ∈ S) : k = l :=
  (Set.ncard_le_one (Set.toFinite _)).1 h k hk l hl

/-- Four arcs lead out of a crossing without loops. -/
theorem numOut_singleton (hloop : ∀ i, (D.edge (c, i)).1 ≠ c) : D.numOut {c} = 4 := by
  have h := numOut_insert (S := ∅) (Set.notMem_empty c) hloop
  simpa [numTo, numOut] using h

/-- The number of arcs that lead out of a set of crossings is even. -/
theorem even_numOut (S : Set D.Crossing) : Even (D.numOut S) := by
  classical
  have h := D.even_card_filter_edge S
  have h2 : D.numOut S =
      (Finset.univ.filter fun d : D.Dart => d.1 ∈ S ∧ (D.edge d).1 ∉ S).card := by
    rw [numOut, ← Set.ncard_coe_finset]
    simp
  rwa [h2]

/-- A prime code with more than one crossing has no loops. -/
theorem IsPrime.edge_fst_ne_self (hP : D.IsPrime) {x y : D.Crossing} (hxy : x ≠ y)
    (c : D.Crossing) (i : ZMod 4) : (D.edge (c, i)).1 ≠ c := by
  have h : ({c} : Set D.Crossing)ᶜ.Nonempty := by
    rcases eq_or_ne x c with rfl | h
    · exact ⟨y, fun h => hxy (Eq.symm h)⟩
    · exact ⟨x, h⟩
  have h4 := hP.four_le_numOut (Set.singleton_nonempty c) h
  obtain ⟨⟨a, j⟩, ha, hj⟩ := (Set.ncard_pos (Set.toFinite _)).1 (by
    rw [numOut] at h4
    omega : 0 < {d : D.Dart | d.1 ∈ ({c} : Set D.Crossing) ∧ (D.edge d).1 ∉ ({c} : Set _)}.ncard)
  obtain rfl : a = c := ha
  exact hP.edge_fst_ne (i := j) hj i

/-- The numbers of arcs that lead out of a part and out of what is left without a crossing. -/
theorem numOut_sdiff_singleton (hc : c ∈ X) (hloop : ∀ i, (D.edge (c, i)).1 ≠ c) :
    D.numOut X + 2 * D.numTo c (X \ {c}) = D.numOut (X \ {c}) + 4 := by
  have h := numOut_insert (S := X \ {c}) (fun h => h.2 rfl) hloop
  rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hc] at h

/-- A crossing of a part that cannot be taken off has at most one free end. -/
theorem three_le_numTo (h1 : 1 < X.ncard) (hloop : ∀ c i, (D.edge (c, i)).1 ≠ c)
    (H : ∀ U ⊂ X, U.Nonempty → D.numOut U = 4 → D.numOut X < D.numOut (X \ U)) (hc : c ∈ X) :
    3 ≤ D.numTo c (X \ {c}) := by
  have h2 := H {c} ((Set.singleton_subset_iff.2 hc).ssubset_of_ne fun h => by
    rw [← h, Set.ncard_singleton] at h1
    lia) (Set.singleton_nonempty c) (numOut_singleton (hloop c))
  have h3 := numOut_sdiff_singleton hc (hloop c)
  lia

/-- A function on the darts of a crossing that does not change from one to the next is constant. -/
theorem eq_of_forall_add_one {α : Type*} {f : ZMod 4 → α} (h : ∀ j, f (j + 1) = f j)
    (j k : ZMod 4) : f j = f k := by
  have key : ∀ n : ℕ, f (k + n) = f k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, h, ih]
  have h1 := key (j - k).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h1

/-- Let two crossings on the rim of a part `X` have one free end each, and let an arc lead from the
free end of the first one straight across it to the second one.  Then a part with four ends can be
taken off `X`: the two crossings, or what lies on one side of them, with or without the second
one. -/
theorem IsPrime.exists_ssubset_of_opp (hP : D.IsPrime) (hX : D.IsDiscPart X) (h8 : D.numOut X ≤ 8)
    (hloop : ∀ c i, (D.edge (c, i)).1 ≠ c) {x y : D.Crossing} {i j : ZMod 4} (hx : x ∈ X)
    (hxi : (D.edge (x, i)).1 ∉ X) (hx3 : D.numTo x (X \ {x}) = 3)
    (hxy' : (D.edge (x, i + 2)).1 = y) (hy : y ∈ X) (hyj : (D.edge (y, j)).1 ∉ X)
    (hy3 : D.numTo y (X \ {y}) = 3) :
    ∃ U ⊂ X, U.Nonempty ∧ D.numOut U = 4 ∧ D.numOut (X \ U) ≤ D.numOut X ∧
      (x ∈ U ∨ 0 < D.numTo x U) ∧ ∀ d : D.Dart, d.1 ∈ X \ {x, y} → (D.edge d).1 ∈ X \ {x, y} →
        d.1 ∈ U → (D.edge d).1 ∈ U := by
  have hxy : x ≠ y := fun h => hloop x (i + 2) (hxy'.trans h.symm)
  have hx1 : D.numTo x (X \ {x})ᶜ ≤ 1 := by
    have := numTo_add_numTo_compl x (X \ {x})
    omega
  set Z := X \ {x, y} with hZ
  have hxZ : X \ {x} = insert y Z := by
    ext c
    rcases eq_or_ne c y with rfl | hc
    · simp [hy, hxy.symm]
    · simp [hZ, hc]
  have hyZ : X \ {y} = insert x Z := by
    ext c
    rcases eq_or_ne c x with rfl | hc
    · simp [hx, hxy]
    · simp [hZ, hc]
  have hxZ' : x ∉ Z := fun h => h.2 (by simp)
  have hyZ' : y ∉ Z := fun h => h.2 (by simp)
  -- the numbers of arcs at the two crossings
  have hdisj : ∀ {c : D.Crossing}, c ∉ Z → Disjoint {c} Z := Set.disjoint_singleton_left.2
  have h1 := numOut_insert (S := {y}) (c := x) (by simpa using hxy) (hloop x)
  have h2 := numOut_insert (S := {x}) (c := y) (by simpa using hxy.symm) (hloop y)
  rw [Set.pair_comm, numOut_singleton (hloop x)] at h2
  rw [numOut_singleton (hloop y)] at h1
  have h3 := numOut_sdiff_singleton hx (hloop x)
  have hx3' := hx3
  rw [hxZ, Set.insert_eq, numTo_union (hdisj hyZ')] at hx3'
  rw [hyZ, Set.insert_eq, numTo_union (hdisj hxZ')] at hy3
  rw [hxZ, Set.insert_eq, numTo_union (hdisj hyZ'), ← Set.insert_eq] at h3
  have h4 := numOut_insert hyZ' (hloop y)
  have h5 : 0 < D.numTo x {y} := numTo_pos_iff.2 ⟨i + 2, hxy'⟩
  have hxyX := Set.insert_subset hx (Set.singleton_subset_iff.2 hy)
  by_cases h6 : D.numTo x {y} = 1
  swap
  · have h7 := hP.four_le_numOut (S := {x, y}) (by simp) ⟨_, fun h => hxi (hxyX h)⟩
    refine ⟨{x, y}, hxyX.ssubset_of_ne fun h => ?_, by simp, by lia, ?_, Or.inl (by simp),
      fun d hd _ hd' => (hd.2 hd').elim⟩
    · rw [hZ, h, Set.sdiff_self, show D.numTo x ∅ = 0 by simp [numTo]] at hx3'
      omega
    · rw [← hZ]
      lia
  have hZ10 : D.numOut Z = D.numOut X + 2 := by lia
  have hxZ2 : D.numTo x Z = 2 := by lia
  have hyZ2 : D.numTo y Z = 2 := by lia
  -- if the two crossings cut off a part with four ends, then this part comes off
  have hcut : ∀ M N : Set D.Crossing, (∀ c, c ∈ Z ↔ c ∈ M ∨ c ∈ N) → Disjoint M N → M.Nonempty →
      (∀ d : D.Dart, d.1 ∈ M → (D.edge d).1 ∉ N) → D.numOut M = 4 →
        D.numOut N + 2 = D.numOut X → D.numTo x M = 1 → D.numTo x N = 1 →
        ∃ U ⊂ X, U.Nonempty ∧ D.numOut U = 4 ∧ D.numOut (X \ U) ≤ D.numOut X ∧
          (x ∈ U ∨ 0 < D.numTo x U) ∧ ∀ d : D.Dart, d.1 ∈ Z → (D.edge d).1 ∈ Z →
            d.1 ∈ U → (D.edge d).1 ∈ U := by
    intro M N hMN hd hM hcl hM4 hN6 hxM hxN
    have hMN' : M ∪ N = Z := Set.ext fun c => (hMN c).symm
    have hxMN : x ∉ M ∧ x ∉ N := not_or.1 fun h => hxZ' ((hMN x).2 h)
    have hyMN : y ∉ M ∧ y ∉ N := not_or.1 fun h => hyZ' ((hMN y).2 h)
    have hXMN : X = insert x (insert y (M ∪ N)) := by
      rw [hMN', ← hxZ, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx]
    have hMX : M ⊆ X := fun c hc => ((hMN c).2 (Or.inl hc)).1
    have hin : ∀ d : D.Dart, (D.edge d).1 ∈ Z → d.1 ∈ M → (D.edge d).1 ∈ M := fun d h1 h2 =>
      ((hMN _).1 h1).resolve_right (hcl d h2)
    have h7 := numOut_insert hyMN.2 (hloop y)
    have h8 : D.numTo y M + D.numTo y N = D.numTo y Z := by
      rw [← numTo_union hd, hMN']
    by_cases h9 : D.numTo y N = 0
    · refine ⟨insert y M, (Set.insert_subset hy hMX).ssubset_of_ne fun h =>
        (h ▸ hx : x ∈ insert y M).elim hxy hxMN.1, by simp, ?_, ?_, Or.inr ?_,
        fun d hd hd' hdM => Or.inr (hin d hd' (hdM.resolve_left fun h => hyZ' (h ▸ hd)))⟩
      · have h10 := numOut_insert hyMN.1 (hloop y)
        lia
      · have h10 := numOut_insert hxMN.2 (hloop x)
        rw [hXMN, Set.insert_sdiff_of_notMem _ (by simp [hxy, hxMN.1]),
          Set.insert_sdiff_of_mem _ (Set.mem_insert _ _), Set.sdiff_insert_of_notMem (hMN' ▸ hyZ'),
          Set.union_sdiff_cancel_left hd.inter_eq.subset]
        rw [← hXMN]
        lia
      · rw [Set.insert_eq, numTo_union (Set.disjoint_singleton_left.2 hyMN.1)]
        lia
    · refine ⟨M, hMX.ssubset_of_ne fun h => hxMN.1 (h ▸ hx), hM, hM4, ?_, Or.inr (by lia),
        fun d _ hd' => hin d hd'⟩
      have h10 := numOut_insert (S := insert y N) (c := x) (by simp [hxy, hxMN.2]) (hloop x)
      rw [Set.insert_eq y N, numTo_union (Set.disjoint_singleton_left.2 hyMN.2),
        ← Set.insert_eq] at h10
      rw [hXMN, Set.insert_sdiff_of_notMem _ hxMN.1, Set.insert_sdiff_of_notMem _ hyMN.1,
        Set.union_sdiff_cancel_left hd.inter_eq.subset]
      rw [← hXMN]
      lia
  -- the closed curve through the two crossings separates the others
  have hA : ((SimpleGraph.fromRel D.Adj).induce {x, y}).Preconnected :=
    preconnected_induce_insert (hP.isDiscPart_singleton y).inside (by simpa using hxy) ⟨_, hxy'⟩
  obtain ⟨g, hg, hg'⟩ := exists_potential_of_preconnected hA hX.outside (x := (x, i)) (y := (y, j))
    (by simp) hxi (by simp) hyj
  have hrot : ∀ d, g (D.rot d) = g (D.edge d) := fun d => by rw [← nextCorner_edge, hg]
  have hflow : ∀ c ∈ X, ∀ k, (c, k) ≠ (x, i) → (c, k) ≠ (y, j) →
      ¬ (c ∈ ({x, y} : Set D.Crossing) ∧ (D.edge (c, k)).1 ∈ ({x, y} : Set D.Crossing)) →
      g (D.edge (c, k)) = g (c, k) := by
    intro c hc k h7 h8 h9
    have h10 : ∀ {z : D.Dart}, (D.edge z).1 ∉ X → (c, k) ≠ D.edge z := fun h e => h (e ▸ hc)
    have h11 := hg' (c, k) h9 fun h => h.1 hc
    simp only [arcFlow, Pi.sub_apply, Pi.single_apply, if_neg h7, if_neg h8, if_neg (h10 hxi),
      if_neg (h10 hyj)] at h11
    exact (sub_eq_zero.1 (by simpa using h11)).symm
  have hconst : ∀ c ∈ Z, ∀ k l, g (c, k) = g (c, l) := fun c hc =>
    eq_of_forall_add_one fun k => (hrot (c, k)).trans (hflow c hc.1 k
      (fun h => hxZ' ((Prod.ext_iff.1 h).1.subst hc))
      (fun h => hyZ' ((Prod.ext_iff.1 h).1.subst hc)) fun h => hc.2 h.1)
  have hxk : ∀ k, k ≠ i → k ≠ i + 2 → (D.edge (x, k)).1 ∈ Z := by
    intro k hk hk'
    refine ⟨by_contra fun h9 => hk ?_, fun h9 => ?_⟩
    · exact eq_of_numTo_le_one hx1 (fun h => h9 h.1) fun h => hxi h.1
    · rcases h9 with h9 | h9
      · exact hloop _ _ h9
      · exact hk' (eq_of_numTo_le_one h6.le h9 hxy')
  set M := {c | c ∈ Z ∧ g (c, 0) = g (x, i + 1)} with hM
  have hMN : ∀ c, c ∈ Z ↔ c ∈ M ∨ c ∈ Z \ M := fun c =>
    ⟨fun h => or_iff_not_imp_left.2 fun h' => ⟨h, h'⟩, fun h => h.elim (fun h => h.1) fun h => h.1⟩
  have key : ∀ i : ZMod 4, i + 1 ≠ i ∧ i + 1 ≠ i + 2 ∧ i + 3 ≠ i ∧ i + 3 ≠ i + 2 ∧
      i + 3 + 1 = i := by
    decide
  obtain ⟨k1, k2, k3, k4, k5⟩ := key i
  have h1M : (D.edge (x, i + 1)).1 ∈ M := by
    have h7 := hxk _ k1 k2
    refine ⟨h7, (hconst _ h7 0 (D.edge (x, i + 1)).2).trans (hflow x hx (i + 1) ?_ ?_ ?_)⟩
    · exact fun h => k1 (congrArg Prod.snd h)
    · exact fun h => hxy (congrArg Prod.fst h)
    · exact fun h => h7.2 h.2
  have h3M : (D.edge (x, i + 3)).1 ∈ Z \ M := by
    have h7 := hxk _ k3 k4
    refine ⟨h7, fun h => ?_⟩
    have h8 : g (x, i) = g (D.edge (x, i)) := calc
      g (x, i) = g (D.edge (x, i + 3)) := by
        rw [← hrot, show D.rot (x, i + 3) = (x, i) from Prod.ext rfl k5]
      _ = g (x, i + 1) := (hconst _ h7 (D.edge (x, i + 3)).2 0).trans h.2
      _ = g (D.edge (x, i)) := hrot (x, i)
    have h9 := hg' (x, i) (fun h => hxi (hxyX h.2)) fun h => h.1 hx
    have h10 : ((x, i) : D.Dart) ≠ (y, j) := fun h => hxy (congrArg Prod.fst h)
    have h11 : ∀ {z : D.Dart}, (D.edge z).1 ∉ X → (x, i) ≠ D.edge z := fun h e => h (e ▸ hx)
    simp [h8, arcFlow, h10, h11 hxi, h11 hyj] at h9
  have hclosed : ∀ d : D.Dart, d.1 ∈ M → (D.edge d).1 ∉ Z \ M := by
    rintro ⟨c, k⟩ hc ⟨h7, h8⟩
    refine h8 ⟨h7, (hconst _ h7 0 (D.edge (c, k)).2).trans ((hflow c hc.1.1 k ?_ ?_ ?_).trans
      ((hconst c hc.1 k 0).trans hc.2))⟩
    · exact fun h => hxZ' ((Prod.ext_iff.1 h).1.subst hc.1)
    · exact fun h => hyZ' ((Prod.ext_iff.1 h).1.subst hc.1)
    · exact fun h => hc.1.2 h.1
  have h7 := numOut_union hclosed Set.disjoint_sdiff_right
  rw [Set.union_sdiff_cancel fun c hc => hc.1, hZ10] at h7
  have h8 := numTo_union (Set.disjoint_sdiff_right (s := M) (t := Z)) x
  rw [Set.union_sdiff_cancel fun c hc => hc.1, hxZ2] at h8
  have h9 := numTo_pos_iff.2 ⟨_, h1M⟩
  have h10 := numTo_pos_iff.2 ⟨_, h3M⟩
  have h11 := hP.four_le_numOut ⟨_, h1M⟩ ⟨x, fun h => hxZ' h.1⟩
  have h12 := hP.four_le_numOut ⟨_, h3M⟩ ⟨x, fun h => hxZ' h.1⟩
  obtain ⟨m, hm⟩ := D.even_numOut M
  rcases (by lia : D.numOut M = 4 ∨ D.numOut M + 2 = D.numOut X) with h13 | h13
  · exact hcut M (Z \ M) hMN Set.disjoint_sdiff_right ⟨_, h1M⟩ hclosed h13 (by lia) (by lia)
      (by lia)
  · exact hcut (Z \ M) M (fun c => (hMN c).trans or_comm) Set.disjoint_sdiff_left ⟨_, h3M⟩
      (fun d hd hd' => hclosed _ hd' (by rwa [D.edge_edge])) (by lia) h13 (by omega) (by omega)

/-- Let a part `X` with at most eight ends have no part with four ends that can be taken off.  Then
no arc leads straight across a crossing on the rim from a free end of it to another crossing on the
rim. -/
theorem IsPrime.edge_fst_mem_of_opp (hP : D.IsPrime) (hX : D.IsDiscPart X) (h8 : D.numOut X ≤ 8)
    (hX1 : 1 < X.ncard) (hloop : ∀ c i, (D.edge (c, i)).1 ≠ c)
    (H : ∀ U ⊂ X, U.Nonempty → D.numOut U = 4 → D.numOut X < D.numOut (X \ U)) {x y : D.Crossing}
    {i j : ZMod 4} (hx : x ∈ X) (hxi : (D.edge (x, i)).1 ∉ X) (hy : (D.edge (x, i + 2)).1 = y)
    (hyX : y ∈ X) : (D.edge (y, j)).1 ∈ X := by
  by_contra hyj
  have hthree : ∀ {c : D.Crossing} {k : ZMod 4}, c ∈ X → (D.edge (c, k)).1 ∉ X →
      D.numTo c (X \ {c}) = 3 := by
    intro c k hc hk
    have h2 := three_le_numTo hX1 hloop H hc
    have h4 := numTo_add_numTo_compl c (X \ {c})
    have h3 : 0 < D.numTo c (X \ {c})ᶜ := numTo_pos_iff.2 ⟨k, fun h => hk h.1⟩
    lia
  obtain ⟨U, hUX, hU, hU4, h, -⟩ := hP.exists_ssubset_of_opp hX h8 hloop hx hxi (hthree hx hxi) hy
    hyX hyj (hthree hyX hyj)
  exact (H U hUX hU hU4).not_ge h

/-- If some arc joins two sets of crossings, then fewer arcs lead out of both together than out of
one and out of the other. -/
theorem numOut_union_lt {d : D.Dart} (hS : d.1 ∈ S) (hS' : (D.edge d).1 ∉ S)
    (hT : (D.edge d).1 ∈ T) : D.numOut (S ∪ T) < D.numOut S + D.numOut T := by
  refine lt_of_lt_of_le (Set.ncard_lt_ncard (t := {d : D.Dart | d.1 ∈ S ∧ (D.edge d).1 ∉ S} ∪
    {d : D.Dart | d.1 ∈ T ∧ (D.edge d).1 ∉ T}) ⟨?_, fun h => ?_⟩ (Set.toFinite _))
    (Set.ncard_union_le _ _)
  · rintro e ⟨h | h, h'⟩
    · exact Or.inl ⟨h, fun h'' => h' (Or.inl h'')⟩
    · exact Or.inr ⟨h, fun h'' => h' (Or.inr h'')⟩
  · exact (h (Or.inl ⟨hS, hS'⟩ : d ∈ _)).2 (Or.inr hT)

/-- The rest of a part without a part with four ends is cut out by a disc if it is connected and if
the latter has a free end. -/
theorem IsPrime.isDiscPart_sdiff (hP : D.IsPrime) (hX : D.IsDiscPart X) {U : Set D.Crossing}
    (hUX : U ⊆ X) (hU4 : D.numOut U = 4) (hXU : D.numOut (X \ U) < D.numOut X + 4)
    (hne : (X \ U).Nonempty)
    (hin : ((SimpleGraph.fromRel D.Adj).induce (X \ U)).Preconnected) : D.IsDiscPart (X \ U) := by
  refine ⟨hne, hin, ?_⟩
  have hcompl : (X \ U)ᶜ = U ∪ Xᶜ := by rw [Set.compl_sdiff, Set.union_comm]
  obtain ⟨d, hd, hd'⟩ : ∃ d : D.Dart, d.1 ∈ U ∧ (D.edge d).1 ∉ X := by
    by_contra! h
    have h1 := numOut_union (K := Xᶜ) (fun d hd => not_not.2 (h d hd))
      (Set.disjoint_compl_right_iff_subset.2 hUX)
    rw [← hcompl, numOut_compl, numOut_compl] at h1
    lia
  rw [hcompl]
  exact (SimpleGraph.connected_induce_union (hP.preconnected_of_numOut_lt (by omega)) hX.outside
    hd hd' ((SimpleGraph.fromRel_adj _ _ _).2
      ⟨fun e => hd' (e ▸ hUX hd), Or.inl ⟨d.2, rfl⟩⟩)).preconnected

/-- If a part with four ends can be taken off a part with eight ends, then there is one such that
what is left is cut out by a disc. -/
theorem IsPrime.exists_isDiscPart_sdiff (hP : D.IsPrime) (hX : D.IsDiscPart X) (h8 : D.numOut X = 8)
    {U : Set D.Crossing} (hUX : U ⊆ X) (hU : U.Nonempty) (hU4 : D.numOut U = 4)
    (hXU : D.numOut (X \ U) ≤ 8) :
    ∃ U ⊆ X, U.Nonempty ∧ D.numOut U = 4 ∧ D.IsDiscPart (X \ U) ∧ D.numOut (X \ U) ≤ 8 := by
  have hne : (X \ U).Nonempty := by
    rw [Set.sdiff_nonempty]
    intro h
    rw [hUX.antisymm h] at hU4
    lia
  by_cases hcon : ((SimpleGraph.fromRel D.Adj).induce (X \ U)).Preconnected
  · exact ⟨U, hUX, hU, hU4, hP.isDiscPart_sdiff hX hUX hU4 (by omega) hne hcon, hXU⟩
  · rw [SimpleGraph.preconnected_iff_closed] at hcon
    push Not at hcon
    obtain ⟨K, hK, hKne, hKcl, hKU⟩ := hcon
    have hL : ((X \ U) \ K).Nonempty := Set.sdiff_nonempty.2 fun h => hKU (hK.antisymm h)
    have hKX : K ⊆ X := fun c hc => (hK hc).1
    have h1 := numOut_union (D := D) (S := K) (K := (X \ U) \ K) (fun d hd hd' => hd'.2
      (hKcl _ hd _ hd'.1 ((SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => hd'.2 (e ▸ hd),
        Or.inl ⟨d.2, rfl⟩⟩))) Set.disjoint_sdiff_right
    rw [Set.union_sdiff_cancel hK] at h1
    have h2 := hP.four_le_numOut hKne (hL.mono fun c hc => hc.2)
    have h3 := hP.four_le_numOut hL (hKne.mono fun c hc h => h.2 hc)
    have h4 : X \ K = U ∪ (X \ U) \ K := by
      ext c
      have h5 : c ∈ U → c ∈ X := fun h => hUX h
      have h6 : c ∈ K → c ∉ U := fun h => (hK h).2
      simp only [Set.mem_sdiff, Set.mem_union]
      tauto
    obtain ⟨d, hd, hd', hd''⟩ : ∃ d : D.Dart, d.1 ∈ U ∧ (D.edge d).1 ∉ U ∧
        (D.edge d).1 ∈ (X \ U) \ K := by
      by_contra! h
      have h5 := SimpleGraph.preconnected_iff_closed.1 hX.inside ((X \ U) \ K)
        (fun c hc => hc.1.1) hL fun a ha b hb hab =>
          ⟨⟨hb, fun hbU => ?_⟩, fun hbK => ha.2 (hKcl b hbK a ha.1 hab.symm)⟩
      · obtain ⟨u, hu⟩ := hU
        exact (h5.ge (hUX hu)).1.2 hu
      · obtain ⟨i, rfl⟩ : D.Adj b a := by
          rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with h6 | h6
          · exact D.adj_symm h6
          · exact h6
        exact h (b, i) hbU ha.1.2 ha
    have h5 := numOut_union_lt hd hd' hd''
    rw [← h4] at h5
    exact ⟨K, hKX, hKne, by lia, hP.isDiscPart_of_numOut_lt (h4 ▸ hU.mono Set.subset_union_left)
      (by lia), by lia⟩

/-- **A part of a prime knot diagram with at most eight ends, from which no part with four ends can
be taken off without more ends arising, is large**: with four, six or eight ends it has at least
six, eight or eleven crossings.  There are as many crossings on the rim as ends.  The arc that leads
straight on from a free end leads to a crossing inside, and so does a further arc from the rim, for
otherwise the crossings on the rim would be joined to a component of their own. -/
theorem IsPrime.five_mul_numOut_lt (hP : D.IsPrime) (hk : D.numComponentsB = 1)
    (hX : D.IsDiscPart X) (hX' : Xᶜ.Nonempty) (h8 : D.numOut X ≤ 8) (hX1 : 1 < X.ncard)
    (H : ∀ U ⊂ X, U.Nonempty → D.numOut U = 4 → D.numOut X < D.numOut (X \ U)) :
    5 * D.numOut X < 4 * X.ncard := by
  set F := {d : D.Dart | d.1 ∈ X ∧ (D.edge d).1 ∉ X} with hF
  have hF8 : F.ncard = D.numOut X := rfl
  obtain ⟨d₀, hd₀⟩ : F.Nonempty := (Set.ncard_pos (Set.toFinite _)).1
    (four_pos.trans_le (hP.four_le_numOut hX.nonempty hX'))
  have hloop := hP.edge_fst_ne_self fun h : d₀.1 = (D.edge d₀).1 => hd₀.2 (h ▸ hd₀.1)
  -- every crossing has at most one free end
  have hone : ∀ d ∈ F, ∀ e : D.Dart, e.1 = d.1 → (D.edge e).1 ∉ X → e = d := by
    rintro d hd ⟨c, j⟩ (rfl : c = d.1) he
    have h1 := three_le_numTo hX1 hloop H hd.1
    have h2 := numTo_add_numTo_compl d.1 (X \ {d.1})
    exact Prod.ext rfl (eq_of_numTo_le_one (S := (X \ {d.1})ᶜ) (by lia) (fun h => he h.1)
      fun h => hd.2 h.1)
  set I := {c | c ∈ X ∧ ∀ k, (D.edge (c, k)).1 ∈ X} with hI
  have hopp : ∀ d ∈ F, (D.edge (D.opp d)).1 ∈ I := by
    intro d hd
    have h1 : (D.edge (D.opp d)).1 ∈ X := by
      by_contra h
      exact (by decide : ∀ i : ZMod 4, i + 2 ≠ i) d.2
        (congrArg Prod.snd (hone d hd (D.opp d) rfl h))
    exact ⟨h1, fun j => hP.edge_fst_mem_of_opp hX h8 hX1 hloop H hd.1 hd.2 rfl h1⟩
  have hmore : ∃ w : D.Dart, w.1 ∈ I ∧ w ∉ (fun d => D.edge (D.opp d)) '' F := by
    by_contra! hcon
    have hsub : Subsingleton D.Component :=
      Fintype.card_le_one_iff_subsingleton.1 (D.card_component.trans hk).le
    have hrim : ∀ d ∈ F, d.1 ∉ I := fun d hd h => hd.2 (h.2 d.2)
    -- a free end at the crossing of a dart that leads inside is opposite to it
    have hfree : ∀ u : D.Dart, (D.edge u).1 ∈ I → D.opp u ∈ F := by
      intro u hu
      obtain ⟨d, hd, h⟩ := hcon _ hu
      rw [← D.edgePerm.injective h, D.opp_opp]
      exact hd
    let f : D.Dart → Prop := fun u => (u.1 ∈ X ∧ u.1 ∉ I) ∧ (D.edge u).1 ∈ X ∧ (D.edge u).1 ∉ I
    have hfopp : ∀ u, f u → f (D.opp u) := by
      rintro u ⟨hu, hu1, hu2⟩
      refine ⟨hu, by_contra fun h => ?_, fun h => ?_⟩
      · have h1 := hopp (D.opp u) ⟨hu.1, h⟩
        rw [D.opp_opp] at h1
        exact hu2 h1
      · have h1 := hfree _ h
        rw [D.opp_opp] at h1
        exact h1.2 hu1
    have h1 : f (D.rot d₀) := by
      refine ⟨⟨hd₀.1, hrim d₀ hd₀⟩, by_contra fun h => ?_, fun h => ?_⟩
      · exact (by decide : ∀ i : ZMod 4, i + 1 ≠ i) d₀.2
          (congrArg Prod.snd (hone d₀ hd₀ (D.rot d₀) rfl h))
      · exact (by decide : ∀ i : ZMod 4, i + 1 + 2 ≠ i) d₀.2
          (congrArg Prod.snd (hone d₀ hd₀ (D.opp (D.rot d₀)) rfl (hfree _ h).2))
    have h2 := D.eq_of_componentOf_eq f (fun u => by simp [f, D.edge_edge, and_comm])
      (fun u => propext ⟨fun h => D.opp_opp u ▸ hfopp _ h, hfopp u⟩) (Subsingleton.elim
        (D.componentOf (D.rot d₀)) (D.componentOf d₀))
    exact hd₀.2 (h2.mp h1).2.1
  obtain ⟨w, hw, hw'⟩ := hmore
  have h1 : (insert w ((fun d => D.edge (D.opp d)) '' F)).ncard ≤
      (I ×ˢ (Set.univ : Set (ZMod 4))).ncard := by
    refine Set.ncard_le_ncard (Set.insert_subset ⟨hw, trivial⟩ ?_) (Set.toFinite _)
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨hopp d hd, trivial⟩
  rw [Set.ncard_insert_of_notMem hw' (Set.toFinite _), Set.ncard_image_of_injective, hF8,
    Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card] at h1
  · have h2 : ((fun d : D.Dart => d.1) '' F ∪ I).ncard ≤ X.ncard := by
      refine Set.ncard_le_ncard (Set.union_subset ?_ fun c hc => hc.1) (Set.toFinite _)
      rintro _ ⟨d, hd, rfl⟩
      exact hd.1
    rw [Set.ncard_union_eq, Set.InjOn.ncard_image, hF8] at h2
    · lia
    · exact fun d hd e he hde => hone e he d hde hd.2
    · rw [Set.disjoint_left]
      rintro _ ⟨d, hd, rfl⟩ h
      exact hd.2 (h.2 d.2)
  · exact D.edgePerm.injective.comp D.oppPerm.injective

/-- From a part with fewer than eight ends and more than one crossing a crossing can be taken off
so that what is left is cut out by a disc with at most eight ends. -/
theorem IsPrime.exists_isDiscPart_sdiff_singleton (hP : D.IsPrime) (hX : D.IsDiscPart X)
    (hX' : Xᶜ.Nonempty) (h8 : D.numOut X < 8) (h1 : 1 < X.ncard) :
    ∃ c ∈ X, D.numOut {c} = 4 ∧ D.IsDiscPart (X \ {c}) ∧ D.numOut (X \ {c}) ≤ 8 := by
  obtain ⟨c, hc, hi, hcX⟩ := hP.exists_next_crossing (hX.compl hX')
    (by rw [compl_compl]; exact hX.nonempty)
  rw [Set.notMem_compl_iff] at hc
  obtain ⟨y, hy, hyc⟩ := (Set.one_lt_ncard_iff_nontrivial.1 h1).exists_ne c
  have hloop := hP.edge_fst_ne_self hyc
  have h2 : (insert c Xᶜ)ᶜ = X \ {c} := by
    rw [← Set.union_singleton, Set.compl_union, compl_compl]
    rfl
  have h3 := numOut_sdiff_singleton hc (hloop c)
  have h4 := numTo_add_numTo_compl c (X \ {c})
  have h5 : 0 < D.numTo c (X \ {c})ᶜ := numTo_pos_iff.2 (hi.imp fun i hi h => hi h.1)
  obtain ⟨m, hm⟩ := D.even_numOut X
  exact ⟨c, hc, numOut_singleton (hloop c), h2 ▸ hcX.compl (h2 ▸ ⟨y, hy, hyc⟩), by lia⟩

/-- **Parts with at most eight ends.**  From a part of a prime knot diagram with at most eight ends
and two to ten crossings a part with four ends can be taken off, a single crossing for instance, so
that what is left is cut out by a disc with at most eight ends. -/
theorem IsPrime.exists_four_ends (hP : D.IsPrime) (hk : D.numComponentsB = 1) (hX : D.IsDiscPart X)
    (hX' : Xᶜ.Nonempty) (h8 : D.numOut X ≤ 8) (h1 : 1 < X.ncard) (h10 : X.ncard ≤ 10) :
    ∃ U ⊆ X, U.Nonempty ∧ D.numOut U = 4 ∧ D.IsDiscPart (X \ U) ∧ D.numOut (X \ U) ≤ 8 := by
  rcases h8.lt_or_eq with h | h
  · obtain ⟨c, hc, hc4, hcX, hc8⟩ := hP.exists_isDiscPart_sdiff_singleton hX hX' h h1
    exact ⟨{c}, Set.singleton_subset_iff.2 hc, Set.singleton_nonempty c, hc4, hcX, hc8⟩
  · by_contra hcon
    have h2 := hP.five_mul_numOut_lt hk hX hX' h8 h1 fun U hU hne hU4 => by
      by_contra h3
      exact hcon (hP.exists_isDiscPart_sdiff hX h hU.subset hne hU4 (by lia))
    lia

end PD

end Diagram
