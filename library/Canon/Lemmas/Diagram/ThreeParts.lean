/-
Two large parts of a diagram and the few crossings that are left.
-/
import Canon.Lemmas.Diagram.BetweenData
import Canon.Lemmas.Diagram.Boxes

/-!
# Two large parts of a diagram and the rest

Let two disjoint parts `S` and `B` of a prime diagram have six ends each, and let no larger part
with one of them inside and the other one outside have at most six ends, except for the complement
of the other one.  If at most seven crossings are left, then as a rule they make up a third part
with at most six ends.  The diagrams of which this is not true are listed.

## Main results

* `RefinedNotions.exists_isDrawn_joined`: the case that an arc joins `S` and `B`.
* `RefinedNotions.exists_isDrawn_ring`: the case that no arc joins them.
-/

open Diagram

namespace RefinedNotions

open Sketch

variable {D : PD} {S B : Set D.Crossing}

theorem map_range_eq {l : List D.Dart} {φ : ℕ → D.Dart} {d : D.Dart}
    (h : ∀ q < l.length, φ q = l.getD q d) : (List.range l.length).map φ = l :=
  List.ext_getElem (by simp) fun i hi hi' => by
    rw [List.getElem_map, List.getElem_range, h i hi', ← List.getElem_eq_getD (h := hi')]

/-- Two large parts that are joined by an arc are the first pieces of a sketch.  Their ends are
numbered along their rims. -/
theorem exists_isDrawn_pair (hSd : D.IsDiscPart S) (hBd : D.IsDiscPart B) (hSB : Disjoint S B)
    {x : D.Dart} {t t' : List D.Dart} (hl : D.IsRim S (x :: t)) (hl' : D.IsRim B (D.edge x :: t'))
    (h5 : t.length = 5) (h5' : t'.length = 5) :
    ∃ V φ, (⟨[⟨6, S.ncard, false⟩, ⟨6, B.ncard, false⟩], [(0, 16)],
      [[17, 18, 19, 20, 21, 1, 2, 3, 4, 5]]⟩ : Sketch).IsDrawn D V φ ∧ V 0 = S ∧ V 1 = B ∧
        (List.range 6).map φ = x :: t ∧ (List.range' 16 6).map φ = D.edge x :: t' := by
  have h6 : (x :: t).length = 6 := congrArg Nat.succ h5
  have h1 := isDrawn_of_isRim hSd.inside hl (by lia) x
  rw [h6] at h1
  obtain ⟨V, φ, h2, h3, h4, h7, h8⟩ := h1.union (q := 0) (u := [1, 2, 3, 4, 5]) (M := []) rfl
    hBd.inside hl' (by omega) rfl fun _ _ => hSB
  rw [h5'] at h2 h8
  refine ⟨V, φ, h2, h3 0 (by simp), h4, ?_, h8⟩
  rw [← h6, map_range_eq fun i hi => h7 i (by simp; lia)]

/-- **Two large parts that are joined by an arc.**  At most six arcs lead out of the rest, or the
diagram is listed in `joinedArcs`; the ends of the two parts are numbered along their rims. -/
theorem exists_isDrawn_joined (hD : D.IsPrime) (hS6 : D.numOut S = 6) (hB6 : D.numOut B = 6)
    (hSB : Disjoint S B) (hS : ∀ X, S ⊂ X → Disjoint X B → D.numOut X ≤ 6 → X = Bᶜ)
    (hB : ∀ X, B ⊂ X → Disjoint X S → D.numOut X ≤ 6 → X = Sᶜ) (hq : (S ∪ B)ᶜ.ncard ≤ 7)
    {x : D.Dart} (hx : x.1 ∈ S) (hx' : (D.edge x).1 ∈ B) :
    D.numOut (S ∪ B) ≤ 6 ∨ ∃ (s : Sketch) (V : _) (φ : _) (j : ℕ), s.IsDrawn D V φ ∧ V 0 = S ∧
      V 1 = B ∧ D.IsRim S ((List.range 6).map φ) ∧ D.IsRim B ((List.range' 16 6).map φ) ∧
        s.pieces = [⟨6, S.ncard, false⟩, ⟨6, B.ncard, false⟩] ++ List.replicate j ⟨4, 1, true⟩ ∧
          s.arcs ∈ joinedArcs ∧ s.holes.flatten = [] := by
  have hdisj : ∀ {c}, c ∈ S → c ∉ B := fun hc => Set.disjoint_left.1 hSB hc
  have hcard : D.numCrossings = S.ncard + B.ncard + (S ∪ B)ᶜ.ncard := by
    rw [← Set.ncard_union_eq hSB, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  obtain hq0 | ⟨q, hq0⟩ : (S ∪ B)ᶜ.ncard = 0 ∨ ∃ q, (S ∪ B)ᶜ.ncard = q + 1 :=
    (Nat.eq_zero_or_eq_succ_pred _).imp_right fun h => ⟨_, h⟩
  · left
    rw [Set.ncard_eq_zero, Set.compl_empty_iff] at hq0
    simp [hq0, PD.numOut]
  have hSd := hD.isDiscPart_of_numOut_lt ⟨_, hx⟩ (S := S) (by lia)
  have hBd := hD.isDiscPart_of_numOut_lt ⟨_, hx'⟩ (S := B) (by omega)
  obtain ⟨l, hl⟩ := hD.exists_isRim hSd ⟨_, fun h => hdisj h hx'⟩
  obtain ⟨t, ht⟩ := hl.exists_cons hx fun h => hdisj h hx'
  have hl := hl.of_isRotated ht
  obtain ⟨l', hl'⟩ := hD.exists_isRim hBd ⟨_, hdisj hx⟩
  obtain ⟨t', ht'⟩ := hl'.exists_cons hx' (by rw [D.edge_edge]; exact hdisj hx)
  have hl' := hl'.of_isRotated ht'
  obtain ⟨V, φ, h2, h3, h4, h7, h8⟩ := exists_isDrawn_pair hSd hBd hSB hl hl'
    (Nat.succ_injective (hl.length_eq.trans hS6)) (Nat.succ_injective (hl'.length_eq.trans hB6))
  have hpos : 0 < S.ncard ∧ 0 < B.ncard :=
    ⟨(Set.ncard_pos (Set.toFinite _)).2 hSd.nonempty,
      (Set.ncard_pos (Set.toFinite _)).2 hBd.nonempty⟩
  refine (h2.exists_of_walk hD h3 h4 (by simp) (r := q + 1) (by simp; lia)
    (by simpa using hpos) (by simp; lia) (by omega) (by omega) hS hB
    ((by decide : ∀ q < 7, [6, 6] ++ List.replicate (q + 1) 4 <+: [6, 6, 4, 4, 4, 4, 4, 4, 4]) q
      (by lia)) (walk_joined q (by omega))).imp_right ?_
  rintro ⟨s', V', φ', j, h9, h10, h11, h12, h13⟩
  refine ⟨s', V', φ', j, h9, h10, h11, ?_, ?_, h13⟩
  · rw [List.map_congr_left fun i hi => h12 i (by simp at hi ⊢; lia), h7]
    exact hl
  · rw [List.map_congr_left fun i hi => h12 i (by simp at hi ⊢; lia), h8]
    exact hl'

/-- A list of different crossings of a part is not longer than the part. -/
theorem length_le_ncard {l : List D.Crossing} (h : l.Nodup) (hS : ∀ c ∈ l, c ∈ S) :
    l.length ≤ S.ncard := by
  classical
  rw [← List.toFinset_card_of_nodup h, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun c hc => hS c (by simpa using hc)) (Set.toFinite _)

/-- The arcs out of a large part that do not lead to the other one lead to different crossings. -/
theorem nodup_ring_of_forall (hD : D.IsPrime) (hS6 : D.numOut S = 6) (hSB : Disjoint S B)
    (hS : ∀ X, S ⊂ X → Disjoint X B → D.numOut X ≤ 6 → X = Bᶜ) (h12 : 4 < D.numOut (S ∪ B))
    (hno : ∀ d : D.Dart, d.1 ∈ S → (D.edge d).1 ∉ B) {l : List D.Dart} (hl : D.IsRim S l) :
    (l.map fun d => (D.edge d).1).Nodup := by
  refine hD.nodup_ring hS6.le (fun c hc _ => ?_) hl
  by_contra! h6
  have hloop : ∀ i, (D.edge (c, i)).1 ≠ c := by
    obtain ⟨d, hd, -⟩ := (Set.ncard_pos (Set.toFinite _)).1 (show 0 < D.numOut S by lia)
    have h1 := hD.four_le_numOut (Set.singleton_nonempty c) ⟨d.1, fun h => hc (h ▸ hd)⟩
    obtain ⟨⟨a, i⟩, rfl, h2⟩ := (Set.ncard_pos (Set.toFinite _)).1 (zero_lt_four.trans_le h1)
    exact hD.edge_fst_ne h2
  have h7 := PD.numOut_insert hc hloop
  by_cases hcB : c ∈ B
  · have h8 : D.numTo c S = 0 := by
      rw [PD.numTo, Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
      intro i hi
      exact hno _ hi (by rwa [D.edge_edge])
    lia
  · have h8 := hS _ (Set.ssubset_insert hc) (Set.disjoint_insert_left.2 ⟨hcB, hSB⟩) h6
    have h9 : (S ∪ B)ᶜ = {c} := by
      rw [Set.compl_union, ← h8, Set.insert_eq, Set.inter_union_distrib_left, Set.compl_inter_self,
        Set.union_empty, Set.inter_eq_right, Set.singleton_subset_iff]
      exact hc
    have h10 := PD.numOut_insert (S := ∅) (Set.notMem_empty c) hloop
    rw [insert_empty_eq, ← h9, PD.numOut_compl] at h10
    have h11 : D.numOut ∅ = 0 := by simp [PD.numOut]
    lia

/-- Two large parts that are not joined by an arc are joined to the same crossing. -/
theorem exists_edge_edge (hD : D.IsPrime) (hS6 : D.numOut S = 6) (hB6 : D.numOut B = 6)
    (hSB : Disjoint S B) (hS : ∀ X, S ⊂ X → Disjoint X B → D.numOut X ≤ 6 → X = Bᶜ)
    (hB : ∀ X, B ⊂ X → Disjoint X S → D.numOut X ≤ 6 → X = Sᶜ) (hq : (S ∪ B)ᶜ.ncard < 12)
    (hno : ∀ d : D.Dart, d.1 ∈ S → (D.edge d).1 ∉ B) {l l' : List D.Dart} (hl : D.IsRim S l)
    (hl' : D.IsRim B l') :
    6 ≤ (S ∪ B)ᶜ.ncard ∧ ∃ d ∈ l, ∃ e ∈ l', (D.edge d).1 = (D.edge e).1 := by
  have hno' : ∀ d : D.Dart, d.1 ∈ B → (D.edge d).1 ∉ S := fun d hd hd' =>
    hno _ hd' (by rwa [D.edge_edge])
  have h12 := PD.numOut_union hno hSB
  have h1 := nodup_ring_of_forall hD hS6 hSB hS (by lia) hno hl
  have h2 := nodup_ring_of_forall hD hB6 hSB.symm hB (by rw [Set.union_comm]; omega) hno' hl'
  have h3 : ∀ c ∈ l.map fun d => (D.edge d).1, c ∈ (S ∪ B)ᶜ := by
    rintro c hc (h | h) <;> obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exacts [((hl.mem_iff d).1 hd).2 h, hno d ((hl.mem_iff d).1 hd).1 h]
  have h4 : ∀ c ∈ l'.map fun d => (D.edge d).1, c ∈ (S ∪ B)ᶜ := by
    rintro c hc (h | h) <;> obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exacts [hno' d ((hl'.mem_iff d).1 hd).1 h, ((hl'.mem_iff d).1 hd).2 h]
  have h5 := length_le_ncard h1 h3
  rw [List.length_map, hl.length_eq, hS6] at h5
  refine ⟨h5, ?_⟩
  by_contra! hcon
  have h6 := length_le_ncard (h1.append h2 fun c hc hc' => ?_) fun c hc =>
    (List.mem_append.1 hc).elim (h3 c) (h4 c)
  · rw [List.length_append, List.length_map, List.length_map, hl.length_eq, hl'.length_eq, hS6,
      hB6] at h6
    omega
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    obtain ⟨e, he, h7⟩ := List.mem_map.1 hc'
    exact hcon d hd e he h7.symm

/-- Two large parts that are not joined by an arc are joined to a common crossing, and these three
are the first pieces of a sketch.  The ends of the two parts are numbered along their rims. -/
theorem exists_isDrawn_common (hD : D.IsPrime) (hS6 : D.numOut S = 6) (hB6 : D.numOut B = 6)
    (hSB : Disjoint S B) (hS : ∀ X, S ⊂ X → Disjoint X B → D.numOut X ≤ 6 → X = Bᶜ)
    (hB : ∀ X, B ⊂ X → Disjoint X S → D.numOut X ≤ 6 → X = Sᶜ) (hq : (S ∪ B)ᶜ.ncard < 12)
    (hno : ∀ d : D.Dart, d.1 ∈ S → (D.edge d).1 ∉ B) : 6 ≤ (S ∪ B)ᶜ.ncard ∧ ∃ j < 3, ∃ V φ,
      (⟨[⟨6, S.ncard, false⟩, ⟨4, 1, true⟩, ⟨6, B.ncard, false⟩], [(17 + j, 32), (0, 16)],
        [[33, 34, 35, 36, 37] ++ ([17, 18, 19, 1, 2, 3, 4, 5].drop (j + 1) ++
          [17, 18, 19, 1, 2, 3, 4, 5].take j)]⟩ : Sketch).IsDrawn D V φ ∧ V 0 = S ∧ V 2 = B ∧
            D.IsRim S ((List.range 6).map φ) ∧ D.IsRim B ((List.range' 32 6).map φ) := by
  obtain ⟨x, hx, hx'⟩ := (Set.ncard_pos (Set.toFinite _)).1 (show 0 < D.numOut S by lia)
  obtain ⟨y, hy, hy'⟩ := (Set.ncard_pos (Set.toFinite _)).1 (show 0 < D.numOut B by omega)
  have hSd := hD.isDiscPart_of_numOut_lt ⟨_, hx⟩ (S := S) (by omega)
  have hBd := hD.isDiscPart_of_numOut_lt ⟨_, hy⟩ (S := B) (by omega)
  obtain ⟨l, hl⟩ := hD.exists_isRim hSd ⟨_, hx'⟩
  obtain ⟨l', hl'⟩ := hD.exists_isRim hBd ⟨_, hy'⟩
  obtain ⟨hq6, d, hd, e, he, hde⟩ := exists_edge_edge hD hS6 hB6 hSB hS hB hq hno hl hl'
  have hd := (hl.mem_iff d).1 hd
  have he := (hl'.mem_iff e).1 he
  obtain ⟨t, ht⟩ := hl.exists_cons hd.1 hd.2
  have hl := hl.of_isRotated ht
  obtain ⟨t', ht'⟩ := hl'.exists_cons he.1 he.2
  have hl' := hl'.of_isRotated ht'
  have h6 : (d :: t).length = 6 := hl.length_eq.trans hS6
  have h5 : t'.length = 5 := Nat.succ_injective (hl'.length_eq.trans hB6)
  have h1 := isDrawn_of_isRim hSd.inside hl (by lia) d
  rw [h6] at h1
  obtain ⟨V₁, φ₁, h2, h3, h4⟩ := h1.grow (x := 0) (t := [1, 2, 3, 4, 5]) (L := []) rfl
    fun _ _ => hd.2
  have h2 : (⟨[⟨6, S.ncard, false⟩, ⟨4, 1, true⟩], [(0, 16)],
    [[17, 18, 19, 1, 2, 3, 4, 5]]⟩ : Sketch).IsDrawn D V₁ φ₁ := h2
  have h16 : φ₁ 16 = D.edge d := (h2.edge_eq (0, 16) (by simp)).symm.trans
    (congrArg D.edge (h4 0 (by simp)))
  have hturn : ∀ i < 4, φ₁ (16 + i) = ((D.edge d).1, (D.edge d).2 + i) := fun i hi =>
    (h2.turn 1 ⟨4, 1, true⟩ rfl rfl i hi).trans (by rw [mul_one, h16])
  obtain ⟨j, hj, hje⟩ : ∃ j < 3, D.edge (φ₁ (17 + j)) = e := by
    have h7 : (D.edge e).2 ≠ (D.edge d).2 := fun h => by
      have h8 : D.edge e = D.edge d := Prod.ext hde.symm h
      have h9 := congrArg D.edge h8
      rw [D.edge_edge, D.edge_edge] at h9
      exact Set.disjoint_left.1 hSB hd.1 (h9 ▸ he.1)
    obtain ⟨j, hj, h8⟩ : ∃ j < 3, (D.edge e).2 = (D.edge d).2 + ((1 + j : ℕ) : ZMod 4) := by
      have h8 : ∀ a b : ZMod 4, a ≠ b → ∃ j < 3, a = b + ((1 + j : ℕ) : ZMod 4) := by decide
      exact h8 _ _ h7
    refine ⟨j, hj, ?_⟩
    rw [show 17 + j = 16 + (1 + j) by ring, hturn _ (by lia), ← h8, hde, Prod.mk.eta, D.edge_edge]
  have hV1 : V₁ 1 = {(D.edge d).1} := by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 (h2.ncard_eq 1 ⟨4, 1, true⟩ rfl)
    have h7 : (φ₁ 17).1 ∈ V₁ 1 := h2.fst_mem 17 (by simp)
    rw [show 17 = 16 + 1 from rfl, hturn 1 (by lia), ha] at h7
    rw [ha, ← Set.mem_singleton_iff.1 h7]
  have h7 := h2.choose (l := [17, 18, 19, 1, 2, 3, 4, 5]) (L := []) (l' := (17 + j) ::
    ([17, 18, 19, 1, 2, 3, 4, 5].drop (j + 1) ++ [17, 18, 19, 1, 2, 3, 4, 5].take j))
    (List.Perm.refl _) (by
      have h8 : ∀ j < 3, [17, 18, 19, 1, 2, 3, 4, 5] ~r (17 + j) ::
        ([17, 18, 19, 1, 2, 3, 4, 5].drop (j + 1) ++ [17, 18, 19, 1, 2, 3, 4, 5].take j) := by
        decide
      exact h8 j hj)
  obtain ⟨V, φ, h8, h9, h10, h12, h13⟩ := h7.union rfl hBd.inside hl' (by lia) hje fun v hv => by
    change v < 2 at hv
    interval_cases v
    · exact (h3 0 (by simp)).symm ▸ hSB
    · rw [hV1, Set.disjoint_singleton_left, hde]
      exact he.2
  rw [h5] at h8 h13
  refine ⟨hq6, j, hj, V, φ, h8, (h9 0 (by simp)).trans (h3 0 (by simp)), h10, ?_, h13.symm ▸ hl'⟩
  rw [← h6, map_range_eq fun i hi => (h12 i (by simp; omega)).trans (h4 i (by simp; lia))]
  exact hl

/-- **Two large parts that are not joined by an arc.**  The diagram is listed in `ringArcs`; the
ends of the two parts are numbered along their rims. -/
theorem exists_isDrawn_ring (hD : D.IsPrime) (hS6 : D.numOut S = 6) (hB6 : D.numOut B = 6)
    (hSB : Disjoint S B) (hS : ∀ X, S ⊂ X → Disjoint X B → D.numOut X ≤ 6 → X = Bᶜ)
    (hB : ∀ X, B ⊂ X → Disjoint X S → D.numOut X ≤ 6 → X = Sᶜ) (hq : (S ∪ B)ᶜ.ncard ≤ 7)
    (hno : ∀ d : D.Dart, d.1 ∈ S → (D.edge d).1 ∉ B) :
    ∃ (s : Sketch) (V : _) (φ : _) (j : ℕ), s.IsDrawn D V φ ∧ V 0 = S ∧ V 2 = B ∧
      D.IsRim S ((List.range 6).map φ) ∧ D.IsRim B ((List.range' 32 6).map φ) ∧
        s.pieces = [⟨6, S.ncard, false⟩, ⟨4, 1, true⟩, ⟨6, B.ncard, false⟩] ++
          List.replicate j ⟨4, 1, true⟩ ∧ s.arcs ∈ ringArcs ∧ s.holes.flatten = [] := by
  have hcard : D.numCrossings = S.ncard + B.ncard + (S ∪ B)ᶜ.ncard := by
    rw [← Set.ncard_union_eq hSB, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  obtain ⟨hq6, j, hj, V, φ, h11, h9, h10, h12, h13⟩ :=
    exists_isDrawn_common hD hS6 hB6 hSB hS hB (by lia) hno
  obtain ⟨q, hq0⟩ := Nat.exists_eq_add_of_le' hq6
  have hpos : 0 < S.ncard ∧ 0 < B.ncard := by
    constructor <;> refine (Set.ncard_pos (Set.toFinite _)).2 ?_
    · exact ⟨_, ((h12.mem_iff (φ 0)).1 (List.mem_map_of_mem (by simp))).1⟩
    · exact ⟨_, ((h13.mem_iff (φ 32)).1 (List.mem_map_of_mem (by simp))).1⟩
  obtain h14 | ⟨s', V', φ', i, h14, h15, h16, h17, h18⟩ := h11.exists_of_walk hD h9 h10 (by simp)
    (r := q + 5) (q := q + 6) (by simp; lia) (by simpa using hpos) (by simp; lia) (by omega)
    (by omega) hS hB
    ((by decide : ∀ q < 2, [6, 4, 6] ++ List.replicate (q + 5) 4 <+: [6, 4, 6, 4, 4, 4, 4, 4, 4]) q
      (by lia)) (walk_ring q (by omega) j hj)
  · rw [PD.numOut_union hno hSB] at h14
    lia
  refine ⟨s', V', φ', i, h14, h15, h16, ?_, ?_, h18⟩
  · rwa [List.map_congr_left fun i hi => h17 i (by simp at hi ⊢; omega)]
  · rwa [List.map_congr_left fun i hi => h17 i (by simp at hi ⊢; lia)]

end RefinedNotions
