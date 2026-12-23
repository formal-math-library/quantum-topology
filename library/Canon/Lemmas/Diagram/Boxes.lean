/-
A part of a diagram in the place of a crossing.
-/
import Canon.Lemmas.Diagram.Sketches
import Canon.Lemmas.Diagram.TwoParts

/-!
# Larger pieces of sketches

When a diagram is explored arc by arc, an open end may lead to a part of the diagram that is known
beforehand: a connected set of crossings with a rim.  The whole part then becomes a piece, and the
other darts of its rim take the place of the open end.

## Main results

* `RefinedNotions.HasHoles.union`: the holes of the known part and of the new one together.
* `RefinedNotions.Sketch.IsDrawn.union`: a part with a rim becomes a piece of a sketch.
* `RefinedNotions.Sketch.isDrawn_of_isRim`: the sketch of one part with a rim.
-/

open Diagram

namespace RefinedNotions

variable {D : PD} {X C : Set D.Crossing} {x y : D.Dart} {s t : List D.Dart} {L : List (List D.Dart)}

/-- If some dart of a connected part lies in a hole, then all of them do. -/
theorem mem_of_preconnected (hC : ((SimpleGraph.fromRel D.Adj).induce C).Preconnected)
    (hXC : Disjoint X C) {T : Set D.Dart} (h : ∀ d ∈ T, D.edge d ∈ T)
    (h' : ∀ d ∈ T, d.1 ∉ X → D.rot d ∈ T) {d e : D.Dart} (hd : d ∈ T) (hdC : d.1 ∈ C)
    (he : e.1 ∈ C) : e ∈ T := by
  have hrot : ∀ d ∈ T, d.1 ∈ C → ∀ j, (d.1, j) ∈ T := by
    intro d hd hd' j
    have hd' := Set.disjoint_right.1 hXC hd'
    have h6 := h' _ hd hd'
    have h7 := h' _ h6 hd'
    have h8 := h' _ h7 hd'
    have h9 : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 1 + 1 := by decide
    rcases h9 d.2 j with rfl | rfl | rfl | rfl
    exacts [hd, h6, h7, h8]
  have h1 := SimpleGraph.preconnected_iff_closed.1 hC {c | c ∈ C ∧ ∀ j, (c, j) ∈ T}
    (fun c hc => hc.1) ⟨d.1, hdC, hrot d hd hdC⟩ ?_
  · exact (h1.ge he).2 e.2
  · rintro a ⟨-, ha⟩ b hb hab
    obtain ⟨j, rfl⟩ : D.Adj a b := by
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with h | h
      · exact h
      · exact D.adj_symm h
    exact ⟨hb, hrot _ (h _ (ha j)) hb⟩

/-- Two cycles of neighbours that are joined at one place make up one. -/
theorem chain_append (hx : D.edge x = y)
    (h : ((x :: t : List D.Dart) : Cycle D.Dart).Chain
      fun a b => D.nextCorner.SameCycle (D.edge a) b)
    (h' : ((y :: s : List D.Dart) : Cycle D.Dart).Chain
      fun a b => D.nextCorner.SameCycle (D.edge a) b) :
    ((s ++ t : List D.Dart) : Cycle D.Dart).Chain
      fun a b => D.nextCorner.SameCycle (D.edge a) b := by
  have hy : D.edge y = x := by rw [← hx, D.edge_edge]
  rw [Cycle.chain_coe_cons] at h h'
  cases s with
  | nil =>
    cases t with
    | nil => exact Cycle.Chain.nil _
    | cons b t =>
      rw [List.cons_append, List.isChain_cons_cons, hx] at h
      rw [List.nil_append, List.isChain_cons_cons, hy] at h'
      rw [List.nil_append, Cycle.chain_coe_cons]
      exact h.2.replace_ends (fun q hq => hq) fun p hp => (hp.trans h'.1).trans h.1
  | cons a s =>
    rw [List.cons_append, List.isChain_cons_cons, hy] at h'
    rw [List.cons_append, Cycle.chain_coe_cons, List.append_assoc]
    exact h'.2.append_of_ends (h.replace_ends (fun q hq => hq) fun p hp => hp.trans h'.1)
      fun p q hp hq => hp.trans (hx ▸ hq)

/-- **An open dart leads to a part with a rim.**  The other darts of the rim take the place of the
open dart. -/
protected theorem HasHoles.union (h : HasHoles D X ((x :: t) :: L))
    (hC : ((SimpleGraph.fromRel D.Adj).induce C).Preconnected) (hl : D.IsRim C (y :: s))
    (hx : D.edge x = y) (hXC : Disjoint X C) : HasHoles D (X ∪ C) ((s ++ t) :: L) := by
  have hy : D.edge y = x := by rw [← hx, D.edge_edge]
  have hxX : x.1 ∈ X := h.fst_mem x (by simp)
  have hyC : y.1 ∈ C := ((hl.mem_iff y).1 List.mem_cons_self).1
  have hXC' : ∀ {c : D.Crossing}, c ∈ X → c ∉ C := fun hc => Set.disjoint_left.1 hXC hc
  have hnd := h.nodup
  rw [List.flatten_cons, List.cons_append, List.nodup_cons] at hnd
  have hsC : ∀ d ∈ s, d.1 ∈ C ∧ (D.edge d).1 ∉ C := fun d hd =>
    (hl.mem_iff d).1 (List.mem_cons_of_mem y hd)
  have hnd' := List.nodup_cons.1 hl.nodup
  have hcons : ∀ d ∈ t ++ L.flatten, d ∈ ((x :: t) :: L).flatten := fun d hd =>
    List.mem_cons_of_mem x hd
  have htX : ∀ d ∈ t ++ L.flatten, d.1 ∈ X := fun d hd => h.fst_mem d (hcons d hd)
  have hfl : ∀ d, d ∈ ((s ++ t) :: L).flatten ↔ d ∈ s ∨ d ∈ t ++ L.flatten := fun d => by simp
  have hflow : ∀ a ∈ X ∪ C, HasFlow D {d | d.1 ∈ X ∪ C ∧ d ∉ ((s ++ t) :: L).flatten} a x.1 := by
    rintro a (ha | ha)
    · refine (h.flow a ha x.1 hxX).mono fun d hd => ⟨Or.inl hd.1, fun h1 => ?_⟩
      rcases (hfl d).1 h1 with h2 | h2
      · exact hXC' hd.1 (hsC d h2).1
      · exact hd.2 (hcons d h2)
    · obtain ⟨z, h1, h2, h3⟩ := PD.exists_flow_of_preconnected hC ha hyC
      refine HasFlow.trans (b := y.1) ⟨z, h1, fun d hd => ⟨Or.inr (h2 d hd).1, fun h4 => ?_⟩, h3⟩ ?_
      · rcases (hfl d).1 h4 with h5 | h5
        · exact (hsC d h5).2 (h2 d hd).2
        · exact hXC' (htX d h5) (h2 d hd).1
      · have h4 := hasFlow_of_mem (D := D) (x := y)
          (E := {d | d.1 ∈ X ∪ C ∧ d ∉ ((s ++ t) :: L).flatten}) ⟨Or.inr hyC, fun h4 => ?_⟩
            ⟨by rw [hy]; exact Or.inl hxX, fun h4 => ?_⟩
        · rwa [hy] at h4
        · exact ((hfl y).1 h4).elim hnd'.1 fun h5 => hXC' (htX y h5) hyC
        · rw [hy] at h4
          exact ((hfl x).1 h4).elim (fun h5 => hXC' hxX (hsC x h5).1) hnd.1
  refine ⟨?_, fun d hd => ?_, fun d hd hd' => ?_, fun a ha b hb => (hflow a ha).trans
    (hflow b hb).symm, fun l hl' => ?_, fun l hl' => ?_⟩
  · rw [List.flatten_cons, List.append_assoc, List.nodup_append']
    exact ⟨hnd'.2, hnd.2, fun d hd hd' => hXC' (htX d hd') (hsC d hd).1⟩
  · exact ((hfl d).1 hd).elim (fun h1 => Or.inr (hsC d h1).1) fun h1 => Or.inl (htX d h1)
  · rw [hfl]
    rcases hd with hd | hd
    · have h1 := h.mem_flatten d hd fun h1 => hd' (Or.inl h1)
      rw [List.flatten_cons, List.cons_append, List.mem_cons] at h1
      refine Or.inr (h1.resolve_left fun h2 => hd' (Or.inr ?_))
      rwa [h2, hx]
    · have h1 := List.mem_cons.1 ((hl.mem_iff d).2 ⟨hd, fun h1 => hd' (Or.inr h1)⟩)
      refine Or.inl (h1.resolve_left fun h2 => hd' (Or.inl ?_))
      rwa [h2, hy]
  · rcases List.mem_cons.1 hl' with rfl | hl'
    · exact chain_append hx (h.chain _ List.mem_cons_self) hl.chain
    · exact h.chain l (List.mem_cons_of_mem _ hl')
  · rcases List.mem_cons.1 hl' with rfl | hl'
    · obtain ⟨T, h1, h2, h3⟩ := h.hole _ List.mem_cons_self
      have hyT : y ∈ T := hx ▸ h1 x ((h3 x hxX).2 List.mem_cons_self)
      refine ⟨{d | d ∈ T ∧ d ≠ x ∧ d ≠ y ∧ (d.1 ∈ C → (D.edge d).1 ∉ C)}, ?_, ?_, fun d hd => ?_⟩
      · rintro d ⟨h4, h5, h6, h7⟩
        refine ⟨h1 d h4, fun h8 => h6 ?_, fun h8 => h5 ?_, fun h8 h9 => ?_⟩
        · rw [← hx, ← h8, D.edge_edge]
        · rw [← hy, ← h8, D.edge_edge]
        · rw [D.edge_edge] at h9
          exact h7 h9 h8
      · rintro d ⟨h4, h5, h6, h7⟩ hd
        refine ⟨h2 d h4 fun h8 => hd (Or.inl h8), ?_, ?_, fun h8 => absurd (Or.inr h8) hd⟩
        · rintro rfl
          exact hd (Or.inl hxX)
        · rintro rfl
          exact hd (Or.inr hyC)
      · rw [List.mem_append]
        rcases hd with hd | hd
        · have h4 := h3 d hd
          rw [List.mem_cons] at h4
          refine ⟨fun h5 => Or.inr ((h4.1 h5.1).resolve_left h5.2.1), fun h5 => ?_⟩
          have h6 : d ∈ t := h5.resolve_left fun h6 => hXC' hd (hsC d h6).1
          exact ⟨h4.2 (Or.inr h6), fun h7 => hnd.1 (h7 ▸ List.mem_append_left _ h6),
            fun h7 => hXC' hd (h7 ▸ hyC), fun h7 => absurd h7 (hXC' hd)⟩
        · refine ⟨fun h5 => Or.inl ?_, fun h5 => ?_⟩
          · exact (List.mem_cons.1 ((hl.mem_iff d).2 ⟨hd, h5.2.2.2 hd⟩)).resolve_left h5.2.2.1
          have h6 : d ∈ s := h5.resolve_right fun h6 => hXC' (htX d (List.mem_append_left _ h6)) hd
          exact ⟨mem_of_preconnected hC hXC h1 h2 hyT hyC hd, fun h7 => hXC' (h7 ▸ hxX) hd,
            fun h7 => hnd'.1 (h7 ▸ h6), fun _ => (hsC d h6).2⟩
    · obtain ⟨T, h1, h2, h3⟩ := h.hole l (List.mem_cons_of_mem _ hl')
      refine ⟨T, h1, fun d hd hd' => h2 d hd fun h4 => hd' (Or.inl h4), fun d hd => ?_⟩
      rcases hd with hd | hd
      · exact h3 d hd
      · refine ⟨fun h4 => ?_, fun h4 => absurd hd (hXC' (htX d (List.mem_append_right _
          (List.mem_flatten_of_mem hl' h4))))⟩
        have h5 := (h3 x hxX).1 (hy ▸ h1 y (mem_of_preconnected hC hXC h1 h2 h4 hd hyC))
        exact absurd (List.mem_append_right _ (List.mem_flatten_of_mem hl' h5)) hnd.1

namespace Sketch

variable {s : Sketch} {V : ℕ → Set D.Crossing} {φ : ℕ → D.Dart} {q : ℕ} {u : List ℕ}
  {M : List (List ℕ)} {l : List D.Dart}

/-- The sketch with a new piece, to which the end `x` leads: it has `w` crossings and `m + 1`
ends. -/
def union (s : Sketch) (q : ℕ) (m w : ℕ) (u : List ℕ) (M : List (List ℕ)) : Sketch where
  pieces := s.pieces ++ [⟨m + 1, w, false⟩]
  arcs := (q, 16 * s.pieces.length) :: s.arcs
  holes := (List.range' (16 * s.pieces.length + 1) m ++ u) :: M

/-- **A part with a rim is added.** -/
protected theorem IsDrawn.union (h : s.IsDrawn D V φ) (hs : s.holes = (q :: u) :: M)
    (hC : ((SimpleGraph.fromRel D.Adj).induce C).Preconnected) (hl : D.IsRim C (y :: l))
    (hl' : l.length < 15) (hx : D.edge (φ q) = y) (hV : ∀ v < s.pieces.length, Disjoint (V v) C) :
    ∃ V' φ', (s.union q l.length C.ncard u M).IsDrawn D V' φ' ∧
      (∀ v < s.pieces.length, V' v = V v) ∧ V' s.pieces.length = C ∧
      (∀ q < 16 * s.pieces.length, φ' q = φ q) ∧
      (List.range' (16 * s.pieces.length) (l.length + 1)).map φ' = y :: l := by
  set k := s.pieces.length with hk
  have hlt : ∀ q ∈ s.codes, q / 16 < k := fun q hq => h.div_lt hq
  have hVC : ∀ v < k, ∀ c ∈ V v, c ∉ C := fun v hv c hc => Set.disjoint_left.1 (hV v hv) hc
  set V' : ℕ → Set D.Crossing := Function.update V k C with hV'
  set φ' : ℕ → D.Dart := fun q => if q / 16 = k then (y :: l).getD (q % 16) y else φ q
    with hφ'
  have hVk : V' k = C := Function.update_self _ _ _
  have hV : ∀ v < k, V' v = V v := fun v hv => Function.update_of_ne hv.ne _ _
  have hφ : ∀ q, q / 16 < k → φ' q = φ q := fun q hq => if_neg hq.ne
  have hφk : ∀ j (hj : j < (y :: l).length), φ' (16 * k + j) = (y :: l)[j] := fun j hj => by
    rw [List.length_cons] at hj
    rw [hφ']
    dsimp only
    rw [if_pos (by omega), show (16 * k + j) % 16 = j by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using hj), Option.getD_some]
  have hφ0 : φ' (16 * k) = y := hφk 0 (by simp)
  have hlen : (s.union q l.length C.ncard u M).pieces.length = k + 1 := by simp [Sketch.union, hk]
  have hget : ∀ v p, (s.union q l.length C.ncard u M).pieces[v]? = some p →
      v < k ∧ s.pieces[v]? = some p ∨ v = k ∧ p = ⟨l.length + 1, C.ncard, false⟩ := by
    intro v p hp
    change (s.pieces ++ [⟨l.length + 1, C.ncard, false⟩])[v]? = some p at hp
    rcases lt_or_ge v k with hv | hv
    · exact Or.inl ⟨hv, by rwa [List.getElem?_append_left hv] at hp⟩
    · rw [List.getElem?_append_right hv, List.getElem?_singleton] at hp
      split_ifs at hp with h0
      exact Or.inr ⟨by lia, (Option.some.inj hp).symm⟩
  have hcodes : (s.union q l.length C.ncard u M).codes.Perm
      (List.range' (16 * k) (l.length + 1) ++ s.codes) := by
    refine List.perm_iff_count.2 fun a => ?_
    simp only [codes, Sketch.union, hs, List.map_cons, List.flatten_cons, List.cons_append,
      List.count_cons, List.count_append, List.range'_succ, ← hk]
    omega
  have hqs : q ∈ s.codes := by simp [codes, hs]
  have hqV : (φ q).1 ∈ V (q / 16) := h.fst_mem q (by simp [hs])
  have hcode : ∀ q', s.IsCode q' → (s.union q l.length C.ncard u M).IsCode q' := by
    rintro q' ⟨p, hp, hq'⟩
    refine ⟨p, ?_, hq'⟩
    change (s.pieces ++ [⟨l.length + 1, C.ncard, false⟩])[q' / 16]? = some p
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hp).1]
  have hcodek : ∀ j < l.length + 1, (s.union q l.length C.ncard u M).IsCode (16 * k + j) := by
    intro j hj
    refine ⟨⟨l.length + 1, C.ncard, false⟩, ?_, by dsimp only; omega⟩
    change (s.pieces ++ [⟨l.length + 1, C.ncard, false⟩])[(16 * k + j) / 16]? = _
    rw [show (16 * k + j) / 16 = k by omega, List.getElem?_append_right le_rfl]
    simp
  have hold : ∀ e ∈ s.arcs, e.1 / 16 < k ∧ e.2 / 16 < k := fun e he =>
    ⟨hlt _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))),
      hlt _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he)))⟩
  refine ⟨V', φ', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hV, hVk, fun q hq => hφ q (by lia),
    List.ext_getElem (by simp) fun j _ hj => by
      rw [List.getElem_map, List.getElem_range', one_mul, hφk j hj]⟩
  · rw [hlen]
    intro v hv w hw c' hc hc'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | hw
    · rw [hV v hv] at hc
      rw [hV w hw] at hc'
      exact h.eq_of_mem v hv w hw c' hc hc'
    · rw [hV v hv] at hc
      rw [hw, hVk] at hc'
      exact absurd hc' (hVC v hv c' hc)
    · rw [hVk] at hc
      rw [hV w hw] at hc'
      exact absurd hc (hVC w hw c' hc')
    · exact hw.symm
  · intro v p hp
    rcases hget v p hp with ⟨hv, hp⟩ | ⟨rfl, rfl⟩
    · rw [hV v hv]
      exact h.ncard_eq v p hp
    · rw [hVk]
  · intro v p hp hp' j hj
    rcases hget v p hp with ⟨hv, hp⟩ | ⟨rfl, rfl⟩
    · rw [hφ _ (by lia), hφ _ (by lia)]
      exact h.turn v p hp hp' j hj
    · exact absurd hp' (by simp)
  · rw [hcodes.nodup_iff, List.nodup_append']
    refine ⟨List.nodup_range', h.nodup, fun q hq hq' => ?_⟩
    have h1 := hlt q hq'
    rw [List.mem_range'_1] at hq
    lia
  · intro q hq
    rcases List.mem_append.1 (hcodes.mem_iff.1 hq) with h1 | h1
    · rw [List.mem_range'_1] at h1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1.1
      exact hcodek j (by omega)
    · exact hcode q (h.isCode q h1)
  · intro q' hq'
    have h1 : (∃ j, ∃ hj : j < (y :: l).length, q' = 16 * k + j) ∨ q' ∈ s.holes.flatten := by
      simp only [Sketch.union, List.flatten_cons, List.append_assoc, List.mem_append, ← hk,
        List.mem_range'_1] at hq'
      rcases hq' with hq' | hq'
      · exact Or.inl ⟨q' - 16 * k, by simp; lia, by lia⟩
      · exact Or.inr (by rw [hs]; simpa using Or.inr hq')
    rcases h1 with ⟨j, hj, rfl⟩ | h1
    · have h2 : (16 * k + j) / 16 = k := by
        rw [List.length_cons] at hj
        omega
      rw [hφk j hj, h2, hVk]
      exact ((hl.mem_iff _).1 (List.getElem_mem hj)).1
    · have h2 := hlt q' (List.mem_append_right _ h1)
      rw [hφ q' h2, hV _ h2]
      exact h.fst_mem q' h1
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · rw [hφ q (hlt q hqs), hx, hφ0]
    · rw [hφ _ (hold e he).1, hφ _ (hold e he).2]
      exact h.edge_eq e he
  · intro U d hd hd'
    rw [hlen] at hd hd'
    have hsub : ∀ c' ∈ unionOf k V U, c' ∈ unionOf (k + 1) V' U := fun c' ⟨v, hv, hU, hc'⟩ =>
      ⟨v, hv.trans (Nat.lt_succ_self k), hU, by rwa [hV v hv]⟩
    obtain ⟨v, hv, hU, hdv⟩ := hd
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · rw [hV v hv] at hdv
      obtain ⟨q', hq', hqU, rfl, hqa⟩ := h.exists_code U d ⟨v, hv, hU, hdv⟩ fun h1 =>
        hd' (hsub _ h1)
      have hqk : q' / 16 < k := by
        obtain ⟨p, hp, -⟩ := hq'
        exact (List.getElem?_eq_some_iff.1 hp).1
      refine ⟨q', hcode q' hq', hqU, hφ q' hqk, fun e he h1 h2 => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · refine ⟨fun h3 => hd' ⟨k, Nat.lt_succ_self k, ?_, ?_⟩, fun h3 => ?_⟩
        · change U.testBit (16 * k / 16) = true at h2
          rwa [show 16 * k / 16 = k by omega] at h2
        · change q = q' at h3
          rw [← h3, hx, hVk]
          exact ((hl.mem_iff y).1 List.mem_cons_self).1
        · change 16 * k = q' at h3
          lia
      · exact hqa e he h1 h2
    · rw [hVk] at hdv
      have h0 : (D.edge d).1 ∉ C := fun h0 => hd' ⟨k, Nat.lt_succ_self k, hU, by rwa [hVk]⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ((hl.mem_iff d).2 ⟨hdv, h0⟩)
      have hj' : j < l.length + 1 := by simpa using hj
      refine ⟨16 * k + j, hcodek j hj', by rwa [show (16 * k + j) / 16 = k by omega],
        hφk j hj, fun e he h1 h2 => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · refine ⟨fun h3 => ?_, fun h3 => hd' ?_⟩
        · change q = _ at h3
          have := hlt q hqs
          lia
        · change 16 * k = _ at h3
          obtain rfl : j = 0 := by lia
          rw [List.getElem_cons_zero, ← hx, D.edge_edge]
          exact hsub _ ⟨q / 16, hlt q hqs, h1, hqV⟩
      · have := hold e he
        lia
  · have h1 : ∀ m : List ℕ, (∀ q ∈ m, q ∈ s.holes.flatten) → m.map φ' = m.map φ := fun m hm =>
      List.map_congr_left fun q hq => hφ q (hlt q (List.mem_append_right _ (hm q hq)))
    have h2 : M.map (List.map φ') = M.map (List.map φ) := List.map_congr_left fun m hm =>
      h1 m fun q hq => by
        rw [hs]
        exact List.mem_flatten_of_mem (List.mem_cons_of_mem _ hm) hq
    have h3 : (List.range' (16 * k + 1) l.length).map φ' = l := by
      refine List.ext_getElem (by simp) fun j hj hj' => ?_
      rw [List.getElem_map, List.getElem_range', show 16 * k + 1 + 1 * j = 16 * k + (j + 1) by ring,
        hφk (j + 1) (by simpa using hj'), List.getElem_cons_succ]
    have h4 : {c | ∃ v < (s.union q l.length C.ncard u M).pieces.length, c ∈ V' v} =
        {c | ∃ v < k, c ∈ V v} ∪ C := by
      ext c'
      rw [hlen]
      constructor
      · rintro ⟨v, hv, hc'⟩
        rcases (Nat.lt_succ_iff_lt_or_eq.1 hv) with hv | rfl
        · exact Or.inl ⟨v, hv, hV v hv ▸ hc'⟩
        · rw [hVk] at hc'
          exact Or.inr hc'
      · rintro (⟨v, hv, hc'⟩ | hc')
        · exact ⟨v, hv.trans (Nat.lt_succ_self k), by rwa [hV v hv]⟩
        · exact ⟨k, Nat.lt_succ_self k, by rwa [hVk]⟩
    rw [h4]
    change HasHoles D _ (((List.range' (16 * k + 1) l.length ++ u).map φ') :: M.map (List.map φ'))
    rw [List.map_append, h1 u fun q hq => by simp [hs, hq], h2, h3]
    have h5 := h.hasHoles
    rw [hs, List.map_cons, List.map_cons] at h5
    exact h5.union hC hl hx (Set.disjoint_left.2 fun c ⟨v, hv, hc⟩ => hVC v hv c hc)

/-- **The first sketch**: one part of a diagram, which has a rim. -/
theorem isDrawn_of_isRim (hC : ((SimpleGraph.fromRel D.Adj).induce C).Preconnected)
    (h : D.IsRim C l) (hl : l.length ≤ 16) (d : D.Dart) :
    (⟨[⟨l.length, C.ncard, false⟩], [], [List.range l.length]⟩ : Sketch).IsDrawn D (fun _ => C)
      fun q => l.getD q d := by
  have hmap : (List.range l.length).map (fun q => l.getD q d) = l :=
    List.ext_getElem (by simp) fun i hi hi' => by
      rw [List.getElem_map, List.getElem_range, ← List.getElem_eq_getD (h := hi')]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv w hw _ _ _
    change v < 1 at hv
    change w < 1 at hw
    lia
  · intro v p hp
    rw [List.mem_singleton.1 (List.mem_of_getElem? hp)]
  · intro v p hp hp'
    rw [List.mem_singleton.1 (List.mem_of_getElem? hp)] at hp'
    exact absurd hp' (by simp)
  · simpa [codes] using List.nodup_range
  · intro q hq
    have hq : q < l.length := by simpa [codes] using hq
    exact ⟨_, by rw [show q / 16 = 0 by lia]; rfl, by dsimp only; lia⟩
  · intro q hq
    have hq : q < l.length := by simpa using hq
    rw [← List.getElem_eq_getD (h := hq)]
    exact ((h.mem_iff _).1 (List.getElem_mem hq)).1
  · simp
  · rintro U d ⟨v, hv, hU, hd⟩ hd'
    change v < 1 at hv
    obtain rfl : v = 0 := by lia
    have h1 : (D.edge d).1 ∉ C := fun h1 => hd' ⟨0, one_pos, hU, h1⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 ((h.mem_iff d).2 ⟨hd, h1⟩)
    have h2 : q / 16 = 0 := by omega
    exact ⟨q, ⟨_, by rw [h2]; rfl, by dsimp only; lia⟩, by rwa [h2],
      (List.getElem_eq_getD (h := hq) d).symm, by simp⟩
  · have h1 : {c | ∃ v < 1, c ∈ C} = C := by simp
    change HasHoles D {c | ∃ v < 1, c ∈ C} [(List.range l.length).map fun q => l.getD q d]
    rw [h1, hmap]
    exact hasHoles_of_isRim hC h

end Sketch

end RefinedNotions
