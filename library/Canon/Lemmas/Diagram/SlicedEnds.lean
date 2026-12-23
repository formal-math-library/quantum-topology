/-
The ends of the pieces of a sliced link diagram and the arcs between its crossings.
-/
import Canon.Lemmas.Diagram.SlicedCycle

/-!
# Ends of pieces and arcs of a sliced link diagram

Let `w` be a word of rows of elementary pieces.  The triples that are ends of pieces of `w`
(`Diagram.Sliced.IsEnd`) are the entries of the list `Diagram.Sliced.allEnds w`, each listed
once, and every end lies on one piece of its row.  In a sliced link diagram a strand followed
backwards passes the same pieces in the opposite order, and the strand that leaves a crossing
enters a crossing again.

## Main definitions and results

* `Diagram.Sliced.IsEnd.exists_piece`: an end of a piece is the end number `loc` of a piece
  `e` of its row.
* `Diagram.Sliced.mem_allEnds_iff_isEnd`, `Diagram.Sliced.allEnds_nodup`: the list `allEnds w`
  lists the ends of the pieces, each of them once.
* `Diagram.Sliced.FirstCross w h D`: the strand followed from the end `h` enters a crossing for
  the first time at the end `D`.
* `Diagram.Sliced.firstCross_walk`: the strand that leaves a crossing of a sliced link diagram
  enters a crossing at the end where `Diagram.Sliced.walk` stops.
* `Diagram.Sliced.FirstCross.reverse`: the strand followed back from the crossing that it
  reaches passes the end at which it started.
-/

namespace Diagram

/-- An end of a row of pieces is an end of one of the pieces: the end number `a` on the side
`side` of the row `s` is the end number `loc` of a piece `e` that has the pieces `s₁` on its
left. -/
theorem exists_piece_of_lt_simpleEnds (s : List Elementary) (side : Bool) (a : ℕ)
    (ha : a < simpleEnds s side) :
    ∃ (s₁ : List Elementary) (e : Elementary) (s₂ : List Elementary) (loc : ℕ),
      s = s₁ ++ e :: s₂ ∧ loc < e.ends side ∧ a = simpleEnds s₁ side + loc := by
  induction s generalizing a with
  | nil => simp [simpleEnds] at ha
  | cons e s ih =>
    rw [simpleEnds_cons] at ha
    rcases Nat.lt_or_ge a (e.ends side) with h | h
    · exact ⟨[], e, s, a, rfl, h, by simp [simpleEnds]⟩
    · obtain ⟨s₁, e', s₂, loc, rfl, hloc, hloc'⟩ := ih (a - e.ends side) (by omega)
      exact ⟨e :: s₁, e', s₂, loc, rfl, hloc, by rw [simpleEnds_cons]; omega⟩

/-- The number of ends of a row that is cut at one of its pieces. -/
theorem simpleEnds_append_cons (s₁ s₂ : List Elementary) (e : Elementary) (side : Bool) :
    simpleEnds (s₁ ++ e :: s₂) side = simpleEnds s₁ side + e.ends side + simpleEnds s₂ side := by
  simp [simpleEnds, Nat.add_assoc]

/-- The strand of a piece that starts at one of its ends arrives at one of its ends. -/
theorem Elementary.through_snd_lt {e : Elementary} {side : Bool} {loc : ℕ}
    (h : loc < e.ends side) : (e.through (side, loc)).2 < e.ends (e.through (side, loc)).1 := by
  cases e <;> cases side <;> simp [Elementary.through, Elementary.ends] at h ⊢

namespace Sliced

variable {w : List (List Elementary)}

/-! ### The piece at an end -/

/-- A row of the word that is not empty is one of its rows. -/
theorem getElem?_of_layer_eq {j : ℕ} {s₁ s₂ : List Elementary} {e : Elementary}
    (h : layer w j = s₁ ++ e :: s₂) : w[j]? = some (s₁ ++ e :: s₂) := by
  rw [layer, List.getD_eq_getElem?_getD] at h
  cases hj : w[j]? with
  | none => simp [hj] at h
  | some s => simpa [hj] using h

/-- An end of a piece of a word is an end of one piece of its row: the piece `e`, which has the
pieces `s₁` on its left, and it is the end number `loc` of `e` on its side. -/
theorem IsEnd.exists_piece {z : ℕ × Bool × ℕ} (hz : IsEnd w z) :
    ∃ (s₁ : List Elementary) (e : Elementary) (s₂ : List Elementary) (loc : ℕ),
      w[z.1]? = some (s₁ ++ e :: s₂) ∧ loc < e.ends z.2.1 ∧
        z.2.2 = simpleEnds s₁ z.2.1 + loc := by
  obtain ⟨s₁, e, s₂, loc, hs, hloc, ha⟩ := exists_piece_of_lt_simpleEnds _ _ _ hz
  exact ⟨s₁, e, s₂, loc, getElem?_of_layer_eq hs, hloc, ha⟩

/-- The ends of the pieces of a row are ends of pieces of the word. -/
theorem isEnd_of_piece {j : ℕ} {s₁ s₂ : List Elementary} {e : Elementary}
    (hrow : w[j]? = some (s₁ ++ e :: s₂)) (side : Bool) {loc : ℕ} (hloc : loc < e.ends side) :
    IsEnd w (j, side, simpleEnds s₁ side + loc) := by
  show simpleEnds s₁ side + loc < simpleEnds (layer w j) side
  rw [layer_eq_of_getElem? hrow, simpleEnds_append_cons]
  omega

/-- The list `allEnds w` lists the ends of the pieces of the word `w`. -/
theorem mem_allEnds_iff_isEnd {z : ℕ × Bool × ℕ} : z ∈ allEnds w ↔ IsEnd w z := by
  constructor
  · intro hz
    obtain ⟨j, hj, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨k, hk, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨side, loc, hloc, rfl⟩ := mem_pieceEnds.mp hz
    exact isEnd_of_piece
      (getElem?_of_layer_eq (eq_take_append_getD_cons_drop (List.mem_range.mp hk))) side hloc
  · intro hz
    have hlen := lt_length_of_lt_simpleEnds hz
    obtain ⟨s₁, e, s₂, loc, hrow, hloc, ha⟩ := hz.exists_piece
    obtain ⟨j, side, a⟩ := z
    have hl : layer w j = s₁ ++ e :: s₂ := layer_eq_of_getElem? hrow
    refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hlen, List.mem_flatMap.mpr
      ⟨s₁.length, List.mem_range.mpr (by simp [hl]), ?_⟩⟩
    have h1 : (layer w j).getD s₁.length Elementary.id = e := by simp [hl]
    have h2 : (layer w j).take s₁.length = s₁ := by simp [hl]
    rw [h1, h2]
    exact mem_pieceEnds.mpr ⟨side, loc, hloc, by simpa using ha⟩

/-- The ends of one piece are different from each other. -/
theorem pieceEnds_nodup (j : ℕ) (e : Elementary) (t b : ℕ) : (pieceEnds j e t b).Nodup := by
  cases e <;> simp [pieceEnds, Elementary.ends, List.range_succ]

/-- No end is listed twice in `allEnds w`. -/
theorem allEnds_nodup (w : List (List Elementary)) : (allEnds w).Nodup := by
  rw [allEnds, List.nodup_flatMap]
  refine ⟨fun j _ => ?_, List.nodup_range.pairwise_of_forall_ne fun j _ j' _ hne => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun k _ => pieceEnds_nodup _ _ _ _,
      List.nodup_range.pairwise_of_forall_ne fun k hk k' hk' hne => ?_⟩
    rw [Function.onFun, List.disjoint_left]
    intro g hg hg'
    have h1 := List.mem_range.mp hk
    have h2 := List.mem_range.mp hk'
    obtain ⟨-, a, ha⟩ := pieceAt_of_mem_pieceEnds (eq_take_append_getD_cons_drop h1) hg
    obtain ⟨-, a', ha'⟩ := pieceAt_of_mem_pieceEnds (eq_take_append_getD_cons_drop h2) hg'
    rw [ha] at ha'
    simp only [Option.some.injEq, Prod.mk.injEq, List.length_take] at ha'
    omega
  · rw [Function.onFun, List.disjoint_left]
    intro g hg hg'
    obtain ⟨k, hk, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨k', hk', hg'⟩ := List.mem_flatMap.mp hg'
    have h := (pieceAt_of_mem_pieceEnds
      (eq_take_append_getD_cons_drop (List.mem_range.mp hk)) hg).1
    have h' := (pieceAt_of_mem_pieceEnds
      (eq_take_append_getD_cons_drop (List.mem_range.mp hk')) hg').1
    exact hne (h.symm.trans h')

/-- The list `dartEnds w` lists the ends of the crossings of the word `w`. -/
theorem mem_dartEnds_iff {z : ℕ × Bool × ℕ} :
    z ∈ dartEnds w ↔ IsEnd w z ∧ isCrossEnd w z = true := by
  rw [dartEnds, List.mem_filter, mem_allEnds_iff_isEnd]

/-- No end of a crossing is listed twice in `dartEnds w`. -/
theorem dartEnds_nodup (w : List (List Elementary)) : (dartEnds w).Nodup :=
  (allEnds_nodup w).filter _

/-- The ends of a piece are ends of a crossing exactly when the piece is a crossing. -/
theorem isCrossEnd_of_piece {j : ℕ} {s₁ s₂ : List Elementary} {e : Elementary}
    (hrow : w[j]? = some (s₁ ++ e :: s₂)) (side : Bool) {loc : ℕ} (hloc : loc < e.ends side) :
    isCrossEnd w (j, side, simpleEnds s₁ side + loc) = e.isCross := by
  rw [isCrossEnd, pieceAt_eq w j s₁ s₂ e hrow side loc hloc]

/-- The two ends of a strand of a piece are ends of a crossing, or neither is. -/
theorem IsEnd.isCrossEnd_exit {z : ℕ × Bool × ℕ} (hz : IsEnd w z) :
    Sliced.isCrossEnd w (Sliced.exit w z) = Sliced.isCrossEnd w z := by
  obtain ⟨s₁, e, s₂, loc, hrow, hloc, ha⟩ := hz.exists_piece
  obtain ⟨j, side, a⟩ := z
  obtain rfl : a = simpleEnds s₁ side + loc := ha
  rw [exit_eq w j s₁ s₂ e hrow side loc hloc, isCrossEnd, isCrossEnd,
    pieceAt_eq w j s₁ s₂ e hrow _ _ (Elementary.through_snd_lt hloc),
    pieceAt_eq w j s₁ s₂ e hrow side loc hloc]

/-! ### Strands followed backwards -/

/-- In a sliced link diagram the strand followed back into a piece meets a crossing exactly when
the piece is a crossing. -/
theorem IsEnd.isCrossEnd_cross_next (hw : IsSliced w 0 0) {z : ℕ × Bool × ℕ} (hz : IsEnd w z) :
    Sliced.isCrossEnd w (Sliced.cross (Sliced.next w z)) = Sliced.isCrossEnd w z := by
  show Sliced.isCrossEnd w (Sliced.cross (Sliced.cross (Sliced.exit w z))) = Sliced.isCrossEnd w z
  rw [hz.exit.cross_cross hw, hz.isCrossEnd_exit]

/-- In a sliced link diagram a strand followed through `k` pieces and then back through `i ≤ k`
pieces is where it was, `i` pieces before, in the opposite direction. -/
theorem IsEnd.iterate_next_cross_iterate_next (hw : IsSliced w 0 0) {z : ℕ × Bool × ℕ}
    (hz : IsEnd w z) (k i : ℕ) (hi : i ≤ k) :
    (Sliced.next w)^[i] (Sliced.cross ((Sliced.next w)^[k] z)) =
      Sliced.cross ((Sliced.next w)^[k - i] z) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
    have hm' := hz.iterate_next hw m
    rw [hm, show k - (i + 1) = m by omega, Function.iterate_succ_apply']
    show Sliced.cross (Sliced.exit w (Sliced.cross (Sliced.cross (Sliced.exit w _)))) = _
    rw [hm'.exit.cross_cross hw, hm'.exit_exit]

/-- In a sliced link diagram every strand closes up: followed from an end of a piece it comes
back to that end after at most as many pieces as the word has ends. -/
theorem IsEnd.exists_period (hw : IsSliced w 0 0) {z : ℕ × Bool × ℕ} (hz : IsEnd w z) :
    ∃ p, 0 < p ∧ p ≤ (allEnds w).length ∧ (Sliced.next w)^[p] z = z := by
  have hmaps : ∀ i ∈ Finset.range ((allEnds w).length + 1),
      (Sliced.next w)^[i] z ∈ (allEnds w).toFinset := fun i _ =>
    List.mem_toFinset.mpr (mem_allEnds_iff_isEnd.mpr (hz.iterate_next hw i))
  have hcard : (allEnds w).toFinset.card < (Finset.range ((allEnds w).length + 1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le (List.toFinset_card_le _)
  obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at hi hj
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ⟨j - i, by omega, by omega, hz.eq_iterate_next_sub hw h.le heq⟩
  · exact ⟨i - j, by omega, by omega, hz.eq_iterate_next_sub hw h.le heq.symm⟩

/-! ### The first crossing along a strand -/

/-- The strand followed from the end `h`, at which it enters a piece, enters a crossing for the
first time at the end `D`: after some number of pieces that are not crossings. -/
def FirstCross (w : List (List Elementary)) (h D : ℕ × Bool × ℕ) : Prop :=
  ∃ k, (∀ i < k, isCrossEnd w ((next w)^[i] h) = false) ∧
    isCrossEnd w ((next w)^[k] h) = true ∧ (next w)^[k] h = D

/-- A strand that enters a crossing has reached its first crossing. -/
theorem firstCross_self {h : ℕ × Bool × ℕ} (hc : isCrossEnd w h = true) : FirstCross w h h :=
  ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i), hc, rfl⟩

/-- The end at which a strand enters its first crossing is an end of a crossing. -/
theorem FirstCross.isCrossEnd_eq {h D : ℕ × Bool × ℕ} (hD : FirstCross w h D) :
    isCrossEnd w D = true := by
  obtain ⟨k, -, hk, rfl⟩ := hD
  exact hk

/-- In a sliced link diagram the end at which a strand followed from an end of a piece enters
its first crossing is an end of a piece. -/
theorem FirstCross.isEnd (hw : IsSliced w 0 0) {h D : ℕ × Bool × ℕ} (hD : FirstCross w h D)
    (hh : IsEnd w h) : IsEnd w D := by
  obtain ⟨k, -, -, rfl⟩ := hD
  exact hh.iterate_next hw k

/-- A strand enters its first crossing at one end only. -/
theorem FirstCross.unique {h D D' : ℕ × Bool × ℕ} (hD : FirstCross w h D)
    (hD' : FirstCross w h D') : D = D' := by
  obtain ⟨k, hlt, hk, rfl⟩ := hD
  obtain ⟨k', hlt', hk', rfl⟩ := hD'
  rcases Nat.lt_trichotomy k k' with hkk | rfl | hkk
  · rw [hlt' k hkk] at hk
    exact absurd hk (by simp)
  · rfl
  · rw [hlt k' hkk] at hk'
    exact absurd hk' (by simp)

/-- A strand that passes `k` pieces that are not crossings has the same first crossing before
and after them. -/
theorem firstCross_iterate_iff {h D : ℕ × Bool × ℕ} (k : ℕ)
    (hk : ∀ i < k, isCrossEnd w ((next w)^[i] h) = false) :
    FirstCross w ((next w)^[k] h) D ↔ FirstCross w h D := by
  constructor
  · rintro ⟨m, hlt, hm, rfl⟩
    refine ⟨m + k, fun i hi => ?_, ?_, ?_⟩
    · rcases Nat.lt_or_ge i k with h1 | h1
      · exact hk i h1
      · have := hlt (i - k) (by omega)
        rwa [← Function.iterate_add_apply, Nat.sub_add_cancel h1] at this
    · rwa [Function.iterate_add_apply]
    · rw [Function.iterate_add_apply]
  · rintro ⟨m, hlt, hm, rfl⟩
    have hkm : k ≤ m := by
      by_contra hlt'
      rw [hk m (by omega)] at hm
      exact absurd hm (by simp)
    refine ⟨m - k, fun i hi => ?_, ?_, ?_⟩
    · rw [← Function.iterate_add_apply]
      exact hlt (i + k) (by omega)
    · rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hkm]
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkm]

/-- A strand that enters a piece that is not a crossing has the same first crossing as from the
next piece on. -/
theorem firstCross_next_iff {h D : ℕ × Bool × ℕ} (hc : isCrossEnd w h = false) :
    FirstCross w (next w h) D ↔ FirstCross w h D :=
  firstCross_iterate_iff (h := h) 1 fun i hi => by
    obtain rfl : i = 0 := by omega
    exact hc

/-- If the strand followed from `g` enters its first crossing after `k` pieces, and `walk` may
pass more than `k` pieces, then `walk` stops at that crossing. -/
theorem walk_eq_iterate_of_first (w : List (List Elementary)) :
    ∀ (l : List (ℕ × Bool × ℕ)) (g : ℕ × Bool × ℕ) (k : ℕ), k < l.length →
      (∀ i < k, isCrossEnd w ((next w)^[i] g) = false) →
      isCrossEnd w ((next w)^[k] g) = true → walk w l g = (next w)^[k] g
  | [], _, _, hk, _, _ => absurd hk (by simp)
  | _ :: l, g, 0, _, _, h => by
    have h' : isCrossEnd w g = true := h
    simp [walk, h']
  | _ :: l, g, k + 1, hk, hlt, h => by
    have h0 : isCrossEnd w g = false := hlt 0 (Nat.succ_pos k)
    rw [walk, h0, if_neg (by simp), Function.iterate_succ_apply]
    refine walk_eq_iterate_of_first w l (next w g) k (by simpa using hk) (fun i hi => ?_) ?_
    · have := hlt (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    · rwa [Function.iterate_succ_apply] at h

/-- **The arc that leaves a crossing.**  In a sliced link diagram the strand that leaves a
crossing at its end `d`, followed from the neighbouring piece on, enters a crossing, and the
end at which it first does so is the end at which `walk` stops. -/
theorem firstCross_walk (hw : IsSliced w 0 0) {d : ℕ × Bool × ℕ} (hd : IsEnd w d)
    (hc : isCrossEnd w d = true) :
    FirstCross w (cross d) (walk w (allEnds w) (cross d)) := by
  have hg := hd.cross hw
  obtain ⟨p, hp0, hpN, hp⟩ := hg.exists_period hw
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have key : (next w)^[q] (cross d) = exit w d := by
    apply (hg.iterate_next hw q).next_inj hw hd.exit
    rw [← Function.iterate_succ_apply' (next w), hp]
    show cross d = cross (exit w (exit w d))
    rw [hd.exit_exit]
  have hex : ∃ k, isCrossEnd w ((next w)^[k] (cross d)) = true :=
    ⟨q, by rw [key, hd.isCrossEnd_exit]; exact hc⟩
  classical
  have hk := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, isCrossEnd w ((next w)^[i] (cross d)) = false := fun i hi => by
    simpa using Nat.find_min hex hi
  have hle : Nat.find hex ≤ q := Nat.find_min' hex (by rw [key, hd.isCrossEnd_exit]; exact hc)
  exact ⟨Nat.find hex, hmin, hk,
    (walk_eq_iterate_of_first w _ _ _ (by omega) hmin hk).symm⟩

/-- **An arc followed backwards.**  In a sliced link diagram, if the strand followed back from
an end `h` of a piece enters its first crossing at the end `D`, then the strand that leaves
that crossing at `D` comes to `h` through pieces that are not crossings; so it has the same
first crossing as the strand followed from `h`. -/
theorem FirstCross.reverse (hw : IsSliced w 0 0) {h D : ℕ × Bool × ℕ} (hh : IsEnd w h)
    (hD : FirstCross w (cross h) D) (D' : ℕ × Bool × ℕ) :
    FirstCross w (cross D) D' ↔ FirstCross w h D' := by
  obtain ⟨k, hlt, -, hDeq⟩ := hD
  have hg := hh.cross hw
  have hiter := hg.iterate_next_cross_iterate_next hw k
  rw [hDeq] at hiter
  have hk : (next w)^[k] (cross D) = h := by
    rw [hiter k le_rfl, Nat.sub_self, Function.iterate_zero, id, hh.cross_cross hw]
  have key := firstCross_iterate_iff (w := w) (h := cross D) (D := D') k fun i hi => by
    rw [hiter i hi.le]
    obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
    rw [hm, Function.iterate_succ_apply', (hg.iterate_next hw m).isCrossEnd_cross_next hw]
    exact hlt m (by omega)
  rw [hk] at key
  exact key.symm

end Sliced

end Diagram
