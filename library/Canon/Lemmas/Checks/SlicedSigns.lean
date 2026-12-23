/-
The crossings of a sliced diagram and the signs of its code.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Reach
import Canon.Lemmas.Diagram.SlicedDarts
import Canon.Lemmas.Diagram.SlicedPlanar

/-!
# The signs of the crossings of a sliced diagram

An orientation of a sliced link diagram is one of the link diagram that it draws, and a crossing
`Diagram.Elementary.crossPos` with both strands directed upwards is positive there.

## Main results

* `Checks.SlicedSigns.exists_orientation`: the orientation of the code, and the sign of each
  crossing of the word.
-/

open Diagram Diagram.Sliced Function

namespace Checks.SlicedSigns

variable {w : List (List Elementary)} {o : List (List Bool)}

/-- The directions along the two sides of a row, at its first piece. -/
theorem exists_of_orientedRow_cons {e : Elementary} {s : List Elementary} {t b : List Bool}
    (h : orientedRow (e :: s) t b = true) :
    ∃ t₁ t₂ b₁ b₂, t = t₁ ++ t₂ ∧ b = b₁ ++ b₂ ∧ t₁.length = e.ends true ∧
      b₁.length = e.ends false ∧ orientedRow [e] t₁ b₁ = true ∧ orientedRow s t₂ b₂ = true := by
  cases e
  · rcases t with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, b⟩ <;> simp [orientedRow] at h
    exact ⟨[x], t, [y], b, rfl, rfl, rfl, rfl, by simp [orientedRow, h.1], h.2⟩
  · rcases t with _ | ⟨x, _ | ⟨x', t⟩⟩ <;> rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩ <;>
      simp [orientedRow] at h
    exact ⟨[x, x'], t, [y, y'], b, rfl, rfl, rfl, rfl, by simp [orientedRow, h.1], h.2⟩
  · rcases t with _ | ⟨x, _ | ⟨x', t⟩⟩ <;> rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩ <;>
      simp [orientedRow] at h
    exact ⟨[x, x'], t, [y, y'], b, rfl, rfl, rfl, rfl, by simp [orientedRow, h.1], h.2⟩
  · rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩ <;> simp [orientedRow] at h
    exact ⟨[], t, [y, y'], b, rfl, rfl, rfl, rfl, by simp [orientedRow, h.1], h.2⟩
  · rcases t with _ | ⟨x, _ | ⟨x', t⟩⟩ <;> simp [orientedRow] at h
    exact ⟨[x, x'], t, [], b, rfl, rfl, rfl, rfl, by simp [orientedRow, h.1], h.2⟩

/-- The directions along the two sides of a row, at one piece of it. -/
theorem exists_of_orientedRow {e : Elementary} {s₂ : List Elementary} : ∀ (s₁ : List Elementary)
    {t b : List Bool}, orientedRow (s₁ ++ e :: s₂) t b = true →
      ∃ t' b', orientedRow [e] t' b' = true ∧
        (∀ i < e.ends true, t.getD (simpleEnds s₁ true + i) false = t'.getD i false) ∧
        ∀ i < e.ends false, b.getD (simpleEnds s₁ false + i) false = b'.getD i false
  | [], t, b, h => by
    obtain ⟨t₁, t₂, b₁, b₂, rfl, rfl, ht, hb, h, -⟩ := exists_of_orientedRow_cons h
    refine ⟨t₁, b₁, h, fun i hi => ?_, fun i hi => ?_⟩
    · rw [show simpleEnds [] true + i = i from Nat.zero_add i, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (ht ▸ hi), List.getD_eq_getElem?_getD]
    · rw [show simpleEnds [] false + i = i from Nat.zero_add i, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (hb ▸ hi), List.getD_eq_getElem?_getD]
  | e' :: s₁, t, b, h => by
    obtain ⟨t₁, t₂, b₁, b₂, rfl, rfl, ht, hb, -, h⟩ := exists_of_orientedRow_cons h
    obtain ⟨t', b', h, ht', hb'⟩ := exists_of_orientedRow s₁ h
    refine ⟨t', b', h, fun i hi => ?_, fun i hi => ?_⟩
    · rw [← ht' i hi, simpleEnds_cons, ← ht, Nat.add_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getD_eq_getElem?_getD]
    · rw [← hb' i hi, simpleEnds_cons, ← hb, Nat.add_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getD_eq_getElem?_getD]

/-- The directions of an oriented word fit each of its rows. -/
theorem orientedRow_of_isOrientation : ∀ {w : List (List Elementary)} {o : List (List Bool)},
    IsOrientation w o → ∀ {j : ℕ} {s : List Elementary}, w[j]? = some s →
      orientedRow s (o.getD j []) (o.getD (j + 1) []) = true
  | s :: w, t :: b :: o, h, 0, s', hs => by
    obtain rfl : s = s' := by simpa using hs
    exact h.1
  | s :: w, t :: b :: o, h, j + 1, s', hs =>
    orientedRow_of_isOrientation (w := w) (o := b :: o) h.2 (by simpa using hs)

/-- A strand of one piece that enters at one end leaves at the other one. -/
theorem dir_through {e : Elementary} {t b : List Bool} (h : orientedRow [e] t b = true)
    {side : Bool} {i : ℕ} (hi : i < e.ends side) :
    (bif (e.through (side, i)).1 then !t.getD (e.through (side, i)).2 false
      else b.getD (e.through (side, i)).2 false) =
      !(bif side then !t.getD i false else b.getD i false) := by
  cases e
  · rcases t with _ | ⟨x, _ | ⟨x', t⟩⟩ <;> rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩ <;>
      simp [orientedRow] at h
    obtain rfl : i = 0 := by cases side <;> simpa [Elementary.ends] using hi
    subst h
    cases side <;> simp [Elementary.through]
  · rcases t with _ | ⟨x, _ | ⟨x', _ | ⟨x'', t⟩⟩⟩ <;>
      rcases b with _ | ⟨y, _ | ⟨y', _ | ⟨y'', b⟩⟩⟩ <;> simp [orientedRow] at h
    obtain rfl | rfl : i = 0 ∨ i = 1 := by cases side <;> simp [Elementary.ends] at hi <;> omega
    all_goals
      obtain ⟨rfl, rfl⟩ := h
      cases side <;> simp [Elementary.through]
  · rcases t with _ | ⟨x, _ | ⟨x', _ | ⟨x'', t⟩⟩⟩ <;>
      rcases b with _ | ⟨y, _ | ⟨y', _ | ⟨y'', b⟩⟩⟩ <;> simp [orientedRow] at h
    obtain rfl | rfl : i = 0 ∨ i = 1 := by cases side <;> simp [Elementary.ends] at hi <;> omega
    all_goals
      obtain ⟨rfl, rfl⟩ := h
      cases side <;> simp [Elementary.through]
  · rcases t with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, _ | ⟨y', _ | ⟨y'', b⟩⟩⟩ <;>
      simp [orientedRow] at h
    cases side
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by simp [Elementary.ends] at hi; omega
      all_goals revert h; cases y <;> cases y' <;> simp [Elementary.through]
    · simp [Elementary.ends] at hi
  · rcases b with _ | ⟨x, b⟩ <;> rcases t with _ | ⟨y, _ | ⟨y', _ | ⟨y'', t⟩⟩⟩ <;>
      simp [orientedRow] at h
    cases side
    · simp [Elementary.ends] at hi
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by simp [Elementary.ends] at hi; omega
      all_goals revert h; cases y <;> cases y' <;> simp [Elementary.through]

/-- A strand that enters at one end leaves at the other one. -/
theorem along_exit (ho : IsOrientation w o) {g : ℕ × Bool × ℕ} (hg : IsEnd w g) :
    along o (exit w g) = !along o g := by
  obtain ⟨s₁, e, s₂, loc, hrow, hloc, ha⟩ := hg.exists_piece
  obtain ⟨j, side, a⟩ := g
  dsimp only at hrow hloc ha
  subst ha
  obtain ⟨t, b, h, ht, hb⟩ := exists_of_orientedRow s₁ (orientedRow_of_isOrientation ho hrow)
  have key : ∀ x : Bool × ℕ, x.2 < e.ends x.1 → along o (j, x.1, simpleEnds s₁ x.1 + x.2) =
      bif x.1 then !t.getD x.2 false else b.getD x.2 false := fun ⟨side, i⟩ hi => by
    cases side
    · exact hb i hi
    · exact congrArg not (ht i hi)
  rw [exit_eq w j s₁ s₂ e hrow side loc hloc, key _ (Elementary.through_snd_lt hloc),
    dir_through h hloc, key (side, loc) hloc]

/-- Following a strand keeps its direction. -/
theorem along_iterate (hw : IsSliced w 0 0) (ho : IsOrientation w o) {g : ℕ × Bool × ℕ}
    (hg : IsEnd w g) (n : ℕ) : along o ((next w)^[n] g) = along o g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := hg.iterate_next hw n
    rw [iterate_succ_apply', next, BorderedKnot.StateSum.along_cross (h.exit.isOuter hw),
      along_exit ho h, ih, Bool.not_not]

/-- The arcs of an oriented sliced diagram pair the ends of its crossings, and the two ends of an
arc have opposite directions. -/
theorem edgeFun_pairing (hw : IsSliced w 0 0) (ho : IsOrientation w o) :
    (∀ d, along o (dartEnd w (edgeFun w d)) = !along o (dartEnd w d)) ∧
      (∀ d, edgeFun w (edgeFun w d) = d) ∧ ∀ d, edgeFun w d ≠ d := by
  have hfirst : ∀ d, FirstCross w (cross (dartEnd w d)) (dartEnd w (edgeFun w d)) := fun d => by
    obtain ⟨hD, hDc⟩ := mem_dartEnds_iff.mp (dartEnd_mem d)
    rw [dartEnd_edgeFun hw]
    exact firstCross_walk hw hD hDc
  have hdir : ∀ d, along o (dartEnd w (edgeFun w d)) = !along o (dartEnd w d) := fun d => by
    obtain ⟨hD, hDc⟩ := mem_dartEnds_iff.mp (dartEnd_mem d)
    obtain ⟨k, -, -, hk⟩ := hfirst d
    rw [← hk, along_iterate hw ho (hD.cross hw), BorderedKnot.StateSum.along_cross (hD.isOuter hw)]
  refine ⟨hdir, fun d => dartEnd_injective ?_, fun d h => ?_⟩
  · obtain ⟨hD, hDc⟩ := mem_dartEnds_iff.mp (dartEnd_mem d)
    exact ((hfirst d).reverse hw hD (dartEnd w (edgeFun w (edgeFun w d)))).1
      (hfirst (edgeFun w d)) |>.unique (firstCross_self hDc)
  · have h₁ := hdir d
    rw [h] at h₁
    simp at h₁

/-- The signs of the crossings, listed by the ends of the crossings. -/
theorem signsAux_eq_ofFn : ∀ (k : ℕ) (gs : List (ℕ × Bool × ℕ)), gs.length = 4 * k →
    signsAux w o gs = List.ofFn fun c : Fin k =>
      if (along o (gs.getD (4 * c.val) (0, false, 0)) ==
        along o (gs.getD (4 * c.val + 1) (0, false, 0))) !=
          isNegEnd w (gs.getD (4 * c.val) (0, false, 0)) then 1 else -1
  | 0, gs, h => by
    obtain rfl : gs = [] := List.length_eq_zero_iff.1 h
    rfl
  | k + 1, gs, h => by
    obtain _ | ⟨g₀, _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, gs⟩⟩⟩⟩ := gs <;> simp at h <;> try omega
    rw [signsAux, List.ofFn_succ, signsAux_eq_ofFn k gs (by omega)]
    rfl

/-- The strand through a dart of a crossing arrives there when it leaves through the opposite
one. -/
theorem along_dartEnd_opp (ho : IsOrientation w o) (c : Fin ((dartEnds w).length / 4))
    (i : ZMod 4) : along o (dartEnd w (c, i + 2)) = !along o (dartEnd w (c, i)) := by
  obtain ⟨j, s₁, e, s₂, hrow, he, h₀, h₁, h₂, h₃⟩ := exists_piece_dartEnd c
  have hexit : exit w (dartEnd w (c, i)) = dartEnd w (c, i + 2) := by
    have hk : ∀ side a, a < 2 → exit w (j, side, simpleEnds s₁ side + a) =
        (j, !side, simpleEnds s₁ (!side) + (1 - a)) := fun side a ha => by
      rw [exit_eq w j s₁ s₂ e hrow side a (by
        cases e <;> cases side <;> simp_all [Elementary.isCross, Elementary.ends])]
      cases e <;> simp_all [Elementary.isCross, Elementary.through]
    have h00 := hk false 0 (by omega)
    have h01 := hk false 1 (by omega)
    have h10 := hk true 0 (by omega)
    have h11 := hk true 1 (by omega)
    have e2 : ((0 : ZMod 4) + 2 = 2) ∧ ((1 : ZMod 4) + 2 = 3) ∧ ((2 : ZMod 4) + 2 = 0) ∧
        ((3 : ZMod 4) + 2 = 1) := by decide
    have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases key i with rfl | rfl | rfl | rfl <;> simp_all
  rw [← hexit, along_exit ho (mem_dartEnds_iff.mp (dartEnd_mem (c, i))).1]

/-- **The signs of the crossings of a sliced diagram.**  An orientation of a sliced link diagram is
one of the link diagram that it draws, with the signs listed in `Diagram.Sliced.signs`.  There the
crossing of a piece `crossPos` is positive exactly when its two strands are both directed upwards or
both downwards, and the one of a piece `crossNeg` exactly when they are not. -/
theorem exists_orientation (hw : IsSliced w 0 0) (ho : IsOrientation w o) :
    ∃ O : (toPD w).Orientation, List.ofFn ((toPD w).sign O) = signs w o ∧
      ∀ {j : ℕ} {s₁ s₂ : List Elementary} {e : Elementary}, w[j]? = some (s₁ ++ e :: s₂) →
        e.isCross = true → ∃ c, (toPD w).sign O c = 1 ↔
          ((o.getD (j + 1) []).getD (simpleEnds s₁ false) false =
            (o.getD (j + 1) []).getD (simpleEnds s₁ false + 1) false ↔ e = .crossPos) := by
  obtain ⟨hdir, hpair⟩ := edgeFun_pairing hw ho
  generalize hD : toPD w = D
  rw [toPD_eq] at hD
  simp only [dif_pos (And.intro hw hpair)] at hD
  subst hD
  have hsign : ∀ c : Fin ((dartEnds w).length / 4),
      (if ((!along o (dartEnd w (c, 0))) == !along o (dartEnd w (c, 1))) !=
        PD.overOfOdd (fun c => isNegEnd w ((dartEnds w).getD (4 * c.val) (0, false, 0))) (c, 1)
        then (1 : ℤ) else -1) =
      if (along o ((dartEnds w).getD (4 * c.val) (0, false, 0)) ==
        along o ((dartEnds w).getD (4 * c.val + 1) (0, false, 0))) !=
          isNegEnd w ((dartEnds w).getD (4 * c.val) (0, false, 0)) then 1 else -1 := fun c => by
    have hodd : ∀ b : Bool, (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == b) = b := by decide
    rw [PD.overOfOdd, hodd]
    have hnot : ∀ a b : Bool, ((!a) == !b) = (a == b) := by decide
    rw [hnot]
    rfl
  refine ⟨⟨fun d => !along o (dartEnd w d), fun d => congrArg not (hdir d),
    fun d => congrArg not (along_dartEnd_opp ho d.1 d.2), fun _ => true⟩, ?_, ?_⟩
  · rw [signs, signsAux_eq_ofFn ((dartEnds w).length / 4) (dartEnds w) (by
      have := length_dartEnds w
      omega)]
    exact congrArg List.ofFn (funext hsign)
  · intro j s₁ s₂ e hrow he
    obtain ⟨c, h₀, h₁, -⟩ := exists_crossing_dartEnd hrow he
    have hneg : isNegEnd w (j, false, simpleEnds s₁ false) = decide (e = .crossNeg) := by
      have h := pieceAt_eq w j s₁ s₂ e hrow false 0 (by
        cases e <;> simp_all [Elementary.isCross, Elementary.ends])
      rw [Nat.add_zero] at h
      rw [isNegEnd, h]
      cases e <;> simp_all [Elementary.isCross]
    refine ⟨c, (Eq.congr_left (hsign c)).trans ?_⟩
    rw [show (dartEnds w).getD (4 * c.val) (0, false, 0) = _ from h₀,
      show (dartEnds w).getD (4 * c.val + 1) (0, false, 0) = _ from h₁, hneg]
    simp only [along, Bool.false_eq_true, if_false]
    generalize (o.getD (j + 1) []).getD (simpleEnds s₁ false) false = x
    generalize (o.getD (j + 1) []).getD (simpleEnds s₁ false + 1) false = y
    cases e <;> simp [Elementary.isCross] at he <;> cases x <;> cases y <;> simp

end Checks.SlicedSigns
