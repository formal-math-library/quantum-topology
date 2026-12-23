import Canon.FiniteTypeFoundations.QTangleIntegral.Diagram
import Canon.Lemmas.Diagram.SlicedCycle
import Canon.Lemmas.Diagram.SlicedOrientable
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Orbits
import Mathlib.Data.List.GetD

/-!
# The successor of a point of a stack of levels

On a stack of levels whose neighbours share their words, the successor of a point is a partial
injection on the points of the cuts. A point has no predecessor exactly when a strand enters the
picture there, and no cycle runs upwards only.

## Main results

* `FiniteTypeFoundations.isPartialInjection_next?`
* `FiniteTypeFoundations.enters_iff_no_predecessor`
* `FiniteTypeFoundations.exists_downward_of_cycle`
-/

namespace FiniteTypeFoundations

open Diagram Kontsevich

/-- The direction at an end of a row, from the lists of directions above and below it. -/
def endDir (t b : List Bool) (x : Bool × ℕ) : Bool := (if x.1 then t else b).getD x.2 false

/-- The directions fit the strands of a row: the two ends of a strand that turns back differ, and
those of one that runs through agree. -/
theorem orientedRow_through :
    ∀ {s : List Elementary} {t b : List Bool}, Sliced.orientedRow s t b = true →
      (t.length = simpleEnds s true ∧ b.length = simpleEnds s false) ∧
        ∀ x : Bool × ℕ, x.2 < simpleEnds s x.1 →
          endDir t b (simpleThrough s x) = (endDir t b x ^^ ((simpleThrough s x).1 == x.1)) := by
  intro s
  induction s with
  | nil =>
    intro t b h
    match t, b with
    | [], [] => exact ⟨⟨rfl, rfl⟩, fun x hx => by simp [simpleEnds] at hx⟩
    | [], _ :: _ => simp [Sliced.orientedRow] at h
    | _ :: _, _ => simp [Sliced.orientedRow] at h
  | cons e s ih =>
    intro t b h
    -- the ends of the other pieces, shifted past the first one
    have step : ∀ (tp bp t' b' : List Bool), tp.length = e.ends true → bp.length = e.ends false →
        t = tp ++ t' → b = bp ++ b' → Sliced.orientedRow s t' b' = true →
        (∀ x : Bool × ℕ, x.2 < e.ends x.1 →
          endDir tp bp (e.through x) = (endDir tp bp x ^^ ((e.through x).1 == x.1)) ∧
            (e.through x).2 < e.ends (e.through x).1) →
        (t.length = simpleEnds (e :: s) true ∧ b.length = simpleEnds (e :: s) false) ∧
          ∀ x : Bool × ℕ, x.2 < simpleEnds (e :: s) x.1 →
            endDir t b (simpleThrough (e :: s) x) =
              (endDir t b x ^^ ((simpleThrough (e :: s) x).1 == x.1)) := by
      rintro tp bp t' b' htp hbp rfl rfl hs hloc
      obtain ⟨⟨ht', hb'⟩, ih'⟩ := ih hs
      have hlo : ∀ x : Bool × ℕ, x.2 < e.ends x.1 →
          endDir (tp ++ t') (bp ++ b') x = endDir tp bp x := by
        rintro ⟨d, a⟩ hx
        cases d
        · simp only [endDir, Bool.false_eq_true, if_false]
          exact List.getD_append _ _ _ _ (hbp ▸ hx)
        · simp only [endDir, if_true]
          exact List.getD_append _ _ _ _ (htp ▸ hx)
      have hhi : ∀ (d : Bool) (a : ℕ),
          endDir (tp ++ t') (bp ++ b') (d, a + e.ends d) = endDir t' b' (d, a) := by
        intro d a
        cases d
        · simp only [endDir, Bool.false_eq_true, if_false, ← hbp]
          rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel]
        · simp only [endDir, if_true, ← htp]
          rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel]
      refine ⟨⟨by rw [List.length_append, htp, ht', simpleEnds_cons],
        by rw [List.length_append, hbp, hb', simpleEnds_cons]⟩, ?_⟩
      rintro ⟨d, a⟩ hx
      by_cases ha : a < e.ends d
      · rw [show simpleThrough (e :: s) (d, a) = e.through (d, a) by simp [simpleThrough, ha],
          hlo _ (hloc _ ha).2, hlo _ ha]
        exact (hloc _ ha).1
      · have hx' : a - e.ends d < simpleEnds s d := by
          simp only [simpleEnds, List.map_cons, List.sum_cons] at hx ⊢
          omega
        have e1 : simpleThrough (e :: s) (d, a) =
            ((simpleThrough s (d, a - e.ends d)).1, (simpleThrough s (d, a - e.ends d)).2 +
              e.ends (simpleThrough s (d, a - e.ends d)).1) := by simp [simpleThrough, ha]
        have e2 : endDir (tp ++ t') (bp ++ b') (d, a) = endDir t' b' (d, a - e.ends d) := by
          have := hhi d (a - e.ends d)
          rwa [Nat.sub_add_cancel (not_lt.mp ha)] at this
        rw [e1, hhi, e2]
        exact ih' (d, a - e.ends d) hx'
    cases e with
    | id =>
      match t, b with
      | [], _ => simp [Sliced.orientedRow] at h
      | _ :: _, [] => simp [Sliced.orientedRow] at h
      | x :: t, y :: b =>
        simp only [Sliced.orientedRow, Bool.and_eq_true, beq_iff_eq] at h
        refine step [x] [y] t b rfl rfl rfl rfl h.2 ?_
        rintro ⟨d, a⟩ ha
        obtain rfl : a = 0 := by simpa [Elementary.ends] using ha
        cases d <;> simp [endDir, Elementary.through, Elementary.ends, h.1]
    | crossPos =>
      match t, b with
      | [], _ => simp [Sliced.orientedRow] at h
      | [_], _ => simp [Sliced.orientedRow] at h
      | _ :: _ :: _, [] => simp [Sliced.orientedRow] at h
      | _ :: _ :: _, [_] => simp [Sliced.orientedRow] at h
      | x₀ :: x₁ :: t, y₀ :: y₁ :: b =>
        simp only [Sliced.orientedRow, Bool.and_eq_true, beq_iff_eq] at h
        refine step [x₀, x₁] [y₀, y₁] t b rfl rfl rfl rfl h.2 ?_
        rintro ⟨d, a⟩ ha
        have : a < 2 := by cases d <;> simpa [Elementary.ends] using ha
        interval_cases a <;> cases d <;>
          simp [endDir, Elementary.through, Elementary.ends, h.1.1, h.1.2]
    | crossNeg =>
      match t, b with
      | [], _ => simp [Sliced.orientedRow] at h
      | [_], _ => simp [Sliced.orientedRow] at h
      | _ :: _ :: _, [] => simp [Sliced.orientedRow] at h
      | _ :: _ :: _, [_] => simp [Sliced.orientedRow] at h
      | x₀ :: x₁ :: t, y₀ :: y₁ :: b =>
        simp only [Sliced.orientedRow, Bool.and_eq_true, beq_iff_eq] at h
        refine step [x₀, x₁] [y₀, y₁] t b rfl rfl rfl rfl h.2 ?_
        rintro ⟨d, a⟩ ha
        have : a < 2 := by cases d <;> simpa [Elementary.ends] using ha
        interval_cases a <;> cases d <;>
          simp [endDir, Elementary.through, Elementary.ends, h.1.1, h.1.2]
    | max =>
      match t, b with
      | _, [] => simp [Sliced.orientedRow] at h
      | _, [_] => simp [Sliced.orientedRow] at h
      | t, y₀ :: y₁ :: b =>
        simp only [Sliced.orientedRow, Bool.and_eq_true] at h
        refine step [] [y₀, y₁] t b rfl rfl rfl rfl h.2 ?_
        rintro ⟨d, a⟩ ha
        cases d
        · have : a < 2 := by simpa [Elementary.ends] using ha
          obtain rfl : y₁ = !y₀ := by revert h; cases y₀ <;> cases y₁ <;> simp
          interval_cases a <;> simp [endDir, Elementary.through, Elementary.ends]
        · simp [Elementary.ends] at ha
    | min =>
      match t, b with
      | [], _ => simp [Sliced.orientedRow] at h
      | [_], _ => simp [Sliced.orientedRow] at h
      | x₀ :: x₁ :: t, b =>
        simp only [Sliced.orientedRow, Bool.and_eq_true] at h
        refine step [x₀, x₁] [] t b rfl rfl rfl rfl h.2 ?_
        rintro ⟨d, a⟩ ha
        cases d
        · simp [Elementary.ends] at ha
        · have : a < 2 := by simpa [Elementary.ends] using ha
          obtain rfl : x₁ = !x₀ := by revert h; cases x₀ <;> cases x₁ <;> simp
          interval_cases a <;> simp [endDir, Elementary.through, Elementary.ends]

namespace QTangle

variable {t b : NonAssocWord Bool} {ls : List Level}

/-- The point that precedes `u` along its strand. -/
def prev? (top : NonAssocWord Bool) (ls : List Level) (u : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if isUp top ls u then
    if u.1 < ls.length then
      some (exitPoint u.1 (Diagram.simpleThrough ((rows ls).getD u.1 []) (true, u.2)))
    else none
  else if u.1 = 0 then none
  else some (exitPoint (u.1 - 1)
    (Diagram.simpleThrough ((rows ls).getD (u.1 - 1) []) (false, u.2)))

theorem getD_dirs_top (h : ls.map Level.top ++ [b] = t :: ls.map Level.bottom) {j : ℕ}
    (hj : j < ls.length) : (dirs t ls).getD j [] = Level.signList ls[j].top := by
  unfold dirs
  rw [← h, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_append_left (by simpa using hj)]
  simp [List.getElem?_eq_getElem hj]

theorem getD_dirs_bottom {j : ℕ} (hj : j < ls.length) :
    (dirs t ls).getD (j + 1) [] = Level.signList ls[j].bottom := by
  unfold dirs
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem getD_rows {j : ℕ} (hj : j < ls.length) : (rows ls).getD j [] = ls[j].shape.row := by
  simp [rows, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem mem_points {s : ℕ × ℕ} :
    s ∈ points t ls ↔ s.1 ≤ ls.length ∧ s.2 < ((dirs t ls).getD s.1 []).length := by
  obtain ⟨j, i⟩ := s
  simp [points, Level.cutPoints, List.mem_flatMap]

/-- The end of a row at a point of the cut above it or below it. -/
theorem exitPoint_step (h : ls.map Level.top ++ [b] = t :: ls.map Level.bottom) {j : ℕ}
    (hj : j < ls.length) {x : Bool × ℕ} (hx : x.2 < simpleEnds ls[j].shape.row x.1) :
    exitPoint j x ∈ points t ls ∧
      isUp t ls (exitPoint j x) =
        endDir (Level.signList ls[j].top) (Level.signList ls[j].bottom) x ∧
      (isUp t ls (exitPoint j x) = !x.1 →
        next? t ls (exitPoint j x) =
          some (exitPoint j (simpleThrough ls[j].shape.row x))) ∧
      (isUp t ls (exitPoint j x) = x.1 →
        prev? t ls (exitPoint j x) =
          some (exitPoint j (simpleThrough ls[j].shape.row x))) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := orientedRow_through ls[j].oriented
  obtain ⟨d, a⟩ := x
  cases d
  · have e : exitPoint j (false, a) = (j + 1, a) := rfl
    rw [e]
    refine ⟨mem_points.mpr ⟨hj, ?_⟩, ?_, fun hu => ?_, fun hu => ?_⟩
    · rw [getD_dirs_bottom hj, h2]; exact hx
    · simp [isUp, endDir, -List.getD_eq_getElem?_getD, getD_dirs_bottom hj]
    · simp [next?, -List.getD_eq_getElem?_getD, hu, getD_rows hj]
    · simp [prev?, -List.getD_eq_getElem?_getD, hu, getD_rows hj]
  · have e : exitPoint j (true, a) = (j, a) := rfl
    rw [e]
    refine ⟨mem_points.mpr ⟨hj.le, ?_⟩, ?_, fun hu => ?_, fun hu => ?_⟩
    · rw [getD_dirs_top h hj, h1]; exact hx
    · simp [isUp, endDir, -List.getD_eq_getElem?_getD, getD_dirs_top h hj]
    · simp [next?, -List.getD_eq_getElem?_getD, hu, getD_rows hj, hj]
    · simp [prev?, -List.getD_eq_getElem?_getD, hu, getD_rows hj, hj]

/-- A strand leaves the row into which it runs, in its direction. -/
theorem out_of_in (h : ls.map Level.top ++ [b] = t :: ls.map Level.bottom) {j : ℕ}
    (hj : j < ls.length) {x : Bool × ℕ} (hx : x.2 < simpleEnds ls[j].shape.row x.1) :
    (simpleThrough ls[j].shape.row x).2 <
        simpleEnds ls[j].shape.row (simpleThrough ls[j].shape.row x).1 ∧
      isUp t ls (exitPoint j (simpleThrough ls[j].shape.row x)) =
        (isUp t ls (exitPoint j x) ^^ ((simpleThrough ls[j].shape.row x).1 == x.1)) := by
  have hy := simpleThrough_snd_lt hx
  refine ⟨hy, ?_⟩
  rw [(exitPoint_step h hj hy).2.1, (exitPoint_step h hj hx).2.1]
  exact (orientedRow_through ls[j].oriented).2 x hx

/-- A successor comes from a row. -/
theorem exists_end_of_next? (h : ls.map Level.top ++ [b] = t :: ls.map Level.bottom)
    {s u : ℕ × ℕ} (hs : s ∈ points t ls) (e : next? t ls s = some u) :
    ∃ (j : ℕ) (hj : j < ls.length) (x : Bool × ℕ), x.2 < simpleEnds ls[j].shape.row x.1 ∧
      isUp t ls (exitPoint j x) = (!x.1) ∧ exitPoint j x = s ∧
        exitPoint j (simpleThrough ls[j].shape.row x) = u := by
  obtain ⟨hk, hi⟩ := mem_points.mp hs
  obtain ⟨k, i⟩ := s
  dsimp only at hk hi
  rcases Bool.eq_false_or_eq_true (isUp t ls (k, i)) with hu | hu
  · rcases k with _ | k
    · simp [next?, -List.getD_eq_getElem?_getD, hu] at e
    · have hj : k < ls.length := hk
      rw [getD_dirs_bottom hj, (orientedRow_through ls[k].oriented).1.2] at hi
      simp [next?, -List.getD_eq_getElem?_getD, hu, getD_rows hj] at e
      exact ⟨k, hj, (false, i), hi, hu, rfl, e⟩
  · simp [next?, -List.getD_eq_getElem?_getD, hu] at e
    obtain ⟨hj, e⟩ := e
    rw [getD_dirs_top h hj, (orientedRow_through ls[k].oriented).1.1] at hi
    rw [getD_rows hj] at e
    exact ⟨k, hj, (true, i), hi, hu, rfl, e⟩

/-- A successor is a point, and it leads back. -/
theorem next?_some (h : ls.map Level.top ++ [b] = t :: ls.map Level.bottom) {s u : ℕ × ℕ}
    (hs : s ∈ points t ls) (e : next? t ls s = some u) :
    u ∈ points t ls ∧ prev? t ls u = some s := by
  obtain ⟨j, hj, x, hx, hin, rfl, rfl⟩ := exists_end_of_next? h hs e
  obtain ⟨hy, hout⟩ := out_of_in h hj hx
  obtain ⟨hm, -, -, hp⟩ := exitPoint_step h hj hy
  refine ⟨hm, ?_⟩
  rw [hp (by rw [hout, hin]; cases x.1 <;> cases (simpleThrough ls[j].shape.row x).1 <;> rfl),
    simpleThrough_simpleThrough_of_lt hx]

/-- A predecessor is a point, and it leads here. -/
theorem prev?_some (h : ls.map Level.top ++ [b] = t :: ls.map Level.bottom) {s u : ℕ × ℕ}
    (hu : u ∈ points t ls) (e : prev? t ls u = some s) :
    s ∈ points t ls ∧ next? t ls s = some u := by
  obtain ⟨hk, hi⟩ := mem_points.mp hu
  obtain ⟨k, i⟩ := u
  dsimp only at hk hi
  have main : ∀ (j : ℕ) (hj : j < ls.length) (y : Bool × ℕ),
      y.2 < simpleEnds ls[j].shape.row y.1 → isUp t ls (exitPoint j y) = y.1 →
      exitPoint j (simpleThrough ls[j].shape.row y) ∈ points t ls ∧
        next? t ls (exitPoint j (simpleThrough ls[j].shape.row y)) = some (exitPoint j y) := by
    intro j hj y hy hup
    obtain ⟨hx, hout⟩ := out_of_in h hj hy
    obtain ⟨hm, -, hn, -⟩ := exitPoint_step h hj hx
    refine ⟨hm, ?_⟩
    rw [hn (by rw [hout, hup]; cases y.1 <;> cases (simpleThrough ls[j].shape.row y).1 <;> rfl),
      simpleThrough_simpleThrough_of_lt hy]
  rcases Bool.eq_false_or_eq_true (isUp t ls (k, i)) with hup | hup
  · simp [prev?, -List.getD_eq_getElem?_getD, hup] at e
    obtain ⟨hj, e⟩ := e
    rw [getD_dirs_top h hj, (orientedRow_through ls[k].oriented).1.1] at hi
    rw [getD_rows hj] at e
    exact e ▸ main k hj (true, i) hi hup
  · rcases k with _ | k
    · simp [prev?, -List.getD_eq_getElem?_getD, hup] at e
    · have hj : k < ls.length := hk
      rw [getD_dirs_bottom hj, (orientedRow_through ls[k].oriented).1.2] at hi
      simp [prev?, -List.getD_eq_getElem?_getD, hup, getD_rows hj] at e
      exact e ▸ main k hj (false, i) hi hup

/-- An entering point has no predecessor, and conversely. -/
theorem prev?_eq_none_iff {u : ℕ × ℕ} (hu : u ∈ points t ls) :
    prev? t ls u = none ↔ enters t ls u = true := by
  have hk := (mem_points.mp hu).1
  unfold prev? enters
  rcases Bool.eq_false_or_eq_true (isUp t ls u) with h | h <;> simp [h] <;> omega

/-- **The successor is a partial injection on the points.** -/
theorem isPartialInjection_next? (h : ls.map Level.top ++ [b] = t :: ls.map Level.bottom) :
    IsPartialInjection (next? t ls) (points t ls).toFinset := by
  refine ⟨fun a ha u e => ?_, fun a ha a' ha' u e e' => ?_⟩
  · exact List.mem_toFinset.mpr (next?_some h (List.mem_toFinset.mp ha) e).1
  · exact Option.some.inj ((next?_some h (List.mem_toFinset.mp ha) e).2.symm.trans
      (next?_some h (List.mem_toFinset.mp ha') e').2)

/-- **The points at which strands enter are those without predecessor.** -/
theorem enters_iff_no_predecessor (h : ls.map Level.top ++ [b] = t :: ls.map Level.bottom)
    {u : ℕ × ℕ} (hu : u ∈ points t ls) :
    enters t ls u = true ↔ ∀ a ∈ (points t ls).toFinset, next? t ls a ≠ some u := by
  rw [← prev?_eq_none_iff hu]
  refine ⟨fun hn a ha e => ?_, fun hno => ?_⟩
  · simp [(next?_some h (List.mem_toFinset.mp ha) e).2] at hn
  · by_contra hne
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨hm, hn⟩ := prev?_some h hu hs
    exact hno s (List.mem_toFinset.mpr hm) hn

/-- **A cycle of successors has a point directed downwards.** -/
theorem exists_downward_of_cycle (h : ls.map Level.top ++ [b] = t :: ls.map Level.bottom)
    {w : List (ℕ × ℕ)} (hw : IsOrbit (next? t ls) (points t ls).toFinset true w) :
    ∃ s ∈ w, isUp t ls s = false := by
  by_contra hcon
  push Not at hcon
  simp only [ne_eq, Bool.not_eq_false] at hcon
  obtain ⟨s, hs, hmin⟩ := w.toFinset.exists_min_image Prod.fst
    ⟨_, List.mem_toFinset.mpr (List.head_mem hw.ne_nil)⟩
  rw [List.mem_toFinset] at hs
  obtain ⟨i, hi, hsi⟩ := List.getElem_of_mem hs
  have hnext := hw.map_getElem_cycle i hi
  rw [hsi] at hnext
  have hsucc := List.getElem_mem (l := w) (n := (i + 1) % w.length) (Nat.mod_lt _ (by omega))
  generalize w[(i + 1) % w.length]'(Nat.mod_lt _ (by omega)) = u at hnext hsucc
  obtain ⟨j, hj, x, hx, hin, hxs, hxu⟩ :=
    exists_end_of_next? h (List.mem_toFinset.mp (hw.subset _ hs)) hnext
  have hup := (out_of_in h hj hx).2
  have hle := hmin u (List.mem_toFinset.mpr hsucc)
  rw [hxu, hin, hcon u hsucc] at hup
  have hx1 : x.1 = false := by
    have := hcon s hs
    rw [← hxs, hin] at this
    simpa using this
  generalize Diagram.simpleThrough ls[j].shape.row x = y at hxu hup
  have hy : y.1 = true := by rw [hx1] at hup; revert hup; cases y.1 <;> simp
  rw [← hxs, ← hxu] at hle
  simp [exitPoint, hx1, hy] at hle

end QTangle

end FiniteTypeFoundations
