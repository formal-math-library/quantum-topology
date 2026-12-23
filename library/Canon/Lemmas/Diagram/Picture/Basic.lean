/-
Pictures: drawings of a code with free loops and with room around the crossings.
-/
import Canon.Lemmas.Diagram.Picture.Threads
import Canon.Lemmas.Diagram.Realization.Drawing
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pictures of a code

A picture of a code is a drawing by straight segments in which the free loops are closed polygons
and the squares one and a half times the parallelograms of the crossings contain nothing but the
first steps of the paths at their corners, which lead straight away from the crossing.  In the
frame of a crossing the over strand runs from `(-1, 0)` to `(1, 0)` and the under strand from
`(0, -1)` to `(0, 1)`, counterclockwise.

## Main definitions

* `Diagram.PD.overIndex`, `Diagram.PD.frame`, `Diagram.PD.box`, `Diagram.PD.IsPicture`.

## Main results

* `Diagram.PD.IsPicture.isDrawing`.
-/

open Set

namespace Diagram

namespace PD

variable (D : PD) (path : D.Dart → List (ℝ × ℝ)) (loops : List (List (ℝ × ℝ)))

/-- The dart `0` or `1` of a crossing, whichever passes over. -/
def overIndex (c : D.Crossing) : ZMod 4 :=
  if D.oddOver c = true then 1 else 0

/-- The coordinates of the corners in the frame, counted from the over dart. -/
def cornerCoord (j : ZMod 4) : ℝ × ℝ :=
  if j = 0 then (-1, 0) else if j = 1 then (0, -1) else if j = 2 then (1, 0) else (0, 1)

/-- The middle of a crossing. -/
noncomputable def centre (c : D.Crossing) : ℝ × ℝ :=
  segPoint (path (c, D.overIndex c)).headI (path (c, D.overIndex c + 2)).headI (1 / 2)

/-- The frame of a crossing. -/
noncomputable def frame (c : D.Crossing) (v : ℝ × ℝ) : ℝ × ℝ :=
  D.centre path c + (v.1 • ((path (c, D.overIndex c + 2)).headI - D.centre path c) +
    v.2 • ((path (c, D.overIndex c + 3)).headI - D.centre path c))

/-- The square of size `r` about a crossing. -/
def box (c : D.Crossing) (r : ℝ) : Set (ℝ × ℝ) :=
  D.frame path c '' {v | |v.1| + |v.2| ≤ r}

/-- The points of a segment. -/
def segSet (P Q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  segPoint P Q '' Icc 0 1

/-- The threads of paths and loops. -/
def threads : Threads D.Dart (ℝ × ℝ) :=
  ⟨D.edge, path, univ, loops⟩

/-- The paths and loops are a picture of the code. -/
structure IsPicture : Prop where
  /-- One loop for each component without crossings. -/
  length_loops : loops.length = D.loops
  /-- The points are distinct. -/
  threaded : (D.threads path loops).IsThreaded
  /-- The diagonals of a crossing have one middle. -/
  corner_add : ∀ c : D.Crossing,
    (path (c, 0)).headI + (path (c, 2)).headI = (path (c, 1)).headI + (path (c, 3)).headI
  /-- The corners are met counterclockwise. -/
  corner_turn : ∀ c : D.Crossing,
    0 < ((path (c, 0)).headI.1 - (path (c, 2)).headI.1) *
          ((path (c, 1)).headI.2 - (path (c, 3)).headI.2) -
        ((path (c, 0)).headI.2 - (path (c, 2)).headI.2) *
          ((path (c, 1)).headI.1 - (path (c, 3)).headI.1)
  /-- Steps meet in their ends only. -/
  separated : ∀ p q p' q', (D.threads path loops).Adj p q → (D.threads path loops).Adj p' q' →
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, segPoint p q t = segPoint p' q' t' →
      (p = p' ∧ q = q' ∨ p = q' ∧ q = p') ∨ (t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1)
  /-- The first step of a path leads away from the crossing, to twice the corner at least. -/
  stub : ∀ d, ∃ s : ℝ, 2 ≤ s ∧
    (path d)[1]? = some (segPoint (D.centre path d.1) (path d).headI s)
  /-- Only first steps come near a crossing. -/
  clear : ∀ c p q, (D.threads path loops).Adj p q → ∀ t ∈ Icc (0 : ℝ) 1,
    segPoint p q t ∈ D.box path c (3 / 2) → ∃ i : ZMod 4,
      p = (path (c, i)).headI ∧ (path (c, i))[1]? = some q ∨
        q = (path (c, i)).headI ∧ (path (c, i))[1]? = some p
  /-- Different crossings are apart. -/
  boxes : ∀ c c', c ≠ c' → Disjoint (D.box path c (3 / 2)) (D.box path c' (3 / 2))

variable {D} {path} {loops}

/-- A segment run backwards. -/
theorem segPoint_swap (P Q : ℝ × ℝ) (t : ℝ) : segPoint Q P (1 - t) = segPoint P Q t := by
  refine Prod.ext ?_ ?_ <;> simp only [segPoint] <;> ring

/-- A segment run backwards, as a set. -/
theorem segSet_comm (P Q : ℝ × ℝ) : segSet P Q = segSet Q P := by
  have key : ∀ P Q : ℝ × ℝ, segSet P Q ⊆ segSet Q P := fun P Q => by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, segPoint_swap P Q t⟩
  exact subset_antisymm (key P Q) (key Q P)

/-- The frame is affine. -/
theorem frame_segPoint (c : D.Crossing) (P Q : ℝ × ℝ) (t : ℝ) :
    D.frame path c (segPoint P Q t) = segPoint (D.frame path c P) (D.frame path c Q) t := by
  refine Prod.ext ?_ ?_ <;>
  · simp only [frame, segPoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
    ring

theorem image_frame_segSet (c : D.Crossing) (P Q : ℝ × ℝ) :
    D.frame path c '' segSet P Q = segSet (D.frame path c P) (D.frame path c Q) := by
  rw [segSet, segSet, image_image]
  exact image_congr fun t _ => frame_segPoint c P Q t

theorem frame_zero (c : D.Crossing) : D.frame path c (0, 0) = D.centre path c := by
  simp [frame]

theorem cornerCoord_norm (j : ZMod 4) :
    |(cornerCoord j).1| + |(cornerCoord j).2| = 1 := by
  unfold cornerCoord
  split_ifs <;> simp

/-- The squares grow with their sizes. -/
theorem box_mono {c : D.Crossing} {r r' : ℝ} (h : r ≤ r') :
    D.box path c r ⊆ D.box path c r' :=
  image_mono fun _ hv => le_trans hv h

/-- The squares are convex. -/
theorem norm_segPoint_le {P Q : ℝ × ℝ} {r t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hP : |P.1| + |P.2| ≤ r) (hQ : |Q.1| + |Q.2| ≤ r) :
    |(segPoint P Q t).1| + |(segPoint P Q t).2| ≤ r := by
  have e1 : (segPoint P Q t).1 = (1 - t) * P.1 + t * Q.1 := by simp [segPoint]; ring
  have e2 : (segPoint P Q t).2 = (1 - t) * P.2 + t * Q.2 := by simp [segPoint]; ring
  have h0 : 0 ≤ 1 - t := by linarith [ht.2]
  rw [e1, e2]
  calc |(1 - t) * P.1 + t * Q.1| + |(1 - t) * P.2 + t * Q.2|
      ≤ (1 - t) * |P.1| + t * |Q.1| + ((1 - t) * |P.2| + t * |Q.2|) := by
        refine add_le_add ((abs_add_le _ _).trans ?_) ((abs_add_le _ _).trans ?_) <;>
          rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg ht.1]
    _ = (1 - t) * (|P.1| + |P.2|) + t * (|Q.1| + |Q.2|) := by ring
    _ ≤ (1 - t) * r + t * r :=
        add_le_add (mul_le_mul_of_nonneg_left hP h0) (mul_le_mul_of_nonneg_left hQ ht.1)
    _ = r := by ring

theorem Threads.Adj.symm {α V : Type*} {T : Threads α V} {p q : V} (h : T.Adj p q) : T.Adj q p :=
  h.imp (fun ⟨x, hx, hc⟩ => ⟨x, hx, hc.symm⟩) fun ⟨l, hl, hc⟩ => ⟨l, hl, hc.symm⟩

/-- A step of a path is a step of the threads. -/
theorem adj_getElem (d : D.Dart) {r : ℕ} (hr : r + 1 < (path d).length) :
    (D.threads path loops).Adj (path d)[r] (path d)[r + 1] :=
  Or.inl ⟨d, mem_univ d, consec_iff_getElem.2 ⟨r, hr, Or.inl ⟨rfl, rfl⟩⟩⟩

namespace IsPicture

variable (h : D.IsPicture path loops)

include h

theorem three_le (d : D.Dart) : 3 ≤ (path d).length :=
  h.threaded.three_le d (mem_univ d)

theorem headI_eq (d : D.Dart) : (path d).headI = (path d)[0]'(by have := h.three_le d; omega) := by
  have key : ∀ (l : List (ℝ × ℝ)) (hl : 0 < l.length), l.headI = l[0] := fun l hl => by
    cases l with
    | nil => exact absurd hl (lt_irrefl _)
    | cons x l => rfl
  exact key _ _

theorem head?_eq (d : D.Dart) : (path d).head? = some (path d).headI := by
  have := h.three_le d
  cases hp : path d with
  | nil => simp [hp] at this
  | cons x l => rfl

/-- The corners in the frame. -/
theorem frame_corner (c : D.Crossing) (j : ZMod 4) :
    D.frame path c (cornerCoord j) = (path (c, D.overIndex c + j)).headI := by
  have a := h.corner_add c
  have a1 := congrArg Prod.fst a
  have a2 := congrArg Prod.snd a
  simp only [Prod.fst_add, Prod.snd_add] at a1 a2
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 :=
    (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j
  all_goals
    unfold frame centre overIndex cornerCoord segPoint
    cases D.oddOver c <;>
    · simp only [Bool.false_eq_true, if_true, if_false, zero_add,
        show (1 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 0 by decide,
        show (2 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 0 by decide,
        show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide,
        show (1 : ZMod 4) + 2 = 3 by decide, show (1 : ZMod 4) + 3 = 0 by decide,
        show (1 : ZMod 4) + 1 = 2 by decide, add_zero]
      refine Prod.ext ?_ ?_ <;>
      · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_sub, Prod.snd_sub]
        linarith

/-- The corners, counted from the dart `0`. -/
theorem headI_corner (c : D.Crossing) (i : ZMod 4) :
    (path (c, i)).headI = D.frame path c (cornerCoord (i - D.overIndex c)) := by
  rw [h.frame_corner, add_sub_cancel]

theorem frame_injective (c : D.Crossing) : Function.Injective (D.frame path c) := by
  intro v w hvw
  have ht := h.corner_turn c
  have a := h.corner_add c
  have a1 := congrArg Prod.fst a
  have a2 := congrArg Prod.snd a
  have e1 := congrArg Prod.fst hvw
  have e2 := congrArg Prod.snd hvw
  simp only [Prod.fst_add, Prod.snd_add] at a1 a2
  simp only [frame, centre, overIndex, segPoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub] at e1 e2
  set T := ((path (c, 0)).headI.1 - (path (c, 2)).headI.1) *
          ((path (c, 1)).headI.2 - (path (c, 3)).headI.2) -
        ((path (c, 0)).headI.2 - (path (c, 2)).headI.2) *
          ((path (c, 1)).headI.1 - (path (c, 3)).headI.1) with hT
  have key : (v.1 - w.1) * T = 0 ∧ (v.2 - w.2) * T = 0 := by
    cases hc : D.oddOver c
    · simp only [hc, Bool.false_eq_true, if_false, zero_add] at e1 e2
      constructor
      · linear_combination (-2 * ((path (c, 1)).headI.2 - (path (c, 3)).headI.2)) * e1 +
          (2 * ((path (c, 1)).headI.1 - (path (c, 3)).headI.1)) * e2 +
          (v.2 - w.2) * (((path (c, 1)).headI.1 - (path (c, 3)).headI.1) * a2 -
            ((path (c, 1)).headI.2 - (path (c, 3)).headI.2) * a1)
      · linear_combination (2 * ((path (c, 0)).headI.2 - (path (c, 2)).headI.2)) * e1 +
          (-2 * ((path (c, 0)).headI.1 - (path (c, 2)).headI.1)) * e2 +
          (v.2 - w.2) * (((path (c, 0)).headI.2 - (path (c, 2)).headI.2) * a1 -
            ((path (c, 0)).headI.1 - (path (c, 2)).headI.1) * a2)
    · simp only [hc, if_true, show (1 : ZMod 4) + 2 = 3 by decide,
        show (1 : ZMod 4) + 3 = 0 by decide] at e1 e2
      constructor
      · linear_combination (2 * ((path (c, 0)).headI.2 - (path (c, 2)).headI.2)) * e1 +
          (-2 * ((path (c, 0)).headI.1 - (path (c, 2)).headI.1)) * e2 +
          (v.2 - w.2) * (-((path (c, 0)).headI.2 - (path (c, 2)).headI.2) * a1 +
            ((path (c, 0)).headI.1 - (path (c, 2)).headI.1) * a2)
      · linear_combination (2 * ((path (c, 1)).headI.2 - (path (c, 3)).headI.2)) * e1 +
          (-2 * ((path (c, 1)).headI.1 - (path (c, 3)).headI.1)) * e2 +
          (v.2 - w.2) * (-((path (c, 1)).headI.2 - (path (c, 3)).headI.2) * a1 +
            ((path (c, 1)).headI.1 - (path (c, 3)).headI.1) * a2)
  exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 key.1).resolve_right ht.ne'))
    (sub_eq_zero.1 ((mul_eq_zero.1 key.2).resolve_right ht.ne'))

/-- Near a crossing a step is a first step, near the parallelogram only at the corner. -/
theorem clear_corner {c : D.Crossing} {p q : ℝ × ℝ} (hpq : (D.threads path loops).Adj p q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1)
    (he : segPoint p q t = D.frame path c v) :
    (t = 0 ∨ t = 1) ∧ ∃ j, v = cornerCoord j := by
  obtain ⟨i, hi⟩ := h.clear c p q hpq t ht ⟨v, le_trans hv (by norm_num), he.symm⟩
  obtain ⟨s, hs, hs1⟩ := h.stub (c, i)
  set j := i - D.overIndex c
  have hc : (path (c, i)).headI = D.frame path c (cornerCoord j) := h.headI_corner c i
  have key : ∀ u ∈ Icc (0 : ℝ) 1, segPoint (path (c, i)).headI
      (segPoint (D.centre path c) (path (c, i)).headI s) u = D.frame path c v →
      u = 0 ∧ v = cornerCoord j := by
    intro u hu e
    rw [hc, ← frame_zero, ← frame_segPoint, ← frame_segPoint] at e
    have e' := (h.frame_injective c e).symm
    have hv' : v = ((1 + u * (s - 1)) * (cornerCoord j).1, (1 + u * (s - 1)) * (cornerCoord j).2) := by
      rw [e']
      refine Prod.ext ?_ ?_ <;> simp [segPoint] <;> ring
    have h1 : 0 ≤ u * (s - 1) := mul_nonneg hu.1 (by linarith)
    rw [hv', abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + u * (s - 1)), ← mul_add,
      cornerCoord_norm, mul_one] at hv
    have h2 : u = 0 := by nlinarith [hu.1]
    exact ⟨h2, by rw [hv', h2]; simp⟩
  rcases hi with ⟨rfl, hq⟩ | ⟨rfl, hp⟩
  · obtain rfl := Option.some.inj (hq.symm.trans hs1)
    obtain ⟨h1, h2⟩ := key t ht he
    exact ⟨Or.inl h1, j, h2⟩
  · obtain rfl := Option.some.inj (hp.symm.trans hs1)
    rw [← segPoint_swap] at he
    obtain ⟨h1, h2⟩ := key (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ he
    exact ⟨Or.inr (by linarith), j, h2⟩

/-- A point of the threads in a parallelogram is a corner. -/
theorem isPoint_frame {c : D.Crossing} {v : ℝ × ℝ}
    (hp : (D.threads path loops).IsPoint (D.frame path c v)) (hv : |v.1| + |v.2| ≤ 1) :
    ∃ j, v = cornerCoord j := by
  have key : ∀ (l : List (ℝ × ℝ)) (z : ℝ × ℝ), 2 ≤ l.length → z ∈ l → ∃ q, Consec l z q := by
    intro l z hl hz
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hz
    by_cases h1 : r + 1 < l.length
    · exact ⟨l[r + 1], consec_iff_getElem.2 ⟨r, h1, Or.inl ⟨rfl, rfl⟩⟩⟩
    · refine ⟨l[r - 1], consec_iff_getElem.2 ⟨r - 1, by omega, Or.inr ⟨?_, rfl⟩⟩⟩
      congr 1
      omega
  obtain ⟨q, hq⟩ : ∃ q, (D.threads path loops).Adj (D.frame path c v) q := by
    rcases hp with ⟨x, hx, hz⟩ | ⟨l, hl, hz⟩
    · obtain ⟨q, hq⟩ := key _ _ (le_trans (by norm_num) (h.three_le x)) hz
      exact ⟨q, Or.inl ⟨x, hx, hq⟩⟩
    · have h3 := (h.threaded.loop_three l hl).1
      obtain ⟨q, hq⟩ := key (l ++ l.take 1) _ (by simp; omega) (List.mem_append_left _ hz)
      exact ⟨q, Or.inr ⟨l, hl, hq⟩⟩
  exact (h.clear_corner (c := c) (v := v) hq ⟨le_rfl, zero_le_one⟩ hv (by simp [segPoint])).2

/-- A picture is a drawing. -/
theorem isDrawing : D.IsDrawing path where
  two_le_length d := le_trans (by norm_num) (h.three_le d)
  path_edge d := h.threaded.path_edge d (mem_univ d)
  corner_add := h.corner_add
  corner_turn := h.corner_turn
  point_inj := by
    intro d d' r r' hr hr' he
    rcases h.threaded.disjoint d (mem_univ d) d' (mem_univ d') _ (List.getElem_mem hr)
      (he ▸ List.getElem_mem hr') with e | e
    · subst e
      exact Or.inl ⟨rfl, ((h.threaded.nodup d' (mem_univ d')).getElem_inj_iff.1 he).symm⟩
    · change d' = D.edge d at e
      subst e
      refine Or.inr ⟨rfl, ?_⟩
      have hp : path (D.edge d) = (path d).reverse := h.threaded.path_edge d (mem_univ d)
      rw [List.getElem_of_eq hp hr', List.getElem_reverse] at he
      have := (h.threaded.nodup d (mem_univ d)).getElem_inj_iff.1 he
      rw [hp, List.length_reverse] at hr'
      omega
  seg_seg := by
    intro d d' r r' hr hr' t t' ht ht' he
    rcases h.separated _ _ _ _ (adj_getElem d hr) (adj_getElem d' hr') t ht t' ht' he with
      (⟨e1, e2⟩ | ⟨e1, e2⟩) | hends
    · have h1 := h.threaded.disjoint d (mem_univ d) d' (mem_univ d') _
        (List.getElem_mem (Nat.lt_of_succ_lt hr)) (e1 ▸ List.getElem_mem (Nat.lt_of_succ_lt hr'))
      rcases h1 with e | e
      · subst e
        exact Or.inl ⟨rfl, ((h.threaded.nodup d' (mem_univ d')).getElem_inj_iff.1 e1).symm⟩
      · change d' = D.edge d at e
        subst e
        exfalso
        have hp : path (D.edge d) = (path d).reverse := h.threaded.path_edge d (mem_univ d)
        rw [List.getElem_of_eq hp, List.getElem_reverse] at e1 e2
        have i1 := (h.threaded.nodup d (mem_univ d)).getElem_inj_iff.1 e1
        have i2 := (h.threaded.nodup d (mem_univ d)).getElem_inj_iff.1 e2
        rw [hp, List.length_reverse] at hr'
        omega
    · have h1 := h.threaded.disjoint d (mem_univ d) d' (mem_univ d') _
        (List.getElem_mem (Nat.lt_of_succ_lt hr)) (e1 ▸ List.getElem_mem hr')
      rcases h1 with e | e
      · subst e
        exfalso
        have i1 := (h.threaded.nodup d' (mem_univ d')).getElem_inj_iff.1 e1
        have i2 := (h.threaded.nodup d' (mem_univ d')).getElem_inj_iff.1 e2
        omega
      · change d' = D.edge d at e
        subst e
        refine Or.inr (Or.inl ⟨rfl, ?_⟩)
        have hp : path (D.edge d) = (path d).reverse := h.threaded.path_edge d (mem_univ d)
        rw [List.getElem_of_eq hp, List.getElem_reverse] at e1
        have i1 := (h.threaded.nodup d (mem_univ d)).getElem_inj_iff.1 e1
        rw [hp, List.length_reverse] at hr'
        omega
    · exact Or.inr (Or.inr hends)
  seg_diag := by
    intro d r hr e t t' ht ht' he
    obtain ⟨c, i⟩ := e
    rw [h.headI_corner c i, show D.opp (c, i) = (c, i + 2) from rfl, h.headI_corner c (i + 2),
      ← frame_segPoint] at he
    obtain ⟨h1, k, hk⟩ := h.clear_corner (adj_getElem d hr) ht (norm_segPoint_le ht' (cornerCoord_norm _).le (cornerCoord_norm _).le) he
    refine ⟨h1, ?_⟩
    have key : ∀ j k : ZMod 4, segPoint (cornerCoord j) (cornerCoord (j + 2)) t' = cornerCoord k →
        t' = 0 ∨ t' = 1 := by
      intro j k hjk
      have e1 := congrArg Prod.fst hjk
      have e2 := congrArg Prod.snd hjk
      obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 :=
        (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j
      all_goals
        obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 :=
          (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) k
        all_goals
          simp only [segPoint, cornerCoord, if_true, if_false, zero_add,
            show (1 : ZMod 4) + 2 = 3 by decide,
            show (2 : ZMod 4) + 2 = 0 by decide, show (3 : ZMod 4) + 2 = 1 by decide,
            show (1 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 0 by decide,
            show (2 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 0 by decide,
            show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide] at e1 e2
          first
            | exact Or.inl (by linarith)
            | exact Or.inr (by linarith)
    refine key (i - D.overIndex c) k ?_
    rw [show i - D.overIndex c + 2 = i + 2 - D.overIndex c by ring]
    exact hk
  diag_diag := by
    intro e e' t t' ht ht' he
    obtain ⟨c, i⟩ := e
    obtain ⟨c', i'⟩ := e'
    refine Or.inl ?_
    by_contra hne
    rw [h.headI_corner c i, show D.opp (c, i) = (c, i + 2) from rfl, h.headI_corner c (i + 2),
      ← frame_segPoint, h.headI_corner c' i', show D.opp (c', i') = (c', i' + 2) from rfl,
      h.headI_corner c' (i' + 2), ← frame_segPoint] at he
    exact Set.disjoint_left.1 (h.boxes c c' fun e => hne e.symm)
      ⟨_, le_trans (norm_segPoint_le ht (cornerCoord_norm _).le (cornerCoord_norm _).le) (by norm_num), rfl⟩
      ⟨_, le_trans (norm_segPoint_le ht' (cornerCoord_norm _).le (cornerCoord_norm _).le) (by norm_num), he.symm⟩

end IsPicture

end PD

end Diagram
