/-
The chains of the two smoothings in the frame of a crossing.
-/
import Canon.Lemmas.Diagram.Picture.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
# The chains of a smoothing

In the frame of a crossing the two smoothings are drawn by chains through four points at given
scales `k` on the two axes: `Q = (-k₁, 0)`, `B = (-k₁/2, 0)`, `P = (0, -k₂)` and `A = (0, k₂/2)`.
The `A`-smoothing runs `(-1, 0)`, `Q`, `A`, `(0, 1)` and `(0, -1)`, `P`, `B`, `(1, 0)`, the
`B`-smoothing `(-1, 0)`, `Q`, `P`, `(0, -1)` and `(1, 0)`, `B`, `A`, `(0, 1)`.

## Main definitions

* `Diagram.PD.joinPoints`, `Diagram.PD.chainSegs`, `Diagram.PD.IsScale`, `Diagram.PD.statePiece`,
  `Diagram.PD.stateShadow`.
-/

open Set

namespace Diagram

namespace PD

/-- The place, counted from the over dart, that a smoothing joins to a place. -/
def partner (b : Bool) (j : ZMod 4) : ZMod 4 :=
  if (decide (j = 0 ∨ j = 2) == b) = true then j + 1 else j - 1

/-- The inner points of the chain that starts at a corner. -/
noncomputable def joinPoints (k : ℝ × ℝ) (b : Bool) (j : ZMod 4) : List (ℝ × ℝ) :=
  bif b then
    (if j = 0 then [(-k.1, 0), (0, -k.2)] else if j = 1 then [(0, -k.2), (-k.1, 0)]
      else if j = 2 then [(-k.1 / 2, 0), (0, k.2 / 2)] else [(0, k.2 / 2), (-k.1 / 2, 0)])
  else
    (if j = 0 then [(-k.1, 0), (0, k.2 / 2)] else if j = 1 then [(0, -k.2), (-k.1 / 2, 0)]
      else if j = 2 then [(-k.1 / 2, 0), (0, -k.2)] else [(0, k.2 / 2), (-k.1, 0)])

/-- The chain that starts at a corner. -/
noncomputable def chain (k : ℝ × ℝ) (b : Bool) (j : ZMod 4) : List (ℝ × ℝ) :=
  cornerCoord j :: (joinPoints k b j ++ [cornerCoord (partner b j)])

/-- The segments of the chains of a smoothing. -/
noncomputable def chainSegs (k : ℝ × ℝ) (b : Bool) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  bif b then [((-1, 0), (-k.1, 0)), ((-k.1, 0), (0, -k.2)), ((0, -k.2), (0, -1)),
    ((1, 0), (-k.1 / 2, 0)), ((-k.1 / 2, 0), (0, k.2 / 2)), ((0, k.2 / 2), (0, 1))]
  else [((-1, 0), (-k.1, 0)), ((-k.1, 0), (0, k.2 / 2)), ((0, k.2 / 2), (0, 1)),
    ((0, -1), (0, -k.2)), ((0, -k.2), (-k.1 / 2, 0)), ((-k.1 / 2, 0), (1, 0))]

/-- Scales with which the chains of a smoothing lie inside the square. -/
def IsScale (k : ℝ × ℝ) : Prop :=
  k.1 ∈ Ioo (0 : ℝ) 1 ∧ k.2 ∈ Ioo (0 : ℝ) 1

variable (D : PD) (path : D.Dart → List (ℝ × ℝ)) (loops : List (List (ℝ × ℝ)))

/-- What a state draws at a crossing: the two diagonals, or the chains of a smoothing. -/
noncomputable def statePiece (c : D.Crossing) : Option (Bool × (ℝ × ℝ)) → Set (ℝ × ℝ)
  | none => D.frame path c '' (segSet (-1, 0) (1, 0) ∪ segSet (0, -1) (0, 1))
  | some (b, k) => {z | ∃ e ∈ chainSegs k b, z ∈ D.frame path c '' segSet e.1 e.2}

/-- The union of the steps of a picture. -/
def stepSet : Set (ℝ × ℝ) :=
  {z | ∃ p q, (D.threads path loops).Adj p q ∧ z ∈ segSet p q}

/-- What a state draws: the steps and, at each crossing, its piece. -/
noncomputable def stateShadow (s : D.Crossing → Option (Bool × (ℝ × ℝ))) : Set (ℝ × ℝ) :=
  D.stepSet path loops ∪ ⋃ c, D.statePiece path c (s c)

variable {D} {path} {loops}

theorem zmod_four (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 :=
  (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j

/-- The smoothing of a crossing, counted from the over dart. -/
theorem smooth_eq_partner (c : D.Crossing) (b : Bool) (i : ZMod 4) :
    D.smooth (fun _ => b) (c, i) = (c, D.overIndex c + partner b (i - D.overIndex c)) := by
  have key : ∀ (o b : Bool) (i : ZMod 4),
      (if (decide (i = 1 ∨ i = 3) == o) = b then i + 1 else i - 1) =
        (if o = true then 1 else 0) + partner b (i - if o = true then 1 else 0) := by
    unfold partner
    decide
  show (if D.isOver (c, i) = b then (c, i + 1) else (c, i - 1)) = _
  rw [D.isOver_eq c i, overIndex, ← key (D.oddOver c) b i]
  split <;> rfl

section

variable {k : ℝ × ℝ}

theorem joinPoints_values :
    joinPoints k false 0 = [(-k.1, 0), (0, k.2 / 2)] ∧
      joinPoints k false 1 = [(0, -k.2), (-k.1 / 2, 0)] ∧
      joinPoints k false 2 = [(-k.1 / 2, 0), (0, -k.2)] ∧
      joinPoints k false 3 = [(0, k.2 / 2), (-k.1, 0)] ∧
      joinPoints k true 0 = [(-k.1, 0), (0, -k.2)] ∧
      joinPoints k true 1 = [(0, -k.2), (-k.1, 0)] ∧
      joinPoints k true 2 = [(-k.1 / 2, 0), (0, k.2 / 2)] ∧
      joinPoints k true 3 = [(0, k.2 / 2), (-k.1 / 2, 0)] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem chain_values :
    chain k false 0 = [(-1, 0), (-k.1, 0), (0, k.2 / 2), (0, 1)] ∧
      chain k false 1 = [(0, -1), (0, -k.2), (-k.1 / 2, 0), (1, 0)] ∧
      chain k false 2 = [(1, 0), (-k.1 / 2, 0), (0, -k.2), (0, -1)] ∧
      chain k false 3 = [(0, 1), (0, k.2 / 2), (-k.1, 0), (-1, 0)] ∧
      chain k true 0 = [(-1, 0), (-k.1, 0), (0, -k.2), (0, -1)] ∧
      chain k true 1 = [(0, -1), (0, -k.2), (-k.1, 0), (-1, 0)] ∧
      chain k true 2 = [(1, 0), (-k.1 / 2, 0), (0, k.2 / 2), (0, 1)] ∧
      chain k true 3 = [(0, 1), (0, k.2 / 2), (-k.1 / 2, 0), (1, 0)] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable (hk : IsScale k)

include hk

theorem joinPoints_norm (b : Bool) (j : ZMod 4) {v : ℝ × ℝ} (hv : v ∈ joinPoints k b j) :
    |v.1| + |v.2| < 1 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hk
  obtain ⟨f0, f1, f2, f3, g0, g1, g2, g3⟩ := joinPoints_values (k := k)
  obtain rfl | rfl | rfl | rfl := zmod_four j <;> cases b <;>
    simp [f0, f1, f2, f3, g0, g1, g2, g3] at hv <;>
    rcases hv with rfl | rfl <;> simp [abs_div, abs_of_pos a1, abs_of_pos b1] <;> linarith

/-- The two chains of a smoothing from a corner and from the opposite one. -/
theorem joinPoints_nodup (b : Bool) (j : ZMod 4) :
    (joinPoints k b j).Nodup ∧ ∀ v ∈ joinPoints k b j, v ∉ joinPoints k b (j + 2) := by
  obtain ⟨⟨a1, -⟩, ⟨b1, -⟩⟩ := hk
  obtain ⟨f0, f1, f2, f3, g0, g1, g2, g3⟩ := joinPoints_values (k := k)
  have e1 : -k.1 ≠ -k.1 / 2 := by linarith
  have e2 : -k.2 ≠ k.2 / 2 := by linarith
  obtain rfl | rfl | rfl | rfl := zmod_four j <;>
    (first
      | rw [show (0 : ZMod 4) + 2 = 2 from rfl] | rw [show (1 : ZMod 4) + 2 = 3 from rfl]
      | rw [show (2 : ZMod 4) + 2 = 0 from rfl] | rw [show (3 : ZMod 4) + 2 = 1 from rfl]) <;>
    cases b <;>
    simp [f0, f1, f2, f3, g0, g1, g2, g3, a1.ne', b1.ne', e1, e2, e1.symm, e2.symm]

theorem chainSegs_norm (b : Bool) {e : (ℝ × ℝ) × (ℝ × ℝ)} (he : e ∈ chainSegs k b) :
    |e.1.1| + |e.1.2| ≤ 1 ∧ |e.2.1| + |e.2.2| ≤ 1 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hk
  cases b <;> simp [chainSegs] at he <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [abs_div, abs_of_pos a1, abs_of_pos b1] <;> (try constructor) <;> linarith

/-- A segment of a smoothing reaches a corner only at its ends. -/
theorem chainSegs_corner (b : Bool) {e : (ℝ × ℝ) × (ℝ × ℝ)} (he : e ∈ chainSegs k b) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {j : ZMod 4} (h : segPoint e.1 e.2 t = cornerCoord j) :
    t = 0 ∨ t = 1 := by
  by_contra hne
  push Not at hne
  have t0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne.1)
  have t1 : t < 1 := lt_of_le_of_ne ht.2 hne.2
  obtain ⟨n1, n2⟩ := chainSegs_norm hk b he
  have hin : |e.1.1| + |e.1.2| < 1 ∨ |e.2.1| + |e.2.2| < 1 := by
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hk
    cases b <;> simp [chainSegs] at he <;>
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | (left; simp [abs_div, abs_of_pos a1, abs_of_pos b1]; linarith)
        | (right; simp [abs_div, abs_of_pos a1, abs_of_pos b1]; linarith)
  have hl : |(cornerCoord j).1| + |(cornerCoord j).2| = 1 := cornerCoord_norm j
  rw [← h] at hl
  have e1 : (segPoint e.1 e.2 t).1 = (1 - t) * e.1.1 + t * e.2.1 := by simp [segPoint]; ring
  have e2 : (segPoint e.1 e.2 t).2 = (1 - t) * e.1.2 + t * e.2.2 := by simp [segPoint]; ring
  have hh : (1 - t) * (|e.1.1| + |e.1.2|) + t * (|e.2.1| + |e.2.2|) < 1 := by
    rcases hin with hin | hin
    · nlinarith
    · nlinarith
  have h0 : 0 ≤ 1 - t := by linarith
  have b1 := abs_add_le ((1 - t) * e.1.1) (t * e.2.1)
  have b2 := abs_add_le ((1 - t) * e.1.2) (t * e.2.2)
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_pos t0] at b1 b2
  rw [e1, e2] at hl
  linarith

/-- An inner point of a segment of a smoothing lies on no other one. -/
theorem chainSegs_interior (b : Bool) {e e' : (ℝ × ℝ) × (ℝ × ℝ)} (he : e ∈ chainSegs k b)
    (he' : e' ∈ chainSegs k b) {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : segPoint e.1 e.2 t = segPoint e'.1 e'.2 t') : e = e' := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hk
  obtain ⟨t0, t1⟩ := ht
  obtain ⟨u0, u1⟩ := ht'
  -- the products that bound the coordinates
  have p1 := mul_pos t0 a1
  have p2 := mul_pos (sub_pos.2 t1) a1
  have p3 := mul_pos t0 (sub_pos.2 a2)
  have p4 := mul_pos (sub_pos.2 t1) (sub_pos.2 a2)
  have p5 := mul_pos t0 b1
  have p6 := mul_pos (sub_pos.2 t1) b1
  have p7 := mul_pos t0 (sub_pos.2 b2)
  have p8 := mul_pos (sub_pos.2 t1) (sub_pos.2 b2)
  have q1 := mul_nonneg u0 a1.le
  have q2 := mul_nonneg (sub_nonneg.2 u1) a1.le
  have q3 := mul_nonneg u0 (sub_pos.2 a2).le
  have q4 := mul_nonneg (sub_nonneg.2 u1) (sub_pos.2 a2).le
  have q5 := mul_nonneg u0 b1.le
  have q6 := mul_nonneg (sub_nonneg.2 u1) b1.le
  have q7 := mul_nonneg u0 (sub_pos.2 b2).le
  have q8 := mul_nonneg (sub_nonneg.2 u1) (sub_pos.2 b2).le
  cases b <;> simp [chainSegs] at he he' <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | (simp only [segPoint, Prod.mk.injEq] at h
         exfalso
         linarith [h.1, h.2])
      | (simp only [segPoint, Prod.mk.injEq] at h
         exfalso
         nlinarith [h.1, h.2])

/-- Segments of a smoothing meet in their ends only. -/
theorem chainSegs_separated (b : Bool) {e e' : (ℝ × ℝ) × (ℝ × ℝ)} (he : e ∈ chainSegs k b)
    (he' : e' ∈ chainSegs k b) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : segPoint e.1 e.2 t = segPoint e'.1 e'.2 t') :
    e = e' ∨ (t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) := by
  by_cases hne : e = e'
  · exact Or.inl hne
  · refine Or.inr ⟨?_, ?_⟩ <;> by_contra hc <;> push Not at hc
    · exact hne (chainSegs_interior hk b he he'
        ⟨lt_of_le_of_ne ht.1 (Ne.symm hc.1), lt_of_le_of_ne ht.2 hc.2⟩ ht' h)
    · exact hne (chainSegs_interior hk b he' he
        ⟨lt_of_le_of_ne ht'.1 (Ne.symm hc.1), lt_of_le_of_ne ht'.2 hc.2⟩ ht h.symm).symm

omit hk in
/-- The steps of the two chains are the segments of the smoothing. -/
theorem consec_chain_iff (b : Bool) (j : ZMod 4) (P Q : ℝ × ℝ) :
    Consec (chain k b j) P Q ∨ Consec (chain k b (j + 2)) P Q ↔
      (P, Q) ∈ chainSegs k b ∨ (Q, P) ∈ chainSegs k b := by
  obtain ⟨f0, f1, f2, f3, g0, g1, g2, g3⟩ := chain_values (k := k)
  have k0 : Consec (chain k b 0) P Q ∨ Consec (chain k b 2) P Q ↔
      (P, Q) ∈ chainSegs k b ∨ (Q, P) ∈ chainSegs k b := by
    cases b <;> simp only [f0, f2, g0, g2, chainSegs, cond_true, cond_false, Consec,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] <;> constructor <;>
      simp only [or_imp] <;> and_intros <;> rintro ⟨rfl, rfl⟩ <;>
      simp only [true_or, or_true, and_self]
  have k1 : Consec (chain k b 1) P Q ∨ Consec (chain k b 3) P Q ↔
      (P, Q) ∈ chainSegs k b ∨ (Q, P) ∈ chainSegs k b := by
    cases b <;> simp only [f1, f3, g1, g3, chainSegs, cond_true, cond_false, Consec,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] <;> constructor <;>
      simp only [or_imp] <;> and_intros <;> rintro ⟨rfl, rfl⟩ <;>
      simp only [true_or, or_true, and_self]
  obtain rfl | rfl | rfl | rfl := zmod_four j
  · exact k0
  · exact k1
  · exact or_comm.trans k0
  · exact or_comm.trans k1

end

/-- The pieces with scales at most one lie in the parallelograms. -/
theorem statePiece_subset_box (c : D.Crossing) (o : Option (Bool × (ℝ × ℝ)))
    (hk : ∀ x, o = some x → IsScale x.2) : D.statePiece path c o ⊆ D.box path c 1 := by
  cases o with
  | none =>
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨v, ?_, rfl⟩
    rcases hv with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
      exact norm_segPoint_le ht (by norm_num) (by norm_num)
  | some x =>
    obtain ⟨b, k⟩ := x
    have hk := hk (b, k) rfl
    rintro _ ⟨e, he, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨_, norm_segPoint_le ht (chainSegs_norm hk b he).1 (chainSegs_norm hk b he).2, rfl⟩

end PD

end Diagram
