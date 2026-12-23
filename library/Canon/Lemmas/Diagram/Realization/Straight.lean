/-
A layered drawing of a code with integer corners is a drawing by straight segments in the plane.
-/
import Canon.Lemmas.Diagram.Realization.Drawing
import Canon.Lemmas.Diagram.Realization.Layers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# From layered drawings to drawings by straight segments

A layered drawing of a whole code (`Diagram.Realization.IsStateDrawing` for the state with all
crossings below an empty line) has integer corners, and each of its segments rises by one level.
Read in the real plane it is a drawing of the code by straight segments
(`Diagram.PD.IsDrawing`): two segments between different pairs of levels can only meet on a
level, hence in an end of both, and two segments between the same levels that do not cross, in
the combinatorial sense, meet at most in a common end.

* `Diagram.Realization.meet_rising`, `Diagram.Realization.meet_diagonal`: the two facts of plane
  geometry.
* `Diagram.Realization.IsStateDrawing.isDrawing`: the drawing by straight segments.
-/

namespace Diagram.Realization

open PD (segPoint)

/-- A point of the plane with integer coordinates, as a point of the real plane. -/
def realPoint (P : ℤ × ℤ) : ℝ × ℝ := ((P.1 : ℝ), (P.2 : ℝ))

/-- Different integer points are different points of the plane. -/
theorem realPoint_injective : Function.Injective realPoint := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  simp only [realPoint, Prod.mk.injEq, Int.cast_inj] at h
  rw [h.1, h.2]

/-- A segment run through backwards. -/
theorem segPoint_comm (P Q : ℝ × ℝ) (t : ℝ) : segPoint P Q t = segPoint Q P (1 - t) := by
  unfold segPoint
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- Two points on segments that rise from different levels to the next level are equal only if
both are ends of their segments. -/
theorem meet_levels {y y' : ℤ} (hne : y ≠ y') {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht' : t' ∈ Set.Icc (0 : ℝ) 1) (h : (y : ℝ) + t = y' + t') :
    (t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (y : ℝ) + 1 ≤ y' := by exact_mod_cast hlt
    exact ⟨Or.inr (by linarith [ht.2, ht'.1]), Or.inl (by linarith [ht.2, ht'.1])⟩
  · have h1 : (y' : ℝ) + 1 ≤ y := by exact_mod_cast hgt
    exact ⟨Or.inl (by linarith [ht.1, ht'.2]), Or.inr (by linarith [ht.1, ht'.2])⟩

/-- Two rising segments with integer ends that do not cross meet at most in a common end, unless
they are the same segment. -/
theorem meet_rising {P Q P' Q' : ℤ × ℤ} (hup : Q.2 = P.2 + 1) (hup' : Q'.2 = P'.2 + 1)
    (h1 : P.2 = P'.2 → P.1 < P'.1 → Q.1 ≤ Q'.1) (h2 : P.2 = P'.2 → P'.1 < P.1 → Q'.1 ≤ Q.1)
    {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht' : t' ∈ Set.Icc (0 : ℝ) 1)
    (heq : segPoint (realPoint P) (realPoint Q) t = segPoint (realPoint P') (realPoint Q') t') :
    (P = P' ∧ Q = Q') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1)) := by
  obtain ⟨x, y⟩ := P
  obtain ⟨x₁, y₁⟩ := Q
  obtain ⟨x', y'⟩ := P'
  obtain ⟨x₁', y₁'⟩ := Q'
  simp only at hup hup' h1 h2
  subst hup hup'
  simp only [segPoint, realPoint, Prod.mk.injEq] at heq
  obtain ⟨hx, hy⟩ := heq
  push_cast at hy
  have hy' : (y : ℝ) + t = y' + t' := by linarith
  by_cases hlev : y = y'
  · subst hlev
    have htt : t = t' := by linarith
    subst htt
    rcases lt_trichotomy x x' with hlt | rfl | hgt
    · have hq := h1 rfl hlt
      have hxr : (x : ℝ) < x' := by exact_mod_cast hlt
      have hqr : (x₁ : ℝ) ≤ x₁' := by exact_mod_cast hq
      have : t = 1 := by
        by_contra hne
        have ht1 : t < 1 := lt_of_le_of_ne ht.2 hne
        nlinarith [mul_pos (sub_pos.2 ht1) (sub_pos.2 hxr), mul_nonneg ht.1 (sub_nonneg.2 hqr)]
      exact Or.inr ⟨Or.inr this, Or.inr this⟩
    · have h0 : t * ((x₁ : ℝ) - x₁') = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h0 | h0
      · exact Or.inr ⟨Or.inl h0, Or.inl h0⟩
      · have : x₁ = x₁' := by exact_mod_cast sub_eq_zero.1 h0
        subst this
        exact Or.inl ⟨rfl, rfl⟩
    · have hq := h2 rfl hgt
      have hxr : (x' : ℝ) < x := by exact_mod_cast hgt
      have hqr : (x₁' : ℝ) ≤ x₁ := by exact_mod_cast hq
      have : t = 1 := by
        by_contra hne
        have ht1 : t < 1 := lt_of_le_of_ne ht.2 hne
        nlinarith [mul_pos (sub_pos.2 ht1) (sub_pos.2 hxr), mul_nonneg ht.1 (sub_nonneg.2 hqr)]
      exact Or.inr ⟨Or.inr this, Or.inr this⟩
  · exact Or.inr (meet_levels hlev ht ht' hy')

/-- A rising segment with integer ends that passes beside the square of a crossing meets a
diagonal of the square at most in a common end. -/
theorem meet_diagonal {P Q B T : ℤ × ℤ} {x h : ℤ} (hup : Q.2 = P.2 + 1)
    (hbes : P.2 = h → (P.1 < x ∧ Q.1 ≤ x) ∨ (x + 2 < P.1 ∧ x + 2 ≤ Q.1))
    (hB : (B = (x, h) ∧ T = (x + 2, h + 1)) ∨ (B = (x + 2, h) ∧ T = (x, h + 1)))
    {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht' : t' ∈ Set.Icc (0 : ℝ) 1)
    (heq : segPoint (realPoint P) (realPoint Q) t = segPoint (realPoint B) (realPoint T) t') :
    (t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) := by
  obtain ⟨px, py⟩ := P
  obtain ⟨qx, qy⟩ := Q
  simp only at hup hbes
  subst hup
  have key : ∀ bx tx : ℤ, x ≤ bx → bx ≤ x + 2 → x ≤ tx → tx ≤ x + 2 →
      segPoint (realPoint (px, py)) (realPoint (qx, py + 1)) t =
        segPoint (realPoint (bx, h)) (realPoint (tx, h + 1)) t' →
      (t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) := by
    intro bx tx hb1 hb2 ht1 ht2 heq
    simp only [segPoint, realPoint, Prod.mk.injEq] at heq
    obtain ⟨hx, hy⟩ := heq
    push_cast at hy
    have hy' : (py : ℝ) + t = h + t' := by linarith
    by_cases hlev : py = h
    · subst hlev
      have htt : t = t' := by linarith
      subst htt
      have hb1r : (x : ℝ) ≤ bx := by exact_mod_cast hb1
      have hb2r : (bx : ℝ) ≤ x + 2 := by exact_mod_cast hb2
      have ht1r : (x : ℝ) ≤ tx := by exact_mod_cast ht1
      have ht2r : (tx : ℝ) ≤ x + 2 := by exact_mod_cast ht2
      have : t = 1 := by
        by_contra hne
        have hlt : t < 1 := lt_of_le_of_ne ht.2 hne
        rcases hbes rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1r : (px : ℝ) < x := by exact_mod_cast h1
          have h2r : (qx : ℝ) ≤ x := by exact_mod_cast h2
          nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h1r), mul_nonneg ht.1 (sub_nonneg.2 h2r),
            mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hb1r),
            mul_nonneg ht.1 (sub_nonneg.2 ht1r)]
        · have h1r : (x : ℝ) + 2 < px := by exact_mod_cast h1
          have h2r : (x : ℝ) + 2 ≤ qx := by exact_mod_cast h2
          nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h1r), mul_nonneg ht.1 (sub_nonneg.2 h2r),
            mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hb2r),
            mul_nonneg ht.1 (sub_nonneg.2 ht2r)]
      exact ⟨Or.inr this, Or.inr this⟩
    · exact meet_levels hlev ht ht' hy'
  rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key x (x + 2) le_rfl (by omega) (by omega) le_rfl heq
  · exact key (x + 2) x (by omega) le_rfl le_rfl (by omega) heq

/-- The parameter of a point of a segment run through backwards is an end if the parameter of
the point is. -/
theorem end_of_flip {t : ℝ} (h : 1 - t = 0 ∨ 1 - t = 1) : t = 0 ∨ t = 1 := by
  rcases h with h | h
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

/-- With a parameter between `0` and `1`, so is the parameter of the segment run through
backwards. -/
theorem flip_mem_Icc {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 1) : 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 h.2, by linarith [h.1]⟩

/-- Two members of a list at consecutive places are consecutive members. -/
theorem pair_infix_getElem {α : Type*} (l : List α) (r : ℕ) (hr : r + 1 < l.length) :
    [l[r], l[r + 1]] <:+: l := by
  refine ⟨l.take r, l.drop (r + 2), ?_⟩
  rw [List.append_assoc]
  change l.take r ++ (l[r] :: l[r + 1] :: l.drop (r + 2)) = l
  rw [← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons, List.take_append_drop]

/-- The first point of a list of integer points, as a point of the real plane. -/
theorem headI_map_realPoint {l : List (ℤ × ℤ)} {a : ℤ × ℤ} (h : l.head? = some a) :
    (l.map realPoint).headI = realPoint a := by
  rcases l with - | ⟨b, l⟩
  · simp at h
  · simp only [List.head?_cons, Option.some.injEq] at h
    rw [h]
    rfl

/-- A parallelogram given by its corners from any of them on: the square of a crossing, the
ends of whose darts are met counterclockwise. -/
theorem parallelogram_of_turn (S : ZMod 4 → ℝ × ℝ) (t : ZMod 4) (x y : ℝ)
    (h1 : S (t + 1) = (x, y)) (h2 : S (t + 2) = (x + 2, y)) (h3 : S (t + 3) = (x + 2, y + 1))
    (h0 : S t = (x, y + 1)) :
    S 0 + S 2 = S 1 + S 3 ∧
      0 < ((S 0).1 - (S 2).1) * ((S 1).2 - (S 3).2) -
        ((S 0).2 - (S 2).2) * ((S 1).1 - (S 3).1) := by
  rcases zmod4_eq t with rfl | rfl | rfl | rfl
  · have e1 : S 1 = (x, y) := h1
    have e2 : S 2 = (x + 2, y) := h2
    have e3 : S 3 = (x + 2, y + 1) := h3
    rw [h0, e1, e2, e3]
    refine ⟨Prod.ext ?_ ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring_nf
    norm_num
  · have e1 : S 2 = (x, y) := h1
    have e2 : S 3 = (x + 2, y) := h2
    have e3 : S 0 = (x + 2, y + 1) := h3
    rw [h0, e1, e2, e3]
    refine ⟨Prod.ext ?_ ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring_nf
    norm_num
  · have e1 : S 3 = (x, y) := h1
    have e2 : S 0 = (x + 2, y) := h2
    have e3 : S 1 = (x + 2, y + 1) := h3
    rw [h0, e1, e2, e3]
    refine ⟨Prod.ext ?_ ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring_nf
    norm_num
  · have e1 : S 0 = (x, y) := h1
    have e2 : S 1 = (x + 2, y) := h2
    have e3 : S 2 = (x + 2, y + 1) := h3
    rw [h0, e1, e2, e3]
    refine ⟨Prod.ext ?_ ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring_nf
    norm_num

section Layered

variable {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {A : Finset (Fin n)}
  {L : List (Fin n × ZMod 4)} {H : ℤ} {path : Fin n × ZMod 4 → List (ℤ × ℤ)}
  {corner : Fin n → ℤ × ℤ} {turn : Fin n → ZMod 4}

/-- Two segments of a layered drawing meet at most in a common end, unless they are the same
segment, possibly run through in opposite directions. -/
theorem IsStateDrawing.meet_seg (h : IsStateDrawing edge A L H path corner turn)
    {d d' : Fin n × ZMod 4} {P Q P' Q' : ℤ × ℤ} (hi : [P, Q] <:+: path d)
    (hi' : [P', Q'] <:+: path d') {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht' : t' ∈ Set.Icc (0 : ℝ) 1)
    (heq : segPoint (realPoint P) (realPoint Q) t = segPoint (realPoint P') (realPoint Q') t') :
    (P = P' ∧ Q = Q') ∨ (P = Q' ∧ Q = P') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1)) := by
  have hinf : ∀ (d : Fin n × ZMod 4) (P Q : ℤ × ℤ), [P, Q] <:+: path d →
      [Q, P] <:+: path (edge d) := by
    intro d P Q hPQ
    rw [h.path_edge, pair_infix_reverse]
    exact hPQ
  have key : ∀ (d d' : Fin n × ZMod 4) (P Q P' Q' : ℤ × ℤ) (t t' : ℝ), [P, Q] <:+: path d →
      [P', Q'] <:+: path d' → Q.2 = P.2 + 1 → Q'.2 = P'.2 + 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      t' ∈ Set.Icc (0 : ℝ) 1 →
      segPoint (realPoint P) (realPoint Q) t = segPoint (realPoint P') (realPoint Q') t' →
      (P = P' ∧ Q = Q') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1)) :=
    fun d d' P Q P' Q' t t' hi hi' hup hup' ht ht' heq =>
      meet_rising hup hup' (fun hl hlt => h.noncross d d' P Q P' Q' hi hi' hup hup' hl hlt)
        (fun hl hlt => h.noncross d' d P' Q' P Q hi' hi hup' hup hl.symm hlt) ht ht' heq
  rcases h.step d P Q hi with hup | hdn <;> rcases h.step d' P' Q' hi' with hup' | hdn'
  · rcases key d d' P Q P' Q' t t' hi hi' hup hup' ht ht' heq with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
  · rw [segPoint_comm (realPoint P') (realPoint Q') t'] at heq
    rcases key d (edge d') P Q Q' P' t (1 - t') hi (hinf d' P' Q' hi') hup hdn' ht
      (flip_mem_Icc ht') heq with e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨e.1, end_of_flip e.2⟩)
  · rw [segPoint_comm (realPoint P) (realPoint Q) t] at heq
    rcases key (edge d) d' Q P P' Q' (1 - t) t' (hinf d P Q hi) hi' hdn hup' (flip_mem_Icc ht)
      ht' heq with e | e
    · exact Or.inr (Or.inl ⟨e.2, e.1⟩)
    · exact Or.inr (Or.inr ⟨end_of_flip e.1, e.2⟩)
  · rw [segPoint_comm (realPoint P) (realPoint Q) t,
      segPoint_comm (realPoint P') (realPoint Q') t'] at heq
    rcases key (edge d) (edge d') Q P Q' P' (1 - t) (1 - t') (hinf d P Q hi) (hinf d' P' Q' hi')
      hdn hdn' (flip_mem_Icc ht) (flip_mem_Icc ht') heq with e | e
    · exact Or.inl ⟨e.2, e.1⟩
    · exact Or.inr (Or.inr ⟨end_of_flip e.1, end_of_flip e.2⟩)

/-- A segment of a layered drawing meets a diagonal of the square of a crossing at most in a
common end. -/
theorem IsStateDrawing.meet_seg_diagonal (h : IsStateDrawing edge A L H path corner turn)
    {d : Fin n × ZMod 4} {P Q : ℤ × ℤ} (hi : [P, Q] <:+: path d) {c : Fin n} (hc : c ∈ A)
    {B T : ℤ × ℤ}
    (hB : (B = ((corner c).1, (corner c).2) ∧ T = ((corner c).1 + 2, (corner c).2 + 1)) ∨
      (B = ((corner c).1 + 2, (corner c).2) ∧ T = ((corner c).1, (corner c).2 + 1)))
    {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht' : t' ∈ Set.Icc (0 : ℝ) 1)
    (heq : segPoint (realPoint P) (realPoint Q) t = segPoint (realPoint B) (realPoint T) t') :
    (t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) := by
  rcases h.step d P Q hi with hup | hdn
  · exact meet_diagonal hup (fun hl => h.beside c hc d P Q hi hup hl) hB ht ht' heq
  · rw [segPoint_comm (realPoint P) (realPoint Q) t] at heq
    have hi' : [Q, P] <:+: path (edge d) := by
      rw [h.path_edge, pair_infix_reverse]
      exact hi
    have := meet_diagonal hdn (fun hl => h.beside c hc (edge d) Q P hi' hdn hl) hB
      (flip_mem_Icc ht) ht' heq
    exact ⟨end_of_flip this.1, this.2⟩

/-- The ends of two opposite darts of a crossing are the ends of a diagonal of its square. -/
theorem IsStateDrawing.exists_diagonal (h : IsStateDrawing edge A L H path corner turn)
    {c : Fin n} (hc : c ∈ A) (j : ZMod 4) :
    ∃ B T : ℤ × ℤ,
      ((B = ((corner c).1, (corner c).2) ∧ T = ((corner c).1 + 2, (corner c).2 + 1)) ∨
        (B = ((corner c).1 + 2, (corner c).2) ∧ T = ((corner c).1, (corner c).2 + 1))) ∧
      (((path (c, j)).head? = some B ∧ (path (c, j + 2)).head? = some T) ∨
        ((path (c, j)).head? = some T ∧ (path (c, j + 2)).head? = some B)) := by
  obtain ⟨h1, h2, h3, h0⟩ := h.corner_eq c hc
  have e1 : ∀ t : ZMod 4, t + 2 + 2 = t := by decide
  have e2 : ∀ t : ZMod 4, t + 3 + 2 = t + 1 := by decide
  have e3 : ∀ t : ZMod 4, t + 1 + 2 = t + 3 := by decide
  have hj : j = turn c ∨ j = turn c + 1 ∨ j = turn c + 2 ∨ j = turn c + 3 := by
    by_cases hjt : j = turn c
    · exact Or.inl hjt
    · exact Or.inr (zmod4_ne hjt)
  rcases hj with rfl | rfl | rfl | rfl
  · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨h0, h2⟩⟩
  · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨h1, by rw [e3]; exact h3⟩⟩
  · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨h2, by rw [e1]; exact h0⟩⟩
  · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨h3, by rw [e2]; exact h1⟩⟩

end Layered

/-- A layered drawing of a whole code, with its integer points read as points of the real plane,
is a drawing of the code by straight segments. -/
theorem IsStateDrawing.isDrawing (D : PD) {H : ℤ} {path : D.Dart → List (ℤ × ℤ)}
    {corner : D.Crossing → ℤ × ℤ} {turn : D.Crossing → ZMod 4}
    (h : IsStateDrawing D.edge Finset.univ [] H path corner turn) :
    D.IsDrawing fun d => (path d).map realPoint := by
  have hlen : ∀ d : D.Dart, ((path d).map realPoint).length = (path d).length :=
    fun d => List.length_map _
  have hget : ∀ (d : D.Dart) (r : ℕ) (hr : r < ((path d).map realPoint).length),
      ((path d).map realPoint)[r] = realPoint ((path d)[r]'(by rwa [hlen] at hr)) :=
    fun d r hr => List.getElem_map _
  have hinfix : ∀ (d : D.Dart) (r : ℕ) (hr : r + 1 < ((path d).map realPoint).length),
      [(path d)[r]'(by rw [hlen] at hr; omega), (path d)[r + 1]'(by rwa [hlen] at hr)] <:+:
        path d := fun d r hr => pair_infix_getElem _ r (by rwa [hlen] at hr)
  have hlen' : ∀ d : D.Dart, (path (D.edge d)).length = (path d).length := fun d => by
    rw [h.path_edge, List.length_reverse]
  have hrev : ∀ (d : D.Dart) (r : ℕ) (hr : r < (path (D.edge d)).length),
      (path (D.edge d))[r] = (path d)[(path d).length - 1 - r]'(by
        rw [hlen'] at hr; omega) := by
    intro d r hr
    rw [List.getElem_of_eq (h.path_edge d), List.getElem_reverse]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    rw [hlen]
    exact h.two_le_length d (Or.inl (Finset.mem_univ _))
  · intro d
    exact (congrArg (List.map realPoint) (h.path_edge d)).trans List.map_reverse
  · intro c
    obtain ⟨h1, h2, h3, h0⟩ := h.corner_eq c (Finset.mem_univ c)
    exact (parallelogram_of_turn (fun j => ((path (c, j)).map realPoint).headI) (turn c)
      (corner c).1 (corner c).2 (headI_map_realPoint h1)
      ((headI_map_realPoint h2).trans (by simp [realPoint]))
      ((headI_map_realPoint h3).trans (by simp [realPoint]))
      ((headI_map_realPoint h0).trans (by simp [realPoint]))).1
  · intro c
    obtain ⟨h1, h2, h3, h0⟩ := h.corner_eq c (Finset.mem_univ c)
    exact (parallelogram_of_turn (fun j => ((path (c, j)).map realPoint).headI) (turn c)
      (corner c).1 (corner c).2 (headI_map_realPoint h1)
      ((headI_map_realPoint h2).trans (by simp [realPoint]))
      ((headI_map_realPoint h3).trans (by simp [realPoint]))
      ((headI_map_realPoint h0).trans (by simp [realPoint]))).2
  · intro d d' r r' hr hr' heq
    rw [hget, hget] at heq
    have hPP := realPoint_injective heq
    rw [hlen] at hr hr' ⊢
    rcases h.mem_inj d d' _ (List.getElem_mem _) (by rw [hPP]; exact List.getElem_mem _) with
      rfl | rfl
    · exact Or.inl ⟨rfl, ((h.nodup d').getElem_inj_iff.1 hPP).symm⟩
    · refine Or.inr ⟨rfl, ?_⟩
      rw [hrev] at hPP
      have := (h.nodup d).getElem_inj_iff.1 hPP
      rw [hlen'] at hr'
      omega
  · intro d d' r r' hr hr' t t' ht ht' heq
    rw [hget, hget, hget, hget] at heq
    have hi := hinfix d r hr
    have hi' := hinfix d' r' hr'
    rw [hlen] at hr hr' ⊢
    rcases h.meet_seg hi hi' ht ht' heq with ⟨e1, e2⟩ | ⟨e1, e2⟩ | e
    · rcases h.mem_inj d d' _ (List.getElem_mem _) (by rw [e1]; exact List.getElem_mem _) with
        rfl | rfl
      · exact Or.inl ⟨rfl, ((h.nodup d').getElem_inj_iff.1 e1).symm⟩
      · exfalso
        rw [hrev] at e1 e2
        have a := (h.nodup d).getElem_inj_iff.1 e1
        have b := (h.nodup d).getElem_inj_iff.1 e2
        rw [hlen'] at hr'
        omega
    · rcases h.mem_inj d d' _ (List.getElem_mem _) (by rw [e1]; exact List.getElem_mem _) with
        rfl | rfl
      · exfalso
        have a := (h.nodup d').getElem_inj_iff.1 e1
        have b := (h.nodup d').getElem_inj_iff.1 e2
        omega
      · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
        rw [hrev] at e1
        have a := (h.nodup d).getElem_inj_iff.1 e1
        rw [hlen'] at hr'
        omega
    · exact Or.inr (Or.inr e)
  · intro d r hr e t t' ht ht' heq
    obtain ⟨c, j⟩ := e
    rw [hget, hget] at heq
    have hi := hinfix d r hr
    obtain ⟨B, T, hBT, hh⟩ := h.exists_diagonal (Finset.mem_univ c) j
    change segPoint _ _ t = segPoint ((path (c, j)).map realPoint).headI
      ((path (c, j + 2)).map realPoint).headI t' at heq
    rcases hh with ⟨hb, hT⟩ | ⟨hT, hb⟩
    · rw [headI_map_realPoint hb, headI_map_realPoint hT] at heq
      exact h.meet_seg_diagonal hi (Finset.mem_univ c) hBT ht ht' heq
    · rw [headI_map_realPoint hT, headI_map_realPoint hb, segPoint_comm (realPoint T)] at heq
      have := h.meet_seg_diagonal hi (Finset.mem_univ c) hBT ht (flip_mem_Icc ht') heq
      exact ⟨this.1, end_of_flip this.2⟩
  · intro e e' t t' ht ht' heq
    obtain ⟨c, j⟩ := e
    obtain ⟨c', j'⟩ := e'
    by_cases hcc : c' = c
    · exact Or.inl hcc
    right
    have key : ∀ (c : D.Crossing) (j : ZMod 4) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        ∃ u ∈ Set.Icc (0 : ℝ) 1, (segPoint ((path (c, j)).map realPoint).headI
          ((path (c, j + 2)).map realPoint).headI t).2 = ((corner c).2 : ℝ) + u ∧
          ((u = 0 ∨ u = 1) → (t = 0 ∨ t = 1)) := by
      intro c j t ht
      obtain ⟨B, T, hBT, hh⟩ := h.exists_diagonal (Finset.mem_univ c) j
      rcases hh with ⟨hb, hT⟩ | ⟨hT, hb⟩
      · refine ⟨t, ht, ?_, id⟩
        rw [headI_map_realPoint hb, headI_map_realPoint hT]
        rcases hBT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [segPoint, realPoint]
      · refine ⟨1 - t, flip_mem_Icc ht, ?_, end_of_flip⟩
        rw [headI_map_realPoint hb, headI_map_realPoint hT]
        rcases hBT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [segPoint, realPoint] <;> ring
    obtain ⟨u, hu, e1, e2⟩ := key c j t ht
    obtain ⟨u', hu', e1', e2'⟩ := key c' j' t' ht'
    have hlev : (corner c).2 ≠ (corner c').2 := fun hl =>
      hcc (h.corner_inj c (Finset.mem_univ c) c' (Finset.mem_univ c') hl).symm
    have := meet_levels hlev hu hu' (by
      rw [← e1, ← e1']
      exact congrArg Prod.snd heq)
    exact ⟨e2 this.1, e2' this.2⟩

end Diagram.Realization
