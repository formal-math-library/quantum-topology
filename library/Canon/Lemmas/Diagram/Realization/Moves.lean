/-
The three moves of the sweep, drawn: a layered drawing of every sweepable state.
-/
import Canon.Lemmas.Diagram.Realization.Layers
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Drawing the moves of the sweep

Every state that can be built up from the empty state by the three moves of the sweep
(`Diagram.Realization.Sweepable`) has a layered drawing (`Diagram.Realization.IsStateDrawing`):
each move extends the drawing upwards by one or two layers.

* `Diagram.Realization.IsStateDrawing.cup`: two new neighbours on the line, joined by a cup, one
  layer: the darts on the right move two places to the right.
* `Diagram.Realization.IsStateDrawing.cross`: a crossing set on three neighbours of the line,
  two layers: in the first the first two darts end at the lower corners of the square of the
  crossing and the third turns inwards to its upper right corner; in the second the fourth dart
  of the crossing goes up from the upper left corner and the darts on the right move two places
  to the left.
* `Diagram.Realization.IsStateDrawing.root`: a crossing set on a line of four darts, one layer.
* `Diagram.Realization.Sweepable.exists_isStateDrawing`: the induction.
-/

namespace Diagram.Realization

variable {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4}

/-- The empty state is drawn by no paths. -/
theorem isStateDrawing_nil (edge : Fin n × ZMod 4 → Fin n × ZMod 4) :
    IsStateDrawing edge ∅ [] 0 (fun _ => []) (fun _ => (0, 0)) (fun _ => 0) where
  path_eq_nil := fun _ _ => rfl
  two_le_length := fun d hd => by
    rcases hd with h | h
    · simp at h
    · simp at h
  path_edge := fun _ => rfl
  head_line := fun j hj => by simp at hj
  level_le := fun _ P hP => by simp at hP
  even_of_level := fun _ P hP => by simp at hP
  step := fun _ P Q h => absurd h (pair_infix_nil P Q)
  nodup := fun _ => List.nodup_nil
  mem_inj := fun _ _ P hP => by simp at hP
  corner_eq := fun c hc => by simp at hc
  corner_inj := fun c hc => by simp at hc
  noncross := fun _ _ P Q _ _ h => absurd h (pair_infix_nil P Q)
  beside := fun c hc => by simp at hc

section Helpers

variable {path pre : Fin n × ZMod 4 → List (ℤ × ℤ)}

/-- A dart without old path and without new parts has no extended path. -/
theorem extendPath_eq_nil {d : Fin n × ZMod 4} (h1 : path d = []) (h2 : pre d = [])
    (h3 : pre (edge d) = []) : extendPath edge path pre d = [] := by
  unfold extendPath
  rw [h1, h2, h3]
  rfl

/-- The extended path is at least as long as the old path. -/
theorem length_le_extendPath (d : Fin n × ZMod 4) :
    (path d).length ≤ (extendPath edge path pre d).length := by
  unfold extendPath
  rw [List.length_append, List.length_append]
  omega

/-- The extended path is at least as long as the new first part. -/
theorem length_pre_le_extendPath (d : Fin n × ZMod 4) :
    (pre d).length ≤ (extendPath edge path pre d).length := by
  unfold extendPath
  rw [List.length_append, List.length_append]
  omega

/-- The extended path is at least as long as the new last part. -/
theorem length_pre_edge_le_extendPath (d : Fin n × ZMod 4) :
    (pre (edge d)).length ≤ (extendPath edge path pre d).length := by
  unfold extendPath
  rw [List.length_append, List.length_append, List.length_reverse]
  omega

/-- The extended path starts with the new first part, if there is one. -/
theorem head?_extendPath_of_ne_nil {d : Fin n × ZMod 4} (h : pre d ≠ []) :
    (extendPath edge path pre d).head? = (pre d).head? := by
  unfold extendPath
  rw [List.append_assoc, List.head?_append_of_ne_nil _ h]

/-- The extended path starts like the old path, if there is no new first part. -/
theorem head?_extendPath_of_eq_nil {d : Fin n × ZMod 4} (h : pre d = []) (h' : path d ≠ []) :
    (extendPath edge path pre d).head? = (path d).head? := by
  unfold extendPath
  rw [h, List.nil_append, List.head?_append_of_ne_nil _ h']

end Helpers

/-! ### A crossing set on a line of four darts -/

/-- The new parts of the paths when a crossing is set on a line of four darts: the first and the
last dart turn inwards to the upper corners of the square of the crossing, the two middle darts
end where they are, at its lower corners. -/
def rootPre (H : ℤ) (j : ℕ) : List (ℤ × ℤ) :=
  if j = 0 then [(2, H + 1)] else if j = 3 then [(4, H + 1)] else []

/-- The new segments when a crossing is set on a line of four darts. -/
theorem newSeg_root {H : ℤ} {P Q : ℤ × ℤ} (h : NewSeg 4 H (rootPre H) [] P Q) :
    (P = (2, H + 1) ∧ Q = (0, H)) ∨ (P = (4, H + 1) ∧ Q = (6, H)) := by
  rcases h with ⟨j, hj, h⟩ | h
  · interval_cases j
    · left
      simpa [rootPre, pair_infix_cons_cons, pair_infix_singleton] using h
    · simp [rootPre, pair_infix_singleton] at h
    · simp [rootPre, pair_infix_singleton] at h
    · right
      simpa [rootPre, pair_infix_cons_cons, pair_infix_singleton] using h
  · exact absurd h (pair_infix_nil P Q)

/-- The rising new segments when a crossing is set on a line of four darts. -/
theorem newSeg_root_up {H : ℤ} {P Q : ℤ × ℤ}
    (h : NewSeg 4 H (rootPre H) [] P Q ∨ NewSeg 4 H (rootPre H) [] Q P) (hup : Q.2 = P.2 + 1) :
    (P = (0, H) ∧ Q = (2, H + 1)) ∨ (P = (6, H) ∧ Q = (4, H + 1)) := by
  rcases h with h | h
  · rcases newSeg_root h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hup <;> omega
  · rcases newSeg_root h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- A drawing of a state whose line consists of the four darts of a crossing is extended to a
drawing of the state in which this crossing lies below an empty line. -/
theorem IsStateDrawing.root {A : Finset (Fin n)} (hs : IsState edge A [])
    (hee : ∀ d, edge (edge d) = d) (hne : ∀ d, edge d ≠ d) {c : Fin n} (hc : c ∈ A) {H : ℤ}
    {path : Fin n × ZMod 4 → List (ℤ × ℤ)} {corner : Fin n → ℤ × ℤ} {turn : Fin n → ZMod 4}
    (hd : IsStateDrawing edge (A.erase c) [(c, 0), (c, 1), (c, 2), (c, 3)] H path corner turn) :
    IsStateDrawing edge A [] (H + 1)
      (extendPath edge path (preOf [(c, 0), (c, 1), (c, 2), (c, 3)] (rootPre H) (c, 0) []))
      (Function.update corner c (2, H)) (Function.update turn c 0) := by
  have hs' := hs.root hc
  have hpre : ∀ (j : ℕ) (hj : j < 4),
      preOf [(c, 0), (c, 1), (c, 2), (c, 3)] (rootPre H) (c, 0) []
        ([(c, (0 : ZMod 4)), (c, 1), (c, 2), (c, 3)][j]) = rootPre H j :=
    fun j hj => preOf_getElem hs'.nodup _ _ _ j hj
  have hpre0 : preOf [(c, 0), (c, 1), (c, 2), (c, 3)] (rootPre H) (c, 0) [] (c, 0) =
      [(2, H + 1)] := hpre 0 (by norm_num)
  have hpre1 : preOf [(c, 0), (c, 1), (c, 2), (c, 3)] (rootPre H) (c, 0) [] (c, 1) = [] :=
    hpre 1 (by norm_num)
  have hpre2 : preOf [(c, 0), (c, 1), (c, 2), (c, 3)] (rootPre H) (c, 0) [] (c, 2) = [] :=
    hpre 2 (by norm_num)
  have hpre3 : preOf [(c, 0), (c, 1), (c, 2), (c, 3)] (rootPre H) (c, 0) [] (c, 3) =
      [(4, H + 1)] := hpre 3 (by norm_num)
  have hpreN : ∀ d : Fin n × ZMod 4, d.1 ≠ c →
      preOf [(c, 0), (c, 1), (c, 2), (c, 3)] (rootPre H) (c, 0) [] d = [] := by
    intro d hdc
    rw [preOf_of_notMem _ _ _ (fun h => hdc ((mem_darts_iff c d).1 h))]
    split_ifs <;> rfl
  have hact : ∀ d, Active A [] d ↔ Active (A.erase c) [(c, 0), (c, 1), (c, 2), (c, 3)] d :=
    fun d => (active_root hc d).symm
  have hne1 : path (c, 1) ≠ [] := fun h => by
    have := hd.two_le_length (c, 1) (Or.inr (by simp))
    rw [h] at this
    simp at this
  have hne2 : path (c, 2) ≠ [] := fun h => by
    have := hd.two_le_length (c, 2) (Or.inr (by simp))
    rw [h] at this
    simp at this
  refine hd.extend hs' hee hne (rootPre H) (c, 0) [] c (fun h => absurd rfl h) (by omega)
    ?_ ?_ ?_ List.nodup_nil ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j hj P hP
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp [rootPre] at hP
    · subst hP
      simp
    · subst hP
      simp
  · intro P hP
    simp at hP
  · intro j hj
    unfold rootPre
    split_ifs <;> simp
  · intro j hj j' hj' P hP hP'
    simp only [List.length_cons, List.length_nil] at hj hj'
    interval_cases j <;> interval_cases j' <;> simp [rootPre] at hP hP' ⊢
    · rw [hP] at hP'
      simp at hP'
    · rw [hP] at hP'
      simp at hP'
  · intro j hj P hP
    simp
  · intro P Q h
    rcases newSeg_root h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · intro P Q P' Q' h h' hup hup' hlev hlt
    rcases newSeg_root_up h hup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases newSeg_root_up h' hup' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hlt ⊢
  · intro d hdn
    have h1 : ¬ Active (A.erase c) [(c, 0), (c, 1), (c, 2), (c, 3)] d := fun h => hdn ((hact d).2 h)
    have h2 : ¬ Active (A.erase c) [(c, 0), (c, 1), (c, 2), (c, 3)] (edge d) := fun h => h1 (by
      have := hs'.active_edge _ h
      rwa [hee] at this)
    have h3 : ∀ d, ¬ Active (A.erase c) [(c, 0), (c, 1), (c, 2), (c, 3)] d → d.1 ≠ c :=
      fun d h h' => h (Or.inr ((mem_darts_iff c d).2 h'))
    exact extendPath_eq_nil (hd.path_eq_nil d h1) (hpreN d (h3 d h1)) (hpreN _ (h3 _ h2))
  · intro d hda
    exact (hd.two_le_length d ((hact d).1 hda)).trans (length_le_extendPath d)
  · intro j hj
    simp at hj
  · intro c' hc'
    by_cases hcc : c' = c
    · subst hcc
      right
      refine ⟨rfl, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp
      · rw [Function.update_self, Function.update_self, zero_add,
          head?_extendPath_of_eq_nil hpre1 hne1]
        exact hd.head_line 1 (by norm_num)
      · rw [Function.update_self, Function.update_self, zero_add,
          head?_extendPath_of_eq_nil hpre2 hne2]
        exact hd.head_line 2 (by norm_num)
      · rw [Function.update_self, Function.update_self, zero_add,
          head?_extendPath_of_ne_nil (by rw [hpre3]; simp), hpre3]
        norm_num
      · rw [Function.update_self, Function.update_self,
          head?_extendPath_of_ne_nil (by rw [hpre0]; simp), hpre0]
        rfl
      · intro P Q h hup hlev
        rw [Function.update_self]
        rcases newSeg_root_up h hup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · left
      exact ⟨Finset.mem_erase.2 ⟨hcc, hc'⟩, Function.update_of_ne hcc _ _,
        Function.update_of_ne hcc _ _⟩

/-! ### A cup -/

/-- The member at the place `l₁.length + i` of a joined list. -/
theorem getElem_append_add {α : Type*} (l₁ l₂ : List α) (i : ℕ) (h : i < l₂.length) :
    (l₁ ++ l₂)[l₁.length + i]'(by rw [List.length_append]; omega) = l₂[i] := by
  rw [List.getElem_append_right (by omega)]
  congr 1
  omega

/-- The new parts of the paths when a cup is set on the line after `k` darts: the darts before
it go straight up, the darts after it move two places to the right. -/
def cupPre (k : ℕ) (H : ℤ) (j : ℕ) : List (ℤ × ℤ) :=
  if j < k then [(2 * (j : ℤ), H + 1)] else [(2 * (j : ℤ) + 4, H + 1)]

/-- The path of a cup set on the line after `k` darts. -/
def cupArc (k : ℕ) (H : ℤ) : List (ℤ × ℤ) :=
  [(2 * (k : ℤ), H + 1), (2 * (k : ℤ) - 1, H), (2 * (k : ℤ) + 2, H + 1)]

/-- The new segments when a cup is set on the line after `k` darts. -/
theorem newSeg_cup {k m : ℕ} {H : ℤ} {P Q : ℤ × ℤ}
    (h : NewSeg m H (cupPre k H) (cupArc k H) P Q) :
    (∃ j : ℕ, j < k ∧ P.1 = 2 * j ∧ P.2 = H + 1 ∧ Q.1 = 2 * j ∧ Q.2 = H) ∨
      (∃ j : ℕ, k ≤ j ∧ P.1 = 2 * j + 4 ∧ P.2 = H + 1 ∧ Q.1 = 2 * j ∧ Q.2 = H) ∨
      (P.1 = 2 * k ∧ P.2 = H + 1 ∧ Q.1 = 2 * k - 1 ∧ Q.2 = H) ∨
      (P.1 = 2 * k - 1 ∧ P.2 = H ∧ Q.1 = 2 * k + 2 ∧ Q.2 = H + 1) := by
  obtain ⟨x, y⟩ := P
  obtain ⟨x', y'⟩ := Q
  rcases h with ⟨j, hj, h⟩ | h
  · by_cases hjk : j < k
    · simp only [cupPre, if_pos hjk, List.cons_append, List.nil_append, pair_infix_cons_cons,
        pair_infix_singleton, or_false, Prod.mk.injEq] at h
      exact Or.inl ⟨j, hjk, h.1.1, h.1.2, h.2.1, h.2.2⟩
    · simp only [cupPre, if_neg hjk, List.cons_append, List.nil_append, pair_infix_cons_cons,
        pair_infix_singleton, or_false, Prod.mk.injEq] at h
      exact Or.inr (Or.inl ⟨j, by omega, h.1.1, h.1.2, h.2.1, h.2.2⟩)
  · simp only [cupArc, pair_infix_cons_cons, pair_infix_singleton, or_false,
      Prod.mk.injEq] at h
    rcases h with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩))

/-- A drawing of a state is extended to a drawing of the state with two more neighbours on the
line, joined by a cup. -/
theorem IsStateDrawing.cup {A : Finset (Fin n)} {L₁ L₂ : List (Fin n × ZMod 4)}
    {p q : Fin n × ZMod 4} (hs : IsState edge A (L₁ ++ p :: q :: L₂))
    (hee : ∀ d, edge (edge d) = d) (hne : ∀ d, edge d ≠ d) (hpq : edge p = q) {H : ℤ}
    {path : Fin n × ZMod 4 → List (ℤ × ℤ)} {corner : Fin n → ℤ × ℤ} {turn : Fin n → ZMod 4}
    (hd : IsStateDrawing edge A (L₁ ++ L₂) H path corner turn) :
    IsStateDrawing edge A (L₁ ++ p :: q :: L₂) (H + 1)
      (extendPath edge path
        (preOf (L₁ ++ L₂) (cupPre L₁.length H) p (cupArc L₁.length H))) corner turn := by
  have hs' := hs.cup hee hpq
  have hqp : edge q = p := by rw [← hpq, hee]
  have hpa : ¬ Active A (L₁ ++ L₂) p := fun h => ((active_cup hs p).1 h).2.1 rfl
  have hqa : ¬ Active A (L₁ ++ L₂) q := fun h => ((active_cup hs q).1 h).2.2 rfl
  have hpL : p ∉ L₁ ++ L₂ := fun h => hpa (Or.inr h)
  have hqL : q ∉ L₁ ++ L₂ := fun h => hqa (Or.inr h)
  have hpq' : q ≠ p := fun h => hne p (hpq.trans h)
  have hprep : preOf (L₁ ++ L₂) (cupPre L₁.length H) p (cupArc L₁.length H) p =
      cupArc L₁.length H := by
    rw [preOf_of_notMem _ _ _ hpL, if_pos rfl]
  have hpreq : preOf (L₁ ++ L₂) (cupPre L₁.length H) p (cupArc L₁.length H) q = [] := by
    rw [preOf_of_notMem _ _ _ hqL, if_neg hpq']
  have hpreN : ∀ d, ¬ Active A (L₁ ++ L₂) d → d ≠ p →
      preOf (L₁ ++ L₂) (cupPre L₁.length H) p (cupArc L₁.length H) d = [] := by
    intro d hda hdp
    rw [preOf_of_notMem _ _ _ (fun h => hda (Or.inr h)), if_neg hdp]
  refine hd.extend hs' hee hne (cupPre L₁.length H) p (cupArc L₁.length H) p.1 (fun _ => hpa)
    (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j hj P hP
    unfold cupPre at hP
    split_ifs at hP <;> simp only [List.mem_singleton] at hP <;> subst hP <;>
      refine ⟨by simp, by simp, fun _ => ?_⟩ <;> simp only <;> omega
  · intro P hP
    simp only [cupArc, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact ⟨Or.inl (by simp), by simp, fun _ => by simp only; omega⟩
    · exact ⟨Or.inr ⟨rfl, by simp only; omega⟩, by simp, fun h => by simp at h⟩
    · exact ⟨Or.inl (by simp), by simp, fun _ => by simp only; omega⟩
  · intro j hj
    unfold cupPre
    split_ifs <;> simp
  · simp only [cupArc, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, List.nodup_nil, and_true, not_or]
    exact ⟨⟨by omega, by omega⟩, by omega, not_false⟩
  · intro j hj j' hj' P hP hP'
    obtain ⟨x, y⟩ := P
    unfold cupPre at hP hP'
    split_ifs at hP hP' <;> simp only [List.mem_singleton, Prod.mk.injEq] at hP hP' <;> omega
  · intro j hj P hP
    obtain ⟨x, y⟩ := P
    unfold cupPre at hP
    simp only [cupArc, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
    split_ifs at hP <;> simp only [List.mem_singleton, Prod.mk.injEq] at hP <;> omega
  · intro P Q h
    rcases newSeg_cup h with ⟨j, h1, h2, h3, h4, h5⟩ | ⟨j, h1, h2, h3, h4, h5⟩ |
      ⟨h2, h3, h4, h5⟩ | ⟨h2, h3, h4, h5⟩ <;> omega
  · intro P Q P' Q' h h' hup hup' hlev hlt
    rcases h with h | h <;>
      rcases newSeg_cup h with ⟨j, h1, h2, h3, h4, h5⟩ | ⟨j, h1, h2, h3, h4, h5⟩ |
        ⟨h2, h3, h4, h5⟩ | ⟨h2, h3, h4, h5⟩ <;>
      rcases h' with h' | h' <;>
      rcases newSeg_cup h' with ⟨j', h1', h2', h3', h4', h5'⟩ | ⟨j', h1', h2', h3', h4', h5'⟩ |
        ⟨h2', h3', h4', h5'⟩ | ⟨h2', h3', h4', h5'⟩ <;> omega
  · intro d hdn
    have h1 : ¬ Active A (L₁ ++ L₂) d := fun h => hdn ((active_cup hs d).1 h).1
    have h2 : ¬ Active A (L₁ ++ L₂) (edge d) := fun h => h1 (by
      have := hs'.active_edge _ h
      rwa [hee] at this)
    have h3 : d ≠ p := fun h => hdn (h ▸ Or.inr (by simp))
    have h4 : edge d ≠ p := fun h => hdn (by
      have : d = q := by rw [← hee d, h, hpq]
      exact this ▸ Or.inr (by simp))
    exact extendPath_eq_nil (hd.path_eq_nil d h1) (hpreN d h1 h3) (hpreN _ h2 h4)
  · intro d hda
    by_cases h1 : d = p
    · subst h1
      refine le_trans ?_ (length_pre_le_extendPath d)
      rw [hprep]
      simp [cupArc]
    by_cases h2 : d = q
    · subst h2
      refine le_trans ?_ (length_pre_edge_le_extendPath d)
      rw [hqp, hprep]
      simp [cupArc]
    exact (hd.two_le_length d ((active_cup hs d).2 ⟨hda, h1, h2⟩)).trans (length_le_extendPath d)
  · intro j hj
    by_cases h1 : j < L₁.length
    · have e : (L₁ ++ p :: q :: L₂)[j] = (L₁ ++ L₂)[j]'(by
          rw [List.length_append]; omega) := by
        rw [List.getElem_append_left h1, List.getElem_append_left h1]
      have e2 := preOf_getElem hs'.nodup (cupPre L₁.length H) p (cupArc L₁.length H) j
        (by rw [List.length_append]; omega)
      rw [e, head?_extendPath_of_ne_nil (by rw [e2]; simp [cupPre, h1]), e2]
      simp [cupPre, h1]
    · obtain ⟨i, rfl⟩ : ∃ i, j = L₁.length + i := ⟨j - L₁.length, by omega⟩
      have hi : i < (p :: q :: L₂).length := by
        rw [List.length_append] at hj
        omega
      have e : (L₁ ++ p :: q :: L₂)[L₁.length + i] = (p :: q :: L₂)[i] :=
        getElem_append_add L₁ _ i hi
      rw [e]
      rcases i with - | - | i
      · rw [List.getElem_cons_zero, head?_extendPath_of_ne_nil (by rw [hprep]; simp [cupArc]),
          hprep]
        simp [cupArc]
      · rw [List.getElem_cons_succ, List.getElem_cons_zero]
        unfold extendPath
        rw [hpreq, hd.path_eq_nil q hqa, hqp, hprep]
        simp [cupArc]
        ring
      · rw [List.getElem_cons_succ, List.getElem_cons_succ]
        have hi' : i < L₂.length := by
          simp only [List.length_cons] at hi
          omega
        have e3 : L₂[i] = (L₁ ++ L₂)[L₁.length + i]'(by rw [List.length_append]; omega) :=
          (getElem_append_add L₁ L₂ i hi').symm
        have e2 := preOf_getElem hs'.nodup (cupPre L₁.length H) p (cupArc L₁.length H)
          (L₁.length + i) (by rw [List.length_append]; omega)
        rw [e3, head?_extendPath_of_ne_nil (by rw [e2]; simp [cupPre]), e2]
        simp [cupPre]
        ring
  · intro c hc
    exact Or.inl ⟨hc, rfl, rfl⟩

/-! ### A crossing set on three neighbours of the line -/

/-- The new parts of the paths when a crossing is set on the darts `k`, `k + 1`, `k + 2` of the
line: the first two of these end where they are, at the lower corners of the square of the
crossing, the third turns inwards to its upper right corner; the darts before them go straight
up, the darts after them go up and then move two places to the left. -/
def crossPre (k : ℕ) (H : ℤ) (j : ℕ) : List (ℤ × ℤ) :=
  if j < k then [(2 * (j : ℤ), H + 2), (2 * (j : ℤ), H + 1)]
  else if j = k then []
  else if j = k + 1 then []
  else if j = k + 2 then [(2 * (k : ℤ) + 2, H + 1)]
  else [(2 * (j : ℤ) - 4, H + 2), (2 * (j : ℤ), H + 1)]

/-- The path that leads from the new dart of the line down to the upper left corner of the
square of a crossing set on the darts `k`, `k + 1`, `k + 2` of the line. -/
def crossArc (k : ℕ) (H : ℤ) : List (ℤ × ℤ) :=
  [(2 * (k : ℤ), H + 2), (2 * (k : ℤ), H + 1)]

/-- The new segments when a crossing is set on three neighbours of the line. -/
theorem newSeg_cross {k m : ℕ} {H : ℤ} {P Q : ℤ × ℤ}
    (h : NewSeg m H (crossPre k H) (crossArc k H) P Q) :
    (∃ j : ℕ, j < k ∧ P.1 = 2 * j ∧ P.2 = H + 2 ∧ Q.1 = 2 * j ∧ Q.2 = H + 1) ∨
      (∃ j : ℕ, j < k ∧ P.1 = 2 * j ∧ P.2 = H + 1 ∧ Q.1 = 2 * j ∧ Q.2 = H) ∨
      (P.1 = 2 * k + 2 ∧ P.2 = H + 1 ∧ Q.1 = 2 * k + 4 ∧ Q.2 = H) ∨
      (∃ j : ℕ, k + 3 ≤ j ∧ P.1 = 2 * j - 4 ∧ P.2 = H + 2 ∧ Q.1 = 2 * j ∧ Q.2 = H + 1) ∨
      (∃ j : ℕ, k + 3 ≤ j ∧ P.1 = 2 * j ∧ P.2 = H + 1 ∧ Q.1 = 2 * j ∧ Q.2 = H) ∨
      (P.1 = 2 * k ∧ P.2 = H + 2 ∧ Q.1 = 2 * k ∧ Q.2 = H + 1) := by
  obtain ⟨x, y⟩ := P
  obtain ⟨x', y'⟩ := Q
  rcases h with ⟨j, hj, h⟩ | h
  · by_cases h1 : j < k
    · simp only [crossPre, if_pos h1, List.cons_append, List.nil_append, pair_infix_cons_cons,
        pair_infix_singleton, or_false, Prod.mk.injEq] at h
      rcases h with h | h
      · exact Or.inl ⟨j, h1, h.1.1, h.1.2, h.2.1, h.2.2⟩
      · exact Or.inr (Or.inl ⟨j, h1, h.1.1, h.1.2, h.2.1, h.2.2⟩)
    by_cases h2 : j = k
    · simp only [crossPre, if_neg h1, if_pos h2, List.nil_append, pair_infix_singleton] at h
    by_cases h3 : j = k + 1
    · simp only [crossPre, if_neg h1, if_neg h2, if_pos h3, List.nil_append,
        pair_infix_singleton] at h
    by_cases h4 : j = k + 2
    · simp only [crossPre, if_neg h1, if_neg h2, if_neg h3, if_pos h4, List.cons_append,
        List.nil_append, pair_infix_cons_cons, pair_infix_singleton, or_false,
        Prod.mk.injEq] at h
      refine Or.inr (Or.inr (Or.inl ⟨h.1.1, h.1.2, ?_, h.2.2⟩))
      rw [h.2.1, h4]
      push_cast
      ring
    · simp only [crossPre, if_neg h1, if_neg h2, if_neg h3, if_neg h4, List.cons_append,
        List.nil_append, pair_infix_cons_cons, pair_infix_singleton, or_false,
        Prod.mk.injEq] at h
      rcases h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, by omega, h.1.1, h.1.2, h.2.1, h.2.2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨j, by omega, h.1.1, h.1.2, h.2.1, h.2.2⟩))))
  · simp only [crossArc, pair_infix_cons_cons, pair_infix_singleton, or_false,
      Prod.mk.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩))))

/-- A drawing of a state is extended to a drawing of the state in which a crossing has been set
on three neighbours of the line, its fourth dart being joined to a new dart of the line. -/
theorem IsStateDrawing.cross {A : Finset (Fin n)} {L₁ L₂ : List (Fin n × ZMod 4)}
    {p : Fin n × ZMod 4} {c : Fin n} {i : ZMod 4} (hs : IsState edge A (L₁ ++ p :: L₂))
    (hee : ∀ d, edge (edge d) = d) (hne : ∀ d, edge d ≠ d) (hc : c ∈ A)
    (hpe : edge p = (c, i)) {H : ℤ} {path : Fin n × ZMod 4 → List (ℤ × ℤ)}
    {corner : Fin n → ℤ × ℤ} {turn : Fin n → ZMod 4}
    (hd : IsStateDrawing edge (A.erase c) (L₁ ++ (c, i + 1) :: (c, i + 2) :: (c, i + 3) :: L₂) H
      path corner turn) :
    IsStateDrawing edge A (L₁ ++ p :: L₂) (H + 2)
      (extendPath edge path (preOf (L₁ ++ (c, i + 1) :: (c, i + 2) :: (c, i + 3) :: L₂)
        (crossPre L₁.length H) p (crossArc L₁.length H)))
      (Function.update corner c (2 * (L₁.length : ℤ), H)) (Function.update turn c i) := by
  have hs' := hs.cross hee hc hpe
  have hcp : edge (c, i) = p := by rw [← hpe, hee]
  obtain ⟨Lo, hLo⟩ : ∃ Lo, Lo = L₁ ++ (c, i + 1) :: (c, i + 2) :: (c, i + 3) :: L₂ := ⟨_, rfl⟩
  rw [← hLo] at hs' hd ⊢
  have hlen : Lo.length = L₁.length + (L₂.length + 3) := by
    rw [hLo]
    simp
  have hact : ∀ d, Active (A.erase c) Lo d ↔ Active A (L₁ ++ p :: L₂) d ∧ d ≠ p ∧ d ≠ (c, i) :=
    fun d => by rw [hLo]; exact active_cross hs hc d
  have hpa : ¬ Active (A.erase c) Lo p := fun h => ((hact p).1 h).2.1 rfl
  have hca : ¬ Active (A.erase c) Lo (c, i) := fun h => ((hact _).1 h).2.2 rfl
  have hpL : p ∉ Lo := fun h => hpa (Or.inr h)
  have hpc : (c, i) ≠ p := fun h => hs.notMem p (by simp) (h ▸ hc)
  have hprep : preOf Lo (crossPre L₁.length H) p (crossArc L₁.length H) p =
      crossArc L₁.length H := by
    rw [preOf_of_notMem _ _ _ hpL, if_pos rfl]
  have hpreN : ∀ d, ¬ Active (A.erase c) Lo d → d ≠ p →
      preOf Lo (crossPre L₁.length H) p (crossArc L₁.length H) d = [] := by
    intro d hda hdp
    rw [preOf_of_notMem _ _ _ (fun h => hda (Or.inr h)), if_neg hdp]
  have hpreL : ∀ (j : ℕ) (hj : j < Lo.length),
      preOf Lo (crossPre L₁.length H) p (crossArc L₁.length H) Lo[j] =
        crossPre L₁.length H j := fun j hj => preOf_getElem hs'.nodup _ _ _ j hj
  have hget : ∀ (t : ℕ) (ht : t < ((c, i + 1) :: (c, i + 2) :: (c, i + 3) :: L₂).length),
      Lo[L₁.length + t]'(by rw [hlen]; simp only [List.length_cons] at ht; omega) =
        ((c, i + 1) :: (c, i + 2) :: (c, i + 3) :: L₂)[t] := by
    intro t ht
    subst hLo
    exact getElem_append_add L₁ _ t ht
  have hx : preOf Lo (crossPre L₁.length H) p (crossArc L₁.length H) (c, i + 1) = [] := by
    have h := hpreL (L₁.length + 0) (by omega)
    rw [hget 0 (by simp)] at h
    rw [List.getElem_cons_zero] at h
    rw [h]
    simp [crossPre]
  have hy : preOf Lo (crossPre L₁.length H) p (crossArc L₁.length H) (c, i + 2) = [] := by
    have h := hpreL (L₁.length + 1) (by omega)
    rw [hget 1 (by simp)] at h
    rw [List.getElem_cons_succ, List.getElem_cons_zero] at h
    rw [h]
    simp [crossPre]
  have hw : preOf Lo (crossPre L₁.length H) p (crossArc L₁.length H) (c, i + 3) =
      [(2 * (L₁.length : ℤ) + 2, H + 1)] := by
    have h := hpreL (L₁.length + 2) (by omega)
    rw [hget 2 (by simp)] at h
    rw [List.getElem_cons_succ, List.getElem_cons_succ, List.getElem_cons_zero] at h
    rw [h]
    simp [crossPre]
  have hxh : (path (c, i + 1)).head? = some (2 * (L₁.length : ℤ), H) := by
    have h := hd.head_line (L₁.length + 0) (by omega)
    rw [hget 0 (by simp)] at h
    rw [List.getElem_cons_zero] at h
    rw [h]
    simp
  have hyh : (path (c, i + 2)).head? = some (2 * (L₁.length : ℤ) + 2, H) := by
    have h := hd.head_line (L₁.length + 1) (by omega)
    rw [hget 1 (by simp)] at h
    rw [List.getElem_cons_succ, List.getElem_cons_zero] at h
    rw [h]
    push_cast
    ring_nf
  refine hd.extend hs' hee hne (crossPre L₁.length H) p (crossArc L₁.length H) c (fun _ => hpa)
    (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j hj P hP
    obtain ⟨x, y⟩ := P
    unfold crossPre at hP
    split_ifs at hP <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hP <;>
      simp only <;> omega
  · intro P hP
    obtain ⟨x, y⟩ := P
    simp only [crossArc, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hP
    simp only
    omega
  · intro j hj
    unfold crossPre
    split_ifs <;> simp
  · simp [crossArc]
  · intro j hj j' hj' P hP hP'
    obtain ⟨x, y⟩ := P
    unfold crossPre at hP hP'
    split_ifs at hP hP' <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hP hP' <;> omega
  · intro j hj P hP
    obtain ⟨x, y⟩ := P
    unfold crossPre at hP
    simp only [crossArc, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
    split_ifs at hP <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hP <;> omega
  · intro P Q h
    rcases newSeg_cross h with ⟨j, h1, h2, h3, h4, h5⟩ | ⟨j, h1, h2, h3, h4, h5⟩ |
      ⟨h2, h3, h4, h5⟩ | ⟨j, h1, h2, h3, h4, h5⟩ | ⟨j, h1, h2, h3, h4, h5⟩ |
      ⟨h2, h3, h4, h5⟩ <;> omega
  · intro P Q P' Q' h h' hup hup' hlev hlt
    rcases h with h | h <;>
      rcases newSeg_cross h with ⟨j, h1, h2, h3, h4, h5⟩ | ⟨j, h1, h2, h3, h4, h5⟩ |
        ⟨h2, h3, h4, h5⟩ | ⟨j, h1, h2, h3, h4, h5⟩ | ⟨j, h1, h2, h3, h4, h5⟩ |
        ⟨h2, h3, h4, h5⟩ <;>
      rcases h' with h' | h' <;>
      rcases newSeg_cross h' with ⟨j', h1', h2', h3', h4', h5'⟩ | ⟨j', h1', h2', h3', h4', h5'⟩ |
        ⟨h2', h3', h4', h5'⟩ | ⟨j', h1', h2', h3', h4', h5'⟩ | ⟨j', h1', h2', h3', h4', h5'⟩ |
        ⟨h2', h3', h4', h5'⟩ <;> omega
  · intro d hdn
    have h1 : ¬ Active (A.erase c) Lo d := fun h => hdn ((hact d).1 h).1
    have h2 : ¬ Active (A.erase c) Lo (edge d) := fun h => h1 (by
      have := hs'.active_edge _ h
      rwa [hee] at this)
    have h3 : d ≠ p := fun h => hdn (h ▸ Or.inr (by simp))
    have h4 : edge d ≠ p := fun h => hdn (by
      have : d = (c, i) := by rw [← hee d, h, hpe]
      exact this ▸ Or.inl hc)
    exact extendPath_eq_nil (hd.path_eq_nil d h1) (hpreN d h1 h3) (hpreN _ h2 h4)
  · intro d hda
    by_cases h1 : d = p
    · subst h1
      refine le_trans ?_ (length_pre_le_extendPath d)
      rw [hprep]
      simp [crossArc]
    by_cases h2 : d = (c, i)
    · subst h2
      refine le_trans ?_ (length_pre_edge_le_extendPath _)
      rw [hcp, hprep]
      simp [crossArc]
    exact (hd.two_le_length d ((hact d).2 ⟨hda, h1, h2⟩)).trans (length_le_extendPath d)
  · intro j hj
    by_cases h1 : j < L₁.length
    · have e : (L₁ ++ p :: L₂)[j] = Lo[j]'(by omega) := by
        subst hLo
        rw [List.getElem_append_left h1, List.getElem_append_left h1]
      have e2 := hpreL j (by omega)
      rw [e, head?_extendPath_of_ne_nil (by rw [e2]; simp [crossPre, h1]), e2]
      simp [crossPre, h1]
    · obtain ⟨t, rfl⟩ : ∃ t, j = L₁.length + t := ⟨j - L₁.length, by omega⟩
      have ht : t < (p :: L₂).length := by
        rw [List.length_append] at hj
        omega
      have e : (L₁ ++ p :: L₂)[L₁.length + t] = (p :: L₂)[t] := getElem_append_add L₁ _ t ht
      rw [e]
      rcases t with - | t
      · rw [List.getElem_cons_zero, head?_extendPath_of_ne_nil (by rw [hprep]; simp [crossArc]),
          hprep]
        simp [crossArc]
      · rw [List.getElem_cons_succ]
        have ht' : t < L₂.length := by
          simp only [List.length_cons] at ht
          omega
        have e3 : L₂[t] = Lo[L₁.length + (t + 3)]'(by omega) := by
          rw [hget (t + 3) (by simp only [List.length_cons]; omega)]
          rfl
        have e2 := hpreL (L₁.length + (t + 3)) (by omega)
        have e4 : crossPre L₁.length H (L₁.length + (t + 3)) =
            [(2 * ((L₁.length + (t + 3) : ℕ) : ℤ) - 4, H + 2),
              (2 * ((L₁.length + (t + 3) : ℕ) : ℤ), H + 1)] := by
          unfold crossPre
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [e3, head?_extendPath_of_ne_nil (by rw [e2, e4]; simp), e2, e4]
        simp
        ring
  · intro c' hc'
    by_cases hcc : c' = c
    · subst hcc
      right
      refine ⟨rfl, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp
      · rw [Function.update_self, Function.update_self, head?_extendPath_of_eq_nil hx
          (fun h => by rw [h] at hxh; simp at hxh)]
        exact hxh
      · rw [Function.update_self, Function.update_self, head?_extendPath_of_eq_nil hy
          (fun h => by rw [h] at hyh; simp at hyh)]
        exact hyh
      · rw [Function.update_self, Function.update_self,
          head?_extendPath_of_ne_nil (by rw [hw]; simp), hw]
        rfl
      · rw [Function.update_self, Function.update_self]
        unfold extendPath
        rw [hpreN _ hca hpc, hd.path_eq_nil _ hca, hcp, hprep]
        simp [crossArc]
      · intro P Q h hup hlev
        rw [Function.update_self] at hlev ⊢
        simp only at hlev ⊢
        rcases h with h | h <;>
          rcases newSeg_cross h with ⟨j, h1, h2, h3, h4, h5⟩ | ⟨j, h1, h2, h3, h4, h5⟩ |
            ⟨h2, h3, h4, h5⟩ | ⟨j, h1, h2, h3, h4, h5⟩ | ⟨j, h1, h2, h3, h4, h5⟩ |
            ⟨h2, h3, h4, h5⟩ <;> omega
    · left
      exact ⟨Finset.mem_erase.2 ⟨hcc, hc'⟩, Function.update_of_ne hcc _ _,
        Function.update_of_ne hcc _ _⟩


/-! ### The induction -/

/-- Every state that can be built up by the moves of the sweep has a layered drawing. -/
theorem Sweepable.exists_isStateDrawing (hee : ∀ d, edge (edge d) = d) (hne : ∀ d, edge d ≠ d)
    {A : Finset (Fin n)} {L : List (Fin n × ZMod 4)} (h : Sweepable edge A L) :
    IsState edge A L → ∃ (H : ℤ) (path : Fin n × ZMod 4 → List (ℤ × ℤ))
      (corner : Fin n → ℤ × ℤ) (turn : Fin n → ZMod 4),
        IsStateDrawing edge A L H path corner turn := by
  induction h with
  | nil => exact fun _ => ⟨0, _, _, _, isStateDrawing_nil edge⟩
  | root c hc _ ih =>
    intro hs
    obtain ⟨H, path, corner, turn, hd⟩ := ih (hs.root hc)
    exact ⟨_, _, _, _, hd.root hs hee hne hc⟩
  | cross L₁ L₂ p c i hc hp _ ih =>
    intro hs
    obtain ⟨H, path, corner, turn, hd⟩ := ih (hs.cross hee hc hp)
    exact ⟨_, _, _, _, hd.cross hs hee hne hc hp⟩
  | cup L₁ L₂ p q hpq _ ih =>
    intro hs
    obtain ⟨H, path, corner, turn, hd⟩ := ih (hs.cup hee hpq)
    exact ⟨_, _, _, _, hd.cup hs hee hne hpq⟩

/-- If every integer flow on the arcs is the coboundary of a rational function on faces, the
whole code has a layered drawing. -/
theorem exists_isStateDrawing_univ (hee : ∀ d, edge (edge d) = d) (hne : ∀ d, edge d ≠ d)
    (hpot : ∀ z : Fin n × ZMod 4 → ℤ, (∀ d, z (edge d) = -z d) →
      (∀ c, ∑ i : ZMod 4, z (c, i) = 0) →
        ∃ g : Fin n × ZMod 4 → ℚ, (∀ d, g ((edge d).1, (edge d).2 + 1) = g d) ∧
          ∀ d, (z d : ℚ) = g d - g (edge d)) :
    ∃ (H : ℤ) (path : Fin n × ZMod 4 → List (ℤ × ℤ)) (corner : Fin n → ℤ × ℤ)
      (turn : Fin n → ZMod 4), IsStateDrawing edge Finset.univ [] H path corner turn :=
  (sweepable_univ hee hne hpot).exists_isStateDrawing hee hne (isState_univ edge)

end Diagram.Realization
