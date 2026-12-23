/-
Layered drawings of the states of the sweep of a code, and their extension upwards.
-/
import Canon.Lemmas.Diagram.Realization.Sweep
import Mathlib.Data.List.Infix
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum

/-!
# Layered drawings of the states of the sweep

A state `(A, L)` of the sweep of a code (`Diagram.Realization.IsState`) is drawn below a
horizontal line by paths with integer corners, every segment of which joins two consecutive
levels.  Such a drawing is extended upwards by new first parts of the paths
(`Diagram.Realization.IsStateDrawing.extend`); all that has to be checked is that the new
segments, which lie above the old line, do not cross each other.

* `Diagram.Realization.IsStateDrawing`: layered drawings of a state.
* `Diagram.Realization.preOf`, `Diagram.Realization.extendPath`, `Diagram.Realization.NewSeg`:
  the new parts of the paths, the extended paths and the new segments.
* `Diagram.Realization.IsStateDrawing.extend`: the extension of a drawing.
-/

namespace Diagram.Realization

/-- No two consecutive members in the empty list. -/
theorem pair_infix_nil {α : Type*} (P Q : α) : ¬ [P, Q] <:+: ([] : List α) := by
  intro h
  have := h.length_le
  simp at this

/-- Two consecutive members of a list with a new first member: the first member and the old
first one, or two consecutive members of the old list. -/
theorem pair_infix_cons {α : Type*} (P Q a : α) (l : List α) :
    [P, Q] <:+: a :: l ↔ (P = a ∧ l.head? = some Q) ∨ [P, Q] <:+: l := by
  rw [List.infix_cons_iff, List.cons_prefix_cons]
  refine or_congr (and_congr Iff.rfl ?_) Iff.rfl
  rcases l with - | ⟨b, l⟩
  · constructor
    · intro h
      have := h.length_le
      simp at this
    · intro h
      simp at h
  · rw [List.cons_prefix_cons, List.head?_cons, Option.some.injEq]
    exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, List.nil_prefix⟩⟩

/-- A list with one member has no two consecutive members. -/
theorem pair_infix_singleton {α : Type*} (P Q a : α) : ¬ [P, Q] <:+: [a] := by
  intro h
  have := h.length_le
  simp at this

/-- Two consecutive members of a list with at least two members: the first two members, or two
consecutive members of the list without its first member. -/
theorem pair_infix_cons_cons {α : Type*} (P Q a b : α) (l : List α) :
    [P, Q] <:+: a :: b :: l ↔ (P = a ∧ Q = b) ∨ [P, Q] <:+: b :: l := by
  rw [pair_infix_cons, List.head?_cons, Option.some.injEq]
  exact or_congr (and_congr Iff.rfl eq_comm) Iff.rfl

/-- Two consecutive members of a joined list: consecutive in one of the two parts, or the last
member of the first part and the first member of the second. -/
theorem pair_infix_append {α : Type*} (P Q : α) (l₁ l₂ : List α) :
    [P, Q] <:+: l₁ ++ l₂ ↔
      [P, Q] <:+: l₁ ∨ [P, Q] <:+: l₂ ∨ (l₁.getLast? = some P ∧ l₂.head? = some Q) := by
  induction l₁ with
  | nil =>
    have := pair_infix_nil P Q
    simp [this]
  | cons a l ih =>
    rw [List.cons_append, pair_infix_cons, ih, pair_infix_cons]
    rcases l with - | ⟨b, l⟩
    · have := pair_infix_nil P Q
      simp only [List.nil_append, List.head?_nil, this, List.getLast?_singleton,
        Option.some.injEq, reduceCtorEq, and_false, false_or]
      constructor
      · rintro (⟨rfl, h⟩ | h | h)
        · exact Or.inr ⟨rfl, h⟩
        · exact Or.inl h
        · exact absurd h.1 (by simp)
      · rintro (h | ⟨rfl, h⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inl ⟨rfl, h⟩
    · simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]
      tauto

/-- Two consecutive members of the reversed list are consecutive, in the other order, in the
list. -/
theorem pair_infix_reverse {α : Type*} (P Q : α) (l : List α) :
    [P, Q] <:+: l.reverse ↔ [Q, P] <:+: l := by
  rw [← List.reverse_infix, List.reverse_reverse]
  rfl

/-- Two consecutive members of a list are members. -/
theorem pair_infix_mem {α : Type*} {P Q : α} {l : List α} (h : [P, Q] <:+: l) : P ∈ l ∧ Q ∈ l :=
  ⟨h.subset (by simp), h.subset (by simp)⟩

/-- A list with at most one member has no two consecutive members. -/
theorem pair_infix_take_one {α : Type*} (P Q : α) (l : List α) : ¬ [P, Q] <:+: l.take 1 := by
  intro h
  have := h.length_le
  simp at this

variable {n : ℕ}

/-- The lists of points `path d` are a drawing of the state `(A, L)` of the sweep below the line
at height `H`.  The points have integer coordinates, and consecutive points of a path lie on
consecutive levels.  The path of an active dart `d` leads from its end to the end of `edge d`;
the end of the `j`-th dart of the line is the point `(2 j, H)`, and the ends of the darts of a
crossing `c` below the line are the corners of a square of width `2` and height `1`, whose lower
left corner is `corner c` and whose upper left corner is the end of the dart `turn c`. Two
segments of the paths between the same two levels do not cross, and they pass on the left or on
the right of the square of a crossing that lies between these levels. -/
structure IsStateDrawing (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (A : Finset (Fin n))
    (L : List (Fin n × ZMod 4)) (H : ℤ) (path : Fin n × ZMod 4 → List (ℤ × ℤ))
    (corner : Fin n → ℤ × ℤ) (turn : Fin n → ZMod 4) : Prop where
  /-- Darts that are not active have no path. -/
  path_eq_nil : ∀ d, ¬ Active A L d → path d = []
  /-- The path of an active dart has at least two points. -/
  two_le_length : ∀ d, Active A L d → 2 ≤ (path d).length
  /-- The path of the dart at the other end of an arc is the same path, run through backwards. -/
  path_edge : ∀ d, path (edge d) = (path d).reverse
  /-- The path of the `j`-th dart of the line starts on the line, at the abscissa `2 j`. -/
  head_line : ∀ (j : ℕ) (hj : j < L.length), (path L[j]).head? = some (2 * (j : ℤ), H)
  /-- All points lie on the line or below it. -/
  level_le : ∀ d, ∀ P ∈ path d, P.2 ≤ H
  /-- The points on the line have even abscissas. -/
  even_of_level : ∀ d, ∀ P ∈ path d, P.2 = H → P.1 % 2 = 0
  /-- Consecutive points of a path lie on consecutive levels. -/
  step : ∀ d P Q, [P, Q] <:+: path d → Q.2 = P.2 + 1 ∨ P.2 = Q.2 + 1
  /-- No path passes twice through a point. -/
  nodup : ∀ d, (path d).Nodup
  /-- A point lies on the paths of the two ends of one arc only. -/
  mem_inj : ∀ d d' P, P ∈ path d → P ∈ path d' → d' = d ∨ d' = edge d
  /-- The ends of the four darts of a crossing below the line are the corners of a square. -/
  corner_eq : ∀ c ∈ A, (path (c, turn c + 1)).head? = some (corner c) ∧
    (path (c, turn c + 2)).head? = some ((corner c).1 + 2, (corner c).2) ∧
    (path (c, turn c + 3)).head? = some ((corner c).1 + 2, (corner c).2 + 1) ∧
    (path (c, turn c)).head? = some ((corner c).1, (corner c).2 + 1)
  /-- The squares of different crossings lie between different pairs of levels. -/
  corner_inj : ∀ c ∈ A, ∀ c' ∈ A, (corner c).2 = (corner c').2 → c = c'
  /-- Two rising segments between the same two levels do not cross. -/
  noncross : ∀ d d' P Q P' Q', [P, Q] <:+: path d → [P', Q'] <:+: path d' → Q.2 = P.2 + 1 →
    Q'.2 = P'.2 + 1 → P.2 = P'.2 → P.1 < P'.1 → Q.1 ≤ Q'.1
  /-- A rising segment between the levels of the square of a crossing passes on its left or on
  its right. -/
  beside : ∀ c ∈ A, ∀ d P Q, [P, Q] <:+: path d → Q.2 = P.2 + 1 → P.2 = (corner c).2 →
    (P.1 < (corner c).1 ∧ Q.1 ≤ (corner c).1) ∨
      ((corner c).1 + 2 < P.1 ∧ (corner c).1 + 2 ≤ Q.1)

/-- The new first part of the path of a dart when a state drawing is extended upwards: the part
`σ j` for the `j`-th dart of the line, the part `π` for one further dart `p`, and nothing for the
other darts. -/
def preOf (L : List (Fin n × ZMod 4)) (σ : ℕ → List (ℤ × ℤ)) (p : Fin n × ZMod 4)
    (π : List (ℤ × ℤ)) (d : Fin n × ZMod 4) : List (ℤ × ℤ) :=
  if d ∈ L then σ (L.idxOf d) else if d = p then π else []

/-- The extended path of a dart: the new first part of the dart, its old path, and the new first
part of the dart at the other end of the arc, run through backwards. -/
def extendPath (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (path : Fin n × ZMod 4 → List (ℤ × ℤ))
    (pre : Fin n × ZMod 4 → List (ℤ × ℤ)) (d : Fin n × ZMod 4) : List (ℤ × ℤ) :=
  pre d ++ path d ++ (pre (edge d)).reverse

/-- The points `P`, `Q` are consecutive points of a new part of a path: of the part `σ j` of the
`j`-th dart of the line, followed by the old end `(2 j, H)` of this dart, or of the part `π`. -/
def NewSeg (m : ℕ) (H : ℤ) (σ : ℕ → List (ℤ × ℤ)) (π : List (ℤ × ℤ)) (P Q : ℤ × ℤ) : Prop :=
  (∃ j, j < m ∧ [P, Q] <:+: σ j ++ [(2 * (j : ℤ), H)]) ∨ [P, Q] <:+: π

section Extend

variable {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {A A' : Finset (Fin n)}
  {L L' : List (Fin n × ZMod 4)} {H H' : ℤ} {path : Fin n × ZMod 4 → List (ℤ × ℤ)}
  {corner corner' : Fin n → ℤ × ℤ} {turn turn' : Fin n → ZMod 4}

/-- The new first part of the `j`-th dart of the line. -/
theorem preOf_getElem (hnd : L.Nodup) (σ : ℕ → List (ℤ × ℤ)) (p : Fin n × ZMod 4)
    (π : List (ℤ × ℤ)) (j : ℕ) (hj : j < L.length) : preOf L σ p π L[j] = σ j := by
  unfold preOf
  rw [if_pos (List.getElem_mem hj), hnd.idxOf_getElem j hj]

/-- The new first part of a dart that is not on the line. -/
theorem preOf_of_notMem (σ : ℕ → List (ℤ × ℤ)) (p : Fin n × ZMod 4) (π : List (ℤ × ℤ))
    {d : Fin n × ZMod 4} (hd : d ∉ L) : preOf L σ p π d = if d = p then π else [] := by
  unfold preOf
  rw [if_neg hd]

/-- A state drawing is extended upwards by new first parts of the paths: the parts `σ j` above
the darts of the line and one further path `π`, with a new crossing `c₀` at most.  The
hypotheses say that the new points lie above the old line, except for points of `π` with odd
abscissa on the line, that they are different from each other, that the new segments join
consecutive levels and do not cross, and that the new paths fit the new state. -/
theorem IsStateDrawing.extend (hs : IsState edge A L) (hee : ∀ d, edge (edge d) = d)
    (hne : ∀ d, edge d ≠ d) (hd : IsStateDrawing edge A L H path corner turn)
    (σ : ℕ → List (ℤ × ℤ)) (p : Fin n × ZMod 4) (π : List (ℤ × ℤ)) (c₀ : Fin n)
    (hp : π ≠ [] → ¬ Active A L p) (hH : H < H')
    (hσ : ∀ j < L.length, ∀ P ∈ σ j, H < P.2 ∧ P.2 ≤ H' ∧ (P.2 = H' → P.1 % 2 = 0))
    (hπ : ∀ P ∈ π, (H < P.2 ∨ (P.2 = H ∧ P.1 % 2 = 1)) ∧ P.2 ≤ H' ∧ (P.2 = H' → P.1 % 2 = 0))
    (hσnd : ∀ j < L.length, (σ j).Nodup) (hπnd : π.Nodup)
    (hσinj : ∀ j < L.length, ∀ j' < L.length, ∀ P ∈ σ j, P ∈ σ j' → j = j')
    (hσπ : ∀ j < L.length, ∀ P ∈ σ j, P ∉ π)
    (hstep : ∀ P Q, NewSeg L.length H σ π P Q → Q.2 = P.2 + 1 ∨ P.2 = Q.2 + 1)
    (hnc : ∀ P Q P' Q', NewSeg L.length H σ π P Q ∨ NewSeg L.length H σ π Q P →
      NewSeg L.length H σ π P' Q' ∨ NewSeg L.length H σ π Q' P' → Q.2 = P.2 + 1 →
        Q'.2 = P'.2 + 1 → P.2 = P'.2 → P.1 < P'.1 → Q.1 ≤ Q'.1)
    (hnil : ∀ d, ¬ Active A' L' d → extendPath edge path (preOf L σ p π) d = [])
    (htwo : ∀ d, Active A' L' d → 2 ≤ (extendPath edge path (preOf L σ p π) d).length)
    (hhead : ∀ (j : ℕ) (hj : j < L'.length),
      (extendPath edge path (preOf L σ p π) L'[j]).head? = some (2 * (j : ℤ), H'))
    (hcorner : ∀ c ∈ A', (c ∈ A ∧ corner' c = corner c ∧ turn' c = turn c) ∨
      (c = c₀ ∧ H ≤ (corner' c).2 ∧
        ((extendPath edge path (preOf L σ p π) (c, turn' c + 1)).head? = some (corner' c) ∧
          (extendPath edge path (preOf L σ p π) (c, turn' c + 2)).head? =
            some ((corner' c).1 + 2, (corner' c).2) ∧
          (extendPath edge path (preOf L σ p π) (c, turn' c + 3)).head? =
            some ((corner' c).1 + 2, (corner' c).2 + 1) ∧
          (extendPath edge path (preOf L σ p π) (c, turn' c)).head? =
            some ((corner' c).1, (corner' c).2 + 1)) ∧
        ∀ P Q, NewSeg L.length H σ π P Q ∨ NewSeg L.length H σ π Q P → Q.2 = P.2 + 1 →
          P.2 = (corner' c).2 → (P.1 < (corner' c).1 ∧ Q.1 ≤ (corner' c).1) ∨
            ((corner' c).1 + 2 < P.1 ∧ (corner' c).1 + 2 ≤ Q.1))) :
    IsStateDrawing edge A' L' H' (extendPath edge path (preOf L σ p π)) corner' turn' := by
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preOf L σ p π := ⟨_, rfl⟩
  rw [← hpre] at hnil htwo hhead hcorner ⊢
  -- the new first parts
  have F1 : ∀ d, d ∈ L → ∃ j, ∃ hj : j < L.length, d = L[j] ∧ pre d = σ j := by
    intro d hdL
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hdL
    exact ⟨j, hj, rfl, by rw [hpre, preOf_getElem hs.nodup]⟩
  have F2 : ∀ d, d ∉ L → pre d = if d = p then π else [] := fun d hdL => by
    rw [hpre, preOf_of_notMem _ _ _ hdL]
  have F4 : ∀ d, ∀ P ∈ pre d, (H < P.2 ∨ (P.2 = H ∧ P.1 % 2 = 1)) ∧ P.2 ≤ H' ∧
      (P.2 = H' → P.1 % 2 = 0) := by
    intro d P hP
    by_cases hdL : d ∈ L
    · obtain ⟨j, hj, -, hj'⟩ := F1 d hdL
      rw [hj'] at hP
      obtain ⟨h1, h2, h3⟩ := hσ j hj P hP
      exact ⟨Or.inl h1, h2, h3⟩
    · rw [F2 d hdL] at hP
      split_ifs at hP
      · exact hπ P hP
      · simp at hP
  have F5 : ∀ d, (pre d).Nodup := by
    intro d
    by_cases hdL : d ∈ L
    · obtain ⟨j, hj, -, hj'⟩ := F1 d hdL
      rw [hj']
      exact hσnd j hj
    · rw [F2 d hdL]
      split_ifs
      · exact hπnd
      · exact List.nodup_nil
  have F6 : ∀ d d' P, P ∈ pre d → P ∈ pre d' → d = d' := by
    intro d d' P hP hP'
    by_cases hdL : d ∈ L
    · obtain ⟨j, hj, rfl, hj'⟩ := F1 d hdL
      rw [hj'] at hP
      by_cases hdL' : d' ∈ L
      · obtain ⟨j', hj', rfl, hj''⟩ := F1 d' hdL'
        rw [hj''] at hP'
        obtain rfl := hσinj j hj j' hj' P hP hP'
        rfl
      · rw [F2 d' hdL'] at hP'
        split_ifs at hP'
        · exact absurd hP' (hσπ j hj P hP)
        · simp at hP'
    · rw [F2 d hdL] at hP
      split_ifs at hP with h1
      · by_cases hdL' : d' ∈ L
        · obtain ⟨j', hj', rfl, hj''⟩ := F1 d' hdL'
          rw [hj''] at hP'
          exact absurd hP (hσπ j' hj' P hP')
        · rw [F2 d' hdL'] at hP'
          split_ifs at hP' with h2
          · rw [h1, h2]
          · simp at hP'
      · simp at hP
  have F7 : ∀ d d' P, P ∈ path d → P ∉ pre d' := by
    intro d d' P hP hP'
    have h1 := hd.level_le d P hP
    have h2 := hd.even_of_level d P hP
    obtain ⟨h3, -, -⟩ := F4 d' P hP'
    omega
  have Fact : ∀ d, path d = [] → ¬ Active A L d := by
    intro d h hact
    have := hd.two_le_length d hact
    rw [h] at this
    simp at this
  have F8 : ∀ d, path d = [] → pre d = [] ∨ pre (edge d) = [] := by
    intro d h
    have hna := Fact d h
    have hdL : d ∉ L := fun h' => hna (Or.inr h')
    rw [F2 d hdL]
    by_cases hdp : d = p
    · by_cases hπ0 : π = []
      · left
        rw [if_pos hdp, hπ0]
      · right
        have hna' : ¬ Active A L (edge d) := fun h' => hna (by
          have := hs.active_edge _ h'
          rwa [hee] at this)
        rw [F2 _ (fun h' => hna' (Or.inr h')), if_neg (fun h' => hne d (h'.trans hdp.symm))]
    · left
      rw [if_neg hdp]
  have F9 : ∀ d P Q, [P, Q] <:+: pre d ++ (path d).take 1 → NewSeg L.length H σ π P Q := by
    intro d P Q h
    by_cases hdL : d ∈ L
    · obtain ⟨j, hj, rfl, hj'⟩ := F1 d hdL
      have hh := hd.head_line j hj
      have ht : (path L[j]).take 1 = [(2 * (j : ℤ), H)] := by
        rcases hpath : path L[j] with - | ⟨a, l⟩
        · rw [hpath] at hh
          simp at hh
        · rw [hpath] at hh
          simp only [List.head?_cons, Option.some.injEq] at hh
          simp [hh]
      rw [hj', ht] at h
      exact Or.inl ⟨j, hj, h⟩
    · rw [F2 d hdL] at h
      split_ifs at h with hdp
      · by_cases hπ0 : π = []
        · rw [hπ0, List.nil_append] at h
          exact absurd h (pair_infix_take_one P Q _)
        · have : path d = [] := hd.path_eq_nil d (hdp ▸ hp hπ0)
          rw [this, List.take_nil, List.append_nil] at h
          exact Or.inr h
      · rw [List.nil_append] at h
        exact absurd h (pair_infix_take_one P Q _)
  have F10 : ∀ d P Q, [P, Q] <:+: extendPath edge path pre d →
      [P, Q] <:+: path d ∨ NewSeg L.length H σ π P Q ∨ NewSeg L.length H σ π Q P := by
    intro d P Q h
    unfold extendPath at h
    by_cases hpd : path d = []
    · rcases F8 d hpd with h0 | h0
      · rw [h0, hpd, List.nil_append, List.nil_append, pair_infix_reverse] at h
        refine Or.inr (Or.inr (F9 (edge d) Q P ?_))
        rw [pair_infix_append]
        exact Or.inl h
      · rw [h0, hpd, List.append_nil, List.reverse_nil, List.append_nil] at h
        refine Or.inr (Or.inl (F9 d P Q ?_))
        rw [pair_infix_append]
        exact Or.inl h
    · obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hpd
      rw [List.append_assoc, pair_infix_append, pair_infix_append] at h
      rcases h with h | (h | h | h) | h
      · refine Or.inr (Or.inl (F9 d P Q ?_))
        rw [pair_infix_append]
        exact Or.inl h
      · exact Or.inl h
      · rw [pair_infix_reverse] at h
        refine Or.inr (Or.inr (F9 (edge d) Q P ?_))
        rw [pair_infix_append]
        exact Or.inl h
      · refine Or.inr (Or.inr (F9 (edge d) Q P ?_))
        rw [pair_infix_append]
        refine Or.inr (Or.inr ?_)
        rw [List.head?_reverse] at h
        refine ⟨h.2, ?_⟩
        rw [hd.path_edge, List.head?_take, if_neg (by norm_num), List.head?_reverse]
        exact h.1
      · refine Or.inr (Or.inl (F9 d P Q ?_))
        rw [pair_infix_append]
        refine Or.inr (Or.inr ⟨h.1, ?_⟩)
        rw [List.head?_take, if_neg (by norm_num)]
        rw [hal] at h ⊢
        simpa using h.2
  have F11 : ∀ P Q, NewSeg L.length H σ π P Q → H ≤ P.2 ∧ H ≤ Q.2 := by
    rintro P Q (⟨j, hj, h⟩ | h)
    · have hm : ∀ R ∈ σ j ++ [(2 * (j : ℤ), H)], H ≤ R.2 := by
        intro R hR
        rw [List.mem_append, List.mem_singleton] at hR
        rcases hR with hR | rfl
        · exact (hσ j hj R hR).1.le
        · exact le_rfl
      exact ⟨hm P (pair_infix_mem h).1, hm Q (pair_infix_mem h).2⟩
    · have hm : ∀ R ∈ π, H ≤ R.2 := fun R hR => by
        rcases (hπ R hR).1 with h1 | h1
        · exact h1.le
        · exact h1.1.ge
      exact ⟨hm P (pair_infix_mem h).1, hm Q (pair_infix_mem h).2⟩
  have F11' : ∀ P Q, NewSeg L.length H σ π P Q ∨ NewSeg L.length H σ π Q P → H ≤ P.2 := by
    rintro P Q (h | h)
    · exact (F11 P Q h).1
    · exact (F11 Q P h).2
  have F12 : ∀ d P Q, [P, Q] <:+: path d → Q.2 = P.2 + 1 → P.2 < H := by
    intro d P Q h hup
    have := hd.level_le d Q (pair_infix_mem h).2
    omega
  have Fmem : ∀ d P, P ∈ extendPath edge path pre d ↔
      P ∈ pre d ∨ P ∈ path d ∨ P ∈ pre (edge d) := by
    intro d P
    unfold extendPath
    rw [List.mem_append, List.mem_append, List.mem_reverse, or_assoc]
  have Fhead : ∀ d, d.1 ∈ A → (extendPath edge path pre d).head? = (path d).head? := by
    intro d hdA
    have hact : Active A L d := Or.inl hdA
    have hdL : d ∉ L := fun h => hs.notMem d h hdA
    have h0 : pre d = [] := by
      rw [F2 d hdL]
      split_ifs with hdp
      · by_contra hπ0
        exact hp hπ0 (hdp ▸ hact)
      · rfl
    have h2 := hd.two_le_length d hact
    unfold extendPath
    rw [h0, List.nil_append]
    rcases hpath : path d with - | ⟨a, l⟩
    · rw [hpath] at h2
      simp at h2
    · rfl
  have Flev : ∀ c ∈ A, (corner c).2 < H := by
    intro c hc
    obtain ⟨-, -, -, h4⟩ := hd.corner_eq c hc
    have := hd.level_le _ _ (List.mem_of_mem_head? h4)
    simp only at this
    omega
  refine ⟨hnil, htwo, ?_, hhead, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    unfold extendPath
    rw [hee, hd.path_edge, List.reverse_append, List.reverse_append, List.reverse_reverse,
      List.append_assoc]
  · intro d P hP
    rw [Fmem] at hP
    rcases hP with h | h | h
    · exact (F4 d P h).2.1
    · exact (hd.level_le d P h).trans hH.le
    · exact (F4 _ P h).2.1
  · intro d P hP hPH
    rw [Fmem] at hP
    rcases hP with h | h | h
    · exact (F4 d P h).2.2 hPH
    · have := hd.level_le d P h
      omega
    · exact (F4 _ P h).2.2 hPH
  · intro d P Q h
    rcases F10 d P Q h with h | h | h
    · exact hd.step d P Q h
    · exact hstep P Q h
    · exact (hstep Q P h).symm
  · intro d
    unfold extendPath
    rw [List.nodup_append, List.nodup_append, List.nodup_reverse]
    refine ⟨⟨F5 d, hd.nodup d, fun a ha b hb hab => F7 d d b hb (hab ▸ ha)⟩, F5 _,
      fun a ha b hb hab => ?_⟩
    rw [List.mem_reverse] at hb
    rw [List.mem_append] at ha
    subst hab
    rcases ha with ha | ha
    · exact hne d (F6 d (edge d) a ha hb).symm
    · exact F7 d (edge d) a ha hb
  · intro d d' P hP hP'
    rw [Fmem] at hP hP'
    rcases hP with h | h | h <;> rcases hP' with h' | h' | h'
    · exact Or.inl (F6 d d' P h h').symm
    · exact absurd h (F7 d' d P h')
    · right
      rw [F6 d (edge d') P h h', hee]
    · exact absurd h' (F7 d d' P h)
    · exact hd.mem_inj d d' P h h'
    · exact absurd h' (F7 d (edge d') P h)
    · exact Or.inr (F6 (edge d) d' P h h').symm
    · exact absurd h (F7 d' (edge d) P h')
    · left
      have := congrArg edge (F6 (edge d) (edge d') P h h')
      rw [hee, hee] at this
      exact this.symm
  · intro c hc
    rcases hcorner c hc with ⟨hcA, h1, h2⟩ | ⟨-, -, h, -⟩
    · rw [h1, h2, Fhead (c, turn c + 1) hcA, Fhead (c, turn c + 2) hcA,
        Fhead (c, turn c + 3) hcA, Fhead (c, turn c) hcA]
      exact hd.corner_eq c hcA
    · exact h
  · intro c hc c' hc' hlev
    rcases hcorner c hc with ⟨hcA, h1, -⟩ | ⟨rfl, h1, -, -⟩ <;>
      rcases hcorner c' hc' with ⟨hcA', h1', -⟩ | ⟨rfl, h1', -, -⟩
    · rw [h1, h1'] at hlev
      exact hd.corner_inj c hcA c' hcA' hlev
    · have := Flev c hcA
      rw [h1] at hlev
      omega
    · have := Flev c' hcA'
      rw [h1'] at hlev
      omega
    · rfl
  · intro d d' P Q P' Q' h h' hup hup' hlev hlt
    rcases F10 d P Q h with h | h <;> rcases F10 d' P' Q' h' with h' | h'
    · exact hd.noncross d d' P Q P' Q' h h' hup hup' hlev hlt
    · have := F12 d P Q h hup
      have := F11' P' Q' h'
      omega
    · have := F12 d' P' Q' h' hup'
      have := F11' P Q h
      omega
    · exact hnc P Q P' Q' h h' hup hup' hlev hlt
  · intro c hc d P Q h hup hlev
    rcases hcorner c hc with ⟨hcA, h1, -⟩ | ⟨rfl, h1, -, h4⟩
    · rw [h1] at hlev ⊢
      rcases F10 d P Q h with h | h
      · exact hd.beside c hcA d P Q h hup hlev
      · have := F11' P Q h
        have := Flev c hcA
        omega
    · rcases F10 d P Q h with h | h
      · have := F12 d P Q h hup
        omega
      · exact h4 P Q h hup hlev

end Extend

end Diagram.Realization
