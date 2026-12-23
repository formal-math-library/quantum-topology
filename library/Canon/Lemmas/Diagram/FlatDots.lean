/-
Dots at the points of flat diagrams without ends.
-/
import Canon.Lemmas.Diagram.FlatCyclic

/-!
# Dots at the points of flat diagrams without ends

Give every flat word without ends a space with one operator at each point of each of its lines,
such that operators at points joined by a maximum, a minimum or a strand agree and neighbours on
a line have equal squares.  If the isomorphisms of exchanges of heights and zigzags and the
sequence of a bubble only respect the operators outside the piece that moves, then one vector
generates each space and every operator squares to zero.  This is the third step of the
comparison of the kernels of Cautis and Kamnitzer with Khovanov's cube.

## Main results

* `Diagram.FlatWord.IsDotSystem.exists_cyclic_vector`
-/

namespace Diagram.FlatWord

/-- The number of strands at the bottom is determined by the word and its top. -/
theorem IsPath.left_unique : ∀ {C : List (Bool × ℕ)} {k k' m : ℕ},
    IsPath k C m → IsPath k' C m → k = k'
  | [], _, _, _, h, h' => h.trans h'.symm
  | (true, i) :: C, _, _, _, ⟨h, hC⟩, ⟨h', hC'⟩ => by have := hC.left_unique hC'; omega
  | (false, i) :: C, _, _, _, ⟨_, hC⟩, ⟨_, hC'⟩ => by have := hC.left_unique hC'; omega

/-- The number of strands at the top is determined by the word and its bottom. -/
theorem IsPath.right_unique : ∀ {C : List (Bool × ℕ)} {k m m' : ℕ},
    IsPath k C m → IsPath k C m' → m = m'
  | [], _, _, _, h, h' => h.symm.trans h'
  | (true, _) :: _, _, _, _, ⟨_, hC⟩, ⟨_, hC'⟩ => hC.right_unique hC'
  | (false, _) :: _, _, _, _, ⟨_, hC⟩, ⟨_, hC'⟩ => hC.right_unique hC'

/-- The point `(t, a)`: the place `a` of the line with `t` steps above it. -/
def IsPoint (w : List (Bool × ℕ)) (p : ℕ × ℕ) : Prop :=
  ∃ A C k, w = A ++ C ∧ C.length = p.1 ∧ IsPath k C 0 ∧ p.2 < k

variable {A A' C C' : List (Bool × ℕ)} {t u a k : ℕ}

/-- The points of a line. -/
theorem isPoint_iff (hC : IsPath k C 0) : IsPoint (A ++ C) (C.length, a) ↔ a < k := by
  refine ⟨?_, fun h => ⟨A, C, k, rfl, rfl, hC, h⟩⟩
  rintro ⟨A₀, C₀, k₀, hw, hl, hC₀, ha⟩
  obtain ⟨-, rfl⟩ := List.append_inj' hw hl.symm
  exact hC.left_unique hC₀ ▸ ha

/-- The points above a line do not see the word below it. -/
theorem IsPoint.above (h : IsPoint (A ++ C) (t, a)) (ht : t ≤ C.length) :
    IsPoint (A' ++ C) (t, a) := by
  obtain ⟨A₀, C₀, k₀, hw, hl, hC₀, ha⟩ := h
  obtain ⟨B, -, rfl⟩ | ⟨B, -, rfl⟩ := List.append_eq_append_iff.1 hw
  · exact ⟨A' ++ B, C₀, k₀, by simp, hl, hC₀, ha⟩
  · obtain rfl : B = [] := List.length_eq_zero_iff.1 (by
      simp only [List.length_append] at hl ht
      omega)
    exact ⟨A', C, k₀, rfl, by simpa using hl, by simpa using hC₀, ha⟩

/-- The points below a line see the word above it only through its number of strands. -/
theorem IsPoint.below (h : IsPoint (A ++ C) (C.length + u, a)) (hw : IsPath 0 (A ++ C) 0)
    (hw' : IsPath 0 (A ++ C') 0) : IsPoint (A ++ C') (C'.length + u, a) := by
  obtain ⟨A₀, C₀, k₀, he, hl, hC₀, ha⟩ := h
  obtain ⟨B, rfl, rfl⟩ : ∃ B, A = A₀ ++ B ∧ C₀ = B ++ C := by
    obtain ⟨B, rfl, rfl⟩ | ⟨B, hA, hC⟩ := List.append_eq_append_iff.1 he
    · obtain rfl : B = [] := List.length_eq_zero_iff.1 (by
        simp only [List.length_append] at hl
        omega)
      exact ⟨[], by simp, by simp⟩
    · exact ⟨B, hA, hC⟩
  refine ⟨A₀, B ++ C', k₀, by simp, ?_, ?_, ha⟩
  · simp only [List.length_append] at hl ⊢
    omega
  · obtain ⟨n, hB, hC⟩ := isPath_append.1 hC₀
    obtain ⟨n', hA, hC'⟩ := isPath_append.1 hw'
    obtain ⟨n'', hA'', hC''⟩ := isPath_append.1 hw
    obtain rfl := hA.right_unique hA''
    obtain rfl := hC.left_unique hC''
    exact isPath_append.2 ⟨_, hB, hC'⟩

variable {K : Type*} [Ring K] {V : List (Bool × ℕ) → Type*} [∀ w, AddCommGroup (V w)]
  [∀ w, Module K (V w)]

/-- The operators at the points of a word. -/
def dots (x : ∀ w, ℕ × ℕ → Module.End K (V w)) (w : List (Bool × ℕ)) : Set (Module.End K (V w)) :=
  x w '' {p | IsPoint w p}

/-- The operators at the points outside the middle `M` are carried to those outside `M'`. -/
def Intertwines (x : ∀ w, ℕ × ℕ → Module.End K (V w)) (A M M' C : List (Bool × ℕ))
    (e : V (A ++ (M ++ C)) →ₗ[K] V (A ++ (M' ++ C))) : Prop :=
  (∀ t a, t ≤ C.length → IsPoint (A ++ (M ++ C)) (t, a) →
    x _ (t, a) ∘ₗ e = e ∘ₗ x _ (t, a)) ∧
  ∀ u a, IsPoint (A ++ (M ++ C)) ((M ++ C).length + u, a) →
    x _ ((M' ++ C).length + u, a) ∘ₗ e = e ∘ₗ x _ ((M ++ C).length + u, a)

/-- Operators at the points that agree along maxima, minima and strands, commute, and have equal
squares at neighbours. -/
structure IsDotSystem (x : ∀ w, ℕ × ℕ → Module.End K (V w)) : Prop where
  /-- The operators commute. -/
  comm {w} (hw : IsPath 0 w 0) {p q} (hp : IsPoint w p) (hq : IsPoint w q) :
    Commute (x w p) (x w q)
  /-- The two ends of a maximum or a minimum agree. -/
  pair {w A C b i} (hw : IsPath 0 w 0) (he : w = A ++ (b, i) :: C) :
    x w (if b = true then C.length + 1 else C.length, i) =
      x w (if b = true then C.length + 1 else C.length, i + 1)
  /-- A strand on the left of a piece. -/
  left {w A C b i a} (hw : IsPath 0 w 0) (he : w = A ++ (b, i) :: C) (ha : a < i) :
    x w (C.length + 1, a) = x w (C.length, a)
  /-- A strand on the right of a piece. -/
  right {w A C b i a} (hw : IsPath 0 w 0) (he : w = A ++ (b, i) :: C) (ha : i ≤ a)
      (hp : IsPoint w (if b = true then C.length else C.length + 1, a)) :
    x w (C.length + 1, if b = true then a + 2 else a) =
      x w (C.length, if b = true then a else a + 2)
  /-- Neighbours have equal squares. -/
  neighbour {w t a} (hw : IsPath 0 w 0) (hp : IsPoint w (t, a + 1)) :
    x w (t, a) * x w (t, a) = x w (t, a + 1) * x w (t, a + 1)

variable {x : ∀ w, ℕ × ℕ → Module.End K (V w)} {w : List (Bool × ℕ)} {b : Bool} {i : ℕ}

/-- A point below a piece that is no end of its maximum has its operator above the piece. -/
theorem IsDotSystem.exists_above (hx : IsDotSystem x) (hw : IsPath 0 w 0)
    (he : w = A ++ (b, i) :: C) (hp : IsPoint w (C.length + 1, a))
    (ha : b = true → a ≠ i ∧ a ≠ i + 1) :
    ∃ a', IsPoint w (C.length, a') ∧ x w (C.length + 1, a) = x w (C.length, a') := by
  subst he
  obtain ⟨k, -, hsC⟩ := isPath_append.1 hw
  have hak : a < k := (isPoint_iff (C := (b, i) :: C) hsC).1 hp
  have hC : ∀ k' a', IsPath k' C 0 → a' < k' → IsPoint (A ++ (b, i) :: C) (C.length, a') :=
    fun k' a' h h' => ⟨A ++ [(b, i)], C, k', by simp, rfl, h, h'⟩
  cases b
  · obtain ⟨hik, hC'⟩ := hsC
    rcases Nat.lt_or_ge a i with h | h
    · exact ⟨a, hC _ _ hC' (by omega), hx.left hw rfl h⟩
    · exact ⟨a + 2, hC _ _ hC' (by omega), hx.right (b := false) hw rfl h hp⟩
  · obtain ⟨hik, hC'⟩ := hsC
    obtain ⟨h₁, h₂⟩ := ha rfl
    rcases Nat.lt_or_ge a i with h | h
    · exact ⟨a, hC _ _ hC' (by omega), hx.left hw rfl h⟩
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
      have hp' := hC _ a' hC' (by omega)
      exact ⟨a', hp', hx.right (b := true) hw rfl (by omega) hp'⟩

/-- A point above a piece that is no end of its minimum has its operator below the piece. -/
theorem IsDotSystem.exists_below (hx : IsDotSystem x) (hw : IsPath 0 w 0)
    (he : w = A ++ (b, i) :: C) (hp : IsPoint w (C.length, a))
    (ha : b = false → a ≠ i ∧ a ≠ i + 1) :
    ∃ a', IsPoint w (C.length + 1, a') ∧ x w (C.length, a) = x w (C.length + 1, a') := by
  subst he
  obtain ⟨k, -, hsC⟩ := isPath_append.1 hw
  have hk : ∀ a', a' < k → IsPoint (A ++ (b, i) :: C) (C.length + 1, a') :=
    fun a' h => ⟨A, (b, i) :: C, k, rfl, rfl, hsC, h⟩
  have hak : ∀ k', IsPath k' C 0 → a < k' := fun k' h => by
    rw [show A ++ (b, i) :: C = (A ++ [(b, i)]) ++ C by simp] at hp
    exact (isPoint_iff h).1 hp
  cases b
  · obtain ⟨hik, hC'⟩ := hsC
    have := hak _ hC'
    obtain ⟨h₁, h₂⟩ := ha rfl
    rcases Nat.lt_or_ge a i with h | h
    · exact ⟨a, hk _ (by omega), (hx.left hw rfl h).symm⟩
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
      have hp' := hk a' (by omega)
      exact ⟨a', hp', (hx.right (b := false) hw rfl (by omega) hp').symm⟩
  · obtain ⟨hik, hC'⟩ := hsC
    have := hak _ hC'
    rcases Nat.lt_or_ge a i with h | h
    · exact ⟨a, hk _ (by omega), (hx.left hw rfl h).symm⟩
    · exact ⟨a + 2, hk _ (by omega), (hx.right (b := true) hw rfl h hp).symm⟩

/-- The three kinds of lines around two steps. -/
theorem line_cases (t : ℕ) (C : List (Bool × ℕ)) :
    t ≤ C.length ∨ t = C.length + 1 ∨ ∃ u, t = C.length + 2 + u := by
  rcases Nat.lt_or_ge t (C.length + 2) with h | h
  · omega
  · exact Or.inr (Or.inr ⟨t - (C.length + 2), by omega⟩)

/-- **A point of the middle line after a move has the operator of an outer point** unless it is
on a circle by itself. -/
theorem IsDotSystem.exists_outer (hx : IsDotSystem x) {p q : ℕ}
    (hw : IsPath 0 (A ++ ([(false, p), (true, q)] ++ C)) 0) (hpq : p ≠ q)
    (h : IsPoint (A ++ ([(false, p), (true, q)] ++ C)) (C.length + 1, a)) :
    (∃ a', IsPoint (A ++ ([(false, p), (true, q)] ++ C)) (C.length, a') ∧
      x _ (C.length + 1, a) = x (A ++ ([(false, p), (true, q)] ++ C)) (C.length, a')) ∨
    ∃ a', IsPoint (A ++ ([(false, p), (true, q)] ++ C)) (C.length + 2 + 0, a') ∧
      x _ (C.length + 1, a) = x (A ++ ([(false, p), (true, q)] ++ C)) (C.length + 2 + 0, a') := by
  have he₁ : A ++ ([(false, p), (true, q)] ++ C) = A ++ (false, p) :: (true, q) :: C := rfl
  have he₂ : A ++ ([(false, p), (true, q)] ++ C) = (A ++ [(false, p)]) ++ (true, q) :: C := by simp
  obtain ⟨n, -, hn⟩ := isPath_append.1 hw
  obtain ⟨hp, hq, hC⟩ := hn
  have hline : ∀ a', a' < n + 2 →
      IsPoint (A ++ ([(false, p), (true, q)] ++ C)) (C.length + 1, a') := fun a' ha' =>
    ⟨A ++ [(false, p)], (true, q) :: C, n + 2, he₂, rfl, ⟨hq, hC⟩, ha'⟩
  by_cases hq' : a = q ∨ a = q + 1
  · by_cases hp' : a = p ∨ a = p + 1
    · -- the shared end of a zigzag: its minimum leads to the other end
      have hpair := hx.pair hw he₁
      simp only [Bool.false_eq_true, if_false, List.length_cons] at hpair
      obtain ⟨a', ha', ha'', hxa⟩ : ∃ a', a' < n + 2 ∧ (a' ≠ q ∧ a' ≠ q + 1) ∧
          x _ (C.length + 1, a) = x (A ++ ([(false, p), (true, q)] ++ C)) (C.length + 1, a') := by
        rcases hp' with rfl | rfl
        · exact ⟨a + 1, by omega, by omega, hpair⟩
        · exact ⟨p, by omega, by omega, hpair.symm⟩
      rw [hxa]
      exact Or.inl (hx.exists_above hw he₂ (hline _ ha') fun _ => ha'')
    · exact Or.inr (hx.exists_below hw he₁ h fun _ => by omega)
  · exact Or.inl (hx.exists_above hw he₂ h fun _ => by omega)

variable {M M' : List (Bool × ℕ)} {e : V (A ++ (M ++ C)) →ₗ[K] V (A ++ (M' ++ C))}

/-- An operator at a point outside the new middle comes from one at an outer point. -/
theorem Intertwines.exists_old (he : Intertwines x A M M' C e) (hw : IsPath 0 (A ++ (M ++ C)) 0)
    (hw' : IsPath 0 (A ++ (M' ++ C)) 0) (hp : IsPoint (A ++ (M' ++ C)) (t, a))
    (ht : t ≤ C.length ∨ (M' ++ C).length ≤ t) :
    ∃ y ∈ dots x (A ++ (M ++ C)), ∀ v, x _ (t, a) (e v) = e (y v) := by
  rcases ht with ht | ht
  · have hp' : IsPoint (A ++ (M ++ C)) (t, a) := by
      rw [← List.append_assoc] at hp ⊢
      exact hp.above ht
    exact ⟨_, ⟨_, hp', rfl⟩, fun v => LinearMap.congr_fun (he.1 t a ht hp') v⟩
  · obtain ⟨u, rfl⟩ := Nat.le.dest ht
    have hp' := hp.below hw' hw
    exact ⟨_, ⟨_, hp', rfl⟩, fun v => LinearMap.congr_fun (he.2 u a hp') v⟩

/-- An operator at a point outside the old middle goes to one at an outer point. -/
theorem Intertwines.exists_new (he : Intertwines x A M M' C e) (hw : IsPath 0 (A ++ (M ++ C)) 0)
    (hw' : IsPath 0 (A ++ (M' ++ C)) 0) (hp : IsPoint (A ++ (M ++ C)) (t, a))
    (ht : t ≤ C.length ∨ (M ++ C).length ≤ t) :
    ∃ y ∈ dots x (A ++ (M' ++ C)), ∀ v, y (e v) = e (x _ (t, a) v) := by
  rcases ht with ht | ht
  · have hp' : IsPoint (A ++ (M' ++ C)) (t, a) := by
      have h := hp
      rw [← List.append_assoc] at h ⊢
      exact h.above ht
    exact ⟨_, ⟨_, hp', rfl⟩, fun v => LinearMap.congr_fun (he.1 t a ht hp) v⟩
  · obtain ⟨u, rfl⟩ := Nat.le.dest ht
    exact ⟨_, ⟨_, hp.below hw hw', rfl⟩, fun v => LinearMap.congr_fun (he.2 u a hp) v⟩

/-- A move to a maximum over a minimum carries operators to operators, both ways. -/
theorem IsDotSystem.exchange_dots (hx : IsDotSystem x) {i j p q : ℕ} (hpq : p ≠ q)
    (e : V (A ++ ([(true, i), (false, j)] ++ C)) →ₗ[K] V (A ++ ([(false, p), (true, q)] ++ C)))
    (hw : IsPath 0 (A ++ ([(true, i), (false, j)] ++ C)) 0)
    (hw' : IsPath 0 (A ++ ([(false, p), (true, q)] ++ C)) 0)
    (he : Intertwines x A [(true, i), (false, j)] [(false, p), (true, q)] C e) :
    (∀ y ∈ dots x _, ∃ y' ∈ dots x _, ∀ v, y' (e v) = e (y v)) ∧
      ∀ y' ∈ dots x _, ∃ y ∈ dots x _, ∀ v, y' (e v) = e (y v) := by
  constructor <;> rintro _ ⟨⟨t, a⟩, hp, rfl⟩
  · rcases line_cases t C with ht | rfl | ⟨u, rfl⟩
    · exact he.exists_new hw hw' hp (Or.inl ht)
    · obtain ⟨a', hp', hxa⟩ := hx.exists_below (b := true) (i := i) hw (C := (false, j) :: C)
        (a := a) rfl hp (fun h => Bool.noConfusion h)
      rw [show x _ (C.length + 1, a) =
        x (A ++ ([(true, i), (false, j)] ++ C)) (C.length + 2, a') from hxa]
      exact he.exists_new hw hw' hp' (Or.inr le_rfl)
    · exact he.exists_new hw hw' hp (Or.inr (Nat.le_add_right _ _))
  · rcases line_cases t C with ht | rfl | ⟨u, rfl⟩
    · exact he.exists_old hw hw' hp (Or.inl ht)
    · rcases hx.exists_outer hw' hpq hp with ⟨a', hp', hxa⟩ | ⟨a', hp', hxa⟩ <;> rw [hxa]
      · exact he.exists_old hw hw' hp' (Or.inl le_rfl)
      · exact he.exists_old hw hw' hp' (Or.inr le_rfl)
    · exact he.exists_old hw hw' hp (Or.inr (Nat.le_add_right _ _))

/-- The insertion of a zigzag carries operators to operators, both ways. -/
theorem IsDotSystem.zigzag_dots (hx : IsDotSystem x) {p q : ℕ} (hpq : p ≠ q)
    (e : V (A ++ C) →ₗ[K] V (A ++ ([(false, p), (true, q)] ++ C)))
    (hw : IsPath 0 (A ++ C) 0) (hw' : IsPath 0 (A ++ ([(false, p), (true, q)] ++ C)) 0)
    (he : Intertwines x A [] [(false, p), (true, q)] C e) :
    (∀ y ∈ dots x _, ∃ y' ∈ dots x _, ∀ v, y' (e v) = e (y v)) ∧
      ∀ y' ∈ dots x _, ∃ y ∈ dots x _, ∀ v, y' (e v) = e (y v) := by
  constructor <;> rintro _ ⟨⟨t, a⟩, hp, rfl⟩
  · exact he.exists_new hw hw' hp (le_total t C.length)
  · rcases line_cases t C with ht | rfl | ⟨u, rfl⟩
    · exact he.exists_old hw hw' hp (Or.inl ht)
    · rcases hx.exists_outer hw' hpq hp with ⟨a', hp', hxa⟩ | ⟨a', hp', hxa⟩ <;> rw [hxa]
      · exact he.exists_old hw hw' hp' (Or.inl le_rfl)
      · exact he.exists_old hw hw' hp' (Or.inr le_rfl)
    · exact he.exists_old hw hw' hp (Or.inr (Nat.le_add_right _ _))

/-- **One vector generates the space of a flat word without ends under the operators at its
points, and these square to zero.** -/
theorem IsDotSystem.exists_cyclic_vector (hx : IsDotSystem x)
    (nil : ∃ g : V [], Submodule.span K {g} = ⊤)
    (exchange : ∀ (A C : List (Bool × ℕ)) (i j : ℕ),
      IsPath 0 (A ++ ([(true, i), (false, j)] ++ C)) 0 →
        (j ≤ i → ∃ e : V (A ++ ([(true, i), (false, j)] ++ C)) →ₗ[K] V (A ++ ([(false, j), (true, i + 2)] ++ C)),
          Function.Surjective e ∧
          Intertwines x A [(true, i), (false, j)] [(false, j), (true, i + 2)] C e) ∧
        (i ≤ j → ∃ e : V (A ++ ([(true, i), (false, j)] ++ C)) →ₗ[K] V (A ++ ([(false, j + 2), (true, i)] ++ C)),
          Function.Surjective e ∧
          Intertwines x A [(true, i), (false, j)] [(false, j + 2), (true, i)] C e))
    (zigzag : ∀ (A C : List (Bool × ℕ)) (j : ℕ), IsPath 0 (A ++ C) 0 →
      (IsPath 0 (A ++ ([(false, j), (true, j + 1)] ++ C)) 0 →
        ∃ e : V (A ++ C) →ₗ[K] V (A ++ ([(false, j), (true, j + 1)] ++ C)), Function.Surjective e ∧
        Intertwines x A [] [(false, j), (true, j + 1)] C e) ∧
      (IsPath 0 (A ++ ([(false, j + 1), (true, j)] ++ C)) 0 →
        ∃ e : V (A ++ C) →ₗ[K] V (A ++ ([(false, j + 1), (true, j)] ++ C)), Function.Surjective e ∧
        Intertwines x A [] [(false, j + 1), (true, j)] C e))
    (circle : ∀ (A C : List (Bool × ℕ)) (j : ℕ), IsPath 0 (A ++ C) 0 →
      IsPath 0 (A ++ ([(false, j), (true, j)] ++ C)) 0 →
        ∃ (ι : V (A ++ C) →ₗ[K] V (A ++ ([(false, j), (true, j)] ++ C)))
          (π : V (A ++ ([(false, j), (true, j)] ++ C)) →ₗ[K] V (A ++ C)), Function.Exact ι π ∧
          Intertwines x A [] [(false, j), (true, j)] C ι ∧
          (Function.Surjective fun v => π (x _ (C.length + 1, j) (ι v))) ∧
          (IsPath 0 C 0 → x (A ++ ([(false, j), (true, j)] ++ C)) (C.length + 1, j) *
            x _ (C.length + 1, j) = 0))
    {w : List (Bool × ℕ)} (hw : IsPath 0 w 0) :
    (∃ g : V w, IsCyclicVector (dots x w) g) ∧ ∀ y ∈ dots x w, y * y = 0 := by
  have hexchange : ∀ A C i j, IsPath 0 (A ++ ([(true, i), (false, j)] ++ C)) 0 → j ≤ i →
      IsPath 0 (A ++ ([(false, j), (true, i + 2)] ++ C)) 0 := fun A C i j h hji =>
    isPath_replace h fun m m' hm => by simp [IsPath] at hm ⊢; omega
  have hexchange' : ∀ A C i j, IsPath 0 (A ++ ([(true, i), (false, j)] ++ C)) 0 → i ≤ j →
      IsPath 0 (A ++ ([(false, j + 2), (true, i)] ++ C)) 0 := fun A C i j h hij =>
    isPath_replace h fun m m' hm => by simp [IsPath] at hm ⊢; omega
  -- the operators on the middle line of a bubble
  have hbubble : ∀ A C j, IsPath 0 (A ++ ([(false, j), (true, j)] ++ C)) 0 →
      ∀ a, IsPoint (A ++ ([(false, j), (true, j)] ++ C)) (C.length + 1, a) →
        (a = j ∨ a = j + 1) ∧
          x _ (C.length + 1, a) = x (A ++ ([(false, j), (true, j)] ++ C)) (C.length + 1, j) ∨
        ∃ a', IsPoint (A ++ ([(false, j), (true, j)] ++ C)) (C.length, a') ∧
          x _ (C.length + 1, a) = x (A ++ ([(false, j), (true, j)] ++ C)) (C.length, a') := by
    intro A C j h a hp
    by_cases ha : a = j ∨ a = j + 1
    · refine Or.inl ⟨ha, ?_⟩
      rcases ha with rfl | rfl
      · rfl
      · have := hx.pair (b := false) (A := A) (i := j) (C := (true, j) :: C) h rfl
        simpa using this.symm
    · exact Or.inr (hx.exists_above (b := true) (i := j) (A := A ++ [(false, j)]) (a := a) h
        (by simp) hp fun _ => by omega)
  have cyclic : ∀ {w : List (Bool × ℕ)}, IsPath 0 w 0 →
      ∃ g : V w, IsCyclicVector (dots x w) g := fun hw =>
    FlatWord.exists_cyclic_vector (dots x) nil
      (fun A C i j h =>
        ⟨fun hji => (((exchange A C i j h).1 hji).imp fun e he =>
          ⟨he.1, (hx.exchange_dots (by omega) e h (hexchange _ _ _ _ h hji) he.2).1⟩),
        fun hij => (((exchange A C i j h).2 hij).imp fun e he =>
          ⟨he.1, (hx.exchange_dots (by omega) e h (hexchange' _ _ _ _ h hij) he.2).1⟩)⟩)
      (fun A C j h =>
        ⟨fun h' => ((zigzag A C j h).1 h').imp fun e he =>
          ⟨he.1, (hx.zigzag_dots (by omega) e h h' he.2).1⟩,
        fun h' => ((zigzag A C j h).2 h').imp fun e he =>
          ⟨he.1, (hx.zigzag_dots (by omega) e h h' he.2).1⟩⟩)
      (fun A C j h h' => by
        obtain ⟨ι, π, hex, hι, honto, -⟩ := circle A C j h h'
        obtain ⟨n, -, hn, -, hC⟩ := isPath_append.1 h'
        have hj : IsPoint (A ++ ([(false, j), (true, j)] ++ C)) (C.length + 1, j) :=
          ⟨A ++ [(false, j)], (true, j) :: C, n + 2, by simp, rfl, ⟨by omega, hC⟩, by omega⟩
        refine ⟨ι, π, hex, ?_, _, ⟨_, hj, rfl⟩, honto⟩
        rintro _ ⟨⟨t, a⟩, hp, rfl⟩
        exact hι.exists_new h h' hp (le_total t C.length))
      hw
  refine ⟨cyclic hw, FlatWord.sq_eq_zero (dots x)
    (fun w hw y ⟨p, hp, hy⟩ y' ⟨p', hp', hy'⟩ => hy ▸ hy' ▸ hx.comm hw hp hp')
    (fun y ⟨p, ⟨A, C, k, hAC, _, hC, hk⟩, _⟩ => ?_)
    (fun A C i j h => ⟨fun hji => ((exchange A C i j h).1 hji).imp fun e he =>
        ⟨he.1, (hx.exchange_dots (by omega) e h (hexchange _ _ _ _ h hji) he.2).2⟩,
      fun hij => ((exchange A C i j h).2 hij).imp fun e he =>
        ⟨he.1, (hx.exchange_dots (by omega) e h (hexchange' _ _ _ _ h hij) he.2).2⟩⟩)
    (fun A C j h => ⟨fun h' => ((zigzag A C j h).1 h').imp fun e he =>
        ⟨he.1, (hx.zigzag_dots (by omega) e h h' he.2).2⟩,
      fun h' => ((zigzag A C j h).2 h').imp fun e he =>
        ⟨he.1, (hx.zigzag_dots (by omega) e h h' he.2).2⟩⟩)
    (fun A C j h h' => ?_) hw⟩
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hAC.symm
    exact absurd hk (by cases hC; omega)
  · obtain ⟨ι, π, hex, hι, honto, hzero⟩ := circle A C j h h'
    obtain ⟨g, hg⟩ := cyclic h
    obtain ⟨n, -, hn, -, hC⟩ := isPath_append.1 h'
    have hmid : ∀ a, a < n + 2 →
        IsPoint (A ++ ([(false, j), (true, j)] ++ C)) (C.length + 1, a) :=
      fun a ha => ⟨A ++ [(false, j)], (true, j) :: C, n + 2, by simp, rfl, ⟨by omega, hC⟩, ha⟩
    refine ⟨ι, ⟨g, hg.extension ι π hex ?_ ⟨_, hmid j (by omega), rfl⟩ honto⟩, ?_⟩
    · rintro _ ⟨⟨t, a⟩, hp, rfl⟩
      exact hι.exists_new h h' hp (le_total t C.length)
    rintro _ ⟨⟨t, a⟩, hp, rfl⟩
    rcases line_cases t C with ht | rfl | ⟨u, rfl⟩
    · exact Or.inr ⟨_, ⟨_, hp, rfl⟩, rfl, hι.exists_old h h' hp (Or.inl ht)⟩
    · rcases hbubble A C j h' a hp with ⟨-, hxa⟩ | ⟨a', hp', hxa⟩
      · rcases Nat.eq_zero_or_pos n with rfl | hn0
        · exact Or.inl (by rw [hxa]; exact hzero hC)
        obtain ⟨c, hc, hcj, hsq⟩ : ∃ c, c < n + 2 ∧ ¬(c = j ∨ c = j + 1) ∧
            x _ (C.length + 1, c) * x (A ++ ([(false, j), (true, j)] ++ C)) (C.length + 1, c) =
              x _ (C.length + 1, j) * x _ (C.length + 1, j) := by
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · refine ⟨2, by omega, by omega, ?_⟩
            rw [← hx.neighbour h' (hmid 2 (by omega))]
            exact (hx.neighbour h' (hmid 1 (by omega))).symm
          · refine ⟨j - 1, by omega, by omega, ?_⟩
            have := hx.neighbour (a := j - 1) h' (hmid (j - 1 + 1) (by omega))
            rwa [Nat.sub_add_cancel hj0] at this
        rcases hbubble A C j h' c (hmid c hc) with ⟨hh, -⟩ | ⟨a', hp', hxc⟩
        · exact absurd hh hcj
        refine Or.inr ⟨_, ⟨_, hp', rfl⟩, ?_, hι.exists_old h h' hp' (Or.inl le_rfl)⟩
        rw [hxa, ← hsq, hxc]
      · exact Or.inr ⟨_, ⟨_, hp', rfl⟩, by rw [hxa],
          hι.exists_old h h' hp' (Or.inl le_rfl)⟩
    · exact Or.inr ⟨_, ⟨_, hp, rfl⟩, rfl,
        hι.exists_old h h' hp (Or.inr (Nat.le_add_right _ _))⟩

end Diagram.FlatWord
