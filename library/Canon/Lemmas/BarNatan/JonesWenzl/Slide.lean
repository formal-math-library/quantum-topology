/-
Sliding a cap through the words of crossings of a full twist.
-/
import Mathlib.Data.List.Range
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-!
# Sliding a cap through a full twist

A word is a list of crossing positions: `j` stands for a crossing of the strands `j` and
`j + 1`, counted from `0`.  The relation `BarNatan.TwistSlide.Slide` records which words of
crossings on `n` strands a cap at position `i` slides through, using only

* far commutation of crossings with crossings and with the cap,
* the pair move: a cap at `i` followed by the crossings `j`, `i` with `|i - j| = 1` is a cap at
  `j`, with degree `1` and shift `1`,
* the kink: a cap at `i` followed by the crossing `i` is the cap, with degree `1` and shift `2`.

No braid relation is used.  The results say that a cap slides through the full twist on `n`
strands, leaving the full twist on `n - 2` strands, with degree `2n - 2` and shift `2n`.
-/

namespace BarNatan

namespace TwistSlide

/-- The word of the crossings `0, 1, …, n - 2` on `n` strands. -/
def coxeterWord (n : ℕ) : List ℕ := List.range (n - 1)

/-- The `k`-th power of a word. -/
def wordPow (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => w ++ wordPow w k

/-- The word of the full twist on `n` strands. -/
def fullTwistWord (n : ℕ) : List ℕ := wordPow (coxeterWord n) n

/-- Two words that differ by exchanging crossings on disjoint pairs of strands. -/
inductive FarEquiv : List ℕ → List ℕ → Prop
  /-- A word is equivalent to itself. -/
  | refl (w : List ℕ) : FarEquiv w w
  /-- Two adjacent crossings on disjoint pairs of strands may be exchanged, either way round. -/
  | swap (u v : List ℕ) {j l : ℕ} (h : j + 1 < l ∨ l + 1 < j) :
      FarEquiv (u ++ j :: l :: v) (u ++ l :: j :: v)
  /-- The relation is transitive. -/
  | trans {w₁ w₂ w₃ : List ℕ} : FarEquiv w₁ w₂ → FarEquiv w₂ w₃ → FarEquiv w₁ w₃

namespace FarEquiv

/-- Far equivalence may be used inside a longer word, on the left. -/
theorem append_left (u : List ℕ) {w w' : List ℕ} (h : FarEquiv w w') :
    FarEquiv (u ++ w) (u ++ w') := by
  induction h with
  | refl w => exact refl _
  | swap x v h =>
    have := swap (u ++ x) v h
    simpa only [List.append_assoc] using this
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Far equivalence may be used inside a longer word, on the right. -/
theorem append_right (v : List ℕ) {w w' : List ℕ} (h : FarEquiv w w') :
    FarEquiv (w ++ v) (w' ++ v) := by
  induction h with
  | refl w => exact refl _
  | swap u x h =>
    have := swap u (x ++ v) h
    simpa only [List.append_assoc, List.cons_append] using this
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A crossing moves to the front of a word of crossings far from it. -/
theorem move_front (a : ℕ) :
    ∀ (w : List ℕ), (∀ l ∈ w, l + 1 < a ∨ a + 1 < l) → FarEquiv (w ++ [a]) (a :: w)
  | [], _ => refl _
  | l :: w, h => by
    have h₁ := (move_front a w fun x hx => h x (List.mem_cons_of_mem l hx)).append_left [l]
    exact h₁.trans (swap [] w (h l (List.mem_cons_self ..)))

end FarEquiv

/-- `Slide n i w w' j d s`: on `n` strands, a cap at `i` followed by the crossings of `w` slides
to the crossings of `w'` on `n - 2` strands followed by a cap at `j`, with degree `d` and
shift `s`, by far commutations, pair moves and kinks. -/
inductive Slide (n : ℕ) : ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → Prop
  /-- The empty word. -/
  | nil {i : ℕ} (hi : i + 1 < n) : Slide n i [] [] i 0 0
  /-- A crossing left of the cap. -/
  | farLeft {i j : ℕ} (hi : i + 1 < n) (h : j + 1 < i) : Slide n i [j] [j] i 0 0
  /-- A crossing right of the cap. -/
  | farRight {i j : ℕ} (h : i + 1 < j) (hj : j + 1 < n) : Slide n i [j] [j - 2] i 0 0
  /-- The pair move. -/
  | pair {i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n) (h : j + 1 = i ∨ i + 1 = j) :
      Slide n i [j, i] [] j 1 1
  /-- The kink. -/
  | kink {i : ℕ} (hi : i + 1 < n) : Slide n i [i] [] i 1 2
  /-- Two slides in a row. -/
  | append {i j l : ℕ} {u u' v v' : List ℕ} {d s d' s' : ℕ} :
      Slide n i u u' j d s → Slide n j v v' l d' s' →
        Slide n i (u ++ v) (u' ++ v') l (d + d') (s + s')
  /-- Far commutation of the crossings of the word. -/
  | far {i j : ℕ} {w₀ w w' : List ℕ} {d s : ℕ} :
      FarEquiv w₀ w → Slide n i w w' j d s → Slide n i w₀ w' j d s

namespace Slide

variable {n : ℕ}

/-- Equal data give the same slide. -/
theorem congr {i j : ℕ} {w w' : List ℕ} {d s : ℕ} (h : Slide n i w w' j d s) {i₁ j₁ : ℕ}
    {w₁ w₁' : List ℕ} {d₁ s₁ : ℕ} (hi : i = i₁) (hw : w = w₁) (hw' : w' = w₁') (hj : j = j₁)
    (hd : d = d₁) (hs : s = s₁) : Slide n i₁ w₁ w₁' j₁ d₁ s₁ := by
  subst hi hw hw' hj hd hs
  exact h

/-- A word of crossings left of the cap. -/
theorem farLeftWord {i : ℕ} (hi : i + 1 < n) :
    ∀ w : List ℕ, (∀ x ∈ w, x + 1 < i) → Slide n i w w i 0 0
  | [], _ => nil hi
  | x :: w, h => (farLeft hi (h x (List.mem_cons_self ..))).append
      (farLeftWord hi w fun y hy => h y (List.mem_cons_of_mem x hy))

/-- A word of crossings right of the cap. -/
theorem farRightWord {i : ℕ} (hi : i + 1 < n) :
    ∀ w : List ℕ, (∀ x ∈ w, i + 1 < x ∧ x + 1 < n) → Slide n i w (w.map (· - 2)) i 0 0
  | [], _ => nil hi
  | x :: w, h => (farRight (h x (List.mem_cons_self ..)).1 (h x (List.mem_cons_self ..)).2).append
      (farRightWord hi w fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Both ends of a slide are positions of caps and the words stay in range. -/
theorem range {i j : ℕ} {w w' : List ℕ} {d s : ℕ} (h : Slide n i w w' j d s) :
    i + 1 < n ∧ j + 1 < n ∧ ∀ x ∈ w', x + 3 < n := by
  induction h with
  | nil hi => exact ⟨hi, hi, by simp⟩
  | @farLeft i j hi h => exact ⟨hi, hi, by simp; omega⟩
  | @farRight i j h hj => exact ⟨by omega, by omega, by simp; omega⟩
  | pair hi hj h => exact ⟨hi, hj, by simp⟩
  | kink hi => exact ⟨hi, hi, by simp⟩
  | append _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1, ih₂.2.1, fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    exacts [ih₁.2.2 x hx, ih₂.2.2 x hx]
  | far _ _ ih => exact ih

end Slide

/-- The word `1, …, m` followed by `0, …, m - 1`, all moved up by `a`, is far equivalent to the
pairs `1 0, 2 1, …`. -/
theorem farEquiv_interleave (a : ℕ) : ∀ m : ℕ,
    FarEquiv (List.range' (a + 1) m ++ List.range' a m)
      ((List.range' a m).flatMap fun j => [j + 1, j])
  | 0 => .refl _
  | m + 1 => by
    have h₁ := FarEquiv.move_front a (List.range' (a + 2) m) (by
      intro l hl
      have := List.mem_range'_1.1 hl
      omega)
    have h₂ := (h₁.append_right (List.range' (a + 1) m)).append_left [a + 1]
    have h₃ := (farEquiv_interleave (a + 1) m).append_left [a + 1, a]
    simp only [List.range'_succ, List.flatMap_cons]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h₂ h₃ ⊢
    exact h₂.trans h₃

/-- A cap climbs through a sequence of pairs. -/
theorem slide_pairs {n : ℕ} : ∀ (m a : ℕ), a + m + 1 < n →
    Slide n a ((List.range' a m).flatMap fun j => [j + 1, j]) [] (a + m) m m
  | 0, a, h => Slide.nil (by omega)
  | m + 1, a, h => by
    have h₁ : Slide n a [a + 1, a] [] (a + 1) 1 1 :=
      Slide.pair (by omega) (by omega) (Or.inr rfl)
    exact (h₁.append (slide_pairs m (a + 1) (by omega))).congr rfl
      (by simp [List.range'_succ]) rfl (by omega) (by omega) (by omega)

/-- A cap not at the first position moves down by one through a Coxeter word. -/
theorem slide_coxeter {n i : ℕ} (h₀ : 0 < i) (hi : i + 1 < n) :
    Slide n i (coxeterWord n) (coxeterWord (n - 2)) (i - 1) 1 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = i + 2 + r := ⟨n - (i + 2), by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  have h₁ : Slide (p + 1 + 2 + r) (p + 1) (List.range' 0 p) (List.range' 0 p) (p + 1) 0 0 :=
    Slide.farLeftWord hi _ fun x hx => by
      have := List.mem_range'_1.1 hx
      omega
  have h₂ : Slide (p + 1 + 2 + r) (p + 1) [p, p + 1] [] p 1 1 :=
    Slide.pair hi (by omega) (Or.inl rfl)
  have h₃ : Slide (p + 1 + 2 + r) p (List.range' (p + 2) r)
      ((List.range' (p + 2) r).map (· - 2)) p 0 0 :=
    Slide.farRightWord (by omega) _ fun x hx => by
      have := List.mem_range'_1.1 hx
      omega
  refine (h₁.append (h₂.append h₃)).congr rfl ?_ ?_ (by omega) (by omega) (by omega)
  · rw [coxeterWord, List.range_eq_range', show p + 1 + 2 + r - 1 = p + (r + 1 + 1) by omega,
      ← List.range'_append_1, List.range'_succ, List.range'_succ]
    simp [Nat.add_assoc]
  · rw [coxeterWord, List.range_eq_range', show p + 1 + 2 + r - 2 - 1 = p + r by omega,
      ← List.range'_append_1, List.nil_append]
    congr 1
    refine List.ext_getElem (by simp) fun x _ _ => ?_
    simp
    omega

/-- A cap at the first position passes through two Coxeter words to the last position. -/
theorem slide_coxeter_sq {n : ℕ} (hn : 1 < n) :
    Slide n 0 (coxeterWord n ++ coxeterWord n) [] (n - 2) n (n + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h₁ : Slide (m + 2) 0 [0] [] 0 1 2 := Slide.kink (by omega)
  have h₂ := slide_pairs (n := m + 2) m 0 (by omega)
  have h₃ : Slide (m + 2) (0 + m) [m] [] m 1 2 :=
    (Slide.kink (i := m) (by omega)).congr (by omega) rfl rfl rfl rfl rfl
  have h₄ := h₁.append (h₂.append h₃)
  have hw : FarEquiv (coxeterWord (m + 2) ++ coxeterWord (m + 2))
      ([0] ++ ((List.range' 0 m).flatMap (fun j => [j + 1, j]) ++ [m])) := by
    have e : coxeterWord (m + 2) = List.range' 0 (m + 1) := by
      simp [coxeterWord, List.range_eq_range']
    rw [e]
    conv_lhs =>
      arg 1
      rw [List.range'_succ]
    rw [List.range'_concat]
    have := ((farEquiv_interleave 0 m).append_right [m]).append_left [0]
    simpa using this
  exact (Slide.far hw h₄).congr rfl rfl rfl (by omega) (by omega) (by omega)

/-- Powers of a word add. -/
theorem wordPow_add (w : List ℕ) : ∀ a b : ℕ, wordPow w (a + b) = wordPow w a ++ wordPow w b
  | 0, b => by simp [wordPow]
  | a + 1, b => by
    rw [Nat.add_right_comm a 1 b]
    simp [wordPow, wordPow_add w a b, List.append_assoc]

/-- A cap moves down by `t` through `t` Coxeter words. -/
theorem slide_coxeter_pow {n : ℕ} : ∀ (t i : ℕ), t ≤ i → i + 1 < n →
    Slide n i (wordPow (coxeterWord n) t) (wordPow (coxeterWord (n - 2)) t) (i - t) t t
  | 0, i, _, hi => Slide.nil hi
  | t + 1, i, h, hi =>
    ((slide_coxeter (by omega) hi).append
      (slide_coxeter_pow t (i - 1) (by omega) (by omega))).congr rfl rfl rfl (by omega)
      (by omega) (by omega)

/-- **A cap slides through a full twist**: it leaves the full twist on two strands less, with
degree `2n - 2` and shift `2n`. -/
theorem slide_fullTwist {n i : ℕ} (hi : i + 1 < n) :
    Slide n i (fullTwistWord n) (fullTwistWord (n - 2)) i (2 * n - 2) (2 * n) := by
  have h₁ := slide_coxeter_pow (n := n) i i le_rfl hi
  have h₂ := slide_coxeter_sq (n := n) (by omega)
  have h₃ := slide_coxeter_pow (n := n) (n - 2 - i) (n - 2) (by omega) (by omega)
  have h₂' : Slide n (i - i) (coxeterWord n ++ coxeterWord n) [] (n - 2) n (n + 2) :=
    h₂.congr (by omega) rfl rfl rfl rfl rfl
  refine (h₁.append (h₂'.append h₃)).congr rfl ?_ ?_ (by omega) (by omega) (by omega)
  · have : n = i + (2 + (n - 2 - i)) := by omega
    rw [fullTwistWord]
    conv_rhs => arg 2; rw [this]
    rw [wordPow_add, wordPow_add]
    simp [wordPow]
  · have : n - 2 = i + (n - 2 - i) := by omega
    rw [fullTwistWord]
    conv_rhs => arg 2; rw [this]
    rw [wordPow_add]
    simp

/-- A slide through a word gives slides through its powers when the cap comes back. -/
theorem Slide.pow {n i : ℕ} (hi : i + 1 < n) {w w' : List ℕ} {d s : ℕ}
    (h : Slide n i w w' i d s) :
    ∀ k : ℕ, Slide n i (wordPow w k) (wordPow w' k) i (k * d) (k * s)
  | 0 => (Slide.nil hi).congr rfl rfl rfl rfl (by simp) (by simp)
  | k + 1 => (h.append (Slide.pow hi h k)).congr rfl rfl rfl rfl (by ring) (by ring)

/-- **A cap slides through the powers of the full twist.** -/
theorem slide_fullTwist_pow {n i : ℕ} (hi : i + 1 < n) (k : ℕ) :
    Slide n i (wordPow (fullTwistWord n) k) (wordPow (fullTwistWord (n - 2)) k) i
      (k * (2 * n - 2)) (k * (2 * n)) :=
  (slide_fullTwist hi).pow hi k

end TwistSlide

end BarNatan
