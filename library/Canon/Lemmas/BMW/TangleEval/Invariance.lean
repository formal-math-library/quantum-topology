import Canon.Lemmas.BMW.TangleEval.Basic

/-!
# Invariance of the state sum under the regular moves
-/

open Diagram

namespace TangleEval

/-- All lists of Booleans of length `k`. -/
def states : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (states k).map (false :: ·) ++ (states k).map (true :: ·)

/-- Every list of booleans of length `k` is a state on `k` ends. -/
theorem mem_states {k : ℕ} {x : List Bool} (h : x.length = k) : x ∈ states k := by
  induction k generalizing x with
  | zero => simp [states, List.length_eq_zero_iff.1 h]
  | succ k ih =>
    match x, h with
    | a :: x, h => cases a <;> simp [states, ih (show x.length = k by simpa using h)]

/-- A non-empty word determines its numbers of ends at the bottom and the top. -/
theorem isSliced_unique {L : List (List Elementary)} (hne : L ≠ []) {k h k' h' : ℕ}
    (h₁ : IsSliced L k h) (h₂ : IsSliced L k' h') : k = k' ∧ h = h' := by
  induction L generalizing h h' with
  | nil => exact absurd rfl hne
  | cons s L ih =>
    refine ⟨?_, h₁.1.symm.trans h₂.1⟩
    by_cases hL : L = []
    · subst hL
      exact (show k = simpleEnds s false from h₁.2).trans
        (show k' = simpleEnds s false from h₂.2).symm
    · exact (ih hL h₁.2 h₂.2).1

/-- Padding a sliced word by strands at both sides adds their numbers to both ends. -/
theorem isSliced_map_pad {L : List (List Elementary)} {k h : ℕ} (hL : IsSliced L k h) (l r : ℕ) :
    IsSliced (L.map (Sliced.pad l r)) (l + k + r) (l + h + r) := by
  induction L generalizing h with
  | nil => have hk : k = h := hL; subst hk; exact rfl
  | cons s L ih =>
    refine ⟨?_, ?_⟩
    · rw [simpleEnds_pad, hL.1]
    · rw [simpleEnds_pad]; exact ih hL.2

/-- A word between other rows splits at the two sides of the local diagram. -/
theorem isSliced_split {u v L : List (List Elementary)} {n l r k h : ℕ} (hne : L ≠ [])
    (hL : IsSliced L k h) (hw : IsSliced (u ++ L.map (Sliced.pad l r) ++ v) n n) :
    IsSliced u (l + h + r) n ∧ IsSliced v n (l + k + r) := by
  rw [List.append_assoc, isSliced_append] at hw
  obtain ⟨p, hu, hrest⟩ := hw
  rw [isSliced_append] at hrest
  obtain ⟨q, hL', hv⟩ := hrest
  obtain ⟨rfl, rfl⟩ := isSliced_unique (by simpa using hne) hL' (isSliced_map_pad hL l r)
  exact ⟨hu, hv⟩

/-- Two local diagrams with the same end points and the same state sums give the same state sums
between other rows. -/
theorem wordW_replace {u v L L' : List (List Elementary)} {n l r k h : ℕ} {t b : List Bool}
    (hne : L ≠ []) (hL : IsSliced L k h) (hL' : IsSliced L' k h)
    (heq : ∀ x ∈ states h, ∀ y ∈ states k, wordW L x y = wordW L' x y)
    (hw : IsSliced (u ++ L.map (Sliced.pad l r) ++ v) n n) (ht : t.length = n) :
    wordW (u ++ L.map (Sliced.pad l r) ++ v) t b =
      wordW (u ++ L'.map (Sliced.pad l r) ++ v) t b := by
  obtain ⟨hu, -⟩ := isSliced_split hne hL hw
  rw [wordW_context hu hL ht, wordW_context hu hL' ht]
  exact sumStates_congr fun x _ => sumStates_congr fun m hm => sumStates_congr fun y _ =>
    sumStates_congr fun m' hm' => by rw [heq m (mem_states hm) m' (mem_states hm')]

/-- Both sides of each regular move are sliced on at most three ends and have equal state sums. -/
theorem regularMoves_weights : ∀ p ∈ Sliced.regularMoves, p.1 ≠ [] ∧
    ∃ k ≤ 3, ∃ h ≤ 3, IsSliced p.1 k h ∧ IsSliced p.2 k h ∧
      ∀ x ∈ states h, ∀ y ∈ states k, wordW p.1 x y = wordW p.2 x y := by
  decide +kernel

/-- The weight of a word of one slice is that of the slice. -/
theorem wordW_singleton {s : List Elementary} {t b : List Bool}
    (hb : b.length = simpleEnds s false) : wordW [s] t b = rowW s t b := by
  simp only [wordW, mul_ite, mul_one, mul_zero]
  rw [sumStates_ite' hb]

/-- The weight of a word of two slices is the sum over the states between them. -/
theorem wordW_pair {s₁ s₂ : List Elementary} {t b : List Bool}
    (hb : b.length = simpleEnds s₂ false) :
    wordW [s₁, s₂] t b =
      sumStates (simpleEnds s₁ false) fun m => rowW s₁ t m * rowW s₂ m b := by
  rw [wordW]
  exact sumStates_congr fun m _ => by rw [wordW_singleton hb]

/-- A condition independent of the state comes out of a sum over states. -/
theorem sumStates_ite_const (k : ℕ) (P : Prop) [Decidable P] (f : List Bool → K) :
    sumStates k (fun x => if P then f x else 0) = if P then sumStates k f else 0 := by
  by_cases h : P <;> simp [h, sumStates_zero]

/-- The state sums do not change when two pieces of a row are drawn at different heights. -/
theorem wordW_heights (s₁ s₂ : List Elementary) {t b : List Bool}
    (ht : t.length = simpleEnds (s₁ ++ s₂) true) (hb : b.length = simpleEnds (s₁ ++ s₂) false) :
    wordW [s₁ ++ s₂] t b =
        wordW [s₁ ++ List.replicate (simpleEnds s₂ true) Elementary.id,
          List.replicate (simpleEnds s₁ false) Elementary.id ++ s₂] t b ∧
    wordW [s₁ ++ s₂] t b =
        wordW [List.replicate (simpleEnds s₁ true) Elementary.id ++ s₂,
          s₁ ++ List.replicate (simpleEnds s₂ false) Elementary.id] t b := by
  rw [simpleEnds_append'] at ht hb
  obtain ⟨t₁, t₂, rfl, ht₁, ht₂⟩ : ∃ t₁ t₂, t = t₁ ++ t₂ ∧ t₁.length = simpleEnds s₁ true ∧
      t₂.length = simpleEnds s₂ true :=
    ⟨t.take (simpleEnds s₁ true), t.drop (simpleEnds s₁ true), (List.take_append_drop _ _).symm,
      by simp; omega, by simp; omega⟩
  obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ : ∃ b₁ b₂, b = b₁ ++ b₂ ∧ b₁.length = simpleEnds s₁ false ∧
      b₂.length = simpleEnds s₂ false :=
    ⟨b.take (simpleEnds s₁ false), b.drop (simpleEnds s₁ false), (List.take_append_drop _ _).symm,
      by simp; omega, by simp; omega⟩
  rw [wordW_singleton (by simp [simpleEnds_append']; omega), rowW_append ht₁ hb₁,
    wordW_pair (by simp [simpleEnds_append', simpleEnds_replicate]; omega),
    wordW_pair (by simp [simpleEnds_append', simpleEnds_replicate]; omega)]
  simp only [simpleEnds_append', simpleEnds_replicate, sumStates_append]
  constructor
  · rw [sumStates_congr fun m₁ hm₁ => sumStates_congr fun m₂ hm₂ => by
      rw [rowW_append ht₁ hm₁, rowW_replicate ht₂ hm₂,
        rowW_append (by simp [simpleEnds_replicate, hm₁]) (by simp [simpleEnds_replicate, hb₁]),
        rowW_replicate hm₁ hb₁]]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, sumStates_ite ht₂,
      sumStates_ite' hb₁, sumStates_ite_const]
  · rw [sumStates_congr fun m₁ hm₁ => sumStates_congr fun m₂ hm₂ => by
      rw [rowW_append (by simp [simpleEnds_replicate, ht₁]) (by simp [simpleEnds_replicate, hm₁]),
        rowW_replicate ht₁ hm₁, rowW_append hm₁ hb₁, rowW_replicate hm₂ hb₂]]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, sumStates_ite ht₁,
      sumStates_ite' hb₂]
    ring

/-- The state sums are unchanged by a regular move. -/
theorem wordW_regularMove {w w' : List (List Elementary)} {n : ℕ} {t b : List Bool}
    (hm : Sliced.IsRegularMove w w') (hw : IsSliced w n n) (ht : t.length = n) :
    wordW w t b = wordW w' t b := by
  obtain ⟨u, v, L, R, l, r, hm, rfl, rfl⟩ := hm
  rcases hm with hm | ⟨s₁, s₂, rfl, hR⟩
  · obtain ⟨hne, k, -, h, -, hL, hR, heq⟩ := regularMoves_weights _ hm
    exact wordW_replace hne hL hR heq hw ht
  · have hmem : ∀ {j : ℕ} {x : List Bool}, x ∈ states j → x.length = j := by
      intro j
      induction j with
      | zero => simp [states]
      | succ j ih =>
        intro x hx
        simp only [states, List.mem_append, List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;> simp [ih hy]
    refine wordW_replace (k := simpleEnds (s₁ ++ s₂) false) (h := simpleEnds (s₁ ++ s₂) true)
      (by simp) ⟨rfl, rfl⟩ ?_ (fun x hx y hy => ?_) hw ht
    · rcases hR with rfl | rfl <;>
        simp [IsSliced, simpleEnds_append', simpleEnds_replicate]
    · rcases hR with rfl | rfl
      · exact (wordW_heights s₁ s₂ (hmem hx) (hmem hy)).1
      · exact (wordW_heights s₁ s₂ (hmem hx) (hmem hy)).2

/-- Sums over lists of a length are sums over functions on `Fin n`. -/
theorem sumStates_eq_sum (n : ℕ) (f : List Bool → K) :
    sumStates n f = ∑ x : Fin n → Bool, f (List.ofFn x) := by
  induction n generalizing f with
  | zero => simp [sumStates]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
    simp [sumStates, ih, add_comm, List.ofFn_succ]

/-- The matrix of state sums of a word. -/
def wordMatrix (n : ℕ) (w : List (List Elementary)) :
    Matrix (Fin n → Bool) (Fin n → Bool) K :=
  fun x y => wordW w (List.ofFn x) (List.ofFn y)

/-- Words related by regular moves have equal matrices. -/
theorem wordMatrix_eq_of_rel {n : ℕ} {a b : {w : List (List Elementary) // IsSliced w n n}}
    (h : (Sliced.regularSetoid n).r a b) : wordMatrix n a.1 = wordMatrix n b.1 := by
  induction h with
  | rel x y hxy =>
    funext p q
    exact wordW_regularMove hxy x.2 List.length_ofFn
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The state sums of tangles, as a homomorphism of monoids to matrices. -/
def toMatrix (n : ℕ) : StripTangle n →* Matrix (Fin n → Bool) (Fin n → Bool) K where
  toFun := Quotient.lift (fun a => wordMatrix n a.1) fun _ _ h => wordMatrix_eq_of_rel h
  map_one' := by
    funext p q
    change (if List.ofFn p = List.ofFn q then (1 : K) else 0) = _
    simp [Matrix.one_apply, List.ofFn_inj]
  map_mul' x y := Quotient.inductionOn₂ x y fun a b => by
    funext p q
    change wordW (a.1 ++ b.1) _ _ = _
    rw [wordW_append a.2 List.length_ofFn, sumStates_eq_sum, Matrix.mul_apply]
    rfl

/-- The matrix of the tangle of a word is the matrix of the word. -/
theorem toMatrix_mk {n : ℕ} (w : List (List Elementary)) (h : IsSliced w n n) :
    toMatrix n (StripTangle.mk w h) = wordMatrix n w :=
  rfl

end TangleEval
