/-
Weight paths that begin highest at a clasp.
-/
import Canon.Lemmas.AdditionalLemmas.B2Clasp.Highest

/-!
# The labels of a clasp

The matching of a normal form is turned until the points of a clasp come first.  If no chord joins
two of these points, the letters of the clasp have the highest labels, unless two single letters
are linked by double letters between them.

* `AdditionalLemmas.B2Clasp.turn`: a matching after turning its points.
* `AdditionalLemmas.B2Clasp.top_or_linked`: the labels of the first letters of a matching.
* `AdditionalLemmas.B2Clasp.top_or_chain`: the labels of the letters of a clasp.
-/

namespace AdditionalLemmas.B2Clasp

open Skein.B2 Skein.B2.Strand

section Turn

/-- Turning `n` points on a circle by `a`. -/
def turnPoint (n a x : ℕ) : ℕ :=
  if x + a < n then x + a else if x < n then x + a - n else x

/-- A matching after turning its points: the point `a` becomes the first one. -/
def turn (n a : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  turnPoint n (n - a) (f (turnPoint n a x))

variable {n a x y : ℕ} {f : ℕ → ℕ}

/-- Turning by `n - a` undoes turning by `a`. -/
theorem turnPoint_turnPoint (h : a ≤ n) (x : ℕ) :
    turnPoint n (n - a) (turnPoint n a x) = x ∧ turnPoint n a (turnPoint n (n - a) x) = x := by
  unfold turnPoint
  constructor <;> split_ifs <;> omega

/-- Turning keeps the `n` points. -/
theorem turnPoint_lt_iff (h : a ≤ n) : turnPoint n a x < n ↔ x < n := by
  unfold turnPoint
  split_ifs <;> omega

/-- Turning keeps the order of two points, unless it takes one of them past the end. -/
theorem turnPoint_lt_turnPoint (hx : x < n) (hy : y < n) :
    turnPoint n a x < turnPoint n a y ↔ (x < y ↔ (x + a < n ↔ y + a < n)) := by
  unfold turnPoint
  split_ifs <;> omega

/-- A turned matching is a matching. -/
theorem isMatching_turn (hf : IsMatching n f) (h : a ≤ n) : IsMatching n (turn n a f) := by
  refine ⟨fun i hi => ?_, fun i hi e => ?_, fun i => ?_, fun i hi => ?_⟩
  · rw [turn, turnPoint_lt_iff (Nat.sub_le _ _), hf.lt_iff, turnPoint_lt_iff h]
    exact hi
  · refine hf.ne _ ((turnPoint_lt_iff h).2 hi) ?_
    have := congrArg (turnPoint n a) e
    rwa [turn, (turnPoint_turnPoint h _).2] at this
  · rw [turn, turn, (turnPoint_turnPoint h _).2, hf.invol, (turnPoint_turnPoint h _).1]
  · rw [turn, hf.outside _ (not_lt.1 fun h' => by rw [turnPoint_lt_iff h] at h'; omega),
      (turnPoint_turnPoint h _).1]

/-- Turning keeps the crossings. -/
theorem crosses_turn (hf : IsMatching n f) (h : a ≤ n) (hx : x < n) (hy : y < n) :
    Crosses (turn n a f) x y ↔ Crosses f (turnPoint n a x) (turnPoint n a y) := by
  have hg := isMatching_turn hf h
  have e z : f (turnPoint n a z) = turnPoint n a (turn n a f z) := (turnPoint_turnPoint h _).2.symm
  have hi {u v} : turnPoint n a u = turnPoint n a v ↔ u = v :=
    (Function.LeftInverse.injective fun z => (turnPoint_turnPoint h z).1).eq_iff
  by_cases h₁ : y = x
  · exact iff_of_false (fun hc => hc.ne.1 h₁) fun hc => hc.ne.1 (hi.2 h₁)
  by_cases h₂ : y = turn n a f x
  · exact iff_of_false (fun hc => hc.ne.2 h₂) fun hc => hc.ne.2 (by rw [e, hi]; exact h₂)
  have h₃ : turn n a f y ≠ x := fun e => h₂ (by rw [← e, hg.invol])
  have h₄ : turn n a f y ≠ turn n a f x := fun e => h₁ (hg.injective e)
  rw [crosses_iff_parity h₁ h₂ h₃ h₄, crosses_iff_parity (mt hi.1 h₁)
    (by rwa [e, ne_eq, hi]) (by rwa [e, ne_eq, hi]) (by rwa [e, e, ne_eq, hi])]
  have hx' := hg.lt x hx
  have hy' := hg.lt y hy
  rw [e, e, turnPoint_lt_turnPoint hx hy, turnPoint_lt_turnPoint hx hy',
    turnPoint_lt_turnPoint hx' hy, turnPoint_lt_turnPoint hx' hy']
  clear * -
  generalize (x < y) = c₁, (x < turn n a f y) = c₂, (turn n a f x < y) = c₃,
    (turn n a f x < turn n a f y) = c₄, (x + a < n) = t₁, (y + a < n) = t₂,
    (turn n a f x + a < n) = t₃, (turn n a f y + a < n) = t₄
  grind

/-- Turning keeps that no three chords cross pairwise. -/
theorem threeFree_turn (hf : IsMatching n f) (h3 : ThreeFree n f) (h : a ≤ n) :
    ThreeFree n (turn n a f) := by
  intro i j k hi hj hk
  rw [crosses_turn hf h hi hj, crosses_turn hf h hj hk, crosses_turn hf h hi hk]
  exact h3 _ _ _ ((turnPoint_lt_iff h).2 hi) ((turnPoint_lt_iff h).2 hj)
    ((turnPoint_lt_iff h).2 hk)

end Turn

section Labels

/-- The chords at the first point of the letter `k` and at the last point of the next letter
cross. -/
def Linked (f : ℕ → ℕ) (s : List Strand) (k : ℕ) : Prop :=
  Crosses f (offset s k) (offset s (k + 2) - 1)

/-- The labels of a concatenation. -/
theorem pathLabels_append (f : ℕ → ℕ) (t : List Strand) :
    ∀ (s : List Strand) (o : ℕ),
      pathLabels f (s ++ t) o = pathLabels f s o ++ pathLabels f t (o + points s)
  | [], o => by simp [pathLabels, points]
  | .single :: s, o => by
    simp [pathLabels, pathLabels_append f t s, points, width, add_assoc]
  | .double :: s, o => by
    simp [pathLabels, pathLabels_append f t s, points, width, add_assoc]

/-- The word `t` ends with a single letter and double letters, each linked to the letter before. -/
def Active (f : ℕ → ℕ) (s t : List Strand) : Prop :=
  ∃ u r, t = u ++ single :: List.replicate r double ∧ ∀ j < r, Linked f s (u.length + j)

variable {n : ℕ} {f : ℕ → ℕ} {s : List Strand}

/-- If the chord at the last point of the letter after `t` ends beyond an entry of the first row,
the letter is linked to a single letter through double letters. -/
theorem active_of_lt (hf : IsMatching n f) (h3 : ThreeFree n f) (hn : points s ≤ n)
    (hs : ∀ k, s[k]? = some double → Crosses f (offset s k) (offset s k + 1))
    (ho : ∀ x < points s, points s ≤ f x) {t t' : List Strand} {c : Strand}
    (e : s = t ++ c :: t')
    (hb : ∀ t₀ d, t = t₀ ++ [d] → (∀ y ∈ (rows f (points t)).1, f (points t₀) ≤ y) ∧
      (Active f s t ∨ ∀ y ∈ (rows f (points t)).1, f (points t - 1) ≤ y))
    {y : ℕ} (hy : y ∈ (rows f (points t)).1) (hlt : y < f (points t + width c - 1)) :
    ∃ u r, t = u ++ single :: List.replicate r double ∧ ∀ j ≤ r, Linked f s (u.length + j) := by
  obtain rfl | ⟨t₀, d, rfl⟩ := t.eq_nil_or_concat'
  · simp [points, rows] at hy
  obtain ⟨h₁, h₂⟩ := hb t₀ d rfl
  have hw : 0 < width c := by cases c <;> decide
  have hd : 0 < width d := by cases d <;> decide
  have hp : points (t₀ ++ [d]) = points t₀ + width d := by simp [points]
  have hps : points t₀ + width d + width c ≤ points s := by
    rw [e]
    simp [points]
    omega
  have hk : offset s t₀.length = points t₀ := by
    rw [e, offset]
    simp
  have hk1 : s[t₀.length]? = some d := by
    rw [e]
    simp
  have hk2 : offset s (t₀.length + 2) = points t₀ + width d + width c := by
    rw [offset, show s = t₀ ++ [d, c] ++ t' by simp [e], List.take_left' (by simp)]
    simp [points, add_assoc]
  set b := points t₀
  set z := points (t₀ ++ [d]) + width c - 1
  have hfb := ho b (by omega)
  have hfz := ho z (by omega)
  have hbz : Crosses f b z := crosses_of_lt (by omega) (by omega) ((h₁ y hy).trans_lt hlt)
  have hl : Linked f s t₀.length := by
    rw [Linked, hk, hk2]
    convert hbz using 1
    omega
  have ha : Active f s (t₀ ++ [d]) := by
    rcases h₂ with h₂ | h₂
    · exact h₂
    cases d with
    | false => exact ⟨t₀, 0, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | true =>
      have hbe : Crosses f b (b + 1) := hk ▸ hs _ hk1
      rw [show width true = 2 from rfl] at hp hps
      have he : points (t₀ ++ [true]) - 1 = b + 1 := by omega
      have hfe := ho (b + 1) (by omega)
      have hlt' : f b < f (b + 1) := by
        have := hbe.1
        simp only [Inside] at this
        have := hf.injective.ne (show b ≠ b + 1 by omega)
        omega
      have hez : Crosses f (b + 1) z :=
        crosses_of_lt (by omega) (by omega) ((he ▸ h₂ y hy).trans_lt hlt)
      exact absurd hbz (h3 b (b + 1) z (by omega) (by omega) (by omega) hbe hez)
  obtain ⟨u, r, hu, hr⟩ := ha
  refine ⟨u, r, hu, fun j hj => ?_⟩
  rcases hj.lt_or_eq with hj | rfl
  · exact hr j hj
  · have := congrArg List.length hu
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
      at this
    rwa [show u.length + j = t₀.length by omega]

/-- The letters of a clasp have the highest labels, unless two single letters are linked by double
letters. -/
theorem top_or_linked (hf : IsMatching n f) (h3 : ThreeFree n f) (hn : points s ≤ n)
    (hs : ∀ k, s[k]? = some double → Crosses f (offset s k) (offset s k + 1))
    (ho : ∀ x < points s, points s ≤ f x) :
    pathLabels f s 0 = s.map highest ∨
      ∃ u r v, s = u ++ single :: (List.replicate r double ++ single :: v) ∧
        ∀ j ≤ r, Linked f s (u.length + j) := by
  by_contra hno
  rw [not_or] at hno
  suffices key : ∀ t t' : List Strand, s = t ++ t' → pathLabels f t 0 = t.map highest ∧
      ∀ t₀ d, t = t₀ ++ [d] → (∀ y ∈ (rows f (points t)).1, f (points t₀) ≤ y) ∧
        (Active f s t ∨ ∀ y ∈ (rows f (points t)).1, f (points t - 1) ≤ y) from
    hno.1 (key s [] (by simp)).1
  intro t
  induction t using List.reverseRecOn with
  | nil => exact fun _ _ => ⟨rfl, by simp⟩
  | append_singleton t c ih =>
    intro t' e
    rw [List.append_assoc, List.singleton_append] at e
    obtain ⟨ht, hb⟩ := ih _ e
    have key := fun y => active_of_lt hf h3 hn hs ho e hb (y := y)
    have hps : points t + width c ≤ points s := by
      rw [e]
      simp [points]
    cases c with
    | false =>
      rw [show width false = 1 from rfl] at hps key
      have hfo := ho (points t) (by omega)
      have hm : ¬ (movable (f (points t)) (rows f (points t))).Nonempty := by
        rintro ⟨y, hy⟩
        obtain ⟨hy, hlt⟩ := Finset.mem_filter.1 hy
        obtain ⟨u, r, rfl, hr⟩ := key y hy hlt
        exact hno.2 ⟨u, r, t', by simp [e], hr⟩
      have hr : rows f (points (t ++ [false])) =
          (insert (f (points t)) (rows f (points t)).1, (rows f (points t)).2) := by
        rw [points_append]
        exact (rowStep_opener (by omega) _).trans (dif_neg hm)
      refine ⟨?_, fun t₀ d htd => ?_⟩
      · have hl : stepLabel f (points t) = 0 := by rw [stepLabel, if_neg (by omega), if_neg hm]
        rw [pathLabels_append, ht, zero_add]
        simp [pathLabels, hl, highest]
      · obtain ⟨rfl, -⟩ := List.append_inj' htd rfl
        refine ⟨fun y hy => ?_, .inl ⟨t, 0, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩⟩
        rw [hr] at hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact le_rfl
        · exact not_lt.1 fun h => hm ⟨y, Finset.mem_filter.2 ⟨hy, h⟩⟩
    | true =>
      rw [show width true = 2 from rfl] at hps key
      have hfo := ho (points t) (by omega)
      have hfo' := ho (points t + 1) (by omega)
      have hX : Crosses f (points t) (points t + 1) := by
        have := hs t.length (by simp [e])
        rwa [show offset s t.length = points t by simp [e, offset]] at this
      have hlt : f (points t) < f (points t + 1) := by
        have := hX.1
        simp only [Inside] at this
        have := hf.injective.ne (show points t ≠ points t + 1 by omega)
        omega
      have hl : (stepLabel f (points t), stepLabel f (points t + 1)) = (0, 1) := by
        have h : ∀ p ∈ crossingSteps, p.1.val < 2 → p.2.val < 2 → p = (0, 1) := by decide
        exact h _ (crossingSteps_of_crosses hf h3 (by omega) hX).1
          (stepLabel_lt_two.2 (by omega)) (stepLabel_lt_two.2 (by omega))
      obtain ⟨hl₀, hl₁⟩ := Prod.mk.inj hl
      have hm : ¬ (movable (f (points t)) (rows f (points t))).Nonempty := fun hm => by
        rw [stepLabel, if_neg (by omega), if_pos hm] at hl₀
        exact absurd hl₀ (by decide)
      have hm' : (movable (f (points t + 1)) (rows f (points t + 1))).Nonempty := by
        by_contra hm'
        rw [stepLabel, if_neg (by omega), if_neg hm'] at hl₁
        exact absurd hl₁ (by decide)
      have hr : rows f (points t + 1) =
          (insert (f (points t)) (rows f (points t)).1, (rows f (points t)).2) :=
        (rowStep_opener (by omega) _).trans (dif_neg hm)
      obtain ⟨hy₀, hy₁, hy₂⟩ := max'_movable hm'
      have hr' : (rows f (points (t ++ [true]))).1 = insert (f (points t + 1))
          ((rows f (points t + 1)).1.erase ((movable _ _).max' hm')) := by
        rw [points_append]
        exact congrArg Prod.fst ((rowStep_opener (by omega) _).trans (dif_pos hm'))
      set y₀ := (movable (f (points t + 1)) (rows f (points t + 1))).max' hm'
      refine ⟨?_, fun t₀ d htd => ?_⟩
      · rw [pathLabels_append, ht, zero_add]
        simp [pathLabels, hl₀, hl₁, pairLabel, highest]
      · obtain ⟨rfl, -⟩ := List.append_inj' htd rfl
        have hR : ∀ y ∈ (rows f (points t)).1, f (points t) ≤ y := fun y hy =>
          not_lt.1 fun h => hm ⟨y, Finset.mem_filter.2 ⟨hy, h⟩⟩
        rw [hr', hr]
        refine ⟨fun y hy => ?_, ?_⟩
        · rcases Finset.mem_insert.1 hy with rfl | hy
          · exact hlt.le
          · rcases Finset.mem_insert.1 (Finset.mem_of_mem_erase hy) with rfl | hy
            · exact le_rfl
            · exact hR y hy
        · by_cases hc : ∃ y ∈ (rows f (points t)).1, y < f (points t + 1)
          · obtain ⟨y, hy, hlt⟩ := hc
            obtain ⟨u, r, hu, hr⟩ := key y hy hlt
            exact .inl ⟨u, r + 1, by rw [hu]; simp [List.replicate_succ'], fun j hj =>
              hr j (Nat.lt_succ_iff.1 hj)⟩
          · push Not at hc
            refine .inr fun y hy => ?_
            rw [points_append, show points [true] = 2 from rfl, show points t + 2 - 1 =
              points t + 1 by omega]
            rcases Finset.mem_insert.1 hy with rfl | hy
            · exact le_rfl
            · obtain ⟨hne, hy⟩ := Finset.mem_erase.1 hy
              rcases Finset.mem_insert.1 hy with rfl | hy
              · rw [hr] at hy₀
                rcases Finset.mem_insert.1 hy₀ with h | h
                · exact absurd h.symm hne
                · exact absurd (hc _ h) (not_le.2 hy₁)
              · exact hc y hy

end Labels

section Letters

variable {ls : List Letter} {f : ℕ → ℕ} {K : ℕ} {e e' : Letter}

/-- A single end is in no merged pair. -/
theorem not_isPair_of_single (he : ls[K]? = some Letter.single) :
    ¬ IsPair ls (start ls K) ∧ ∀ p, IsPair ls p → start ls K ≠ p + 1 := by
  have key : ∀ p, IsPair ls p → start ls K ≠ p ∧ start ls K ≠ p + 1 := by
    rintro p ⟨k, hk, rfl⟩
    rcases Nat.lt_trichotomy k K with h | rfl | h
    · have := start_add_le hk h
      simp only [Letter.word, List.length_cons, List.length_nil] at this
      omega
    · simp [he] at hk
    · have := start_add_le he h
      simp only [Letter.word, List.length_cons, List.length_nil] at this
      omega
  exact ⟨fun h => (key _ h).1 rfl, fun p hp => (key p hp).2⟩

/-- The exchange of merged points stays under the same ends. -/
theorem swapPairs_lt_start_iff (ls : List Letter) (k x : ℕ) :
    swapPairs (IsPair ls) x < start ls k ↔ x < start ls k := by
  have key : ∀ p, IsPair ls p → (p < start ls k ↔ p + 1 < start ls k) := by
    rintro p ⟨m, hm, rfl⟩
    rcases Nat.lt_or_ge m k with h | h
    · have := start_add_le hm h
      simp only [Letter.word, List.length_cons, List.length_nil] at this
      omega
    · have := start_mono ls h
      omega
  rcases Clean.swapPairs_cases (P := IsPair ls) x with ⟨hx, e⟩ | ⟨p, hp, -, rfl, e⟩ | ⟨-, -, e⟩
  · rw [e, key x hx]
  · rw [e, key p hp]
  · rw [e]

/-- Linked letters are no bare double strands, and their neighbouring chords cross or have merged
other ends. -/
theorem linked_spec (h : Clean (IsPair ls) (split ls) f) (he : ls[K]? = some e)
    (he' : ls[K + 1]? = some e')
    (hno : ∀ i, start ls K ≤ i → i < start ls (K + 2) → f i < start ls K ∨ start ls (K + 2) ≤ f i)
    (hc : Crosses (pointMatching ls f) (offset (colours ls) K)
      (offset (colours ls) (K + 2) - 1)) :
    e ≠ Letter.bare ∧ e' ≠ Letter.bare ∧
      (Crosses f (start ls (K + 1) - 1) (start ls (K + 1)) ∨
        f (start ls (K + 1) - 1) = f (start ls (K + 1)) + 1 ∧
          IsPair ls (f (start ls (K + 1)))) := by
  have hg := h.good_conjPairs
  have hm := h.good.matching
  have hs₁ := start_succ he
  have hs₂ : start ls (K + 2) = start ls (K + 1) + e'.word.length := start_succ he'
  have hl : ∀ e : Letter, 0 < e.word.length := fun e => by cases e <;> decide
  have hl₁ := hl e
  have hl₂ := hl e'
  obtain ⟨c, hi⟩ : ∃ c, (split ls)[start ls K]? = some c :=
    ⟨_, (getElem?_split he hl₁).trans (List.getElem?_eq_getElem hl₁)⟩
  obtain ⟨d, hj⟩ : ∃ d, (split ls)[start ls (K + 2) - 1]? = some d := by
    have hl₃ : e'.word.length - 1 < e'.word.length := by omega
    have := (getElem?_split he' hl₃).trans (List.getElem?_eq_getElem hl₃)
    rw [show start ls (K + 1) + (e'.word.length - 1) = start ls (K + 2) - 1 by omega] at this
    exact ⟨_, this⟩
  have hc₀ : 0 < width c := by cases c <;> decide
  have hd₀ : 0 < width d := by cases d <;> decide
  have ho := offset_succ hj
  rw [show start ls (K + 2) - 1 + 1 = start ls (K + 2) by omega, offset_start] at ho
  rw [← offset_start, show offset (colours ls) (K + 2) - 1 =
    offset (split ls) (start ls (K + 2) - 1) + (width d - 1) by omega,
    ← Nat.add_zero (offset (split ls) (start ls K))] at hc
  have hin : ∀ i, start ls K ≤ i → i < start ls (K + 2) → start ls K ≤ swapPairs (IsPair ls) i ∧
      swapPairs (IsPair ls) i < start ls (K + 2) := fun i h₁ h₂ =>
    ⟨not_lt.1 fun h => not_lt.2 h₁ ((swapPairs_lt_start_iff ls K i).1 h),
      (swapPairs_lt_start_iff ls (K + 2) i).2 h₂⟩
  have hX : Crosses (conjPairs (IsPair ls) f) (start ls K) (start ls (K + 2) - 1) := by
    refine (hg.crosses_of_crosses_thicken hi hc₀ hj (by omega) hc).resolve_right ?_
    rintro ⟨h₁ | h₁, -⟩
    · omega
    · have h₂ := hin _ le_rfl (show start ls K < start ls (K + 2) by omega)
      have h₃ := hin (start ls (K + 2) - 1) (by omega) (by omega)
      rw [h₁, conjPairs, h.swapPairs_swapPairs] at h₃
      have := hno _ h₂.1 h₂.2
      omega
  obtain ⟨hci, hdj⟩ := hg.single_of_crosses hX
  have hA : e ≠ Letter.bare ∧ ((start ls (K + 1) = start ls K + 1 ∧ ¬ IsPair ls (start ls K) ∧
      ∀ p, IsPair ls p → start ls K ≠ p + 1) ∨
        (start ls (K + 1) = start ls K + 2 ∧ IsPair ls (start ls K))) := by
    cases e with
    | single => exact ⟨by decide, .inl ⟨hs₁, not_isPair_of_single he⟩⟩
    | pair => exact ⟨by decide, .inr ⟨hs₁, K, he, rfl⟩⟩
    | bare =>
      have := getElem?_split he (i := 0) (by decide)
      simp [hci, Letter.word] at this
  have hB : e' ≠ Letter.bare ∧ ((start ls (K + 2) = start ls (K + 1) + 1 ∧
      ¬ IsPair ls (start ls (K + 1)) ∧ ∀ p, IsPair ls p → start ls (K + 1) ≠ p + 1) ∨
        (start ls (K + 2) = start ls (K + 1) + 2 ∧ IsPair ls (start ls (K + 1)))) := by
    cases e' with
    | single => exact ⟨by decide, .inl ⟨hs₂, not_isPair_of_single he'⟩⟩
    | pair => exact ⟨by decide, .inr ⟨hs₂, K + 1, he', rfl⟩⟩
    | bare =>
      have := getElem?_split he' (i := 0) (by decide)
      rw [show start ls (K + 2) - 1 = start ls (K + 1) + 0 by
        simp only [Letter.word, List.length_cons, List.length_nil] at hs₂; omega] at hdj
      rw [← Nat.add_zero (start ls (K + 1)), hdj] at this
      simp [Letter.word] at this
  refine ⟨hA.1, hB.1, ?_⟩
  replace hA := hA.2
  replace hB := hB.2
  obtain ⟨p, hp⟩ : ∃ p, start ls (K + 1) = p + 1 := ⟨start ls (K + 1) - 1, by omega⟩
  rw [hp, Nat.add_sub_cancel]
  rw [hp] at hA hB
  have fix : ∀ x, ¬ IsPair ls x → (∀ p, IsPair ls p → x ≠ p + 1) →
      swapPairs (IsPair ls) x = x := fun x h₁ h₂ => by
    rcases Clean.swapPairs_cases (P := IsPair ls) x with ⟨hx, -⟩ | ⟨p, hp, -, e, -⟩ | ⟨-, -, e⟩
    · exact absurd hx h₁
    · exact absurd e (h₂ p hp)
    · exact e
  have sp : swapPairs (IsPair ls) p = start ls K := by
    rcases hA with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂⟩
    · obtain rfl : p = start ls K := by omega
      exact fix _ h₂ h₃
    · obtain rfl : p = start ls K + 1 := by omega
      exact h.swapPairs_snd h₂
  have sp' : swapPairs (IsPair ls) (p + 1) = start ls (K + 2) - 1 := by
    rcases hB with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂⟩
    · rw [h₁, Nat.add_sub_cancel]
      exact fix _ h₂ h₃
    · rw [h₁, Clean.swapPairs_fst h₂]
      rfl
  have n₁ := hno p (by omega) (by omega)
  have n₂ := hno (p + 1) (by omega) (by omega)
  rw [← sp, ← sp', h.crosses_conjPairs_iff (by omega) (by omega)] at hX
  have np : ¬ IsPair ls p := by
    rcases hA with ⟨h₁, h₂, -⟩ | ⟨h₁, h₂⟩
    · obtain rfl : p = start ls K := by omega
      exact h₂
    · obtain rfl : p = start ls K + 1 := by omega
      exact h.sep _ h₂
  refine hX.imp_right ?_
  rintro ((⟨j, -⟩ | ⟨-, j⟩) | (⟨j, -⟩ | ⟨j, e⟩) | (⟨-, j⟩ | ⟨j, e⟩) | (⟨j, e⟩ | ⟨j, e⟩))
  · exact absurd j np
  · omega
  · exact absurd j np
  · rcases hA with ⟨h₁, -, h₃⟩ | ⟨h₁, -⟩
    · obtain rfl : p = start ls K := by omega
      exact absurd e (h₃ _ j)
    · omega
  · omega
  · rcases hB with ⟨-, h₂, -⟩ | ⟨h₁, -⟩
    · exact absurd j h₂
    · omega
  · refine absurd ?_ (h.uncrossed _ j)
    rw [← e, hm.crosses_apply_left, hm.crosses_apply_right]
    simp only [Crosses, Inside, e]
    omega
  · exact ⟨e, j⟩

/-- If no chord joins two ends among some neighbours, none joins two of their points. -/
theorem pointMatching_outside (h : Clean (IsPair ls) (split ls) f) {k k' : ℕ}
    (hno : ∀ i, start ls k ≤ i → i < start ls k' → f i < start ls k ∨ start ls k' ≤ f i) {y : ℕ}
    (h₁ : offset (colours ls) k ≤ y) (h₂ : y < offset (colours ls) k') :
    pointMatching ls f y < offset (colours ls) k ∨
      offset (colours ls) k' ≤ pointMatching ls f y := by
  rw [← offset_start] at h₁ h₂ ⊢
  rw [← offset_start]
  have hy : y < points (split ls) := h₂.trans_le (by
    rw [offset, points, points, List.map_take]
    exact List.Sublist.sum_le_sum (List.take_sublist _ _) (by simp))
  obtain ⟨c, e, hc, he, hy⟩ := exists_eq_offset_add hy
  set i := letterAt (split ls) y
  have hi₁ : start ls k ≤ i := not_lt.1 fun hi => by
    have := offset_add_width_le hc hi
    omega
  have hi₂ : i < start ls k' := not_le.1 fun hi => by
    have := offset_mono (split ls) hi
    omega
  rw [pointMatching, hy, thicken_offset_add hc he]
  have hc' : (split ls)[conjPairs (IsPair ls) f i]? = some c :=
    (h.good_conjPairs.colour i).trans hc
  have := hno (swapPairs (IsPair ls) i)
    (not_lt.1 fun h => not_lt.2 hi₁ ((swapPairs_lt_start_iff ls k i).1 h))
    ((swapPairs_lt_start_iff ls k' i).2 hi₂)
  rw [← swapPairs_lt_start_iff ls k, ← not_lt, ← swapPairs_lt_start_iff ls k', not_lt] at this
  rcases this with hl | hl
  · have := offset_add_width_le hc' hl
    exact .inl (by omega)
  · have := offset_mono (split ls) hl
    exact .inr (this.trans (Nat.le_add_right _ _))

/-- The letters of a clasp have the highest labels in the turned matching of a normal form, unless a
chord joins two ends of the clasp, or two single ends are linked by merged pairs between them. -/
theorem top_or_chain {la lm lb : List Letter} (hls : la ++ lm ++ lb = ls)
    (h : Clean (IsPair ls) (split ls) f)
    (hno : ∀ i, (split la).length ≤ i → i < (split (la ++ lm)).length →
      f i < (split la).length ∨ (split (la ++ lm)).length ≤ f i) :
    pathLabels (turn (points (colours ls)) (points (colours la)) (pointMatching ls f))
        (colours lm) 0 = (colours lm).map highest ∨
      ∃ u r v, lm = u ++ [Letter.single] ++ List.replicate r Letter.pair ++ [Letter.single] ++ v ∧
        ∀ j ≤ r, Crosses f ((split (la ++ u)).length + 2 * j)
            ((split (la ++ u)).length + 2 * j + 1) ∨
          f ((split (la ++ u)).length + 2 * j) = f ((split (la ++ u)).length + 2 * j + 1) + 1 ∧
            IsPair ls (f ((split (la ++ u)).length + 2 * j + 1)) := by
  obtain ⟨hM, hM3, hMx⟩ := h.pointMatching_spec
  have ha : start ls la.length = (split la).length := by simp [start, ← hls]
  have hb : start ls (la ++ lm).length = (split (la ++ lm)).length := by
    rw [start, ← hls, List.take_left]
  rw [← ha, ← hb] at hno
  set M := pointMatching ls f
  set a := points (colours la)
  set s := colours lm
  have hx : colours ls = colours la ++ (s ++ colours lb) := by simp [← hls, s]
  have hn : points (colours ls) = a + points s + points (colours lb) := by
    rw [hx, points_append, points_append, add_assoc]
  set n := points (colours ls)
  have hoff : ∀ k ≤ s.length, offset (colours ls) (la.length + k) = offset s k + a := by
    intro k hk
    rw [offset, hx, show la.length = (colours la).length by simp, List.take_length_add_append,
      points_append, List.take_append_of_le_length hk, add_comm]
    rfl
  have ht : ∀ x < points s, turnPoint n a x = x + a := fun x hx => by
    rw [turnPoint, if_pos (by omega)]
  have hs : ∀ k, s[k]? = some double → Crosses (turn n a M) (offset s k) (offset s k + 1) := by
    intro k hk
    have := offset_add_lt hk (e := 1) (by decide)
    rw [crosses_turn hM (by omega) (by omega) (by omega), ht _ (by omega), ht _ this,
      show offset s k + 1 + a = offset s k + a + 1 by omega,
      ← hoff k (List.getElem?_eq_some_iff.1 hk).1.le]
    refine hMx _ ?_
    rw [hx, List.getElem?_append_right (by simp), List.getElem?_append_left (by
      have := (List.getElem?_eq_some_iff.1 hk).1
      simpa using this)]
    simpa using hk
  have ho : ∀ x < points s, points s ≤ turn n a M x := by
    intro x hx
    have h₀ : offset (colours ls) la.length = a := by simpa [offset, points] using hoff 0 (by simp)
    have h₁ : offset (colours ls) (la ++ lm).length = points s + a := by
      have := hoff s.length le_rfl
      rw [offset_of_length_le le_rfl] at this
      simpa [s] using this
    have h₂ := pointMatching_outside h hno (y := x + a) (by omega) (by omega)
    have h₃ := hM.lt (x + a) (by omega)
    rw [h₀, h₁] at h₂
    rw [turn, ht x hx, turnPoint]
    change M (x + a) < a ∨ points s + a ≤ M (x + a) at h₂
    split_ifs <;> omega
  refine (top_or_linked (isMatching_turn hM (by omega)) (threeFree_turn hM hM3 (by omega))
    (by omega) hs ho).imp_right ?_
  rintro ⟨u, r, v, hu, hr⟩
  obtain ⟨lu, l₁, hlm, rfl, h₁⟩ := List.map_eq_append_iff.1 hu
  obtain ⟨e₁, l₂, rfl, he₁, h₂⟩ := List.map_eq_cons_iff.1 h₁
  obtain ⟨ld, l₃, rfl, hld, h₃⟩ := List.map_eq_append_iff.1 h₂
  obtain ⟨e₂, lv, rfl, he₂, -⟩ := List.map_eq_cons_iff.1 h₃
  have hs' : ∀ e : Letter, e.colour = single → e = Letter.single := by
    intro e
    cases e <;> decide
  obtain rfl := hs' e₁ he₁
  obtain rfl := hs' e₂ he₂
  have hlen : ld.length = r := by simpa using congrArg List.length hld
  have hlm' := congrArg List.length hlm
  simp only [List.length_append, List.length_cons, hlen] at hlm'
  have key : ∀ j ≤ r, ∀ e, ls[la.length + lu.length + j + 1]? = some e → e ≠ Letter.bare ∧
      (Crosses f (start ls (la.length + lu.length + j + 1) - 1)
          (start ls (la.length + lu.length + j + 1)) ∨
        f (start ls (la.length + lu.length + j + 1) - 1) =
            f (start ls (la.length + lu.length + j + 1)) + 1 ∧
          IsPair ls (f (start ls (la.length + lu.length + j + 1)))) := by
    intro j hj e he
    have hK : la.length + lu.length + j < ls.length := by
      have := (List.getElem?_eq_some_iff.1 he).1
      omega
    refine (linked_spec h (List.getElem?_eq_getElem hK) he (fun i h₁ h₂ => ?_) ?_).2
    · have := start_mono ls (show la.length ≤ la.length + lu.length + j by omega)
      have := start_mono ls (show la.length + lu.length + j + 2 ≤ (la ++ lm).length by
        simp [hlm']; omega)
      have := hno i (by omega) (by omega)
      omega
    · have hc := hr j hj
      have hsl : s.length = lm.length := List.length_map _
      rw [Linked, List.length_map] at hc
      have h₀ := hoff (lu.length + j) (by omega)
      have h₂ := hoff (lu.length + j + 2) (by omega)
      have h₃ := offset_add_width_le
        (List.getElem?_eq_getElem (show lu.length + j < s.length by omega))
        (show lu.length + j < lu.length + j + 2 by omega)
      have h₄ := offset_mono s (show lu.length + j + 2 ≤ s.length by omega)
      rw [offset_of_length_le le_rfl] at h₄
      have h₅ : ∀ c, 0 < width c := by decide
      have h₆ := h₅ s[lu.length + j]
      rw [crosses_turn hM (by omega) (by omega) (by omega), ht _ (by omega), ht _ (by omega),
        ← h₀, show offset s (lu.length + j + 2) - 1 + a = offset s (lu.length + j + 2) + a - 1 by
          omega, ← h₂] at hc
      simpa only [← add_assoc] using hc
  have hpair : ld = List.replicate r Letter.pair := by
    refine List.eq_replicate_iff.2 ⟨hlen, fun e he => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    have hne := (key i (by omega) ld[i] (by
      rw [← hls, hlm, List.append_assoc, List.getElem?_append_right (by omega),
        List.append_assoc, List.getElem?_append_right (by omega),
        show la.length + lu.length + i + 1 - la.length - lu.length = i + 1 by omega,
        List.cons_append, List.getElem?_cons_succ, List.append_assoc,
        List.getElem?_append_left hi]
      exact List.getElem?_eq_getElem hi)).1
    have hc : ld[i].colour = double := by
      have := congrArg (·[i]?) hld
      simpa [hi, hlen ▸ hi] using this
    revert hne hc
    cases ld[i] <;> decide
  refine ⟨lu, r, lv, by simp [hlm, hpair], fun j hj => ?_⟩
  have hst : start ls (la.length + lu.length + j + 1) = (split (la ++ lu)).length + 2 * j + 1 := by
    have e : ls = (la ++ lu ++ [Letter.single] ++ List.replicate j Letter.pair) ++
        (List.replicate (r - j) Letter.pair ++ Letter.single :: lv ++ lb) := by
      have hr : List.replicate r Letter.pair =
          List.replicate j Letter.pair ++ List.replicate (r - j) Letter.pair := by
        rw [← List.replicate_add, Nat.add_sub_cancel' hj]
      rw [← hls, hlm, hpair, hr]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hp : ∀ j, (split (List.replicate j Letter.pair)).length = 2 * j := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => simp [List.replicate_succ, split, ih, Letter.word]; omega
    rw [start, e, List.take_left' (by simp; omega), split_append, List.length_append, hp,
      split_append, List.length_append]
    simp [split, Letter.word]
    omega
  have hlt : la.length + lu.length + j + 1 < ls.length := by
    rw [← hls]
    simp [hlm']
    omega
  have := (key j hj _ (List.getElem?_eq_getElem hlt)).2
  rwa [hst, Nat.add_sub_cancel] at this

end Letters

end AdditionalLemmas.B2Clasp
