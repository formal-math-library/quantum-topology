/-
The root face of a lune tree and the order of its vertices on the axis.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneWalk
import Mathlib.Data.Finset.Max

/-!
# Faces of lunes

The root face of a lune tree consists of the steps of its word, its letters; between two
consecutive letters lies a child.  Above the axis the feet of the letters descend except at the
peak, so they lie outside the chord of the lune and inside the gap of the peak, and the chords of
the children are disjoint.

## Main definitions

* `BorderedFloer.CurveFloer.IsFace`: a set of steps is the root face of a lune.

## Main results

* `BorderedFloer.CurveFloer.isLune_iff_exists_isFace`
* `BorderedFloer.CurveFloer.IsLune.exists_forward_around`: in a lune every backward step is
  under a forward one.
-/

namespace BorderedFloer.CurveFloer

variable {w : ℕ → ℝ} {up : Bool} {i j : ℕ}

/-- A lune word has an odd number of steps. -/
theorem IsLuneWord.exists_eq {f : Bool} (h : IsLuneWord w up f i j) : ∃ d, j = i + (2 * d + 1) := by
  induction h with
  | peak _ => exact ⟨0, rfl⟩
  | side _ => exact ⟨0, rfl⟩
  | consPeak _ _ _ _ ih₁ ih₂ =>
    obtain ⟨⟨d, hd⟩, ⟨e, he⟩⟩ := ih₁, ih₂
    exact ⟨d + e + 1, by omega⟩
  | consSide _ _ _ _ ih₁ ih₂ =>
    obtain ⟨⟨d, hd⟩, ⟨e, he⟩⟩ := ih₁, ih₂
    exact ⟨d + e + 1, by omega⟩

/-- A lune ends after its beginning. -/
theorem IsLune.lt (h : IsLune w up i j) : i < j := by
  obtain ⟨d, hd⟩ := h.1.exists_eq
  omega

/-- A lune word keeps its form when its crossings are renumbered in the same order. -/
theorem IsLuneWord.comp {f : Bool} {w' : ℕ → ℝ} (h : IsLuneWord w up f i j) {g : ℕ → ℕ}
    (hw : ∀ k, i ≤ k → k ≤ j → w' (g k) = w k) (hg : ∀ k, i ≤ k → k < j → g (k + 1) = g k + 1) :
    IsLuneWord w' up f (g i) (g j) := by
  have key : ∀ (b : Bool) (p q : ℕ), i ≤ p → p ≤ j → i ≤ q → q ≤ j →
      Forward w b p q → Forward w' b (g p) (g q) := by
    intro b p q hp hp' hq hq' hf
    simpa only [Forward, hw p hp hp', hw q hq hq'] using hf
  induction h with
  | @peak up i h =>
    rw [hg i le_rfl (Nat.lt_succ_self i)]
    refine IsLuneWord.peak ?_
    rw [← hg i le_rfl (Nat.lt_succ_self i)]
    exact key _ _ _ le_rfl i.le_succ i.le_succ le_rfl h
  | @side up i h =>
    rw [hg i le_rfl (Nat.lt_succ_self i)]
    refine IsLuneWord.side ?_
    rw [← hg i le_rfl (Nat.lt_succ_self i)]
    exact key _ _ _ i.le_succ le_rfl le_rfl i.le_succ h
  | @consPeak up i k j h child hchild rest ih₁ ih₂ =>
    obtain ⟨d, hd⟩ := child.exists_eq
    obtain ⟨e, he⟩ := rest.exists_eq
    have e₀ := hg i le_rfl (by omega)
    refine IsLuneWord.consPeak (k := g k) (e₀ ▸ key _ _ _ le_rfl (by omega) (by omega) (by omega) h)
      ?_ (e₀ ▸ key _ _ _ (by omega) (by omega) (by omega) (by omega) hchild) ?_
    · rw [← e₀]
      exact ih₁ (fun l hl hl' => hw l (by omega) (by omega)) (fun l hl hl' => hg l (by omega)
        (by omega)) (fun b p q hp hp' hq hq' => key b p q (by omega) (by omega) (by omega)
        (by omega))
    · exact ih₂ (fun l hl hl' => hw l (by omega) hl') (fun l hl hl' => hg l (by omega) hl')
        (fun b p q hp hp' hq hq' => key b p q (by omega) hp' (by omega) hq')
  | @consSide up b i k j h child hchild rest ih₁ ih₂ =>
    obtain ⟨d, hd⟩ := child.exists_eq
    obtain ⟨e, he⟩ := rest.exists_eq
    have e₀ := hg i le_rfl (by omega)
    refine IsLuneWord.consSide (k := g k) (e₀ ▸ key _ _ _ (by omega) (by omega) le_rfl (by omega) h)
      ?_ (e₀ ▸ key _ _ _ (by omega) (by omega) (by omega) (by omega) hchild) ?_
    · rw [← e₀]
      exact ih₁ (fun l hl hl' => hw l (by omega) (by omega)) (fun l hl hl' => hg l (by omega)
        (by omega)) (fun b p q hp hp' hq hq' => key b p q (by omega) (by omega) (by omega)
        (by omega))
    · exact ih₂ (fun l hl hl' => hw l (by omega) hl') (fun l hl hl' => hg l (by omega) hl')
        (fun b p q hp hp' hq hq' => key b p q (by omega) hp' (by omega) hq')

/-- A lune keeps its form when its crossings are renumbered in the same order. -/
theorem IsLune.comp {w' : ℕ → ℝ} (h : IsLune w up i j) {g : ℕ → ℕ}
    (hw : ∀ k, i ≤ k → k ≤ j → w' (g k) = w k) (hg : ∀ k, i ≤ k → k < j → g (k + 1) = g k + 1) :
    IsLune w' up (g i) (g j) :=
  ⟨h.1.comp hw hg, by simpa only [Forward, hw i le_rfl h.lt.le, hw j h.lt.le le_rfl] using h.2⟩

/-- A lune reflected is a lune on the other side. -/
theorem IsLuneWord.neg {f : Bool} (h : IsLuneWord w up f i j) :
    IsLuneWord (-w) (!up) f i j := by
  induction h with
  | peak h => exact .peak (by simpa only [forward_neg, Bool.not_not] using h)
  | side h => exact .side (by simpa only [forward_neg, Bool.not_not] using h)
  | consPeak h _ hc _ ih₁ ih₂ =>
    exact .consPeak (by simpa only [forward_neg, Bool.not_not] using h) ih₁
      (by simpa only [forward_neg, Bool.not_not] using hc) ih₂
  | consSide h _ hc _ ih₁ ih₂ =>
    exact .consSide (by simpa only [forward_neg, Bool.not_not] using h) ih₁
      (by simpa only [forward_neg, Bool.not_not] using hc) ih₂

/-- A lune reflected is a lune on the other side. -/
theorem IsLune.neg (h : IsLune w up i j) : IsLune (-w) (!up) i j :=
  ⟨h.1.neg, by simpa only [forward_neg, Bool.not_not] using h.2⟩

/-- `S` is the root face of a lune on the side `up` from `i` to `j`: its letters, one of them
forward, with children between consecutive ones. -/
structure IsFace (w : ℕ → ℝ) (up : Bool) (i j : ℕ) (S : Finset ℕ) : Prop where
  /-- The letters are steps of the walk. -/
  bounds : ∀ a ∈ S, i ≤ a ∧ a < j
  /-- The first step is a letter. -/
  first_mem : i ∈ S
  /-- Between two consecutive letters lies a child. -/
  child : ∀ a ∈ S, a + 1 < j →
    ∃ b ∈ S, a + 1 < b ∧ (∀ c ∈ S, c ≤ a ∨ b ≤ c) ∧ IsLune w (!up) (a + 1) b
  /-- Exactly one letter, the peak, is forward. -/
  peak : ∃ P ∈ S, Forward w up P (P + 1) ∧ ∀ a ∈ S, a ≠ P → Forward w up (a + 1) a
  /-- The lune runs forward. -/
  chord : Forward w up i j

/-- The root face of a reflected lune. -/
theorem IsFace.neg {S : Finset ℕ} (h : IsFace w up i j S) : IsFace (-w) (!up) i j S where
  bounds := h.bounds
  first_mem := h.first_mem
  child a ha ha' := by
    obtain ⟨b, hb, h₁, h₂, h₃⟩ := h.child a ha ha'
    exact ⟨b, hb, h₁, h₂, h₃.neg⟩
  peak := by
    obtain ⟨P, hP, h₁, h₂⟩ := h.peak
    exact ⟨P, hP, by simpa only [forward_neg, Bool.not_not] using h₁,
      fun a ha hne => by simpa only [forward_neg, Bool.not_not] using h₂ a ha hne⟩
  chord := by simpa only [forward_neg, Bool.not_not] using h.chord

/-- The letters of a word. -/
theorem IsLuneWord.exists_letters {f : Bool} (h : IsLuneWord w up f i j) :
    ∃ S : Finset ℕ, (∀ a ∈ S, i ≤ a ∧ a < j) ∧ i ∈ S ∧ (∀ a ∈ S, a + 1 < j →
      ∃ b ∈ S, a + 1 < b ∧ (∀ c ∈ S, c ≤ a ∨ b ≤ c) ∧ IsLune w (!up) (a + 1) b) ∧
      (f = true → ∃ P ∈ S, Forward w up P (P + 1) ∧ ∀ a ∈ S, a ≠ P → Forward w up (a + 1) a) ∧
      (f = false → ∀ a ∈ S, Forward w up (a + 1) a) := by
  induction h with
  | @peak up i h =>
    exact ⟨{i}, by simp, by simp, by simp,
      fun _ => ⟨i, by simp, h, by simp⟩, by simp⟩
  | @side up i h => exact ⟨{i}, by simp, by simp, by simp, by simp, by simpa using h⟩
  | @consPeak up i k j h child hchild rest _ ih =>
    obtain ⟨S, hb, hk, hc, -, hf⟩ := ih
    obtain ⟨d, hd⟩ := child.exists_eq
    obtain ⟨e, he⟩ := rest.exists_eq
    refine ⟨insert i S, ?_, by simp, ?_, fun _ => ⟨i, by simp, h, ?_⟩, by simp⟩
    · intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · omega
      · have := hb a ha; omega
    · intro a ha ha'
      rcases Finset.mem_insert.1 ha with rfl | haS
      · refine ⟨k, by simp [hk], by omega, fun c hc' => ?_, child, hchild⟩
        rcases Finset.mem_insert.1 hc' with rfl | hc'
        · exact Or.inl le_rfl
        · exact Or.inr (hb c hc').1
      · obtain ⟨b, hb', h₁, h₂, h₃⟩ := hc a haS ha'
        refine ⟨b, by simp [hb'], h₁, fun c hc' => ?_, h₃⟩
        rcases Finset.mem_insert.1 hc' with rfl | hc'
        · exact Or.inl (by have := hb a haS; omega)
        · exact h₂ c hc'
    · intro a ha hne
      exact hf rfl a ((Finset.mem_insert.1 ha).resolve_left hne)
  | @consSide up b i k j h child hchild rest _ ih =>
    obtain ⟨S, hb, hk, hc, ht, hf⟩ := ih
    obtain ⟨d, hd⟩ := child.exists_eq
    obtain ⟨e, he⟩ := rest.exists_eq
    refine ⟨insert i S, ?_, by simp, ?_, fun hb' => ?_, fun hb' => ?_⟩
    · intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · omega
      · have := hb a ha; omega
    · intro a ha ha'
      rcases Finset.mem_insert.1 ha with rfl | haS
      · refine ⟨k, by simp [hk], by omega, fun c hc' => ?_, child, hchild⟩
        rcases Finset.mem_insert.1 hc' with rfl | hc'
        · exact Or.inl le_rfl
        · exact Or.inr (hb c hc').1
      · obtain ⟨q, hq, h₁, h₂, h₃⟩ := hc a haS ha'
        refine ⟨q, by simp [hq], h₁, fun c hc' => ?_, h₃⟩
        rcases Finset.mem_insert.1 hc' with rfl | hc'
        · exact Or.inl (by have := hb a haS; omega)
        · exact h₂ c hc'
    · obtain ⟨P, hP, h₁, h₂⟩ := ht hb'
      refine ⟨P, by simp [hP], h₁, fun a ha hne => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact h
      · exact h₂ a ha hne
    · intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact h
      · exact hf hb' a ha

namespace IsFace

variable {S : Finset ℕ}

/-- The word of a face, read from a letter to the end. -/
theorem isLuneWord_from (h : IsFace w up i j S) {P : ℕ} (hP : P ∈ S)
    (hP₁ : Forward w up P (P + 1)) (hP₂ : ∀ a ∈ S, a ≠ P → Forward w up (a + 1) a) :
    ∀ a ∈ S, IsLuneWord w up (decide (a ≤ P)) a j := by
  intro a
  induction hn : j - a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    subst hn
    intro ha
    obtain ⟨h₀, h₀'⟩ := h.bounds a ha
    by_cases hlast : a + 1 < j
    · obtain ⟨b, hb, hab, hbetween, hl⟩ := h.child a ha hlast
      have hrest := ih (j - b) (by have := h.bounds b hb; omega) b rfl hb
      by_cases haP : a = P
      · subst haP
        rw [show decide (b ≤ a) = false from decide_eq_false (by omega)] at hrest
        rw [show decide (a ≤ a) = true from decide_eq_true le_rfl]
        exact .consPeak hP₁ hl.1 hl.2 hrest
      · rw [show decide (a ≤ P) = decide (b ≤ P) from Bool.decide_congr
          ⟨fun h' => (hbetween P hP).resolve_left (by omega), fun h' => by omega⟩]
        exact .consSide (hP₂ a ha haP) hl.1 hl.2 hrest
    · obtain rfl : j = a + 1 := by omega
      by_cases haP : a = P
      · subst haP
        rw [show decide (a ≤ a) = true from decide_eq_true le_rfl]
        exact .peak hP₁
      · rw [show decide (a ≤ P) = false from decide_eq_false (by have := h.bounds P hP; omega)]
        exact .side (hP₂ a ha haP)

/-- A face belongs to a lune. -/
theorem isLune (h : IsFace w up i j S) : IsLune w up i j := by
  obtain ⟨P, hP, hP₁, hP₂⟩ := h.peak
  have := h.isLuneWord_from hP hP₁ hP₂ i h.first_mem
  rw [show decide (i ≤ P) = true from decide_eq_true (h.bounds P hP).1] at this
  exact ⟨this, h.chord⟩

/-- A step that is no letter belongs to a child, as does the end of every child but the first
letter. -/
theorem exists_child_around (h : IsFace w up i j S) {v : ℕ} (hv : i < v) (hv' : v < j) :
    ∃ a ∈ S, ∃ b ∈ S, a < v ∧ v ≤ b ∧ a + 1 < b ∧ (∀ c ∈ S, c ≤ a ∨ b ≤ c) ∧
      IsLune w (!up) (a + 1) b := by
  obtain ⟨a, ha, hmax⟩ := (S.filter (· < v)).exists_max_image id
    ⟨i, Finset.mem_filter.2 ⟨h.first_mem, hv⟩⟩
  obtain ⟨haS, hav⟩ := Finset.mem_filter.1 ha
  obtain ⟨b, hb, hab, hbetween, hl⟩ := h.child a haS (by omega)
  refine ⟨a, haS, b, hb, hav, ?_, hab, hbetween, hl⟩
  by_contra hbv
  have := hmax b (Finset.mem_filter.2 ⟨hb, by omega⟩)
  simp only [id] at this
  omega

/-- A later letter ends the child before it. -/
theorem exists_pred (h : IsFace w up i j S) {b : ℕ} (hb : b ∈ S) (hib : i < b) :
    ∃ a ∈ S, a + 1 < b ∧ (∀ c ∈ S, c ≤ a ∨ b ≤ c) ∧ IsLune w (!up) (a + 1) b := by
  obtain ⟨a, ha, b', hb', hab, hbb', h₁, h₂, h₃⟩ := h.exists_child_around hib (h.bounds b hb).2
  obtain rfl : b' = b := by have := (h₂ b hb).resolve_left (by omega); omega
  exact ⟨a, ha, h₁, h₂, h₃⟩

/-- The letters have the parity of the first. -/
theorem even_add (h : IsFace w up i j S) {a : ℕ} (ha : a ∈ S) : Even (a + i) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    rcases (h.bounds a ha).1.eq_or_lt with rfl | hlt
    · exact ⟨i, rfl⟩
    obtain ⟨c, hc, hca, -, hl⟩ := h.exists_pred ha hlt
    obtain ⟨d, hd⟩ := hl.1.exists_eq
    have := ih c (by omega) hc
    rw [Nat.even_iff] at this ⊢
    omega

variable {P : ℕ}

/-- Above the axis a backward letter runs to the left. -/
theorem back_lt (hP₂ : ∀ a ∈ S, a ≠ P → Forward w true (a + 1) a)
    {a : ℕ} (ha : a ∈ S) (hne : a ≠ P) : w (a + 1) < w a := by
  simpa [Forward] using hP₂ a ha hne

/-- Above the axis the feet descend where no peak intervenes. -/
theorem chain (h : IsFace w true i j S) (hP₂ : ∀ a ∈ S, a ≠ P → Forward w true (a + 1) a)
    {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (hP : ¬(a < P ∧ P < b)) :
    w b < w (a + 1) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    obtain ⟨c, hc, hcb, hbetween, hl⟩ := h.exists_pred hb ((h.bounds a ha).1.trans_lt hab)
    have hlt : w b < w (c + 1) := by simpa [Forward] using hl.2
    rcases (((hbetween a ha).resolve_right (by omega))).eq_or_lt with rfl | hac
    · exact hlt
    · exact hlt.trans ((back_lt hP₂ hc (by omega)).trans (ih c (by omega) hc hac (by omega)))

/-- Above the axis, up to the peak the feet lie between the left end of the peak and the start
of the lune. -/
theorem before_peak (h : IsFace w true i j S) (hP₂ : ∀ a ∈ S, a ≠ P → Forward w true (a + 1) a)
    (hP : P ∈ S) {a : ℕ} (ha : a ∈ S) (haP : a < P) :
    w P < w (a + 1) ∧ w (a + 1) < w a ∧ w a ≤ w i := by
  refine ⟨h.chain hP₂ ha hP haP (by omega), back_lt hP₂ ha haP.ne, ?_⟩
  rcases (h.bounds a ha).1.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (((h.chain hP₂ h.first_mem ha hlt (by omega))).trans
      (back_lt hP₂ h.first_mem (by omega))).le

/-- The peak starts left of the lune. -/
theorem peak_le (h : IsFace w true i j S) (hP₂ : ∀ a ∈ S, a ≠ P → Forward w true (a + 1) a)
    (hP : P ∈ S) : w P ≤ w i := by
  rcases (h.bounds P hP).1.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨h₁, h₂, h₃⟩ := h.before_peak hP₂ hP h.first_mem hlt
    linarith

/-- The last step is a letter. -/
theorem last_mem (h : IsFace w up i j S) : ∃ L ∈ S, L + 1 = j := by
  obtain ⟨L, hL, hmax⟩ := S.exists_max_image id ⟨i, h.first_mem⟩
  refine ⟨L, hL, ?_⟩
  by_contra hne
  obtain ⟨b, hb, hLb, -, -⟩ := h.child L hL (by have := h.bounds L hL; omega)
  have := hmax b hb
  simp only [id] at this
  omega

/-- Above the axis, from the peak on the feet lie between the end of the lune and the right end
of the peak. -/
theorem after_peak (h : IsFace w true i j S) (hP₂ : ∀ a ∈ S, a ≠ P → Forward w true (a + 1) a)
    (hP : P ∈ S) {a : ℕ} (ha : a ∈ S) (haP : P < a) :
    w j ≤ w (a + 1) ∧ w (a + 1) < w a ∧ w a < w (P + 1) := by
  refine ⟨?_, back_lt hP₂ ha haP.ne', h.chain hP₂ hP ha haP (by omega)⟩
  obtain ⟨L, hL, rfl⟩ := h.last_mem
  rcases (Nat.lt_succ_iff.1 (h.bounds a ha).2).eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact ((back_lt hP₂ hL (by omega)).trans (h.chain hP₂ ha hL hlt (by omega))).le

/-- The peak ends right of the lune. -/
theorem le_peak (h : IsFace w true i j S) (hP₂ : ∀ a ∈ S, a ≠ P → Forward w true (a + 1) a)
    (hP : P ∈ S) : w j ≤ w (P + 1) := by
  obtain ⟨L, hL, rfl⟩ := h.last_mem
  rcases (Nat.lt_succ_iff.1 (h.bounds P hP).2).eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨-, h₂, h₃⟩ := h.after_peak hP₂ hP hL hlt
    linarith

/-- Above the axis the feet of a letter other than the peak lie in the gap of the peak. -/
theorem inGap_peak (h : IsFace w true i j S) (hP₂ : ∀ a ∈ S, a ≠ P → Forward w true (a + 1) a)
    (hP : P ∈ S) {a : ℕ} (ha : a ∈ S) (hne : a ≠ P) :
    InGap w P (w a) ∧ InGap w P (w (a + 1)) := by
  have := h.peak_le hP₂ hP
  have := h.le_peak hP₂ hP
  have hch : w i < w j := by simpa [Forward] using h.chord
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨h₁, h₂, h₃⟩ := h.before_peak hP₂ hP ha hlt
    exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h.after_peak hP₂ hP ha hlt
    exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩

/-- Above the axis the feet of the letters are outside the chord. -/
theorem outside_chord (h : IsFace w true i j S) {a : ℕ} (ha : a ∈ S) {v : ℕ}
    (hv : v = a ∨ v = a + 1) : w v ≤ w i ∨ w j ≤ w v := by
  obtain ⟨P, hP, -, hP₂⟩ := h.peak
  have := h.peak_le hP₂ hP
  have := h.le_peak hP₂ hP
  rcases lt_trichotomy a P with hlt | rfl | hlt
  · obtain ⟨h₁, h₂, h₃⟩ := h.before_peak hP₂ hP ha hlt
    rcases hv with rfl | rfl <;> left <;> linarith
  · rcases hv with rfl | rfl
    · left; linarith
    · right; linarith
  · obtain ⟨h₁, h₂, h₃⟩ := h.after_peak hP₂ hP ha hlt
    rcases hv with rfl | rfl <;> right <;> linarith

/-- Above the axis the chord of a child is outside the chord of the lune. -/
theorem child_outside_chord (h : IsFace w true i j S) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a + 1 < b) (hbetween : ∀ c ∈ S, c ≤ a ∨ b ≤ c) :
    w (a + 1) ≤ w i ∨ w j ≤ w b := by
  obtain ⟨P, hP, -, hP₂⟩ := h.peak
  rcases hbetween P hP with hle | hle
  · exact Or.inr (by
      obtain ⟨h₁, h₂, -⟩ := h.after_peak hP₂ hP hb (by omega)
      linarith)
  · exact Or.inl (by
      obtain ⟨-, h₂, h₃⟩ := h.before_peak hP₂ hP ha (by omega)
      linarith)

/-- Above the axis the chord of an earlier child is right of that of a later one, or they are
separated by the chord of the lune. -/
theorem child_disjoint (h : IsFace w true i j S) {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (hbetween : ∀ e ∈ S, e ≤ a ∨ b ≤ e) (hab : a + 1 < b)
    (hcd : c + 1 < d) (hac : a < c) : w (c + 1) ≤ w b ∨ w (a + 1) ≤ w d := by
  obtain ⟨P, hP, -, hP₂⟩ := h.peak
  have hbc := (hbetween c hc).resolve_left (by omega)
  by_cases hPm : a < P ∧ P ≤ c
  · right
    obtain ⟨-, h₂, h₃⟩ := h.before_peak hP₂ hP ha hPm.1
    obtain ⟨h₄, h₅, -⟩ := h.after_peak hP₂ hP hd (by omega)
    have hch : w i < w j := by simpa [Forward] using h.chord
    linarith
  · left
    have h₁ := back_lt hP₂ hc (by omega)
    rcases hbc.eq_or_lt with rfl | hlt
    · exact h₁.le
    · have h₂ := h.chain hP₂ hb hc hlt (by omega)
      have h₃ := back_lt hP₂ hb (by omega)
      linarith

/-- Above the axis a peak with an empty gap is the only letter. -/
theorem eq_of_gapFree_peak (h : IsFace w true i j S)
    (hP₂ : ∀ a ∈ S, a ≠ P → Forward w true (a + 1) a) (hP : P ∈ S) (hfree : GapFree w i j P)
    {a : ℕ} (ha : a ∈ S) : a = P := by
  by_contra hne
  exact hfree a (h.bounds a ha).1 (h.bounds a ha).2.le (h.inGap_peak hP₂ hP ha hne).1

end IsFace

/-- A lune has a root face, and conversely. -/
theorem isLune_iff_exists_isFace : IsLune w up i j ↔ ∃ S, IsFace w up i j S := by
  refine ⟨fun h => ?_, fun ⟨S, h⟩ => h.isLune⟩
  obtain ⟨S, h₁, h₂, h₃, h₄, -⟩ := h.1.exists_letters
  exact ⟨S, h₁, h₂, h₃, h₄ rfl, h.2⟩

/-- The backward letters of a face are under its peak. -/
theorem IsFace.exists_forward_around {S : Finset ℕ} (h : IsFace w up i j S) {a : ℕ} (ha : a ∈ S)
    (hback : ¬Forward w up a (a + 1)) :
    ∃ b ∈ S, Forward w up b (b + 1) ∧ InGap w b (w a) := by
  obtain ⟨P, hP, hP₁, hP₂⟩ := h.peak
  refine ⟨P, hP, hP₁, ?_⟩
  have hne : a ≠ P := fun e => hback (e ▸ hP₁)
  cases up
  · have h' := h.neg
    have := (h'.inGap_peak (P := P) (fun c hc hc' => by
      simpa [forward_neg] using hP₂ c hc hc') hP ha hne).1
    rwa [Pi.neg_apply, inGap_neg] at this
  · exact (h.inGap_peak hP₂ hP ha hne).1

/-- In a lune every backward step is under a forward step on the same side. -/
theorem IsLune.exists_forward_around (h : IsLune w up i j) :
    ∀ a, i ≤ a → a < j → ¬StepForward w (sideAt up i) a →
      ∃ b, i ≤ b ∧ b < j ∧ Even (a + b) ∧ StepForward w (sideAt up i) b ∧ InGap w b (w a) := by
  induction hn : j - i using Nat.strong_induction_on generalizing i j up with
  | _ n ih =>
    subst hn
    obtain ⟨S, hS⟩ := isLune_iff_exists_isFace.1 h
    intro a hia haj hback
    have hside : ∀ c, Even (c + i) → sideAt (sideAt up i) c = up := by
      intro c hc
      rw [sideAt_eq_of_even_add hc]
      by_cases he : Even i <;> simp [sideAt, he]
    by_cases ha : a ∈ S
    · have he := hS.even_add ha
      rw [StepForward, hside a he] at hback
      obtain ⟨b, hb, h₁, h₂⟩ := hS.exists_forward_around ha hback
      refine ⟨b, (hS.bounds b hb).1, (hS.bounds b hb).2, ?_, ?_, h₂⟩
      · have := hS.even_add hb
        rw [Nat.even_iff] at he this ⊢
        omega
      · rwa [StepForward, hside b (hS.even_add hb)]
    · have hlt : i < a := hia.lt_of_ne (fun e => ha (e ▸ hS.first_mem))
      obtain ⟨c, hc, d, hd, hca, had, -, -, hl⟩ := hS.exists_child_around hlt haj
      have had' : a < d := had.lt_of_ne (fun e => ha (e ▸ hd))
      have hs : sideAt (!up) (c + 1) = sideAt up i := by
        rw [sideAt_succ, ← sideAt_eq_of_even_add (hS.even_add hc)]
        by_cases he : Even c <;> simp [sideAt, he]
      have := ih (d - (c + 1)) (by have := hS.bounds c hc; have := hS.bounds d hd; omega) hl rfl
        a hca had' (by rwa [hs])
      rw [hs] at this
      obtain ⟨b, h₁, h₂, h₃⟩ := this
      exact ⟨b, by have := hS.bounds c hc; omega, by have := hS.bounds d hd; omega, h₃⟩

end BorderedFloer.CurveFloer
