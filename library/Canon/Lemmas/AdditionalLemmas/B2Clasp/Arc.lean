/-
Cut paths around clasps of B2 webs with an arc on the clasp.
-/
import Canon.Lemmas.AdditionalLemmas.B2Clasp.Slices
import Canon.Lemmas.Skein.Spider.B2.Encode

/-!
# Cut paths under an arc

A chord with both ends on one clasp can be drawn close to the clasp.  The path under it crosses
fewer strands.
-/

namespace AdditionalLemmas.B2Clasp

open FurtherNotions.B2Clasp Skein.B2 Skein.PlanarWebSignature

open Strand

/-- An arc from left to right over `m` single strands. -/
def arc : ℕ → Slices
  | 0 => [(0, .cup single)]
  | m + 1 => shift 1 (arc m) ++ crossOp 0

/-- An arc adds an end on either side of the strands under it. -/
theorem runs_arc : ∀ m : ℕ, run (S := extendedSignature) (List.replicate m single) (arc m) =
    some ([single] ++ List.replicate m single ++ [single])
  | 0 => by decide
  | m + 1 => by
    have h := runs_shift (runs_arc m) [single] []
    have h' := runs_shift runs_crossOp [] (List.replicate m single ++ [single])
    simp only [List.append_nil, List.nil_append, List.length_nil, shift_zero] at h h'
    rw [arc, runs_append (S := extendedSignature), List.replicate_succ]
    simp only [List.length_singleton, List.singleton_append] at h
    rw [h]
    simpa using h'

/-- A grown web with a chord under which no other chord ends twice ends with an arc. -/
theorem exists_iso_arc {A C : List Strand} {f : ℕ → ℕ} {l : Slices} {m : ℕ}
    (h : Built (A ++ ([single] ++ List.replicate m single ++ [single]) ++ C) f l)
    (hf : f A.length = A.length + m + 1)
    (hno : ∀ x, A.length < x → x < A.length + m + 1 → f x < A.length ∨ A.length + m + 1 < f x) :
    ∃ l₁, run (S := extendedSignature) [] l₁ = some (A ++ List.replicate m single ++ C) ∧
      SliceIso [] l (l₁ ++ shift A.length (arc m)) := by
  induction m generalizing A f l with
  | zero =>
    have hk : (A ++ ([single] ++ List.replicate 0 single ++ [single]) ++ C)[A.length]? =
      some single := by simp
    obtain ⟨l₁, hl₁, hi, -⟩ := h.exists_iso_of_peel (Peel.cup hf hk)
    refine ⟨l₁, ?_, by simpa [arc, shift] using hi⟩
    have e := hl₁.runs_eq
    rwa [show delWord A.length (A ++ ([single] ++ List.replicate 0 single ++ [single]) ++ C) =
      A ++ List.replicate 0 single ++ C by simpa using delWord_append A C single single] at e
  | succ m ih =>
    have hc : Crosses f A.length (A.length + 1) := by
      have := hno (A.length + 1) (by omega) (by omega)
      simp only [Crosses, Inside, hf]
      omega
    obtain ⟨l₁, hl₁, hi, -⟩ := h.exists_iso_of_peel (Peel.cross hc)
    have hl₁' : Built ((A ++ [single]) ++ ([single] ++ List.replicate m single ++ [single]) ++ C)
        (conjFlip A.length f) l₁ := by simpa [List.replicate_succ] using hl₁
    have key := ih hl₁' ?_ ?_
    · obtain ⟨l₂, hr, hi₂⟩ := key
      refine ⟨l₂, by simpa [List.replicate_succ] using hr,
        hi.trans ((hi₂.append_right (crossOp A.length)).trans ?_)⟩
      simpa [arc, shift_append, shift_shift, shift_joinOp] using
        SliceIso.refl (S := extendedSignature) _ _
    · have e : flip A.length (A.length + (m + 1) + 1) = A.length + (m + 1) + 1 :=
        flip_of_ne (by omega) (by omega)
      simp only [List.length_append, List.length_singleton, conjFlip, flip_right, hf, e]
      omega
    · intro x h₁ h₂
      simp only [List.length_append, List.length_singleton] at h₁ h₂ ⊢
      have := hno x (by omega) (by omega)
      simp (disch := omega) only [conjFlip, flip_of_ne]
      omega

/-- The ends along a path through strands only. -/
@[simp]
theorem pathEnds_map_some (s : List Strand) : pathEnds (s.map some) = s := by
  induction s with
  | nil => rfl
  | cons c s ih => exact congrArg (c :: ·) ih

/-- The strip along a path through strands only has no slices. -/
@[simp]
theorem strip_map_some (s : List Strand) : strip (s.map some) = [] := by
  induction s with
  | nil => rfl
  | cons c s ih => simp [strip, ih, whiskLayers]

/-- The weight of a path through strands only. -/
theorem pathWeight_map_some (s : List Strand) : pathWeight (s.map some) = weight s := by
  simp [pathWeight, Function.comp_def]

/-- A path crosses the ends of a normal form that are left when a last part of the web is cut off.
-/
theorem hasCutPath_of_part {la u b b' v lb : List Letter} {x : List Strand} {l l₁ o : Slices}
    (hb : mergeAll b = []) (hb' : split b = colours b)
    (ho : run (S := extendedSignature) (split b) o = some (split b'))
    (hl₁ : run (S := extendedSignature) [] l₁ = some (split ((la ++ u) ++ b ++ (v ++ lb))))
    (h : SliceIso [] l (l₁ ++ shift (split (la ++ u)).length o))
    (hx : run (S := extendedSignature) [] (l ++ mergeAll (la ++ (u ++ b' ++ v) ++ lb)) = some x) :
    HasCutPath (colours la) (colours (u ++ b' ++ v)) (colours lb)
      ((colours (u ++ b ++ v)).map some) (Quot.mk _ (webOf _ hx)) := by
  have hr : run (S := extendedSignature) (colours b) (o ++ mergeAll b') = some (colours b') := by
    rw [runs_append (S := extendedSignature), ← hb', ho]
    exact runs_mergeAll b'
  have e := (iso_mergeAll (a := la ++ u) (c := v ++ lb) hr ho
    (by simpa [hb] using SliceIso.refl (S := extendedSignature) _ _)).append_left hl₁
  refine hasCutPath_of_sliceIso (y := l₁ ++ mergeAll ((la ++ u) ++ b ++ (v ++ lb)))
    (z := shift u.length (o ++ mergeAll b')) hx ?_ ?_ ?_
  · rw [runs_append (S := extendedSignature), hl₁, pathEnds_map_some]
    simpa using runs_mergeAll ((la ++ u) ++ b ++ (v ++ lb))
  · rw [pathEnds_map_some]
    simpa using runs_shift hr (colours u) (colours v)
  · have e₁ := (h.append_right (mergeAll (la ++ (u ++ b' ++ v) ++ lb)))
    simp only [List.append_assoc, strip_map_some, slicesOf, List.map_nil, List.nil_append,
      List.length_append, shift_shift, List.length_map] at e e₁ ⊢
    exact e₁.trans e.symm

/-- Ends without merges read the word under them. -/
theorem mergeAll_eq_nil : ∀ {b : List Letter}, Letter.pair ∉ b →
    mergeAll b = [] ∧ split b = colours b
  | [], _ => ⟨rfl, rfl⟩
  | e :: b, h => by
    obtain ⟨h₁, h₂⟩ := mergeAll_eq_nil fun hb => h (List.mem_cons_of_mem e hb)
    cases e
    · simp [mergeAll, split, h₁, h₂, Letter.word, Letter.colour]
    · simp [mergeAll, split, h₁, h₂, Letter.word, Letter.colour]
    · simp at h

/-- What is left of an end when its point next to an arc is taken away. -/
def under : Letter → List Letter
  | .pair => [.single]
  | _ => []

/-- A merged end among others. -/
theorem isPair_append (a c : List Letter) :
    IsPair (a ++ [Letter.pair] ++ c) (split a).length :=
  ⟨a.length, by simp, by simp [start]⟩

/-- A path under an arc between two ends of a clasp with single ends only between them. -/
theorem exists_cutPath_of_arc {la u v lb : List Letter} {e e' : Letter} {m : ℕ} {f : ℕ → ℕ}
    {l : Slices} {x : List Strand}
    (h : Built (split (la ++ (u ++ ([e] ++ List.replicate m .single ++ [e']) ++ v) ++ lb)) f l)
    (he : (e ≠ .bare ∧ e' ≠ .bare) ∨ (e = .bare ∧ e' = .bare ∧ m = 0)) {i : ℕ}
    (hi : i = (split (la ++ u)).length + (split (under e)).length) (hf : f i = i + m + 1)
    (hno : ∀ x, i < x → x < i + m + 1 → f x < i ∨ i + m + 1 < f x)
    (hx : run (S := extendedSignature) [] (l ++ mergeAll
      (la ++ (u ++ ([e] ++ List.replicate m .single ++ [e']) ++ v) ++ lb)) = some x) :
    ∃ p, ¬ WeightLE (weight (colours (u ++ ([e] ++ List.replicate m .single ++ [e']) ++ v)))
        (pathWeight p) ∧
      HasCutPath (colours la) (colours (u ++ ([e] ++ List.replicate m .single ++ [e']) ++ v))
        (colours lb) p (Quot.mk _ (webOf _ hx)) := by
  have hs : split (List.replicate m Letter.single) = List.replicate m single := by
    rw [(mergeAll_eq_nil (by simp)).2]
    simp [Letter.colour]
  rcases he with ⟨he, he'⟩ | ⟨rfl, rfl, rfl⟩
  · have hw : e.word = split (under e) ++ [single] := by
      cases e <;> simp_all [Letter.word, under, split]
    have hw' : e'.word = [single] ++ split (under e') := by
      cases e' <;> simp_all [Letter.word, under, split]
    have hb : Letter.pair ∉ under e ++ List.replicate m Letter.single ++ under e' := by
      cases e <;> cases e' <;> simp [under]
    have h' : Built ((split (la ++ u ++ under e)) ++ ([single] ++ List.replicate m single ++
        [single]) ++ split (under e' ++ (v ++ lb))) f l := by
      simpa [split, hw, hw', hs] using h
    have hA : (split (la ++ u ++ under e)).length = i := by simp [hi]; omega
    obtain ⟨l₁, hr, hiso⟩ := exists_iso_arc h' (by rw [hA, hf]) (by rwa [hA])
    refine ⟨_, ?_, hasCutPath_of_part (mergeAll_eq_nil hb).1 (mergeAll_eq_nil hb).2
      (o := shift (split (under e)).length (arc m)) (l₁ := l₁) ?_ ?_ ?_ hx⟩
    · rintro ⟨a, b, h₀, h₁⟩
      rw [pathWeight_map_some] at h₀ h₁
      cases e <;> cases e' <;> simp_all [weight, under, Letter.colour] <;> omega
    · have := runs_shift (runs_arc m) (split (under e)) (split (under e'))
      simpa [split, hw, hw', hs] using this
    · simpa [hs] using hr
    · simpa [shift_shift, Nat.add_assoc] using hiso
  · have hi' : i = (split (la ++ u)).length := by simpa [under, split] using hi
    have h' : Built (split (la ++ u) ++ [double, double] ++ split (v ++ lb)) f l := by
      simpa [split, Letter.word] using h
    obtain ⟨l₁, hl₁, hiso, -⟩ := h'.exists_iso_of_peel (Peel.cup (k := i) (c := double) (by omega)
      (by simp [hi']))
    subst hi'
    rw [delWord_append] at hl₁
    refine ⟨_, ?_, hasCutPath_of_part (b := [])
      (b' := [Letter.bare] ++ List.replicate 0 Letter.single ++ [Letter.bare]) (l₁ := l₁)
      (o := [(0, .cup double)]) rfl rfl ?_ ?_ ?_ hx⟩
    rotate_left
    · simpa [split, Letter.word] using runs_cup double
    · simpa using hl₁.runs_eq
    · simpa [shift] using hiso
    rintro ⟨a, b, h₀, h₁⟩
    rw [pathWeight_map_some] at h₀ h₁
    simp_all [weight, Letter.colour]
    omega

/-- A point under some ends lies under one of them. -/
theorem exists_letter {ls : List Letter} {i : ℕ} (hi : i < (split ls).length) :
    ∃ u e v, ls = u ++ e :: v ∧ (split u).length ≤ i ∧ i < (split u).length + e.word.length := by
  obtain ⟨k, e, hk, h₁, h₂⟩ := exists_start hi
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  exact ⟨ls.take k, ls[k], ls.drop (k + 1), by simp, h₁, h₂⟩

/-- The letters under an end among others. -/
theorem getElem?_split_append (a c : List Letter) {e : Letter} {d : ℕ} (hd : d < e.word.length) :
    (split (a ++ e :: c))[(split a).length + d]? = e.word[d]? := by
  rw [split_append, split, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hd]

/-- A chord with both ends on a clasp gives a path of lower weight: the one under a shortest such
chord. -/
theorem exists_cutPath_of_chord {la lm lb : List Letter} {f : ℕ → ℕ} {l : Slices}
    {x : List Strand} {i : ℕ} (h : Built (split (la ++ lm ++ lb)) f l)
    (hc : Clean (IsPair (la ++ lm ++ lb)) (split (la ++ lm ++ lb)) f)
    (h₁ : (split la).length ≤ i) (h₂ : i < f i) (h₃ : f i < (split (la ++ lm)).length)
    (hx : run (S := extendedSignature) [] (l ++ mergeAll (la ++ lm ++ lb)) = some x) :
    ∃ p, ¬ WeightLE (weight (colours lm)) (pathWeight p) ∧
      HasCutPath (colours la) (colours lm) (colours lb) p (Quot.mk _ (webOf _ hx)) := by
  have hg := hc.good
  have hm := hg.matching
  -- A shortest chord.
  obtain ⟨i, h₁, h₂, h₃, hno⟩ : ∃ i, (split la).length ≤ i ∧ i < f i ∧
      f i < (split (la ++ lm)).length ∧ ∀ x, i < x → x < f i → f x < i ∨ f i < f x := by
    induction hd : f i - i using Nat.strong_induction_on generalizing i with
    | _ d ih =>
      by_cases hx : ∀ x, i < x → x < f i → f x < i ∨ f i < f x
      · exact ⟨i, h₁, h₂, h₃, hx⟩
      push Not at hx
      obtain ⟨x, a₁, a₂, a₃, a₄⟩ := hx
      have hn : x < (split (la ++ lm ++ lb)).length := by
        simp only [split_append, List.length_append] at h₃ ⊢
        omega
      have hx := hm.invol x
      have hne : f x ≠ i := fun e => by rw [e] at hx; omega
      have hne' : f x ≠ f i := fun e => by have := hm.injective e; omega
      rcases Nat.lt_or_gt_of_ne (hm.ne x hn) with e | e
      · exact ih (f (f x) - f x) (by omega) (by omega) (by omega) (by omega) rfl
      · exact ih (f x - x) (by omega) (by omega) (by omega) (by omega) rfl
  have hcross : ∀ x, i < x → x < f i → Crosses f i x := fun x a b => by
    have := hno x a b
    simp only [Crosses, Inside]
    omega
  have hcomm : ∀ x, i < x → x < f i → Crosses f x i := fun x a b =>
    (hm.crosses_comm (hm.lt_of_crosses (hcross x a b)).1 (hm.lt_of_crosses (hcross x a b)).2).1
      (hcross x a b)
  rw [split_append, List.length_append] at h₃
  -- The ends at its two points.
  obtain ⟨u, e, r, rfl, b₁, b₂⟩ := exists_letter (ls := lm) (i := i - (split la).length) (by omega)
  have hP : ∀ {a c}, la ++ (u ++ e :: r) ++ lb = a ++ [Letter.pair] ++ c →
      IsPair (la ++ (u ++ e :: r) ++ lb) (split a).length := fun {a c} h => h ▸ isPair_append a c
  have hD : ∀ {a c}, la ++ (u ++ e :: r) ++ lb = a ++ [Letter.bare] ++ c →
      (split (la ++ (u ++ e :: r) ++ lb))[(split a).length]? = some double := fun {a c} h => by
    simp [h, split, Letter.word]
  have hr : (split u).length + e.word.length ≤ f i - (split la).length := by
    by_contra hlt
    cases e <;> simp only [Letter.word, List.length_cons, List.length_nil] at hlt b₂
    · omega
    · omega
    · have := hc.short _ (hP (a := la ++ u) (c := r ++ lb) (by simp))
      simp only [split_append, List.length_append] at this
      refine this ?_
      rw [show (split la).length + (split u).length = i by omega]
      omega
  simp only [split_append, split, List.length_append] at h₃
  obtain ⟨M, e', v, rfl, c₁, c₂⟩ := exists_letter (ls := r)
    (i := f i - (split la).length - (split u).length - e.word.length) (by omega)
  -- The ends between them are single.
  have hM : ∀ b ∈ M, b = Letter.single := by
    intro b hb
    obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem hb
    simp only [split_append, split, List.length_append] at c₁
    have w₁ : Letter.bare.word.length = 1 := rfl
    have w₂ : Letter.pair.word.length = 2 := rfl
    cases b with
    | single => rfl
    | bare =>
      have hd := hD (a := la ++ u ++ [e] ++ M₁) (c := M₂ ++ e' :: v ++ lb) (by simp)
      exact absurd (hcomm _ (by simp [split]; omega) (by simp [split]; omega)) (hg.double _ _ hd)
    | pair =>
      have hp := hP (a := la ++ u ++ [e] ++ M₁) (c := M₂ ++ e' :: v ++ lb) (by simp)
      exact absurd ⟨hcomm _ (by simp [split]; omega) (by simp [split]; omega),
        hcomm _ (by simp [split]; omega) (by simp [split]; omega)⟩ (hc.noCommon _ hp i)
  obtain ⟨m, rfl⟩ : ∃ m, M = List.replicate m .single := ⟨_, List.eq_replicate_of_mem hM⟩
  have hs : (split (List.replicate m Letter.single)).length = m := by
    rw [(mergeAll_eq_nil (by simp)).2]
    simp
  rw [hs] at c₁ c₂
  -- The chord joins the neighbouring points of its two ends.
  have w₀ : Letter.single.word.length = 1 := rfl
  have w₁ : Letter.bare.word.length = 1 := rfl
  have w₂ : Letter.pair.word.length = 2 := rfl
  have hi : i + 1 = (split la).length + (split u).length + e.word.length := by
    cases e with
    | single => omega
    | bare => omega
    | pair =>
      by_contra hne
      have hp := hP (a := la ++ u) (c := List.replicate m .single ++ e' :: v ++ lb) (by simp)
      rw [show (split (la ++ u)).length = i by simp; omega] at hp
      exact hc.uncrossed i hp (hcross (i + 1) (by omega) (by omega))
  have hj : f i = (split la).length + (split u).length + e.word.length + m := by
    cases e' with
    | single => omega
    | bare => omega
    | pair =>
      by_contra hne
      have hp := hP (a := la ++ u ++ [e] ++ List.replicate m .single) (c := v ++ lb) (by simp)
      have hl : (split (la ++ u ++ [e] ++ List.replicate m .single)).length + 1 = f i := by
        simp [split, hs]; omega
      have hx := hcomm (split (la ++ u ++ [e] ++ List.replicate m .single)).length (by omega)
        (by omega)
      rw [← hm.crosses_apply_right, ← hl] at hx
      exact hc.uncrossed _ hp hx
  have hfi : (split (la ++ (u ++ e :: (List.replicate m .single ++ e' :: v)) ++ lb))[f i]? =
      e'.word[0]? := by
    have := getElem?_split_append (la ++ (u ++ e :: List.replicate m .single)) (v ++ lb)
      (e := e') (d := 0) (by cases e' <;> decide)
    rw [← this]
    congr 1
    · simp
    · simp [split, hs]; omega
  have hii : (split (la ++ (u ++ e :: (List.replicate m .single ++ e' :: v)) ++ lb))[i]? =
      e.word[e.word.length - 1]? := by
    have := getElem?_split_append (la ++ u) (List.replicate m .single ++ e' :: v ++ lb)
      (e := e) (d := e.word.length - 1) (by cases e <;> decide)
    rw [← this]
    congr 1
    · simp
    · simp; omega
  have he : (e ≠ .bare ∧ e' ≠ .bare) ∨ (e = .bare ∧ e' = .bare ∧ m = 0) := by
    have hcol := hg.colour i
    rw [hfi, hii] at hcol
    have hd : e = .bare → m = 0 := by
      rintro rfl
      by_contra hm0
      exact hg.double i (i + 1) hii (hcross _ (by omega) (by omega))
    cases e <;> cases e' <;> simp_all [Letter.word]
  have hu : e.word.length = (split (under e)).length + 1 := by cases e <;> rfl
  have := exists_cutPath_of_arc (la := la) (u := u) (v := v) (lb := lb) (e := e) (e' := e') (m := m)
    (f := f) (l := l) (x := x) (i := i) (by simpa using h) he (by simp; omega) (by omega)
    (fun x a b => by have := hno x a (by omega); omega) (by simpa using hx)
  simpa using this

end AdditionalLemmas.B2Clasp
