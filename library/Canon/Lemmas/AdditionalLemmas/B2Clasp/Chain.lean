/-
Cut paths around clasps of B2 webs through a chain of linked ends.
-/
import Canon.Lemmas.AdditionalLemmas.B2Clasp.Arc
import Canon.Lemmas.AdditionalLemmas.B2Clasp.Band

/-!
# Cut paths through a chain

Neighbouring points of a clasp whose chords cross, or are merged at the other end, hang on one
tetravalent vertex or one double strand.  If two single ends of a clasp are linked by merged ends
all of whose neighbours are tied in this way, the path through these vertices and double strands has
a lower weight than the clasp.

* `AdditionalLemmas.B2Clasp.IsChain`: neighbouring points that are tied in groups of two.
* `AdditionalLemmas.B2Clasp.IsChain.hasChain`: the vertices and double strands on which they hang.
* `AdditionalLemmas.B2Clasp.exists_cutPath_of_chain`: the path through them.
-/

namespace AdditionalLemmas.B2Clasp

open FurtherNotions.B2Clasp Skein.B2 Skein.PlanarWebSignature

open Strand

variable {a c : List Letter} {f : ℕ → ℕ} {l : Slices} {p : ℕ}

/-- The merged ends of ends that are put together from two parts. -/
theorem isPair_append_iff :
    IsPair (a ++ c) p ↔ IsPair a p ∨ ∃ q, IsPair c q ∧ p = (split a).length + q := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases h : k < a.length
    · exact .inl ⟨k, by rwa [List.getElem?_append_left h] at hk,
        by simp [start, List.take_append_of_le_length h.le]⟩
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hk
      exact .inr ⟨_, ⟨d, hk, rfl⟩, by simp [start, List.take_length_add_append]⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨-, ⟨k, hk, rfl⟩, rfl⟩)
    · have h := (List.getElem?_eq_some_iff.1 hk).1
      exact ⟨k, by rwa [List.getElem?_append_left h],
        by simp [start, List.take_append_of_le_length h.le]⟩
    · exact ⟨a.length + k, by rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left],
        by simp [start, List.take_length_add_append]⟩

/-- The ends before and after a merged one. -/
theorem exists_of_isPair (h : IsPair a p) :
    ∃ x y, a = x ++ [Letter.pair] ++ y ∧ (split x).length = p := by
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 hk
  exact ⟨a.take k, a.drop (k + 1), by simp [← e], rfl⟩

/-- A merged end covers two points. -/
theorem lt_of_isPair (h : IsPair a p) : p + 1 < (split a).length :=
  (List.getElem?_eq_some_iff.1 h.singlesAt.2).1

/-- The chords at two neighbouring points cross, or nothing crosses them and they are merged at the
other end. -/
def Tied (ls : List Letter) (f : ℕ → ℕ) (p : ℕ) : Prop :=
  Crosses f p (p + 1) ∨
    IsPair ls (f (p + 1)) ∧ f p = f (p + 1) + 1 ∧ ∀ x, ¬ Crosses f p x ∧ ¬ Crosses f (p + 1) x

/-- A fork under the merges of other ends. -/
theorem iso_fork (a c : List Letter) :
    SliceIso (split (a ++ [Letter.bare] ++ c))
      (forkOp (split a).length ++ mergeAll (a ++ [Letter.single, Letter.single] ++ c))
      (mergeAll (a ++ [Letter.bare] ++ c) ++ forkOp a.length) := by
  have h := iso_mergeAll (a := a) (b := [Letter.bare]) (b' := [Letter.single, Letter.single])
    (c := c) (o := forkOp 0) (o' := forkOp 0) (by decide) (by decide)
    (by simpa [mergeAll] using SliceIso.refl (S := extendedSignature) _ _)
  simpa [shift_forkOp] using h.symm

/-- A band of a normal form that is merged at one end is a double strand with a fork at the other.
-/
theorem exists_iso_band {α μ γ : List Letter} (h : IsBand (split α) (split μ) (split γ) f)
    (hb : Built (split α ++ [single, single] ++ split μ ++ [single, single] ++ split γ) f l) :
    ∃ l₀, Built (split (α ++ [Letter.bare] ++ μ ++ [Letter.bare] ++ γ))
        (thin (split α).length ((split α).length + 2 + (split μ).length) f) l₀ ∧
      SliceIso (S := extendedSignature) []
        (l ++ mergeAll (α ++ [Letter.single, Letter.single] ++ μ ++ [Letter.pair] ++ γ))
        (l₀ ++ mergeAll (α ++ [Letter.bare] ++ μ ++ [Letter.bare] ++ γ) ++ forkOp α.length) ∧
      SliceIso (S := extendedSignature) []
        (l ++ mergeAll (α ++ [Letter.pair] ++ μ ++ [Letter.single, Letter.single] ++ γ))
        (l₀ ++ mergeAll (α ++ [Letter.bare] ++ μ ++ [Letter.bare] ++ γ) ++
          forkOp (α ++ [Letter.bare] ++ μ).length) := by
  obtain ⟨l₀, h₀, i₁, i₂⟩ := h.exists_iso_thin hb
  have h₀' : Built (split (α ++ [Letter.bare] ++ μ ++ [Letter.bare] ++ γ))
      (thin (split α).length ((split α).length + 2 + (split μ).length) f) l₀ := by
    simpa [split, Letter.word] using h₀
  refine ⟨l₀, h₀', ?_, ?_⟩
  · have e₁ := (iso_merge_letter (a := α ++ [Letter.single, Letter.single] ++ μ)
      (c := γ)).symm.append_left (p := l)
      (by simpa [split, Letter.word] using hb.runs_eq)
    have e₂ := (iso_fork α (μ ++ [Letter.bare] ++ γ)).append_left (p := l₀)
      (by simpa using h₀'.runs_eq)
    have e₃ := i₁.append_right (mergeAll (α ++ [Letter.single, Letter.single] ++ μ ++
      [Letter.bare] ++ γ))
    rw [show (split (α ++ [Letter.single, Letter.single] ++ μ)).length =
      (split α).length + 2 + (split μ).length by simp [split, Letter.word]; omega] at e₁
    rw [List.append_assoc] at e₃
    exact e₁.trans (e₃.trans (by simpa using e₂))
  · have e₁ := (iso_merge_letter (a := α) (c := μ ++ [Letter.single, Letter.single] ++
      γ)).symm.append_left (p := l) (by simpa [split, Letter.word] using hb.runs_eq)
    have e₂ := (iso_fork (α ++ [Letter.bare] ++ μ) γ).append_left (p := l₀)
      (by simpa using h₀'.runs_eq)
    refine SliceIso.trans (by simpa using e₁) (SliceIso.trans ?_
      ((i₂.append_right (mergeAll (α ++ [Letter.bare] ++ μ ++ [Letter.single, Letter.single] ++
        γ))).trans ?_))
    · simpa using SliceIso.refl (S := extendedSignature) _ _
    · simpa [split, Letter.word, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e₂

/-- The merged ends that are left when a band becomes a double strand. -/
theorem isPair_of_widen {α b μ b' γ : List Letter} {y : ℕ} (hb : (split b).length = 2)
    (hb' : (split b').length = 2) (hy : y ≠ (split α).length)
    (h : IsPair (α ++ b ++ μ ++ b' ++ γ)
      (widen (split α).length ((split α).length + 2 + (split μ).length) y)) :
    IsPair (α ++ [Letter.bare] ++ μ ++ [Letter.bare] ++ γ) y := by
  have hw : (y < (split α).length ∧
        widen (split α).length ((split α).length + 2 + (split μ).length) y = y) ∨
      ((split α).length < y ∧ y < (split α).length + 1 + (split μ).length ∧
        widen (split α).length ((split α).length + 2 + (split μ).length) y = y + 1) ∨
      ((split α).length + 1 + (split μ).length ≤ y ∧
        widen (split α).length ((split α).length + 2 + (split μ).length) y = y + 2) := by
    unfold widen
    split_ifs <;> omega
  revert h hw
  generalize widen (split α).length ((split α).length + 2 + (split μ).length) y = w
  intro h hw
  have h₁ : (split [Letter.bare]).length = 1 := rfl
  simp only [isPair_append_iff, split_append, List.length_append, h₁, hb, hb'] at h ⊢
  rcases h with (((h | ⟨q, h, e⟩) | ⟨q, h, e⟩) | ⟨q, h, e⟩) | ⟨q, h, e⟩
  · have := lt_of_isPair h
    obtain rfl : w = y := by omega
    exact .inl (.inl (.inl (.inl h)))
  · have := lt_of_isPair h
    omega
  · have := lt_of_isPair h
    exact .inl (.inl (.inr ⟨q, h, by omega⟩))
  · have := lt_of_isPair h
    omega
  · exact .inr ⟨q, h, by omega⟩

/-- A normal form whose `2n` single ends between `a` and `c` hang on a chain of `n` vertices and
double strands. -/
def HasChain (a c : List Letter) (n : ℕ) (l : Slices) : Prop :=
  ∃ (r : List (Option Strand)) (y z : Slices),
    r.map (·.getD double) = List.replicate n double ∧
    run (S := extendedSignature) [] y = some (colours a ++ pathEnds r ++ colours c) ∧
    run (S := extendedSignature) (pathEnds r) z = some (List.replicate (2 * n) single) ∧
    SliceIso (S := extendedSignature) []
      (l ++ mergeAll (a ++ List.replicate (2 * n) Letter.single ++ c))
      (y ++ shift a.length (slicesOf (strip r) ++ z))

/-- An empty chain. -/
theorem hasChain_zero (h : run (S := extendedSignature) [] l = some (split (a ++ c))) :
    HasChain a c 0 l := by
  refine ⟨[], l ++ mergeAll (a ++ c), [], rfl, ?_, rfl, ?_⟩
  · rw [runs_append (S := extendedSignature), h]
    simpa [pathEnds] using runs_mergeAll (a ++ c)
  · simpa [strip, slicesOf, shift] using SliceIso.refl (S := extendedSignature) _ _

/-- A chain with a further double strand. -/
theorem HasChain.double {a' c' : List Letter} {n : ℕ} {l₀ : Slices}
    (h : HasChain a' ([Letter.bare] ++ c') n l₀) (ha : colours a' = colours a)
    (hc : colours c' = colours c)
    (hi : SliceIso (S := extendedSignature) []
      (l ++ mergeAll (a ++ List.replicate (2 * (n + 1)) Letter.single ++ c))
      (l₀ ++ mergeAll (a' ++ List.replicate (2 * n) Letter.single ++ ([Letter.bare] ++ c')) ++
        forkOp (a.length + 2 * n))) : HasChain a c (n + 1) l := by
  obtain ⟨r, y, z, hr, hy, hz, e⟩ := h
  have hl : a'.length = a.length := by simpa using congrArg List.length ha
  have e₀ : slicesOf (strip [some Strand.double]) = [] := rfl
  refine ⟨r ++ [some Strand.double], y, z ++ forkOp (2 * n), ?_, ?_, ?_, ?_⟩
  · simp [hr, List.replicate_succ']
  · simpa [ha, ← hc, pathEnds, Letter.colour] using hy
  · have h₁ := runs_shift hz [] [Strand.double]
    have h₂ := runs_shift (show run (S := extendedSignature) [Strand.double] (forkOp 0) =
      some [single, single] by decide) (List.replicate (2 * n) single) []
    simp only [List.nil_append, List.length_nil, shift_zero] at h₁
    rw [runs_append (S := extendedSignature), pathEnds_append]
    change (run (pathEnds r ++ [Strand.double]) z).bind _ = _
    rw [h₁]
    simpa [shift_forkOp, List.replicate_succ', Nat.mul_succ] using h₂
  · refine hi.trans ?_
    have := e.append_right (forkOp (a.length + 2 * n))
    simpa [slicesOf_strip_append, e₀, hl, shift_append, shift_forkOp] using this

/-- A chain with a further vertex. -/
theorem HasChain.cross {n : ℕ} {l₁ : Slices}
    (h : HasChain a ([Letter.single, Letter.single] ++ c) n l₁)
    (hi : SliceIso (S := extendedSignature) []
      (l ++ mergeAll (a ++ List.replicate (2 * (n + 1)) Letter.single ++ c))
      (l₁ ++ mergeAll (a ++ List.replicate (2 * n) Letter.single ++
        ([Letter.single, Letter.single] ++ c)) ++ crossOp (a.length + 2 * n))) :
    HasChain a c (n + 1) l := by
  obtain ⟨r, y, z, hr, hy, hz, e⟩ := h
  refine ⟨r ++ [none], y, z, ?_, ?_, ?_, ?_⟩
  · simp [hr, List.replicate_succ']
  · simpa [pathEnds, Letter.colour] using hy
  · have h₁ := runs_shift hz [] [single, single]
    simpa [List.replicate_succ', Nat.mul_succ, pathEnds] using h₁
  · have ex := ((SliceIso.exchange_list hz runs_crossOp).shift (colours a) (colours c)).append_left
      (p := y ++ shift a.length (slicesOf (strip r))) (w := []) (by
        have h₁ := runs_shift (runs_slicesOf (isWeb_strip r)) (colours a)
          ([single, single] ++ colours c)
        rw [runs_append (S := extendedSignature), hy]
        simpa [Letter.colour] using h₁)
    have e₁ := e.append_right (crossOp (a.length + 2 * n))
    refine hi.trans (e₁.trans ?_)
    simpa [slicesOf_strip_append, slicesOf_strip_none, shift_append, shift_shift, shift_joinOp]
      using ex

/-- Tied points stay tied when a band becomes a double strand. -/
theorem Tied.thin {α b μ b' γ : List Letter} {x : ℕ}
    (hB : IsBand (split α) (split μ) (split γ) f) (hb : (split b).length = 2)
    (hb' : (split b').length = 2) (hx : x + 1 ≠ (split α).length + 1 + (split μ).length)
    (hs : widen (split α).length ((split α).length + 2 + (split μ).length) (x + 1) =
      widen (split α).length ((split α).length + 2 + (split μ).length) x + 1)
    (h : Tied (α ++ b ++ μ ++ b' ++ γ) f
      (widen (split α).length ((split α).length + 2 + (split μ).length) x)) :
    Tied (α ++ [Letter.bare] ++ μ ++ [Letter.bare] ++ γ)
      (thin (split α).length ((split α).length + 2 + (split μ).length) f) x := by
  have hm := hB.good.matching
  have hw := widen_thin hm (i := (split α).length) (by omega) hB.inner
  have hc := fun x y => crosses_thin (x := x) (y := y) hm (i := (split α).length) (by omega)
    hB.inner
  rcases h with h | ⟨hP, e, hu⟩
  · exact .inl ((hc _ _).2 (by rwa [hs]))
  refine .inr ⟨isPair_of_widen hb hb' (fun hy => hx ?_) (by rwa [hw, hs]), ?_, fun y =>
    ⟨fun h => (hu _).1 ((hc _ _).1 h), fun h => (hu _).2 (hs ▸ (hc _ _).1 h)⟩⟩
  · have h₁ := hw (x + 1)
    rw [hy, widen, if_pos le_rfl] at h₁
    have h₂ := congrArg f h₁
    rw [hm.invol, hB.outer] at h₂
    revert h₂
    unfold widen
    split_ifs <;> omega
  · have h₁ := hw x
    have h₂ := hw (x + 1)
    rw [hs] at h₂
    rw [e, ← h₂] at h₁
    revert h₁
    generalize B2Clasp.thin _ _ f x = y
    generalize B2Clasp.thin _ _ f (x + 1) = y'
    unfold widen
    split_ifs <;> omega

/-- Tied points stay tied when two chords away from them are uncrossed. -/
theorem Tied.conjFlip {ls : List Letter} {n k : ℕ} (hm : IsMatching n f) (hc : Crosses f k (k + 1))
    (hp : p + 1 < k) (h₁ : f p ≠ k ∧ f p ≠ k + 1) (h₂ : f (p + 1) ≠ k ∧ f (p + 1) ≠ k + 1)
    (h : Tied ls f p) : Tied ls (conjFlip k f) p := by
  have hf : ∀ x, x < k → Skein.B2.flip k x = x := fun x hx => flip_of_ne (by omega) (by omega)
  have e₁ : Skein.B2.conjFlip k f p = f p := by
    rw [Skein.B2.conjFlip, hf p (by omega), flip_of_ne h₁.1 h₁.2]
  have e₂ : Skein.B2.conjFlip k f (p + 1) = f (p + 1) := by
    rw [Skein.B2.conjFlip, hf _ hp, flip_of_ne h₂.1 h₂.2]
  rcases h with h | ⟨hP, e, hu⟩
  · have := h.conjFlip (k := k) ⟨by omega, by omega, h₁⟩
    rw [hf _ hp] at this
    exact .inl this
  · refine .inr ⟨by rwa [e₂], by rw [e₁, e₂, e], fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · have := hm.crosses_of_conjFlip hc hx
      rw [hf p (by omega)] at this
      exact (hu _).1 this
    · have := hm.crosses_of_conjFlip hc hx
      rw [hf _ hp] at this
      exact (hu _).2 this

/-- `2n` points after the ends `a` whose chords end elsewhere and are tied in groups of two. -/
structure IsChain (a c : List Letter) (n : ℕ) (f : ℕ → ℕ) : Prop where
  outside : ∀ i, (split a).length ≤ i → i < (split a).length + 2 * n →
    f i < (split a).length ∨ (split a).length + 2 * n ≤ f i
  tied : ∀ j < n, Tied (a ++ List.replicate (2 * n) Letter.single ++ c) f ((split a).length + 2 * j)

/-- The ends that are not merged in a row. -/
theorem split_replicate (n : ℕ) :
    split (List.replicate n Letter.single) = List.replicate n single := by
  rw [(mergeAll_eq_nil (by simp)).2]
  simp [Letter.colour]

/-- The last two points of a chain are merged at the left. -/
theorem IsChain.left {a₁ a₂ : List Letter} {n P : ℕ}
    (h : IsChain (a₁ ++ [Letter.pair] ++ a₂) c (n + 1) f)
    (hg : Good (split (a₁ ++ [Letter.pair] ++ a₂ ++ List.replicate (2 * (n + 1)) Letter.single ++
      c)) f) (hP : P = (split a₁).length + 2 + (split a₂).length + 2 * n)
    (e₁ : f (P + 1) = (split a₁).length) (e₂ : f P = (split a₁).length + 1)
    (hu : ∀ x, ¬ Crosses f (P + 1) x) :
    IsBand (split a₁) (split (a₂ ++ List.replicate (2 * n) Letter.single)) (split c) f ∧
      IsChain (a₁ ++ [Letter.bare] ++ a₂) ([Letter.bare] ++ c) n (thin (split a₁).length
        ((split a₁).length + 2 +
          (split (a₂ ++ List.replicate (2 * n) Letter.single)).length) f) := by
  have hm := hg.matching
  have ha : (split (a₁ ++ [Letter.pair] ++ a₂)).length =
      (split a₁).length + 2 + (split a₂).length := by simp [split, Letter.word]; omega
  have ha' : (split (a₁ ++ [Letter.bare] ++ a₂)).length =
      (split a₁).length + 1 + (split a₂).length := by simp [split, Letter.word]; omega
  have hμ : (split (a₂ ++ List.replicate (2 * n) Letter.single)).length =
      (split a₂).length + 2 * n := by simp [split_replicate]
  have hB : IsBand (split a₁) (split (a₂ ++ List.replicate (2 * n) Letter.single)) (split c) f := by
    refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
    · simpa [split, Letter.word, Nat.mul_succ, List.replicate_succ'] using hg
    · rw [← e₁, hm.invol, hμ]
      omega
    · rw [← e₂, hm.invol, hμ]
      omega
    · rw [← e₁, hm.crosses_apply_left] at hx
      exact hu _ hx
  have hw : ∀ i, (split a₁).length < i → i < (split a₁).length + 1 + (split a₂).length + 2 * n →
      widen (split a₁).length ((split a₁).length + 2 +
        (split (a₂ ++ List.replicate (2 * n) Letter.single)).length) i = i + 1 := fun i _ _ => by
    rw [widen, if_neg (by omega), if_pos (by omega)]
  refine ⟨hB, fun i h₁ h₂ => ?_, fun j hj => ?_⟩
  · rw [ha'] at h₁ h₂ ⊢
    have ho := h.outside (i + 1) (by omega) (by omega)
    rw [ha, ← hw i (by omega) (by omega),
      ← widen_thin hB.good.matching (i := (split a₁).length) (by omega) hB.inner] at ho
    revert ho
    generalize B2Clasp.thin _ _ f i = y
    rw [hμ]
    unfold widen
    split_ifs <;> omega
  · have hj' := h.tied j (by omega)
    have := Tied.thin (α := a₁) (b := [Letter.pair])
      (μ := a₂ ++ List.replicate (2 * n) Letter.single) (b' := [Letter.single, Letter.single])
      (γ := c) (x := (split (a₁ ++ [Letter.bare] ++ a₂)).length + 2 * j) hB rfl rfl
      (by omega) ?_ ?_
    · simpa using this
    · rw [hw _ (by omega) (by omega), hw _ (by omega) (by omega)]
    · rw [hw _ (by omega) (by omega)]
      convert hj' using 1
      · simp [Nat.mul_succ, List.replicate_succ']
      · omega

/-- The last two points of a chain are merged at the right. -/
theorem IsChain.right {c₁ c₂ : List Letter} {n P : ℕ}
    (h : IsChain a (c₁ ++ [Letter.pair] ++ c₂) (n + 1) f)
    (hg : Good (split (a ++ List.replicate (2 * (n + 1)) Letter.single ++
      (c₁ ++ [Letter.pair] ++ c₂))) f) (hP : P = (split a).length + 2 * n)
    (e₁ : f (P + 1) = P + 2 + (split c₁).length) (e₂ : f P = P + 3 + (split c₁).length)
    (hu : ∀ x, ¬ Crosses f P x) :
    IsBand (split (a ++ List.replicate (2 * n) Letter.single)) (split c₁) (split c₂) f ∧
      IsChain a ([Letter.bare] ++ c₁ ++ [Letter.bare] ++ c₂) n
        (thin (split (a ++ List.replicate (2 * n) Letter.single)).length
          ((split (a ++ List.replicate (2 * n) Letter.single)).length + 2 +
            (split c₁).length) f) := by
  have hm := hg.matching
  have hα : (split (a ++ List.replicate (2 * n) Letter.single)).length = P := by
    simp [split_replicate, hP]
  have hB : IsBand (split (a ++ List.replicate (2 * n) Letter.single)) (split c₁) (split c₂) f := by
    refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
    · simpa [split, Letter.word, Nat.mul_succ, List.replicate_succ'] using hg
    · rw [hα, e₂]
    · rw [hα, e₁]
    · rw [hα] at hx
      exact hu _ hx
  have hw : ∀ i, i < P →
      widen (split (a ++ List.replicate (2 * n) Letter.single)).length
        ((split (a ++ List.replicate (2 * n) Letter.single)).length + 2 +
          (split c₁).length) i = i := fun i _ => by
    rw [widen, if_pos (by omega)]
  refine ⟨hB, fun i h₁ h₂ => ?_, fun j hj => ?_⟩
  · have ho := h.outside i (by omega) (by omega)
    rw [← hw i (by omega), ← widen_thin hB.good.matching
      (i := (split (a ++ List.replicate (2 * n) Letter.single)).length) (by omega) hB.inner] at ho
    revert ho
    generalize B2Clasp.thin _ _ f i = y
    rw [hα]
    unfold widen
    split_ifs <;> omega
  · have hj' := h.tied j (by omega)
    have := Tied.thin (α := a ++ List.replicate (2 * n) Letter.single)
      (b := [Letter.single, Letter.single]) (μ := c₁) (b' := [Letter.pair])
      (γ := c₂) (x := (split a).length + 2 * j) hB rfl rfl (by omega) ?_ ?_
    · simpa using this
    · rw [hw _ (by omega), hw _ (by omega)]
    · rw [hw _ (by omega)]
      convert hj' using 1
      simp [Nat.mul_succ, List.replicate_succ']

/-- A grown web with a chain of tied points has a chain of vertices and double strands. -/
theorem IsChain.hasChain {n : ℕ} (h : IsChain a c n f)
    (hb : Built (split (a ++ List.replicate (2 * n) Letter.single ++ c)) f l) :
    HasChain a c n l := by
  induction n generalizing a c f l with
  | zero => exact hasChain_zero (by simpa using hb.runs_eq)
  | succ n ih =>
    have hg := hb.good
    have hm := hg.matching
    have hls : a ++ List.replicate (2 * (n + 1)) Letter.single ++ c =
        a ++ List.replicate (2 * n) Letter.single ++ ([Letter.single, Letter.single] ++ c) := by
      simp [Nat.mul_succ, List.replicate_succ']
    have hl : (split (a ++ List.replicate (2 * n) Letter.single)).length =
        (split a).length + 2 * n := by simp [split_replicate]
    rcases h.tied n (by omega) with hc | ⟨hP, e, hu⟩
    · obtain ⟨l₁, hl₁, hi, -⟩ := hb.exists_iso_of_peel (Peel.cross hc)
      refine HasChain.cross (ih (f := conjFlip ((split a).length + 2 * n) f) ⟨fun i h₁ h₂ => ?_,
        fun j hj => ?_⟩ (by rwa [← hls])) ?_
      · have := h.outside i h₁ (by omega)
        simp (disch := omega) only [conjFlip, flip_of_ne]
        omega
      · have h₁ := h.outside ((split a).length + 2 * j) (by omega) (by omega)
        have h₂ := h.outside ((split a).length + 2 * j + 1) (by omega) (by omega)
        rw [← hls]
        exact (h.tied j (by omega)).conjFlip hm hc (by omega) (by omega) (by omega)
      · have e := (iso_mergeAll (a := a ++ List.replicate (2 * n) Letter.single)
          (b := [Letter.single, Letter.single]) (b' := [Letter.single, Letter.single]) (c := c)
          (o := crossOp 0) (o' := crossOp 0) (by decide) (by decide)
          (by simpa [mergeAll] using SliceIso.refl (S := extendedSignature) _ _)).symm.append_left
          (p := l₁) (by simpa [hls] using hl₁.runs_eq)
        have e' := hi.append_right (mergeAll (a ++ List.replicate (2 * (n + 1)) Letter.single ++ c))
        refine e'.trans ?_
        rw [hl] at e
        simpa [hls, shift_joinOp] using e
    rw [isPair_append_iff, isPair_append_iff] at hP
    rcases hP with (hP | ⟨q, ⟨k, hk, -⟩, -⟩) | ⟨q, hP, hq⟩
    · obtain ⟨a₁, a₂, rfl, hq⟩ := exists_of_isPair hP
      have ha : (split (a₁ ++ [Letter.pair] ++ a₂)).length =
          (split a₁).length + 2 + (split a₂).length := by simp [split, Letter.word]; omega
      obtain ⟨hB, hC⟩ := h.left (P := (split (a₁ ++ [Letter.pair] ++ a₂)).length + 2 * n) hg
        (by omega) hq.symm (by rw [e, hq]) fun x => (hu x).2
      obtain ⟨l₀, hl₀, -, hi⟩ := exists_iso_band hB (l := l)
        (by simpa [split, Letter.word, Nat.mul_succ, List.replicate_succ'] using hb)
      refine HasChain.double (a' := a₁ ++ [Letter.bare] ++ a₂) (c' := c)
        (ih hC (by simpa using hl₀)) (by simp [Letter.colour]) rfl ?_
      simpa [Nat.mul_succ, List.replicate_succ', Nat.add_assoc, Nat.add_comm 1] using hi
    · simp [List.getElem?_replicate] at hk
    · obtain ⟨c₁, c₂, rfl, rfl⟩ := exists_of_isPair hP
      have ha : (split (a ++ List.replicate (2 * (n + 1)) Letter.single)).length =
          (split a).length + 2 * n + 2 := by simp [split_replicate]; omega
      obtain ⟨hB, hC⟩ := h.right (P := (split a).length + 2 * n) hg rfl (by rw [hq, ha])
        (by rw [e, hq, ha]; omega) fun x => (hu x).1
      obtain ⟨l₀, hl₀, hi, -⟩ := exists_iso_band hB (l := l)
        (by simpa [split, Letter.word, Nat.mul_succ, List.replicate_succ'] using hb)
      refine HasChain.double (a' := a) (c' := c₁ ++ [Letter.bare] ++ c₂)
        (ih hC (by simpa using hl₀)) rfl (by simp [Letter.colour]) ?_
      simpa [Nat.mul_succ, List.replicate_succ', Nat.add_assoc] using hi

/-- Two nested chords that are merged at one end are crossed by nothing. -/
theorem not_crosses_of_noCommon {n : ℕ} (hm : IsMatching n f) (h : NoCommon f (f (p + 1)))
    (e : f p = f (p + 1) + 1) (x : ℕ) : ¬ Crosses f p x ∧ ¬ Crosses f (p + 1) x := by
  have h' := h x
  rw [← e, hm.crosses_apply_left, hm.crosses_apply_left] at h'
  suffices Crosses f p x ↔ Crosses f (p + 1) x by tauto
  have h₁ : f x = f p ↔ x = p := hm.injective.eq_iff
  have h₂ : f x = f (p + 1) ↔ x = p + 1 := hm.injective.eq_iff
  have h₃ : f x = p ↔ x = f p := ⟨fun h => by rw [← h, hm.invol], fun h => by rw [h, hm.invol]⟩
  have h₄ : f x = p + 1 ↔ x = f (p + 1) :=
    ⟨fun h => by rw [← h, hm.invol], fun h => by rw [h, hm.invol]⟩
  simp only [Crosses, Inside, e] at h₁ h₃ ⊢
  omega

/-- Two single ends with merged ends between them cover an even number of points. -/
theorem split_chain (r : ℕ) :
    split ([Letter.single] ++ List.replicate r Letter.pair ++ [Letter.single]) =
      List.replicate (2 * (r + 1)) single := by
  have h : split (List.replicate r Letter.pair) = List.replicate (2 * r) single := by
    induction r with
    | zero => rfl
    | succ r ih => simp [List.replicate_succ, split, Letter.word, ih, Nat.mul_succ]
  simp [split, Letter.word, h, Nat.mul_succ, List.replicate_succ, ← List.replicate_succ']

/-- A clasp with two single ends that are linked by a chain of merged ends has a cut path of lower
weight: the one through the chain. -/
theorem exists_cutPath_of_chain {la lm lb u v : List Letter} {r : ℕ} {x : List Strand}
    (h : Built (split (la ++ lm ++ lb)) f l)
    (hc : Clean (IsPair (la ++ lm ++ lb)) (split (la ++ lm ++ lb)) f)
    (hno : ∀ i, (split la).length ≤ i → i < (split (la ++ lm)).length →
      f i < (split la).length ∨ (split (la ++ lm)).length ≤ f i)
    (hlm : lm = u ++ [Letter.single] ++ List.replicate r Letter.pair ++ [Letter.single] ++ v)
    (hr : ∀ j ≤ r, Crosses f ((split (la ++ u)).length + 2 * j)
        ((split (la ++ u)).length + 2 * j + 1) ∨
      f ((split (la ++ u)).length + 2 * j) = f ((split (la ++ u)).length + 2 * j + 1) + 1 ∧
        IsPair (la ++ lm ++ lb) (f ((split (la ++ u)).length + 2 * j + 1)))
    (hx : run (S := extendedSignature) [] (l ++ mergeAll (la ++ lm ++ lb)) = some x) :
    ∃ p, ¬ WeightLE (weight (colours lm)) (pathWeight p) ∧
      HasCutPath (colours la) (colours lm) (colours lb) p (Quot.mk _ (webOf _ hx)) := by
  have hm := hc.good.matching
  obtain ⟨b, hb⟩ : ∃ b, b = [Letter.single] ++ List.replicate r Letter.pair ++ [Letter.single] :=
    ⟨_, rfl⟩
  have hs : split b = List.replicate (2 * (r + 1)) single := hb ▸ split_chain r
  have hls : la ++ lm ++ lb = la ++ u ++ b ++ (v ++ lb) := by simp [hlm, hb]
  have hl : (split (la ++ lm)).length = (split (la ++ u)).length + 2 * (r + 1) +
      (split v).length := by
    rw [show la ++ lm = la ++ u ++ b ++ v by simp [hlm, hb]]
    simp [hs]
    omega
  have hla : (split la).length ≤ (split (la ++ u)).length := by simp
  have hC : IsChain (la ++ u) (v ++ lb) (r + 1) f := by
    refine ⟨fun i h₁ h₂ => ?_, fun j hj => ?_⟩
    · have := hno i (by omega) (by omega)
      omega
    rcases hr j (by omega) with h | ⟨e, hP⟩
    · exact .inl h
    refine .inr ⟨?_, e, not_crosses_of_noCommon hm (hc.noCommon _ hP) e⟩
    have ho := hno ((split (la ++ u)).length + 2 * j + 1) (by omega) (by omega)
    rw [hls, isPair_append_iff, isPair_append_iff] at hP
    rw [isPair_append_iff, isPair_append_iff]
    rcases hP with (hP | ⟨q, hq, e'⟩) | ⟨q, hq, e'⟩
    · exact .inl (.inl hP)
    · have := lt_of_isPair hq
      rw [hs, List.length_replicate] at this
      omega
    · refine .inr ⟨q, hq, ?_⟩
      rw [e']
      simp [hs, split_replicate]
  obtain ⟨ρ, y, z, hρ, hy, hz, e⟩ := hC.hasChain (l := l) (by
    rw [hls] at h
    simpa [hs, split_replicate] using h)
  refine ⟨(colours u).map some ++ ρ ++ (colours v).map some, ?_,
    hasCutPath_of_sliceIso (y := y) (z := shift u.length (z ++ mergeAll b)) hx ?_ ?_ ?_⟩
  · have hcol : colours lm =
        colours u ++ [single] ++ List.replicate r double ++ [single] ++ colours v := by
      rw [hlm]
      simp only [List.map_append, List.map_replicate]
      rfl
    have hu : ∀ w : List Strand, (w.map some).map (·.getD double) = w := fun w => by
      simp [Function.comp_def]
    rintro ⟨a, b, h₀, h₁⟩
    rw [hcol] at h₀ h₁
    simp only [pathWeight, List.map_append (f := fun c : Option Strand => c.getD double), hρ, hu]
      at h₀ h₁
    generalize colours u = U at h₀ h₁
    generalize colours v = V at h₀ h₁
    simp [weight, List.count_replicate] at h₀ h₁
    omega
  · simp only [pathEnds_append, pathEnds_map_some]
    simpa using hy
  · have h₁ : run (S := extendedSignature) (pathEnds ρ) (z ++ mergeAll b) = some (colours b) := by
      rw [runs_append (S := extendedSignature), hz, ← hs]
      exact runs_mergeAll b
    have h₂ := runs_shift h₁ (colours u) (colours v)
    simp only [pathEnds_append, pathEnds_map_some]
    simpa [hlm, hb] using h₂
  · have hR := mergeAll_eq_nil (b := List.replicate (2 * (r + 1)) Letter.single) (by simp)
    have e₁ := iso_mergeAll (a := la ++ u) (b := List.replicate (2 * (r + 1)) Letter.single)
      (b' := b) (c := v ++ lb) (o := mergeAll b) (o' := [])
      (by rw [← hR.2, split_replicate, ← hs]; exact runs_mergeAll b)
      (by rw [split_replicate, hs]; rfl)
      (by simpa [hR.1] using SliceIso.refl (S := extendedSignature) _ _)
    have e₂ := e₁.symm.append_left (p := l) (w := []) (by
      rw [hls] at h
      simpa [hs, split_replicate] using h.runs_eq)
    have e₃ := e.append_right (shift (la ++ u).length (mergeAll b))
    rw [shift_nil, List.nil_append, ← hls, ← List.append_assoc] at e₂
    refine e₂.trans (e₃.trans ?_)
    have es : slicesOf (strip ((colours u).map some ++ ρ ++ (colours v).map some)) =
        shift u.length (slicesOf (strip ρ)) := by
      rw [slicesOf_strip_append, slicesOf_strip_append, strip_map_some, strip_map_some,
        pathEnds_map_some]
      simp [slicesOf]
    rw [es]
    simpa [shift_append, shift_shift] using SliceIso.refl (S := extendedSignature) _ _

end AdditionalLemmas.B2Clasp
