/-
Merged bands of grown B2 webs as forked double strands.
-/
import Canon.Lemmas.Skein.Spider.B2.NormalForm

/-!
# Bands of two chords that merge at one end

Two nested neighbouring chords that nothing crosses, merged at one end, are a double strand that is
forked at the other end.

* `AdditionalLemmas.B2Clasp.thin`: the matching with a double chord in place of the two.
* `AdditionalLemmas.B2Clasp.IsBand.exists_iso_thin`: the fork.
-/

namespace AdditionalLemmas.B2Clasp

open Skein.B2 Skein.PlanarWebSignature

open Strand

/-- The point that the point `x` is when the points `i + 1` and `z` are inserted. -/
def widen (i z x : ℕ) : ℕ :=
  if x ≤ i then x else if x + 1 < z then x + 1 else x + 2

/-- The point that the point `y` becomes when the points `i + 1` and `z` are removed. -/
def narrow (i z y : ℕ) : ℕ :=
  if y ≤ i then y else if y < z then y - 1 else y - 2

/-- The matching without the chord between `i + 1` and `z`. -/
def thin (i z : ℕ) (f : ℕ → ℕ) : ℕ → ℕ := fun x => narrow i z (f (widen i z x))

variable {i z x y n : ℕ} {f : ℕ → ℕ}

/-- Inserting undoes removing away from the two points. -/
theorem widen_narrow (h : i + 2 ≤ z) (h₁ : y ≠ i + 1) (h₂ : y ≠ z) :
    widen i z (narrow i z y) = y := by
  unfold widen narrow; split_ifs <;> omega

/-- Inserting is strictly monotone. -/
theorem widen_strictMono (i z : ℕ) : StrictMono (widen i z) := fun a b h => by
  unfold widen; split_ifs <;> omega

/-- Inserting avoids the two points. -/
theorem widen_ne (h : i + 2 ≤ z) (x : ℕ) : widen i z x ≠ i + 1 ∧ widen i z x ≠ z := by
  unfold widen; split_ifs <;> omega

/-- Inserting commutes with removing a chord. -/
theorem widen_thin (hm : IsMatching n f) (h : i + 2 ≤ z) (hf : f (i + 1) = z) (x : ℕ) :
    widen i z (thin i z f x) = f (widen i z x) := by
  refine widen_narrow h (fun e => ?_) fun e => ?_
  · exact (widen_ne h x).2 ((hm.invol _).symm.trans ((congrArg f e).trans hf))
  · exact (widen_ne h x).1 (hm.injective (e.trans hf.symm))

/-- Crossings without a chord. -/
theorem crosses_thin (hm : IsMatching n f) (h : i + 2 ≤ z) (hf : f (i + 1) = z) :
    Crosses (thin i z f) x y ↔ Crosses f (widen i z x) (widen i z y) := by
  simp only [Crosses, Inside, ← widen_thin hm h hf, (widen_strictMono i z).lt_iff_lt, ne_eq,
    (widen_strictMono i z).injective.eq_iff]

/-- Removing a chord under the two points. -/
theorem del_thin {k : ℕ} (hm : IsMatching n f) (hk : i < k) (hz : k < z)
    (hf : f (k + 1) = k + 2) : del k (thin i (z + 2) f) = thin i z (del (k + 1) f) := by
  funext x
  simp only [del, thin]
  rw [show widen i (z + 2) (lift k x) = lift (k + 1) (widen i z x) by
    unfold widen lift; split_ifs <;> omega]
  have hne := hm.apply_lift_ne hf (widen i z x)
  revert hne
  generalize f (lift (k + 1) (widen i z x)) = y
  intro hne
  unfold sink narrow; split_ifs <;> omega

/-- Uncrossing two chords under the two points. -/
theorem conjFlip_thin {k : ℕ} (hm : IsMatching n f) (hk : i < k) (hz : k + 2 < z)
    (hf : f (i + 1) = z) : conjFlip k (thin i z f) = thin i z (conjFlip (k + 1) f) := by
  funext x
  simp only [conjFlip, thin]
  rw [show widen i z (Skein.B2.flip k x) = Skein.B2.flip (k + 1) (widen i z x) by
    unfold widen Skein.B2.flip; split_ifs <;> omega]
  have hne : f (Skein.B2.flip (k + 1) (widen i z x)) ≠ z := fun e => by
    have h := hm.injective (e.trans hf.symm)
    revert h; unfold widen Skein.B2.flip; split_ifs <;> omega
  revert hne
  generalize f (Skein.B2.flip (k + 1) (widen i z x)) = y
  intro hne
  unfold Skein.B2.flip narrow; split_ifs <;> omega

/-- Two nested chords at neighbouring single letters that nothing crosses. -/
structure IsBand (A m C : List Strand) (f : ℕ → ℕ) : Prop where
  good : Good (A ++ [single, single] ++ m ++ [single, single] ++ C) f
  outer : f A.length = A.length + 3 + m.length
  inner : f (A.length + 1) = A.length + 2 + m.length
  uncrossed : ∀ x, ¬ Crosses f A.length x

namespace IsBand

variable {A m C : List Strand}

/-- The letters of the word with a double chord in place of the band. -/
theorem getElem?_thin (A m C : List Strand) (x : ℕ) :
    (A ++ [double] ++ m ++ [double] ++ C)[x]? =
      if x = A.length ∨ x = A.length + 1 + m.length then some double else
        (A ++ [single, single] ++ m ++ [single, single] ++ C)[
          widen A.length (A.length + 2 + m.length) x]? := by
  have mid : ∀ (X m Y : List Strand) (d : ℕ), d < m.length → (X ++ m ++ Y)[X.length + d]? = m[d]? :=
    fun X m Y d hd => by
      rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hd]
  have last : ∀ (X C : List Strand) (d : ℕ), (X ++ C)[X.length + d]? = C[d]? := fun X C d => by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  split_ifs with h
  · rcases h with rfl | rfl
    · simp
    · have e := mid (A ++ [double] ++ m) [double] C 0 Nat.one_pos
      simp only [List.length_append, List.length_singleton, Nat.add_zero] at e
      exact e
  rw [not_or] at h
  rcases Nat.lt_or_gt_of_ne h.1 with h₁ | h₁
  · rw [widen, if_pos h₁.le]
    simp [List.getElem?_append, h₁]
  rcases Nat.lt_or_gt_of_ne h.2 with h₂ | h₂
  · rw [widen, if_neg (by omega), if_pos (by omega)]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h₁
    have e₁ := mid (A ++ [double]) m ([double] ++ C) d (by omega)
    have e₂ := mid (A ++ [single, single]) m ([single, single] ++ C) d (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc] at e₁ e₂ ⊢
    rw [show A.length + d + 1 = A.length + (0 + 1) + d by omega, e₁,
      show A.length + (0 + 1) + d + 1 = A.length + (0 + 1 + 1) + d by omega, e₂]
  · rw [widen, if_neg (by omega), if_neg (by omega)]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h₂
    have e₁ := last (A ++ [double] ++ m ++ [double]) C d
    have e₂ := last (A ++ [single, single] ++ m ++ [single, single]) C d
    simp only [List.length_append, List.length_cons, List.length_nil] at e₁ e₂
    rw [show A.length + 1 + m.length + d + 1 = A.length + (0 + 1) + m.length + (0 + 1) + d by omega,
      e₁, show A.length + (0 + 1) + m.length + (0 + 1) + d + 2 =
        A.length + (0 + 1 + 1) + m.length + (0 + 1 + 1) + d by omega, e₂]

/-- The matching with a double chord in place of a band. -/
theorem good_thin (h : IsBand A m C f) : Good (A ++ [double] ++ m ++ [double] ++ C)
    (thin A.length (A.length + 2 + m.length) f) := by
  have hm := h.good.matching
  have hw := widen_thin hm (i := A.length) (z := A.length + 2 + m.length) (by omega) h.inner
  have hc := fun x y => crosses_thin (x := x) (y := y) hm (i := A.length)
    (z := A.length + 2 + m.length) (by omega) h.inner
  have hinj := (widen_strictMono A.length (A.length + 2 + m.length)).injective
  have hl : ∀ x, widen A.length (A.length + 2 + m.length) x <
      (A ++ [single, single] ++ m ++ [single, single] ++ C).length ↔
        x < (A ++ [double] ++ m ++ [double] ++ C).length := fun x => by
    simp only [List.length_append, List.length_cons, List.length_nil]
    unfold widen; split_ifs <;> omega
  have hM : IsMatching (A ++ [double] ++ m ++ [double] ++ C).length
      (thin A.length (A.length + 2 + m.length) f) := by
    refine ⟨fun x hx => ?_, fun x hx e => ?_, fun x => hinj ?_, fun x hx => hinj ?_⟩
    · rw [← hl, hw]
      exact hm.lt _ ((hl x).2 hx)
    · exact hm.ne _ ((hl x).2 hx) (by rw [← hw, e])
    · rw [hw, hw, hm.invol]
    · rw [hw, hm.outside _ (not_lt.1 fun h => absurd ((hl x).1 h) (by omega))]
  have e₀ : thin A.length (A.length + 2 + m.length) f A.length = A.length + 1 + m.length := by
    rw [thin, widen, if_pos le_rfl, h.outer, narrow, if_neg (by omega), if_neg (by omega)]
    omega
  have e₁ : thin A.length (A.length + 2 + m.length) f (A.length + 1 + m.length) = A.length := by
    rw [← e₀, hM.invol]
  have hz : widen A.length (A.length + 2 + m.length) (A.length + 1 + m.length) = f A.length := by
    rw [widen, if_neg (by omega), if_neg (by omega), h.outer]
    omega
  refine ⟨hM, fun x => ?_, fun x y hx hxy => ?_, fun a b c _ _ _ h₁ h₂ h₃ => ?_⟩
  · by_cases hx : x = A.length
    · subst hx
      rw [e₀, getElem?_thin, getElem?_thin]
      simp
    by_cases hx' : x = A.length + 1 + m.length
    · subst hx'
      rw [e₁, getElem?_thin, getElem?_thin]
      simp
    rw [getElem?_thin, getElem?_thin, if_neg, if_neg (by omega), hw, h.good.colour]
    rintro (e | e)
    · exact hx' (hM.injective (e.trans e₁.symm))
    · exact hx (hM.injective (e.trans e₀.symm))
  · rw [hc] at hxy
    rw [getElem?_thin] at hx
    split_ifs at hx with hx'
    · rcases hx' with rfl | rfl
      · rw [widen, if_pos le_rfl] at hxy
        exact h.uncrossed _ hxy
      · rw [hz, hm.crosses_apply_left] at hxy
        exact h.uncrossed _ hxy
    · exact h.good.double _ _ hx hxy
  · rw [hc] at h₁ h₂ h₃
    exact h.good.threeFree _ _ _ (hm.lt_of_crosses h₁).1 (hm.lt_of_crosses h₁).2
      (hm.lt_of_crosses h₂).2 h₁ h₂ h₃

/-- A reduction under a band is one under the double chord. -/
theorem exists_peel_thin {m₁ m₂ w₁ : List Strand} {d : Strand} {f₁ : ℕ → ℕ} {q : Slices}
    (h : IsBand A (m₁ ++ [d, d] ++ m₂) C f)
    (hp : Peel (A ++ [single, single] ++ (m₁ ++ [d, d] ++ m₂) ++ [single, single] ++ C) f
      (A.length + 2 + m₁.length) w₁ f₁ q) :
    ∃ a q₀, w₁ = A ++ [single, single] ++ (m₁ ++ a ++ m₂) ++ [single, single] ++ C ∧
      run (S := extendedSignature) a q₀ = some [d, d] ∧ q = shift (A.length + 2 + m₁.length) q₀ ∧
      IsBand A (m₁ ++ a ++ m₂) C f₁ ∧
      Peel (A ++ [double] ++ (m₁ ++ [d, d] ++ m₂) ++ [double] ++ C)
        (thin A.length (A.length + 2 + (m₁ ++ [d, d] ++ m₂).length) f)
        (A.length + 1 + m₁.length) (A ++ [double] ++ (m₁ ++ a ++ m₂) ++ [double] ++ C)
        (thin A.length (A.length + 2 + (m₁ ++ a ++ m₂).length) f₁)
        (shift (A.length + 1 + m₁.length) q₀) := by
  have hg := h.good
  have hm := hg.matching
  obtain ⟨a, q₀, rfl, hr, rfl, hkind⟩ := hp.exists_local hg (u := A ++ [single, single] ++ m₁)
    (v := m₂ ++ [single, single] ++ C) (c := d) (by simp) (by simp; omega)
  have hgood : Good (A ++ [single, single] ++ (m₁ ++ a ++ m₂) ++ [single, single] ++ C) f₁ := by
    simpa using hp.good hg
  have h₁ := h.outer
  have h₂ := h.inner
  simp only [List.length_append, List.length_cons, List.length_nil] at h₁ h₂
  refine ⟨a, q₀, by simp, hr, rfl, ⟨hgood, ?_, ?_, fun x hx => ?_⟩, ?_⟩
  · rcases hkind with ⟨rfl, rfl, hk, rfl⟩ | ⟨rfl, rfl, rfl, hc, rfl⟩
    · simp only [del, lift, if_pos (show A.length < A.length + 2 + m₁.length by omega), h₁, sink,
        List.length_append, List.length_nil]
      split_ifs <;> omega
    · simp (disch := omega) only [conjFlip, flip_of_ne, h₁, List.length_append, List.length_cons,
        List.length_nil]
  · rcases hkind with ⟨rfl, rfl, hk, rfl⟩ | ⟨rfl, rfl, rfl, hc, rfl⟩
    · simp only [del, lift, if_pos (show A.length + 1 < A.length + 2 + m₁.length by omega), h₂,
        sink, List.length_append, List.length_nil]
      split_ifs <;> omega
    · simp (disch := omega) only [conjFlip, flip_of_ne, h₂, List.length_append, List.length_cons,
        List.length_nil]
  · rcases hkind with ⟨rfl, rfl, hk, rfl⟩ | ⟨rfl, rfl, rfl, hc, rfl⟩
    · rw [hm.crosses_del hk, lift, if_pos (by omega)] at hx
      exact h.uncrossed _ hx
    · have hx' := hm.crosses_of_conjFlip hc hx
      rw [flip_of_ne (by omega) (by omega)] at hx'
      exact h.uncrossed _ hx'
  · rcases hkind with ⟨rfl, rfl, hk, rfl⟩ | ⟨rfl, rfl, rfl, hc, rfl⟩
    · have hp' := Peel.cup (w := (A ++ [double] ++ m₁) ++ [d, d] ++ (m₂ ++ [double] ++ C))
        (f := thin A.length (A.length + 2 + (m₁ ++ m₂).length + 2) f)
        (k := (A ++ [double] ++ m₁).length) (c := d) ?_ (by simp)
      · rw [delWord_append, del_thin hm (by simp) (by simp; omega) (by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk)] at hp'
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, shift] using hp'
      · have e : (A ++ [double] ++ m₁).length + 1 = A.length + 2 + m₁.length := by simp; omega
        rw [thin, widen, if_neg (by simp), if_pos (by simp; omega), e, hk, narrow,
          if_neg (by omega), if_pos (by simp)]
        rfl
    · have e₁ : widen A.length (A.length + 2 + (m₁ ++ [single, single] ++ m₂).length)
          (A.length + 1 + m₁.length) = A.length + 2 + m₁.length := by
        rw [widen, if_neg (by omega), if_pos (by simp; omega)]
        omega
      have e₂ : widen A.length (A.length + 2 + (m₁ ++ [single, single] ++ m₂).length)
          (A.length + 1 + m₁.length + 1) = A.length + 2 + m₁.length + 1 := by
        rw [widen, if_neg (by omega), if_pos (by simp; omega)]
        omega
      have hp' := Peel.cross (w := A ++ [double] ++ (m₁ ++ [single, single] ++ m₂) ++ [double] ++ C)
        ((crosses_thin hm (by omega) h.inner).2 (by rw [e₁, e₂]; exact hc))
      rw [conjFlip_thin hm (by omega) (by simp; omega) h.inner,
        show A.length + 1 + m₁.length + 1 = A.length + 2 + m₁.length by omega] at hp'
      simpa [shift_joinOp] using hp'

/-- A band merged at one end is a double strand forked at the other. -/
theorem exists_iso_thin {l : Slices} (h : IsBand A m C f)
    (hb : Built (A ++ [single, single] ++ m ++ [single, single] ++ C) f l) :
    ∃ l₀, Built (A ++ [double] ++ m ++ [double] ++ C)
        (thin A.length (A.length + 2 + m.length) f) l₀ ∧
      SliceIso (S := extendedSignature) [] (l ++ mergeOp (A.length + 2 + m.length))
        (l₀ ++ forkOp A.length) ∧
      SliceIso (S := extendedSignature) [] (l ++ mergeOp A.length)
        (l₀ ++ forkOp (A.length + 1 + m.length)) := by
  induction hn : l.length using Nat.strong_induction_on generalizing m f l with | _ n ih => ?_
  subst hn
  have hg := h.good
  have hm := hg.matching
  by_cases hm0 : m = []
  · subst hm0
    have hk : (A ++ [single, single] ++ [] ++ [single, single] ++ C)[A.length + 1]? =
        some single := by simp
    obtain ⟨l₁, hl₁, hi₁, -⟩ := hb.exists_iso_of_peel (Peel.cup (by simpa using h.inner) hk)
    have hd : del (A.length + 1) f A.length = A.length + 1 := by
      simp [del, lift, h.outer, sink]
    rw [show delWord (A.length + 1) (A ++ [single, single] ++ [] ++ [single, single] ++ C) =
      A ++ [single, single] ++ C by
        simpa using delWord_append (A ++ [single]) ([single] ++ C) single single] at hl₁
    obtain ⟨l₂, hl₂, hi₂, -⟩ := hl₁.exists_iso_of_peel (Peel.cup hd (c := single) (by simp))
    rw [delWord_append] at hl₂
    have hiso : SliceIso (S := extendedSignature) [] l
        (l₂ ++ [(A.length, .cup single), (A.length + 1, .cup single)]) := by
      simpa using hi₁.trans (hi₂.append_right _)
    have hk' : (A ++ [double] ++ [] ++ [double] ++ C)[A.length]? = some double := by simp
    have hp := Peel.cup (f := thin A.length (A.length + 2 + ([] : List Strand).length) f)
      (by simp [thin, widen, h.outer, narrow]) hk'
    rw [show delWord A.length (A ++ [double] ++ [] ++ [double] ++ C) = A ++ C by
      simpa using delWord_append A C double double,
      show del A.length (thin A.length (A.length + 2 + ([] : List Strand).length) f) =
        del A.length (del (A.length + 1) f) by
          funext x
          simp only [del, thin, List.length_nil, Nat.add_zero]
          rw [show widen A.length (A.length + 2) (lift A.length x) =
            lift (A.length + 1) (lift A.length x) by unfold widen lift; split_ifs <;> omega]
          have hne := hm.apply_lift_ne (k := A.length + 1) (by simpa using h.inner)
            (lift A.length x)
          revert hne
          generalize f (lift (A.length + 1) (lift A.length x)) = y
          intro hne
          unfold sink narrow; split_ifs <;> omega] at hp
    have e₁ := (cup_fork_left.shift A C).append_left (p := l₂) (by simpa using hl₂.runs_eq)
    have e₂ := (cup_fork_right.shift A C).append_left (p := l₂) (by simpa using hl₂.runs_eq)
    refine ⟨_, .step h.good_thin hp hl₂, (hiso.append_right _).trans ?_,
      (hiso.append_right _).trans ?_⟩
    · simpa [shift, joinOp, forkOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e₁.symm
    · simpa [shift, joinOp, forkOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e₂.symm
  -- A reduction between the ends is undone after the merge.
  have hpos : 0 < m.length := List.length_pos_iff.2 hm0
  obtain ⟨k, h₁, h₂, hstep⟩ : ∃ k, A.length + 1 < k ∧ k + 1 < f (A.length + 1) ∧
      (f k = k + 1 ∨ Crosses f k (k + 1)) := by
    rcases hg.exists_step_inside (i := A.length + 1) (by have := h.inner; omega) with h' | hall
    · exact h'
    · have hx := hall (A.length + 2) (by omega) (by have := h.inner; omega)
      refine absurd ?_ (h.uncrossed (A.length + 2))
      have h₁ := h.outer
      have h₂ := h.inner
      have h₃ := hm.invol (A.length + 2)
      have : f (A.length + 2) ≠ A.length := fun e => by rw [e] at h₃; omega
      have : f (A.length + 2) ≠ A.length + 1 := fun e => by rw [e] at h₃; omega
      have : f (A.length + 2) ≠ f A.length := fun e => by have := hm.injective e; omega
      have : f (A.length + 2) ≠ f (A.length + 1) := fun e => by have := hm.injective e; omega
      simp only [Crosses, Inside] at hx ⊢
      omega
  rw [h.inner] at h₂
  obtain ⟨w₁, f₁, q, hp⟩ := hg.exists_peel hstep
  obtain ⟨l₁, hl₁, hiso, hlen⟩ := hb.exists_iso_of_peel hp
  obtain ⟨u, v, a, d, q₀, hu, hw, -, -, -, -⟩ := hp.exists_pair hg
  obtain ⟨m₁, m₂, rfl, hm₁⟩ : ∃ m₁ m₂, m = m₁ ++ [d, d] ++ m₂ ∧
      A.length + 2 + m₁.length = k := by
    refine ⟨m.take (k - (A.length + 2)), m.drop (k - (A.length + 2) + 2), ?_, by simp; omega⟩
    have get : ∀ e, e < 2 → m[k - (A.length + 2) + e]? = some d := fun e he => by
      have h0 : (A ++ [single, single] ++ m ++ [single, single] ++ C)[k + e]? = some d := by
        rw [hw, List.getElem?_append_left (by simp; omega),
          List.getElem?_append_right (by omega)]
        subst hu
        match e, he with
        | 0, _ => simp
        | 1, _ => simp
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp; omega)] at h0
      rwa [show k + e - (A ++ [single, single]).length = k - (A.length + 2) + e by
        simp; omega] at h0
    exact eq_take_append_pair (by simpa using get 0 (by omega)) (get 1 (by omega))
  clear hu hw u v a q₀
  subst hm₁
  obtain ⟨a, q₀, rfl, hr, rfl, hb₁, hp'⟩ := h.exists_peel_thin hp
  have hpos : 0 < q₀.length := by simpa [shift] using hp.length_pos
  obtain ⟨l₀, hl₀, i₁, i₂⟩ := ih l₁.length (by simp [shift] at hlen; omega) hb₁ hl₁ rfl
  have hfork : run (S := extendedSignature) [double] (forkOp 0) = some [single, single] := by
    decide
  refine ⟨_, .step h.good_thin hp' hl₀, (hiso.append_right _).trans ?_,
    (hiso.append_right _).trans ?_⟩
  · have e₁ := (SliceIso.exchange_apart (A ++ [single, single] ++ m₁) m₂ C hr
      runs_mergeOp).append_left (p := l₁) (by simpa using hl₁.runs_eq)
    have e₂ := (SliceIso.exchange_apart A m₁ (m₂ ++ [double] ++ C) hfork hr).append_left
      (p := l₀) (by simpa using hl₀.runs_eq)
    refine SliceIso.trans ?_ ((i₁.append_right (shift (A.length + 2 + m₁.length) q₀)).trans ?_)
    · simpa [shift_joinOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e₁
    · simpa [shift_forkOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e₂
  · have e₁ := (SliceIso.exchange_apart A m₁ (m₂ ++ [single, single] ++ C) runs_mergeOp
      hr).symm.append_left (p := l₁) (by simpa using hl₁.runs_eq)
    have e₂ := (SliceIso.exchange_apart (A ++ [double] ++ m₁) m₂ C hr hfork).symm.append_left
      (p := l₀) (by simpa using hl₀.runs_eq)
    refine SliceIso.trans ?_ ((i₂.append_right (shift (A.length + 1 + m₁.length) q₀)).trans ?_)
    · simpa [shift_joinOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e₁
    · simpa [shift_forkOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e₂

end IsBand

end AdditionalLemmas.B2Clasp
