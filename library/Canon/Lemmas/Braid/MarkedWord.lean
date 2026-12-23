/-
Braid words with marked letters.
-/
import Canon.Lemmas.Braid.Geometric
import Canon.ChordDiagram.Endpoints

/-!
# Braid words with marked letters

A marked braid word is a word in the Artin generators and their inverses in which `k` letters,
numbered `0, …, k - 1`, carry a mark instead of a sign.  Giving every marked letter a sign
produces a braid word, so a marked word stands for `2 ^ k` braid words that differ by crossing
changes at the marked letters; it also stands for the singular braid in which the marked letters
are double points.

## Main definitions

* `Braid.MarkedWord n k`: braid words on `n` strands with `k` marks.
* `Braid.MarkedWord.resolve w ε`: the braid word in which the letter with the mark `j` has the
  sign `ε j`; `Braid.MarkedWord.top w`: the one in which every marked letter is a generator.
* `Braid.MarkedWord.IsMarked`: every mark is carried by exactly one letter.
* `Braid.MarkedWord.perm`: the permutation of the strands.
* `Braid.MarkedWord.chordDiagramFrom w k₀`: the chord diagram of the closure of a marked word
  whose strands form one cycle: the chord of the mark `j` joins the two passages of the closed
  strand, started in the slot `k₀`, through the letter with the mark `j`.
* `Braid.MarkedWord.altSum f w`: the alternating sum of a function of braid words over the braid
  words of a marked word.
-/

namespace Braid

variable {n k : ℕ}

/-- A braid word on `n` strands with `k` marks: a list of letters `(i, x)`, where `i` is the
number of an Artin generator and `x` is either a sign (`Sum.inl true` for the generator,
`Sum.inl false` for its inverse) or the number `j` of a mark (`Sum.inr j`). -/
abbrev MarkedWord (n k : ℕ) : Type :=
  List (Fin (n - 1) × (Bool ⊕ Fin k))

namespace MarkedWord

/-- The braid word obtained from a marked word by giving the letter with the mark `j` the sign
`ε j`: the generator if `ε j` is true, its inverse if `ε j` is false. -/
def resolve (w : MarkedWord n k) (ε : Fin k → Bool) : List (Fin (n - 1) × Bool) :=
  w.map fun l => (l.1, Sum.elim id ε l.2)

/-- The braid word of a marked word in which every marked letter is a generator. -/
def top (w : MarkedWord n k) : List (Fin (n - 1) × Bool) :=
  w.resolve fun _ => true

/-- Every mark is carried by exactly one letter of the word. -/
def IsMarked (w : MarkedWord n k) : Prop :=
  ∀ j : Fin k, ∃! l : Fin w.length, (w.get l).2 = Sum.inr j

/-- The permutation of the strands of a marked word; the signs and marks play no role. -/
def perm (w : MarkedWord n k) : Equiv.Perm (Fin n) :=
  strandPerm w.top

/-- The place in the word of the first letter with the mark `j` (the length of the word if
there is none). -/
def markIdx (w : MarkedWord n k) (j : Fin k) : ℕ :=
  (w.map Prod.snd).findIdx (· = Sum.inr j)

/-- The number of turns after which the closed strand that starts in the slot `k₀` starts a turn
in the slot `s`, and `0` if it never does. -/
def turnFrom (π : Equiv.Perm (Fin n)) (k₀ s : Fin n) : ℕ :=
  if h : ∃ τ, τ < n ∧ (π ^ τ) k₀ = s then Nat.find h else 0

/-- The slot in which a strand starts a turn if it is, just before the letter number `l`, at the
left position of that letter (`b` true) or at its right position (`b` false). -/
def slotAt (w : MarkedWord n k) (l : Fin w.length) (b : Bool) : Fin n :=
  (strandPerm (w.top.take l)).symm
    (if b then ⟨(w.get l).1.val, lt_of_lt_of_le (w.get l).1.isLt (Nat.sub_le n 1)⟩
      else ⟨(w.get l).1.val + 1, Nat.add_lt_of_lt_sub (w.get l).1.isLt⟩)

/-- The place of a foot of the chord of the mark `j` on the closed strand that starts in the
slot `k₀`: the closed strand is measured by the number of letters it has run past, whether they
exchange it with another strand or not, so that a turn has the length of the word.  The foot `b`
is the passage through the letter with the mark `j` at its left position (`b` true) or at its
right position (`b` false). -/
def foot (w : MarkedWord n k) (k₀ : Fin n) (j : Fin k) (b : Bool) : ℕ :=
  if h : w.markIdx j < w.length then
    turnFrom w.perm k₀ (w.slotAt ⟨w.markIdx j, h⟩ b) * w.length + w.markIdx j
  else 0

/-- The chord diagram of the closure of a marked word whose strands form one cycle, read along
the closed strand from the slot `k₀` at the top of the word: the chord of the mark `j` joins the
two passages of the closed strand through the letter with the mark `j`. -/
noncomputable def chordDiagramFrom (w : MarkedWord n k) (k₀ : Fin n) : ChordDiagram.OnCircles 1 :=
  ChordDiagram.ofEndpoints fun j b => (0, (w.foot k₀ j b : ℝ))

/-- The alternating sum of a function `f` of braid words over the `2 ^ k` braid words of a marked
word: the word with the signs `ε` is counted with the sign `(-1) ^ m`, where `m` is the number
of marks whose letter is the inverse of a generator. -/
def altSum {A : Type*} [AddCommGroup A] (f : List (Fin (n - 1) × Bool) → A) (w : MarkedWord n k) :
    A :=
  ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • f (w.resolve ε)

/-- The braid words of a marked word have the length of the marked word. -/
@[simp]
theorem length_resolve (w : MarkedWord n k) (ε : Fin k → Bool) :
    (w.resolve ε).length = w.length := by
  simp [resolve]

/-- The generator word of a marked word has the length of the marked word. -/
@[simp]
theorem length_top (w : MarkedWord n k) : w.top.length = w.length :=
  length_resolve w _

/-- The permutation of the strands of a braid word depends only on its generators. -/
theorem strandPerm_eq_of_map_fst_eq {u v : List (Fin (n - 1) × Bool)}
    (h : u.map Prod.fst = v.map Prod.fst) : strandPerm u = strandPerm v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [strandPerm_cons, strandPerm_cons, ih h.2, h.1]

/-- All the braid words of a marked word have the same permutation of the strands. -/
theorem strandPerm_resolve (w : MarkedWord n k) (ε : Fin k → Bool) :
    strandPerm (w.resolve ε) = w.perm :=
  strandPerm_eq_of_map_fst_eq (by simp [resolve, top])

/-- The permutation of the strands of a marked word is that of its generator word. -/
theorem strandPerm_top (w : MarkedWord n k) : strandPerm w.top = w.perm :=
  rfl

/-- The letters of the braid words of a marked word. -/
theorem get_resolve (w : MarkedWord n k) (ε : Fin k → Bool) (l : Fin w.length) :
    (w.resolve ε).get (l.cast (length_resolve w ε).symm) =
      ((w.get l).1, Sum.elim id ε (w.get l).2) := by
  simp only [resolve, List.get_eq_getElem, List.getElem_map]
  rfl

/-- The braid words of a marked word have the same permutations of the strands after their
first letters. -/
theorem strandPerm_take_resolve (w : MarkedWord n k) (ε : Fin k → Bool) (l : ℕ) :
    strandPerm ((w.resolve ε).take l) = strandPerm (w.top.take l) :=
  strandPerm_eq_of_map_fst_eq (by
    simp only [resolve, top, List.map_take, List.map_map]
    rfl)

/-- The place of the letter with a mark lies in the word. -/
theorem IsMarked.markIdx_lt {w : MarkedWord n k} (hw : w.IsMarked) (j : Fin k) :
    w.markIdx j < w.length := by
  obtain ⟨l, hl, -⟩ := hw j
  have h := List.findIdx_lt_length_of_exists (xs := w.map Prod.snd) (p := (· = Sum.inr j))
    ⟨(w.get l).2, List.mem_map.2 ⟨w.get l, List.get_mem _ _, rfl⟩, by simpa using hl⟩
  simpa [markIdx] using h

/-- The letter at the place of a mark carries the mark. -/
theorem IsMarked.get_markIdx {w : MarkedWord n k} (hw : w.IsMarked) (j : Fin k) :
    (w.get ⟨w.markIdx j, hw.markIdx_lt j⟩).2 = Sum.inr j := by
  have hlt : (w.map Prod.snd).findIdx (· = Sum.inr j) < (w.map Prod.snd).length := by
    simpa [markIdx] using hw.markIdx_lt j
  have h := List.findIdx_getElem (xs := w.map Prod.snd) (p := (· = Sum.inr j)) (w := hlt)
  simpa [markIdx] using h

/-- A mark is carried by the letter at its place only. -/
theorem IsMarked.eq_markIdx {w : MarkedWord n k} (hw : w.IsMarked) {l : Fin w.length} {j : Fin k}
    (h : (w.get l).2 = Sum.inr j) : l.val = w.markIdx j := by
  obtain ⟨l₀, -, huniq⟩ := hw j
  have h1 := huniq l h
  have h2 := huniq ⟨w.markIdx j, hw.markIdx_lt j⟩ (hw.get_markIdx j)
  rw [h1, ← h2]

/-- The number of turns from a slot to a slot of its cycle: after that many turns the closed
strand is in the second slot, and the number is less than the length of the cycle. -/
theorem turnFrom_spec {π : Equiv.Perm (Fin n)} {k₀ s : Fin n} (h : π.SameCycle k₀ s) :
    (π ^ turnFrom π k₀ s) k₀ = s ∧ turnFrom π k₀ s < Function.minimalPeriod π k₀ := by
  obtain ⟨i, hi⟩ := h
  have hper : (π ^ Function.minimalPeriod π k₀) k₀ = k₀ := by
    have h := Function.isPeriodicPt_minimalPeriod π k₀
    rwa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow] at h
  have hN : 0 < Function.minimalPeriod π k₀ := by
    apply Function.minimalPeriod_pos_of_mem_periodicPts
    refine Function.mk_mem_periodicPts (orderOf_pos π) ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
    rfl
  have hNn : Function.minimalPeriod π k₀ ≤ n := by
    have := Function.minimalPeriod_le_card (f := π) (x := k₀)
    simpa using this
  set N : ℕ := Function.minimalPeriod π k₀ with hNdef
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hr0 : 0 ≤ i % (N : ℤ) := Int.emod_nonneg _ hN'.ne'
  have hr1 : i % (N : ℤ) < N := Int.emod_lt_of_pos _ hN'
  have hex : ∃ τ, τ < n ∧ (π ^ τ) k₀ = s := by
    refine ⟨(i % (N : ℤ)).toNat, ?_, ?_⟩
    · have : (i % (N : ℤ)).toNat < N := by omega
      omega
    · have hi' : i = (i % (N : ℤ)).toNat + (N : ℤ) * (i / (N : ℤ)) := by
        rw [Int.toNat_of_nonneg hr0]
        exact (Int.emod_add_mul_ediv i N).symm
      rw [← hi]
      conv_rhs => rw [hi']
      rw [zpow_add, Equiv.Perm.mul_apply, zpow_mul, zpow_natCast, zpow_natCast,
        Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hper]
  have hspec := Nat.find_spec hex
  refine ⟨by rw [turnFrom, dif_pos hex]; exact hspec.2, ?_⟩
  rw [turnFrom, dif_pos hex]
  have hmin : Nat.find hex ≤ (i % (N : ℤ)).toNat := by
    apply Nat.find_min'
    refine ⟨?_, ?_⟩
    · have : (i % (N : ℤ)).toNat < N := by omega
      omega
    · have hi' : i = (i % (N : ℤ)).toNat + (N : ℤ) * (i / (N : ℤ)) := by
        rw [Int.toNat_of_nonneg hr0]
        exact (Int.emod_add_mul_ediv i N).symm
      rw [← hi]
      conv_rhs => rw [hi']
      rw [zpow_add, Equiv.Perm.mul_apply, zpow_mul, zpow_natCast, zpow_natCast,
        Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hper]
  omega

/-- A strand that starts a turn in the slot `slotAt w l b` is, just before the letter number
`l`, at the left position of the letter if `b` is true and at its right position otherwise. -/
theorem strandPerm_take_slotAt (w : MarkedWord n k) (l : Fin w.length) (b : Bool) :
    (strandPerm (w.top.take l) (w.slotAt l b)).val = (w.get l).1.val + if b then 0 else 1 := by
  rw [slotAt, Equiv.apply_symm_apply]
  cases b <;> simp

/-- The strands at the two positions of a letter start the turn in different slots. -/
theorem slotAt_true_ne_false (w : MarkedWord n k) (l : Fin w.length) :
    w.slotAt l true ≠ w.slotAt l false := by
  intro h
  have h1 := strandPerm_take_slotAt w l true
  have h2 := strandPerm_take_slotAt w l false
  rw [h] at h1
  simp at h1 h2
  omega

section Marked

variable {w : MarkedWord n k} (hw : w.IsMarked) (κ₀ : Fin n)

include hw

/-- The place of the letter with the mark `j`, as an index of the word. -/
def IsMarked.idx (j : Fin k) : Fin w.length :=
  ⟨w.markIdx j, hw.markIdx_lt j⟩

/-- The letter at the place of the mark `j` carries the mark `j`. -/
theorem IsMarked.get_idx (j : Fin k) : (w.get (hw.idx j)).2 = Sum.inr j :=
  hw.get_markIdx j

/-- The letter that carries the mark `j` is the one at the place of the mark `j`. -/
theorem IsMarked.idx_eq {l : Fin w.length} {j : Fin k} (h : (w.get l).2 = Sum.inr j) :
    l = hw.idx j :=
  Fin.ext (hw.eq_markIdx h)

/-- The place of a foot of the chord of a mark that the word carries. -/
theorem IsMarked.foot_eq (j : Fin k) (b : Bool) :
    w.foot κ₀ j b = turnFrom w.perm κ₀ (w.slotAt (hw.idx j) b) * w.length + w.markIdx j := by
  rw [foot, dif_pos (hw.markIdx_lt j)]
  rfl

/-- The feet of the chords of a marked word with one cycle are pairwise distinct. -/
theorem IsMarked.foot_injective (hcyc : ∀ s, w.perm.SameCycle κ₀ s) {j j' : Fin k}
    {b b' : Bool} (h : w.foot κ₀ j b = w.foot κ₀ j' b') : j = j' ∧ b = b' := by
  rw [hw.foot_eq κ₀ j b, hw.foot_eq κ₀ j' b'] at h
  have h1 := hw.markIdx_lt j
  have h2 := hw.markIdx_lt j'
  have hm : w.markIdx j = w.markIdx j' := by
    have h3 := congrArg (· % w.length) h
    simpa [Nat.mul_add_mod_of_lt h1, Nat.mul_add_mod_of_lt h2] using h3
  have hidx : hw.idx j = hw.idx j' := Fin.ext hm
  have hj : j = j' :=
    Sum.inr.inj ((hw.get_idx j).symm.trans
      ((congrArg (fun l => (w.get l).2) hidx).trans (hw.get_idx j')))
  subst hj
  refine ⟨rfl, ?_⟩
  have hτ : turnFrom w.perm κ₀ (w.slotAt (hw.idx j) b) =
      turnFrom w.perm κ₀ (w.slotAt (hw.idx j) b') :=
    Nat.eq_of_mul_eq_mul_right (lt_of_le_of_lt (Nat.zero_le _) h1) (by omega)
  have hs : w.slotAt (hw.idx j) b = w.slotAt (hw.idx j) b' := by
    rw [← (turnFrom_spec (hcyc (w.slotAt (hw.idx j) b))).1, hτ, (turnFrom_spec (hcyc _)).1]
  by_contra hne
  cases b <;> cases b' <;> simp at hne
  · exact slotAt_true_ne_false w _ hs.symm
  · exact slotAt_true_ne_false w _ hs

end Marked

end MarkedWord

end Braid
