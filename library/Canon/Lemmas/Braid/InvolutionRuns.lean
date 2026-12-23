/-
Conjugacy classes of free products of groups of order two fixed by substitutions.
-/
import Canon.Lemmas.Braid.InvolutionProduct
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group

/-!
# Runs of cyclically reduced words under a substitution

A cyclically reduced word of the free product of groups of order two is cut by the letters
outside a pair `{a, b}` into runs alternating between `a` and `b`.  The substitution of the pair
fixes the runs of even length and moves a run of odd length to another one, and the length of
this as a function of the exponent is convex.  So if the class of a word is fixed, the sum of the
lengths of its images under the squares of the substitution and of its inverse is twice the
length of the word, and no run has length one or three.

## Main results

* `InvolutionProduct.length_eq_of_isConj`: conjugate cyclically reduced words have equal length.
* `InvolutionProduct.exists_isCyclicallyReduced`: an even element has a cyclically reduced
  conjugate.
* `InvolutionProduct.no_short_odd_run`: a fixed class has no run of length one or three.
-/

namespace InvolutionProduct

variable {α : Type*}

/-- A product is not longer than its factors. -/
theorem length_word_mul_le [DecidableEq α] (g h : InvolutionProduct α) :
    (word (g * h)).length ≤ (word g).length + (word h).length := by
  obtain ⟨k, hk, hk', hw, -⟩ := word_mul_prefix (isChain_word g) h
  rw [prod_word] at hw
  rw [hw]
  simp
  omega

/-- The length of a power. -/
theorem length_word_pow_le [DecidableEq α] (g : InvolutionProduct α) (m : ℕ) :
    (word (g ^ m)).length ≤ m * (word g).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (length_word_mul_le _ _).trans (by omega)

/-- A list with no two equal neighbours, also across the ends. -/
def IsCyclicallyReduced (l : List α) : Prop := (l ++ l).IsChain (· ≠ ·)

/-- A cyclically reduced word is reduced. -/
theorem IsCyclicallyReduced.isChain {l : List α} (h : IsCyclicallyReduced l) :
    l.IsChain (· ≠ ·) :=
  List.IsChain.left_of_append h

/-- The repetitions of a cyclically reduced word are reduced. -/
theorem IsCyclicallyReduced.flatten_replicate {l : List α} (h : IsCyclicallyReduced l) (m : ℕ) :
    (List.replicate m l).flatten.IsChain (· ≠ ·) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.isChain_append]
    refine ⟨h.isChain, ih, fun x hx y hy => (List.isChain_append.1 h).2.2 x hx y ?_⟩
    rcases m with - | m
    · simp at hy
    · rw [List.replicate_succ, List.flatten_cons] at hy
      rcases l with - | ⟨c, l⟩
      · simp at hx
      · simpa using hy

/-- The word of a power. -/
theorem IsCyclicallyReduced.word_pow [DecidableEq α] {l : List α} (h : IsCyclicallyReduced l) (m : ℕ) :
    word ((l.map gen).prod ^ m) = (List.replicate m l).flatten := by
  rw [← word_prod (h.flatten_replicate m)]
  simp [List.map_flatten, List.prod_flatten]

/-- The product of a rotated word is conjugate to the product. -/
theorem isConj_prod_swap (s t : List α) :
    IsConj ((s ++ t).map gen).prod ((t ++ s).map gen).prod :=
  isConj_iff.2 ⟨(s.map gen).prod⁻¹, by simp⟩

/-- The product of a rotated word is conjugate to the product. -/
theorem isConj_prod_rotate (l : List α) (k : ℕ) :
    IsConj (l.map gen).prod ((l.rotate k).map gen).prod := by
  rw [List.rotate_eq_drop_append_take_mod]
  have := isConj_prod_swap (l.take (k % l.length)) (l.drop (k % l.length))
  rwa [List.take_append_drop] at this

/-- **Conjugate cyclically reduced words have equal length.** -/
theorem length_eq_of_isConj [DecidableEq α] {l l' : List α} (h : IsCyclicallyReduced l)
    (h' : IsCyclicallyReduced l') (hc : IsConj (l.map gen).prod (l'.map gen).prod) :
    l.length = l'.length := by
  suffices key : ∀ {l l' : List α}, IsCyclicallyReduced l → IsCyclicallyReduced l' →
      IsConj (l.map gen).prod (l'.map gen).prod → l'.length ≤ l.length from
    le_antisymm (key h' h hc.symm) (key h h' hc)
  intro l l' h h' hc
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  set m := (word c).length + (word c⁻¹).length + 1 with hm
  have h1 : (word ((l'.map gen).prod ^ m)).length ≤
      (word c).length + m * (word (l.map gen).prod).length + (word c⁻¹).length := by
    rw [← hc, conj_pow]
    exact (length_word_mul_le _ _).trans (Nat.add_le_add_right ((length_word_mul_le _ _).trans
      (Nat.add_le_add_left (length_word_pow_le _ _) _)) _)
  rw [h'.word_pow, word_prod h.isChain] at h1
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul] at h1
  by_contra hlt
  have : m * (l.length + 1) ≤ m * l'.length := Nat.mul_le_mul_left m (by omega)
  rw [Nat.mul_succ] at this
  omega

/-- An element of even length has a cyclically reduced conjugate in the same letters. -/
theorem exists_isCyclicallyReduced [DecidableEq α] (g : InvolutionProduct α) (hg : Even (word g).length) :
    ∃ l : List α, IsCyclicallyReduced l ∧ IsConj g (l.map gen).prod ∧ ∀ c ∈ l, c ∈ word g := by
  suffices key : ∀ n, ∀ w : List α, w.length = n → Even n → w.IsChain (· ≠ ·) →
      ∃ l : List α, IsCyclicallyReduced l ∧ IsConj (w.map gen).prod (l.map gen).prod ∧
        ∀ c ∈ l, c ∈ w by
    simpa using key _ (word g) rfl hg (isChain_word g)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro w hn he hw
  by_cases hr : IsCyclicallyReduced w
  · exact ⟨w, hr, IsConj.refl _, fun c hc => hc⟩
  obtain ⟨x, hx, y, hy, rfl⟩ : ∃ x ∈ w.getLast?, ∃ y ∈ w.head?, x = y := by
    by_contra hne
    push Not at hne
    exact hr (List.isChain_append.2 ⟨hw, hw, hne⟩)
  rcases w with - | ⟨a, u⟩
  · simp at hx
  rcases List.eq_nil_or_concat u with rfl | ⟨v, z, rfl⟩
  · simp at hn
    subst hn
    exact absurd he (by decide)
  simp only [List.concat_eq_append] at hx hy hn hw ⊢
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  rw [List.getLast?_cons] at hx
  simp at hx
  subst hx hy
  have hv : v.IsChain (· ≠ ·) := hw.tail.left_of_append
  simp at hn
  obtain ⟨l, hl, hlc, hlm⟩ := ih v.length (by omega) v rfl
    (by subst hn; simpa [parity_simps] using he) hv
  refine ⟨l, hl, ?_, fun c hc => List.mem_cons_of_mem _ (List.mem_append_left _ (hlm c hc))⟩
  refine IsConj.trans (isConj_iff.2 ⟨gen a, ?_⟩) hlc
  simp [mul_assoc]

/-! ### The runs -/

variable {a b : α}

/-- The alternating word of length `n` beginning with `a`. -/
def alternating : ℕ → α → α → List α
  | 0, _, _ => []
  | n + 1, a, b => a :: alternating n b a

/-- The length of the alternating word. -/
@[simp]
theorem length_alternating (n : ℕ) (a b : α) : (alternating n a b).length = n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp [alternating, ih]

/-- The letters of the alternating word. -/
theorem mem_alternating {n : ℕ} {a b c : α} (h : c ∈ alternating n a b) : c = a ∨ c = b := by
  induction n generalizing a b with
  | zero => simp [alternating] at h
  | succ n ih =>
    rcases List.mem_cons.1 h with h | h
    · exact .inl h
    · exact (ih h).symm

/-- The alternating word is reduced. -/
theorem isChain_alternating (h : a ≠ b) (n : ℕ) : (alternating n a b).IsChain (· ≠ ·) := by
  induction n generalizing a b with
  | zero => simp [alternating]
  | succ n ih =>
    cases n with
    | zero => simp [alternating]
    | succ n => exact List.isChain_cons_cons.2 ⟨h, ih h.symm⟩

/-- The run of exponent `m`: of length `|m|`, beginning with `a` for `m > 0` and with `b` for
`m < 0`. -/
def run (a b : α) (m : ℤ) : List α :=
  if 0 ≤ m then alternating m.natAbs a b else alternating m.natAbs b a

/-- The length of a run. -/
@[simp]
theorem length_run (a b : α) (m : ℤ) : (run a b m).length = m.natAbs := by
  unfold run
  split <;> simp

/-- The letters of a run. -/
theorem mem_run {m : ℤ} {c : α} (h : c ∈ run a b m) : c = a ∨ c = b := by
  unfold run at h
  split at h
  exacts [mem_alternating h, (mem_alternating h).symm]

/-- A run is reduced. -/
theorem isChain_run (hab : a ≠ b) (m : ℤ) : (run a b m).IsChain (· ≠ ·) := by
  unfold run
  split
  exacts [isChain_alternating hab _, isChain_alternating hab.symm _]

/-- Shifting the exponent by two multiplies the run by `x_a x_b`. -/
theorem prod_run_add_two (a b : α) (m : ℤ) :
    ((run a b (m + 2)).map gen).prod = gen a * gen b * ((run a b m).map gen).prod := by
  unfold run
  rcases lt_trichotomy m (-1) with h | rfl | h
  · rw [if_neg (show ¬ 0 ≤ m by omega), show m.natAbs = (m + 2).natAbs + 2 by omega]
    by_cases h2 : 0 ≤ m + 2
    · simp [show m + 2 = 0 by omega, alternating, mul_assoc]
    · simp [if_neg h2, alternating, mul_assoc]
  · simp [alternating, mul_assoc]
  · rw [if_pos (show 0 ≤ m + 2 by omega), if_pos (show 0 ≤ m by omega),
      show (m + 2).natAbs = m.natAbs + 2 by omega]
    simp [alternating, mul_assoc]

/-- The exponent after a substitution iterated `s` times. -/
def shiftExp (s m : ℤ) : ℤ := if m % 2 = 0 then m else m + 2 * s

/-- The shifted exponent vanishes only with the exponent. -/
theorem shiftExp_eq_zero_iff (s m : ℤ) : shiftExp s m = 0 ↔ m = 0 := by
  unfold shiftExp
  split <;> omega

/-- The value of a run. -/
theorem prod_run_eq (a b : α) (k j : ℤ) :
    ((run a b (2 * k + j)).map gen).prod = (gen a * gen b) ^ k * ((run a b j).map gen).prod := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show 2 * ((k : ℤ) + 1) + j = 2 * k + j + 2 by ring, prod_run_add_two, ih,
      show (k : ℤ) + 1 = 1 + k by ring, zpow_add, zpow_one]
    simp only [mul_assoc]
  | pred k ih =>
    rw [show 2 * -(k : ℤ) + j = 2 * (-(k : ℤ) - 1) + j + 2 by ring, prod_run_add_two] at ih
    rw [zpow_sub_one, (Commute.zpow_self _ _).symm.inv_left.eq.symm, mul_assoc, ← ih,
      ← mul_assoc, inv_mul_cancel, one_mul]

/-- The substitution shifts the exponents of the odd runs by two. -/
theorem twist_prod_run [DecidableEq α] (hab : a ≠ b) (m : ℤ) :
    twist a b ((run a b m).map gen).prod = ((run a b (shiftExp 1 m)).map gen).prod := by
  have hr : ∀ k : ℤ, twist a b ((gen a * gen b) ^ k) = (gen a * gen b) ^ k := fun k => by
    rw [map_zpow]
    simp [twist_right hab, mul_assoc]
  obtain ⟨k, rfl | rfl⟩ : ∃ k, m = 2 * k + 0 ∨ m = 2 * k + 1 := ⟨m / 2, by omega⟩
  · rw [shiftExp, if_pos (by omega), prod_run_eq]
    simp [hr, run, alternating]
  · rw [shiftExp, if_neg (by omega), show 2 * k + 1 + 2 * 1 = 2 * (k + 1) + 1 by ring,
      prod_run_eq, prod_run_eq, map_mul, hr, zpow_add_one]
    simp [run, alternating, mul_assoc]

/-- The word given by runs and separators. -/
def runWord (a b : α) (L : List (ℤ × α)) : List α := L.flatMap fun t => run a b t.1 ++ [t.2]

/-- Apply `shiftExp` to all runs. -/
def shiftRuns (s : ℤ) (L : List (ℤ × α)) : List (ℤ × α) := L.map fun t => (shiftExp s t.1, t.2)

/-- The substitution acts on a word given by runs and separators run by run. -/
theorem twist_prod_runWord [DecidableEq α] (hab : a ≠ b) {L : List (ℤ × α)}
    (hL : ∀ t ∈ L, t.2 ≠ a ∧ t.2 ≠ b) :
    twist a b ((runWord a b L).map gen).prod =
      ((runWord a b (shiftRuns 1 L)).map gen).prod := by
  induction L with
  | nil => simp [runWord, shiftRuns]
  | cons t L ih =>
    have h1 := hL t List.mem_cons_self
    have h2 := ih fun u hu => hL u (List.mem_cons_of_mem _ hu)
    simp only [runWord, shiftRuns, List.map_cons, List.flatMap_cons, List.map_append,
      List.prod_append, map_mul] at h2 ⊢
    simp only [List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [h2, twist_prod_run hab, twist_of_ne h1.1 h1.2]

/-- Iterating the shift. -/
theorem shiftRuns_shiftRuns (s t : ℤ) (L : List (ℤ × α)) :
    shiftRuns s (shiftRuns t L) = shiftRuns (s + t) L := by
  simp only [shiftRuns, List.map_map]
  refine List.map_congr_left fun u _ => Prod.ext ?_ rfl
  simp only [Function.comp_apply, shiftExp]
  split_ifs <;> omega

/-- The shift of zero steps. -/
theorem shiftRuns_zero (L : List (ℤ × α)) : shiftRuns 0 L = L := by
  simp [shiftRuns, shiftExp]

/-- The shift keeps the separators. -/
theorem snd_of_mem_shiftRuns {s : ℤ} {L : List (ℤ × α)} (hL : ∀ t ∈ L, t.2 ≠ a ∧ t.2 ≠ b) :
    ∀ t ∈ shiftRuns s L, t.2 ≠ a ∧ t.2 ≠ b := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact hL u hu

/-- The shift keeps a word reduced. -/
theorem isChain_runWord_shift (hab : a ≠ b) (s : ℤ) {L : List (ℤ × α)}
    (hL : ∀ t ∈ L, t.2 ≠ a ∧ t.2 ≠ b) (h : (runWord a b L).IsChain (· ≠ ·)) :
    (runWord a b (shiftRuns s L)).IsChain (· ≠ ·) := by
  induction L with
  | nil => simp [runWord, shiftRuns]
  | cons t L ih =>
    have h1 := hL t List.mem_cons_self
    have hL' := fun u hu => hL u (List.mem_cons_of_mem _ hu)
    have e : ∀ (u : ℤ × α) (M : List (ℤ × α)),
        runWord a b (u :: M) = run a b u.1 ++ u.2 :: runWord a b M := fun u M => by
      simp [runWord]
    rw [e] at h
    rw [shiftRuns, List.map_cons, e, List.isChain_append]
    obtain ⟨-, hc⟩ := List.isChain_cons.1 h.right_of_append
    refine ⟨isChain_run hab _, List.isChain_cons.2 ⟨?_, ih hL' hc⟩, ?_⟩
    · intro y hy
      have hc' := (List.isChain_cons.1 h.right_of_append).1
      rcases L with - | ⟨⟨m', c'⟩, L⟩
      · simp [runWord] at hy
      rw [List.map_cons, e] at hy
      rw [e] at hc'
      rcases hm : run a b (shiftExp s m') with - | ⟨d, r⟩
      · have h0 : m' = 0 := by
          have := congrArg List.length hm
          simp at this
          exact (shiftExp_eq_zero_iff s m').1 this
        subst h0
        simp [hm] at hy
        exact hc' y (by simp [hy, run, alternating])
      · simp [hm] at hy
        subst hy
        rcases mem_run (a := a) (b := b) (m := shiftExp s m') (hm ▸ List.mem_cons_self) with
          h | h <;> subst h
        exacts [h1.1, h1.2]
    · intro x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      rcases mem_run (List.mem_of_mem_getLast? hx) with h | h <;> subst h
      exacts [Ne.symm h1.1, Ne.symm h1.2]

/-- A word without repeated neighbours that does not end in the pair is given by runs and
separators. -/
theorem exists_runWord {l : List α} (hl : l.IsChain (· ≠ ·))
    (hlast : ∀ x ∈ l.getLast?, x ≠ a ∧ x ≠ b) :
    ∃ L : List (ℤ × α), (∀ t ∈ L, t.2 ≠ a ∧ t.2 ≠ b) ∧ runWord a b L = l := by
  induction l with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons x l ih =>
    have hlast' : ∀ y ∈ l.getLast?, y ≠ a ∧ y ≠ b := fun y hy => hlast y (by
      rcases l with - | ⟨z, l⟩
      · simp at hy
      · simpa [List.getLast?_cons] using hy)
    obtain ⟨L, hL, hLl⟩ := ih hl.tail hlast'
    by_cases hx : x ≠ a ∧ x ≠ b
    · exact ⟨(0, x) :: L, by simpa [hx] using hL, by simp [runWord, ← hLl, run, alternating]⟩
    rcases L with - | ⟨⟨m, c⟩, L⟩
    · subst hLl
      exact absurd (hlast x (by simp [runWord])) hx
    have hhead : ∀ y ∈ (run a b m ++ [c]).head?, x ≠ y := fun y hy => by
      refine (List.isChain_cons.1 hl).1 y ?_
      rw [← hLl]
      simp only [runWord, List.flatMap_cons]
      rcases hm : run a b m ++ [c] with - | ⟨d, r⟩
      · simp at hm
      · simpa [hm] using hy
    have hc := hL (m, c) List.mem_cons_self
    suffices h : ∃ m', run a b m' = x :: run a b m by
      obtain ⟨m', hm'⟩ := h
      exact ⟨(m', c) :: L, fun t ht => (List.mem_cons.1 ht).elim (fun e => e ▸ hc)
        fun h => hL t (List.mem_cons_of_mem _ h), by simp [← hLl, runWord, hm']⟩
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · have hxa : x = a := by
        by_contra hne
        refine hhead b ?_ (by tauto)
        obtain ⟨k, hk⟩ : ∃ k, m.natAbs = k + 1 := ⟨m.natAbs - 1, by omega⟩
        simp [run, hm.not_ge, hk, alternating]
      exact ⟨-m + 1, by
        simp [run, hm.not_ge, show (0 : ℤ) ≤ -m + 1 by omega,
          show (-m + 1).natAbs = m.natAbs + 1 by omega, alternating, hxa]⟩
    · rcases (by tauto : x = a ∨ x = b) with h | h
      exacts [⟨1, by simp [run, alternating, h]⟩, ⟨-1, by simp [run, alternating, h]⟩]
    · have hxb : x = b := by
        by_contra hne
        refine hhead a ?_ (by tauto)
        obtain ⟨k, hk⟩ : ∃ k, m.natAbs = k + 1 := ⟨m.natAbs - 1, by omega⟩
        simp [run, hm.le, hk, alternating]
      exact ⟨-m - 1, by
        rw [run, run, if_neg (by omega), if_pos hm.le,
          show (-m - 1).natAbs = m.natAbs + 1 by omega, hxb]
        rfl⟩

/-- The lengths under the squares of the substitution and of its inverse. -/
theorem two_mul_length_runWord_le (a b : α) (L : List (ℤ × α)) :
    2 * (runWord a b L).length ≤
      (runWord a b (shiftRuns 2 L)).length + (runWord a b (shiftRuns (-2) L)).length := by
  induction L with
  | nil => simp [runWord, shiftRuns]
  | cons t L ih =>
    simp only [runWord, shiftRuns, List.map_cons, List.flatMap_cons, List.length_append,
      length_run, List.length_singleton] at ih ⊢
    have : 2 * t.1.natAbs ≤ (shiftExp 2 t.1).natAbs + (shiftExp (-2) t.1).natAbs := by
      unfold shiftExp
      split_ifs <;> omega
    omega

/-- **A class fixed by a substitution has no run of length one or three.** -/
theorem no_short_odd_run [DecidableEq α] (hab : a ≠ b) {m : ℤ} (hm : m % 2 = 1) (hm3 : m.natAbs ≤ 3) {n : α}
    (hn : n ≠ a ∧ n ≠ b) {rest : List α}
    (hlast : ∀ x ∈ rest.getLast?, x ≠ a ∧ x ≠ b) {l : List α}
    (hl : l = run a b m ++ n :: rest) (hr : IsCyclicallyReduced l)
    (hc : IsConj (twist a b (l.map gen).prod) (l.map gen).prod) : False := by
  subst hl
  obtain ⟨L, hL, rfl⟩ := exists_runWord (hr.isChain.right_of_append.tail) hlast
  set L₀ := (m, n) :: L with hL₀
  have e : run a b m ++ n :: runWord a b L = runWord a b L₀ := by simp [runWord, hL₀]
  rw [e] at hr hc
  have hL' : ∀ t ∈ L₀, t.2 ≠ a ∧ t.2 ≠ b := List.forall_mem_cons.2 ⟨hn, hL⟩
  have hcr : ∀ s, IsCyclicallyReduced (runWord a b (shiftRuns s L₀)) := fun s => by
    have h2 : runWord a b (shiftRuns s (L₀ ++ L₀)) =
        runWord a b (shiftRuns s L₀) ++ runWord a b (shiftRuns s L₀) := by
      simp [runWord, shiftRuns]
    rw [IsCyclicallyReduced, ← h2]
    refine isChain_runWord_shift hab s (fun t ht => hL' t ?_) ?_
    · simpa using ht
    · simpa [runWord, IsCyclicallyReduced] using hr
  have hback : ∀ g : InvolutionProduct α, IsConj (twist a b g) g → IsConj (twist b a g) g :=
    fun g hg => by simpa [twist_twist hab] using ((twist b a).map_isConj hg.symm)
  have hsquare : ∀ (f : InvolutionProduct α →* InvolutionProduct α) g, IsConj (f g) g →
      IsConj (f (f g)) g := fun f g hg => (f.map_isConj hg).trans hg
  have key : ∀ s, s = 2 ∨ s = -2 →
      IsConj ((runWord a b (shiftRuns s L₀)).map gen).prod ((runWord a b L₀).map gen).prod := by
    have h1 : ∀ t, twist a b ((runWord a b (shiftRuns t L₀)).map gen).prod =
        ((runWord a b (shiftRuns (1 + t) L₀)).map gen).prod := fun t => by
      rw [twist_prod_runWord hab (snd_of_mem_shiftRuns hL'), shiftRuns_shiftRuns]
    have h2 : ∀ t, twist b a ((runWord a b (shiftRuns (1 + t) L₀)).map gen).prod =
        ((runWord a b (shiftRuns t L₀)).map gen).prod := fun t => by
      rw [← h1, twist_twist hab]
    rintro s (rfl | rfl)
    · have h3 := hsquare _ _ hc
      conv at h3 => enter [1, 2, 2]; rw [← shiftRuns_zero L₀]
      rwa [h1, h1] at h3
    · have h3 := hsquare _ _ (hback _ hc)
      conv at h3 => enter [1, 2, 2]; rw [← shiftRuns_zero L₀]
      rwa [show (0 : ℤ) = 1 + -1 by rfl, h2, show (-1 : ℤ) = 1 + -2 by rfl, h2] at h3
  have l2 := length_eq_of_isConj (hcr 2) hr (key 2 (.inl rfl))
  have l2' := length_eq_of_isConj (hcr (-2)) hr (key (-2) (.inr rfl))
  have hle := two_mul_length_runWord_le a b L
  simp only [hL₀, runWord, shiftRuns, List.map_cons, List.flatMap_cons, List.length_append,
    length_run, List.length_singleton] at l2 l2' hle
  have em : ∀ s, shiftExp s m = m + 2 * s := fun s => if_neg (by omega)
  rw [em] at l2 l2'
  omega

end InvolutionProduct
