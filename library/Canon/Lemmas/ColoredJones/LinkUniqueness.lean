/-
The coloured Jones function of a framed link exists and is unique.
-/
import Canon.ColoredJones.LinkFunction
import Canon.Lemmas.Braid.BlackboardClosure
import Canon.Lemmas.Braid.ComponentWrithe
import Canon.Lemmas.Braid.LabelledMarkov
import Canon.Lemmas.Braid.UprightTwist
import Canon.Lemmas.ColoredJones.BraidingValues
import Canon.Lemmas.ColoredJones.ColouredBraidRep
import Canon.Lemmas.ColoredJones.Existence
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.ColoredJones.StateSumMultisum
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.PLMarkov.Assembly

/-!
# Every framed link has exactly one coloured Jones function

The relation `ColoredJones.IsColoredJonesFunction L J` reads a function `J` of the colours of the
components off a closed braid with the blackboard framing that presents the framed link `L`.
This file shows that there is exactly one such function for every framed oriented link in `ℝ³`,
so that definitions may speak of the coloured Jones function of a framed link.

* The quantum trace of a braid word with strands of any colours does not change under
  conjugation (`ColoredJones.quantumTraceB_append_comm`), and a stabilisation multiplies it by the
  factor of a kink on the component of the last strand (`ColoredJones.quantumTraceB_stabWord`).
* Hence the quantum trace, corrected by the kinks of each component, is the same for two braids
  with labelled slots that are joined by Markov moves respecting the labels
  (`ColoredJones.quantumTraceB_mul_T_eq_of_lMarkovEquiv`).
* With Markov's theorem for links with numbered components a framed link has at most one
  coloured Jones function (`ColoredJones.IsColoredJonesFunction.unique`), and with Alexander's
  theorem for framed links it has one (`ColoredJones.IsColoredJonesFunction.existsUnique`).

Everything here is a helper for definitions and proofs; no notion of the library is defined in
this file.
-/

namespace ColoredJones

open LaurentPolynomial Finset

/-! ### Conjugation, for any colours -/

/-- The colours at the end of a product of two words: the second word acts first. -/
theorem colourAfter_append {α : Type*} {m : ℕ} (w₁ w₂ : List (Fin (m - 1) × Bool))
    (n : Fin m → α) : colourAfter (w₁ ++ w₂) n = colourAfter w₁ (colourAfter w₂ n) := by
  induction w₁ with
  | nil => rfl
  | cons g w₁ ih => rw [List.cons_append, colourAfter, colourAfter, ih]

/-- The operator of a word with one more letter in front: the new letter acts last. -/
theorem tau_cons {m : ℕ} (g : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool))
    (n a b : Fin m → ℕ) :
    tau (g :: w) n a b =
      ∑ c ∈ states (colourAfter w n), tau w n a c * letterEntry g (colourAfter w n) c b :=
  rfl

/-- The operator of a word of one letter is the operator of the letter, on label tuples below
the colours. -/
theorem tau_singleton {m : ℕ} (g : Fin (m - 1) × Bool) (n a b : Fin m → ℕ)
    (ha : a ∈ states n) : tau [g] n a b = letterEntry g n a b := by
  rw [tau_cons]
  simp only [tau, colourAfter, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos ha]

/-- The operator of a product of two words is the composite of the operators of the two words;
the second word acts first. -/
theorem tau_append {m : ℕ} (w₁ w₂ : List (Fin (m - 1) × Bool)) (n a b : Fin m → ℕ)
    (hb : b ∈ states (colourAfter (w₁ ++ w₂) n)) :
    tau (w₁ ++ w₂) n a b =
      ∑ c ∈ states (colourAfter w₂ n), tau w₂ n a c * tau w₁ (colourAfter w₂ n) c b := by
  induction w₁ generalizing b with
  | nil =>
    rw [List.nil_append] at hb
    simp only [List.nil_append, tau, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', if_pos hb]
  | cons g w₁ ih =>
    rw [List.cons_append, tau_cons]
    simp only [tau_cons, Finset.mul_sum]
    rw [Finset.sum_comm, colourAfter_append]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [ih c (by rw [colourAfter_append]; exact hc), Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_assoc]

/-- A braid word rearranges the colours of the positions, so the sum of the colours at its end
is the sum of the colours at its start. -/
theorem sum_colourAfter_apply {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n : Fin m → ℕ) :
    ∑ i, colourAfter w n i = ∑ i, n i := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [colourAfter, ← ih]
    exact Equiv.sum_comp (Equiv.swap (leftStrand g.1) (rightStrand g.1)) (colourAfter w n)

/-- The operator of a letter keeps the total label: an entry between two label tuples is zero
unless the labels of the two tuples have the same sum. -/
theorem sum_eq_sum_of_letterEntry_ne_zero {m : ℕ} (g : Fin (m - 1) × Bool) (n a b : Fin m → ℕ)
    (h : letterEntry g n a b ≠ 0) : ∑ i, a i = ∑ i, b i := by
  have hrest : ∀ j : Fin m, j ≠ leftStrand g.1 → j ≠ rightStrand g.1 → b j = a j := by
    by_contra hrest
    exact h (if_neg hrest)
  have hlr : rightStrand g.1 ≠ leftStrand g.1 := by
    intro h'
    have := congrArg Fin.val h'
    simp [leftStrand, rightStrand] at this
  have hpair : b (leftStrand g.1) + b (rightStrand g.1) =
      a (leftStrand g.1) + a (rightStrand g.1) := by
    unfold letterEntry at h
    split_ifs at h with h1
    · by_contra hne
      exact h (if_neg fun hc => hne hc.2)
    · by_contra hne
      exact h (if_neg fun hc => hne hc.2)
  have hsplit : ∀ f : Fin m → ℕ, ∑ i, f i = f (leftStrand g.1) + f (rightStrand g.1) +
      ∑ i ∈ (Finset.univ.erase (leftStrand g.1)).erase (rightStrand g.1), f i := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (leftStrand g.1)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hlr, Finset.mem_univ _⟩), add_assoc]
  rw [hsplit a, hsplit b, hpair]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_erase, Finset.mem_erase] at hi
  exact (hrest i hi.2.1 hi.1).symm

/-- The operator of a braid word keeps the total label: an entry between two label tuples is
zero unless the labels of the two tuples have the same sum. -/
theorem sum_eq_sum_of_tau_ne_zero {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n a b : Fin m → ℕ)
    (h : tau w n a b ≠ 0) : ∑ i, a i = ∑ i, b i := by
  induction w generalizing b with
  | nil =>
    rw [tau] at h
    split_ifs at h with hab
    · rw [hab]
    · exact absurd rfl h
  | cons g w ih =>
    rw [tau_cons] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [ih c (left_ne_zero_of_mul hc)]
    exact sum_eq_sum_of_letterEntry_ne_zero g _ c b (right_ne_zero_of_mul hc)

/-- Conjugation, for strands of any colours.  If the colours `n` return to their places at the
end of `w₁ w₂`, the quantum trace of `w₁ w₂` with the colours `n` is that of `w₂ w₁` with the
colours that `w₂` leaves. -/
theorem quantumTraceB_append_comm {m : ℕ} (w₁ w₂ : List (Fin (m - 1) × Bool))
    (n : Fin m → ℕ) (h : colourAfter (w₁ ++ w₂) n = n) :
    quantumTraceB (w₁ ++ w₂) n = quantumTraceB (w₂ ++ w₁) (colourAfter w₂ n) := by
  have h1 : colourAfter w₁ (colourAfter w₂ n) = n := by
    rw [← colourAfter_append]
    exact h
  have h2 : colourAfter (w₂ ++ w₁) (colourAfter w₂ n) = colourAfter w₂ n := by
    rw [colourAfter_append, h1]
  have hL : quantumTraceB (w₁ ++ w₂) n = ∑ a ∈ states n, ∑ c ∈ states (colourAfter w₂ n),
      tau w₂ n a c * tau w₁ (colourAfter w₂ n) c a *
        T (-(2 * ∑ i, ((n i : ℤ) - 1 - 2 * (a i : ℤ)))) := by
    rw [quantumTraceB_eq_sum_tau _ _ h]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [tau_append w₁ w₂ n a a (by rw [h]; exact ha), Finset.sum_mul]
  have hR : quantumTraceB (w₂ ++ w₁) (colourAfter w₂ n) =
      ∑ c ∈ states (colourAfter w₂ n), ∑ a ∈ states n,
        tau w₁ (colourAfter w₂ n) c a * tau w₂ n a c *
          T (-(2 * ∑ i, (((colourAfter w₂ n i : ℕ) : ℤ) - 1 - 2 * (c i : ℤ)))) := by
    rw [quantumTraceB_eq_sum_tau _ _ h2]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [tau_append w₂ w₁ (colourAfter w₂ n) c c (by rw [h2]; exact hc), h1, Finset.sum_mul]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases h0 : tau w₂ n a c = 0
  · rw [h0, zero_mul, zero_mul, mul_zero, zero_mul]
  · have hac := sum_eq_sum_of_tau_ne_zero w₂ n a c h0
    have hn := sum_colourAfter_apply w₂ n
    have hexp : ∑ i, (((colourAfter w₂ n i : ℕ) : ℤ) - 1 - 2 * (c i : ℤ)) =
        ∑ i, ((n i : ℤ) - 1 - 2 * (a i : ℤ)) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hn' : ∑ i, ((colourAfter w₂ n i : ℕ) : ℤ) = ∑ i, (n i : ℤ) := by exact_mod_cast hn
      have hac' : ∑ i, (a i : ℤ) = ∑ i, (c i : ℤ) := by exact_mod_cast hac
      rw [hn', hac']
    rw [hexp, mul_comm (tau w₂ n a c)]

/-! ### One more strand and stabilisation, for any colours -/

/-- A sum over the label tuples of `m + 1` strands splits into a sum over the label tuples of
the first `m` strands and a sum over the labels of the last one. -/
theorem sum_mem_states_snoc {M : Type*} [AddCommMonoid M] {m : ℕ} (n : Fin m → ℕ) (x : ℕ)
    (f : (Fin (m + 1) → ℕ) → M) :
    ∑ a ∈ states (Fin.snoc n x : Fin (m + 1) → ℕ), f a =
      ∑ e ∈ states n, ∑ u ∈ range x, f (Fin.snoc e u : Fin (m + 1) → ℕ) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun a => (Fin.init a, a (Fin.last m)))
    (fun p => (Fin.snoc p.1 p.2 : Fin (m + 1) → ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_states_iff] at ha
    rw [Finset.mem_product, mem_states_iff, Finset.mem_range]
    refine ⟨fun j => ?_, ?_⟩
    · have h := ha (Fin.castSucc j)
      rwa [Fin.snoc_castSucc] at h
    · have h := ha (Fin.last m)
      rwa [Fin.snoc_last] at h
  · intro p hp
    rw [Finset.mem_product, mem_states_iff, Finset.mem_range] at hp
    rw [mem_states_iff]
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.snoc_last, Fin.snoc_last]
      exact hp.2
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hp.1 i
  · intro a _
    exact Fin.snoc_init_self a
  · intro p _
    ext
    · simp [Fin.init_snoc]
    · simp
  · intro a _
    rw [Fin.snoc_init_self]

/-- A word read on one more strand moves the colours of the old strands as before and leaves
the colour of the new strand in place. -/
theorem colourAfter_inclWord_snoc {α : Type*} {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (n : Fin m → α) (x : α) :
    colourAfter (inclWord w) (Fin.snoc n x : Fin (m + 1) → α) =
      (Fin.snoc (colourAfter w n) x : Fin (m + 1) → α) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    have hcons : inclWord (g :: w) = (⟨g.1.val, by omega⟩, g.2) :: inclWord w := rfl
    rw [hcons, colourAfter, ih, colourAfter]
    have hl : leftStrand (m := m + 1) (⟨g.1.val, by omega⟩ : Fin (m + 1 - 1)) =
        Fin.castSucc (leftStrand g.1) := rfl
    have hr : rightStrand (m := m + 1) (⟨g.1.val, by omega⟩ : Fin (m + 1 - 1)) =
        Fin.castSucc (rightStrand g.1) := rfl
    rw [hl, hr]
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have h1 : Equiv.swap (Fin.castSucc (leftStrand g.1)) (Fin.castSucc (rightStrand g.1))
          (Fin.last m) = Fin.last m :=
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne' (Fin.castSucc_lt_last _).ne'
      rw [Function.comp_apply, h1, Fin.snoc_last, Fin.snoc_last]
    · have h1 : Equiv.swap (Fin.castSucc (leftStrand g.1)) (Fin.castSucc (rightStrand g.1))
          (Fin.castSucc i) = Fin.castSucc (Equiv.swap (leftStrand g.1) (rightStrand g.1) i) :=
        (Fin.castSucc_injective m).swap_apply _ _ _
      rw [Function.comp_apply, h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Function.comp_apply]

/-- The operator of a letter read on one more strand is the operator of the letter on the old
labels and the identity on the label of the new strand. -/
theorem letterEntry_incl_snoc {m : ℕ} (g : Fin (m - 1) × Bool) (n e b : Fin m → ℕ) (x u z : ℕ) :
    letterEntry (m := m + 1) (⟨g.1.val, by omega⟩, g.2) (Fin.snoc n x : Fin (m + 1) → ℕ)
        (Fin.snoc e u : Fin (m + 1) → ℕ) (Fin.snoc b z : Fin (m + 1) → ℕ) =
      if u = z then letterEntry g n e b else 0 := by
  have hl : leftStrand (m := m + 1) (⟨g.1.val, by omega⟩ : Fin (m + 1 - 1)) =
      Fin.castSucc (leftStrand g.1) := rfl
  have hr : rightStrand (m := m + 1) (⟨g.1.val, by omega⟩ : Fin (m + 1 - 1)) =
      Fin.castSucc (rightStrand g.1) := rfl
  have hiff : (∀ j : Fin (m + 1), j ≠ Fin.castSucc (leftStrand g.1) →
      j ≠ Fin.castSucc (rightStrand g.1) →
        (Fin.snoc b z : Fin (m + 1) → ℕ) j = (Fin.snoc e u : Fin (m + 1) → ℕ) j) ↔
      u = z ∧ ∀ j : Fin m, j ≠ leftStrand g.1 → j ≠ rightStrand g.1 → b j = e j := by
    constructor
    · intro h
      refine ⟨?_, fun j h1 h2 => ?_⟩
      · have h0 := h (Fin.last m) (Fin.castSucc_lt_last _).ne' (Fin.castSucc_lt_last _).ne'
        rw [Fin.snoc_last, Fin.snoc_last] at h0
        exact h0.symm
      · have h0 := h (Fin.castSucc j) (fun h' => h1 (Fin.castSucc_injective _ h'))
          (fun h' => h2 (Fin.castSucc_injective _ h'))
        rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at h0
    · rintro ⟨huz, h⟩ j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro _ _
        rw [Fin.snoc_last, Fin.snoc_last, huz]
      · intro h1 h2
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact h i (fun h' => h1 (by rw [h'])) (fun h' => h2 (by rw [h']))
  unfold letterEntry
  simp only [hl, hr]
  rw [if_congr hiff rfl rfl]
  simp only [Fin.snoc_castSucc]
  by_cases huz : u = z
  · rw [if_pos huz]
    by_cases h : ∀ j : Fin m, j ≠ leftStrand g.1 → j ≠ rightStrand g.1 → b j = e j
    · rw [if_pos ⟨huz, h⟩, if_pos h]
    · rw [if_neg fun h' => h h'.2, if_neg h]
  · rw [if_neg huz, if_neg fun h' => huz h'.1]

/-- The operator of a word read on one more strand is the operator of the word on the old
labels and the identity on the label of the new strand. -/
theorem tau_inclWord_snoc {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n c b : Fin m → ℕ)
    (x y z : ℕ) (hy : y < x) :
    tau (inclWord w) (Fin.snoc n x : Fin (m + 1) → ℕ) (Fin.snoc c y : Fin (m + 1) → ℕ)
        (Fin.snoc b z : Fin (m + 1) → ℕ) =
      if y = z then tau w n c b else 0 := by
  induction w generalizing b z with
  | nil =>
    have hnil : inclWord ([] : List (Fin (m - 1) × Bool)) = [] := rfl
    rw [hnil, tau, tau]
    by_cases hyz : y = z
    · rw [if_pos hyz]
      refine if_congr ?_ rfl rfl
      rw [Fin.snoc_inj]
      exact ⟨fun h => h.1, fun h => ⟨h, hyz⟩⟩
    · rw [if_neg hyz, if_neg]
      rw [Fin.snoc_inj]
      exact fun h => hyz h.2
  | cons g w ih =>
    have hcons : inclWord (g :: w) = (⟨g.1.val, by omega⟩, g.2) :: inclWord w := rfl
    rw [hcons, tau_cons, colourAfter_inclWord_snoc, sum_mem_states_snoc, tau_cons]
    have hterm : ∀ e ∈ states (colourAfter w n), ∑ u ∈ range x,
        tau (inclWord w) (Fin.snoc n x : Fin (m + 1) → ℕ) (Fin.snoc c y : Fin (m + 1) → ℕ)
            (Fin.snoc e u : Fin (m + 1) → ℕ) *
          letterEntry (m := m + 1) (⟨g.1.val, by omega⟩, g.2)
            (Fin.snoc (colourAfter w n) x : Fin (m + 1) → ℕ)
            (Fin.snoc e u : Fin (m + 1) → ℕ) (Fin.snoc b z : Fin (m + 1) → ℕ) =
        if y = z then tau w n c e * letterEntry g (colourAfter w n) e b else 0 := by
      intro e _
      rw [Finset.sum_eq_single y]
      · rw [ih, letterEntry_incl_snoc, if_pos rfl, mul_ite, mul_zero]
      · intro u _ hu
        rw [ih, if_neg (Ne.symm hu), zero_mul]
      · intro h
        exact absurd (Finset.mem_range.2 hy) h
    rw [Finset.sum_congr rfl hterm]
    by_cases hyz : y = z
    · simp only [if_pos hyz]
    · simp only [if_neg hyz, Finset.sum_const_zero]

/-- The operator of the letter that crosses the last two of `m + 2` strands: the identity on
the first `m` labels and the braiding operator on the last two. -/
theorem letterEntry_last_snoc_snoc {m : ℕ} (s : Bool) (n a c : Fin (m + 1) → ℕ) (x y z : ℕ) :
    letterEntry ((Fin.last m : Fin (m + 2 - 1)), s) (Fin.snoc n x : Fin (m + 2) → ℕ)
        (Fin.snoc a y : Fin (m + 2) → ℕ) (Fin.snoc c z : Fin (m + 2) → ℕ) =
      if ∀ i : Fin (m + 1), i ≠ Fin.last m → c i = a i then
        (if s then bPlus else bMinus) (n (Fin.last m)) x (a (Fin.last m)) y (c (Fin.last m)) z
      else 0 := by
  have hl : leftStrand (m := m + 2) (Fin.last m : Fin (m + 2 - 1)) =
      Fin.castSucc (Fin.last m) := rfl
  have hr : rightStrand (m := m + 2) (Fin.last m : Fin (m + 2 - 1)) = Fin.last (m + 1) := rfl
  have hiff : (∀ j : Fin (m + 2), j ≠ leftStrand (m := m + 2) (Fin.last m : Fin (m + 2 - 1)) →
      j ≠ rightStrand (m := m + 2) (Fin.last m : Fin (m + 2 - 1)) →
        (Fin.snoc c z : Fin (m + 2) → ℕ) j = (Fin.snoc a y : Fin (m + 2) → ℕ) j) ↔
      ∀ i : Fin (m + 1), i ≠ Fin.last m → c i = a i := by
    rw [hl, hr]
    constructor
    · intro h i hi
      have h0 := h (Fin.castSucc i) (fun h' => hi (Fin.castSucc_injective _ h'))
        (Fin.castSucc_lt_last i).ne
      rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at h0
    · intro h j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro _ h2
        exact absurd rfl h2
      · intro h1 _
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact h i fun h' => h1 (by rw [h'])
  unfold letterEntry
  rw [if_congr hiff rfl rfl, show crossingPlus = bPlus from rfl,
    show crossingMinus = bMinus from rfl]
  simp only [hl, hr, Fin.snoc_castSucc, Fin.snoc_last]

/-- Stabilisation, for strands of any colours.  Let the colours `n` of the `m + 1` strands of
a word `w` return to their places at the end of the word.  Adding a strand with the colour `N` of
the last strand and one crossing of the two multiplies the quantum trace by `T ^ (-(N ^ 2 - 1))`
for a positive crossing and by `T ^ (N ^ 2 - 1)` for a negative one. -/
theorem quantumTraceB_stabWord {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (s : Bool) (n : Fin (m + 1) → ℕ) (h : colourAfter w n = n) :
    quantumTraceB (stabWord w s) (Fin.snoc n (n (Fin.last m)) : Fin (m + 2) → ℕ) =
      T (-(((n (Fin.last m) : ℤ) ^ 2 - 1) * (bif s then 1 else -1))) * quantumTraceB w n := by
  set N : ℕ := n (Fin.last m) with hN
  have hstab : stabWord w s =
      (inclWord w : List (Fin (m + 2 - 1) × Bool)) ++
        ([(Fin.last m, s)] : List (Fin (m + 2 - 1) × Bool)) := rfl
  have hcol1 : colourAfter ([(Fin.last m, s)] : List (Fin (m + 2 - 1) × Bool))
      (Fin.snoc n N : Fin (m + 2) → ℕ) = (Fin.snoc n N : Fin (m + 2) → ℕ) := by
    have hl : leftStrand (m := m + 2) (Fin.last m : Fin (m + 2 - 1)) =
        Fin.castSucc (Fin.last m) := rfl
    have hr : rightStrand (m := m + 2) (Fin.last m : Fin (m + 2 - 1)) = Fin.last (m + 1) := rfl
    rw [colourAfter, colourAfter, hl, hr]
    funext j
    rw [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, Fin.snoc_last, Fin.snoc_castSucc]
    · rw [h2, Fin.snoc_last, Fin.snoc_castSucc]
    · rfl
  have hcolw : colourAfter (inclWord w : List (Fin (m + 2 - 1) × Bool))
      (Fin.snoc n N : Fin (m + 2) → ℕ) = (Fin.snoc n N : Fin (m + 2) → ℕ) := by
    have h1 := colourAfter_inclWord_snoc w n N
    rw [h] at h1
    exact h1
  have htau : ∀ (c a : Fin (m + 1) → ℕ) (y z : ℕ), z < N →
      tau (inclWord w : List (Fin (m + 2 - 1) × Bool)) (Fin.snoc n N : Fin (m + 2) → ℕ)
          (Fin.snoc c z : Fin (m + 2) → ℕ) (Fin.snoc a y : Fin (m + 2) → ℕ) =
        if z = y then tau w n c a else 0 :=
    fun c a y z hz => tau_inclWord_snoc w n c a N z y hz
  have hF : ∀ a c : ℕ, a < N → c < N →
      ∑ y ∈ range N, (if s then bPlus else bMinus) N N a y c y *
          T (-(2 * ((N : ℤ) - 1 - 2 * (y : ℤ)))) =
        if c = a then T (-(((N : ℤ) ^ 2 - 1) * (bif s then 1 else -1))) else 0 := by
    intro a c ha hc
    cases s
    · have h1 := sum_bMinus_mul_T N a c ha hc
      simp only [Bool.false_eq_true, if_false, cond_false]
      rw [h1]
      congr 2
      ring
    · have h1 := sum_bPlus_mul_T N a c ha hc
      simp only [if_true, cond_true]
      rw [h1]
      congr 2
      ring
  have hentry : ∀ a ∈ states n, ∀ y ∈ range N,
      tau (stabWord w s) (Fin.snoc n N : Fin (m + 2) → ℕ) (Fin.snoc a y : Fin (m + 2) → ℕ)
          (Fin.snoc a y : Fin (m + 2) → ℕ) =
        ∑ c ∈ states n, (if ∀ i : Fin (m + 1), i ≠ Fin.last m → c i = a i then
          (if s then bPlus else bMinus) N N (a (Fin.last m)) y (c (Fin.last m)) y else 0) *
            tau w n c a := by
    intro a ha y hy
    have hay : (Fin.snoc a y : Fin (m + 2) → ℕ) ∈ states (Fin.snoc n N : Fin (m + 2) → ℕ) := by
      rw [mem_states_iff] at ha ⊢
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [Fin.snoc_last, Fin.snoc_last]
        exact Finset.mem_range.1 hy
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact ha i
    rw [hstab, tau_append _ _ _ _ _ (by rw [colourAfter_append, hcol1, hcolw]; exact hay),
      hcol1, sum_mem_states_snoc]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single y]
    · rw [tau_singleton _ _ _ _ hay, htau _ _ _ _ (Finset.mem_range.1 hy), if_pos rfl,
        letterEntry_last_snoc_snoc]
    · intro z hz hzy
      rw [htau _ _ _ _ (Finset.mem_range.1 hz), if_neg hzy, mul_zero]
    · intro hy'
      exact absurd hy hy'
  have hexp : ∀ (a : Fin (m + 1) → ℕ) (y : ℕ),
      ∑ i : Fin (m + 2), ((((Fin.snoc n N : Fin (m + 2) → ℕ) i : ℕ) : ℤ) - 1 -
          2 * (((Fin.snoc a y : Fin (m + 2) → ℕ) i : ℕ) : ℤ)) =
        ∑ i : Fin (m + 1), ((n i : ℤ) - 1 - 2 * (a i : ℤ)) + ((N : ℤ) - 1 - 2 * (y : ℤ)) := by
    intro a y
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hcols : colourAfter (stabWord w s) (Fin.snoc n N : Fin (m + 2) → ℕ) =
      (Fin.snoc n N : Fin (m + 2) → ℕ) := by
    rw [hstab, colourAfter_append, hcol1, hcolw]
  rw [quantumTraceB_eq_sum_tau _ _ hcols, quantumTraceB_eq_sum_tau _ _ h, sum_mem_states_snoc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hterm : ∀ y ∈ range N,
      tau (stabWord w s) (Fin.snoc n N : Fin (m + 2) → ℕ) (Fin.snoc a y : Fin (m + 2) → ℕ)
          (Fin.snoc a y : Fin (m + 2) → ℕ) *
        T (-(2 * ∑ i : Fin (m + 2), ((((Fin.snoc n N : Fin (m + 2) → ℕ) i : ℕ) : ℤ) - 1 -
          2 * (((Fin.snoc a y : Fin (m + 2) → ℕ) i : ℕ) : ℤ)))) =
      ∑ c ∈ states n, (if ∀ i : Fin (m + 1), i ≠ Fin.last m → c i = a i then
          (if s then bPlus else bMinus) N N (a (Fin.last m)) y (c (Fin.last m)) y *
            T (-(2 * ((N : ℤ) - 1 - 2 * (y : ℤ)))) else 0) *
          (tau w n c a * T (-(2 * ∑ i : Fin (m + 1), ((n i : ℤ) - 1 - 2 * (a i : ℤ))))) := by
    intro y hy
    rw [hentry a ha y hy, hexp, mul_add, neg_add, T_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcond : ∀ i : Fin (m + 1), i ≠ Fin.last m → c i = a i
    · simp only [if_pos hcond]
      ring
    · simp only [if_neg hcond, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hc : ∀ c ∈ states n, ∑ y ∈ range N,
      (if ∀ i : Fin (m + 1), i ≠ Fin.last m → c i = a i then
          (if s then bPlus else bMinus) N N (a (Fin.last m)) y (c (Fin.last m)) y *
            T (-(2 * ((N : ℤ) - 1 - 2 * (y : ℤ)))) else 0) *
          (tau w n c a * T (-(2 * ∑ i : Fin (m + 1), ((n i : ℤ) - 1 - 2 * (a i : ℤ))))) =
      if c = a then T (-(((N : ℤ) ^ 2 - 1) * (bif s then 1 else -1))) *
        (tau w n a a * T (-(2 * ∑ i : Fin (m + 1), ((n i : ℤ) - 1 - 2 * (a i : ℤ))))) else 0 := by
    intro c hc
    rw [← Finset.sum_mul]
    by_cases hcond : ∀ i : Fin (m + 1), i ≠ Fin.last m → c i = a i
    · simp only [if_pos hcond]
      rw [hF _ _ (mem_states_iff.1 ha (Fin.last m)) (mem_states_iff.1 hc (Fin.last m))]
      by_cases hlast : c (Fin.last m) = a (Fin.last m)
      · have hca : c = a := by
          funext i
          by_cases hi : i = Fin.last m
          · rw [hi, hlast]
          · exact hcond i hi
        rw [if_pos hlast, if_pos hca, hca]
      · rw [if_neg hlast, if_neg fun hca => hlast (by rw [hca]), zero_mul]
    · simp only [if_neg hcond, Finset.sum_const_zero, zero_mul]
      rw [if_neg fun hca => hcond fun i _ => by rw [hca]]
  rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq' (states n) a, if_pos ha]

/-! ### Markov moves that respect the components -/

/-- The colours at the end of a braid word are the colours at its start carried along by the
permutation of the strands. -/
theorem colourAfter_comp_strandPerm {α : Type*} {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (n : Fin m → α) : colourAfter w n = n ∘ ⇑(Braid.strandPerm w) := by
  rw [colourAfter_eq_comp_toPerm, Braid.strandPerm_eq_toPerm_inv]

/-- Colours that are read off a labelling of the slots which is constant along the cycles of
the permutation of a word return to their places at the end of the word. -/
theorem colourAfter_comp_of_forall_strandPerm {ι : Type*} {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (N : ι → ℕ) (lab : Fin m → ι) (hlab : ∀ k, lab (Braid.strandPerm w k) = lab k) :
    colourAfter w (fun k => N (lab k)) = fun k => N (lab k) := by
  rw [colourAfter_comp_strandPerm]
  funext k
  exact congrArg N (hlab k)

/-- The quantum trace under Markov moves that respect a labelling of the slots by `p`
components.  For colours `N` of the components, the quantum trace of a word whose strands are
coloured through the labels, times `T` to the sum of `±(N i ^ 2 - 1)` over the crossings of two
strands of one component `i`, is the same for two labelled braids joined by such moves. -/
theorem quantumTraceB_mul_T_eq_of_lMarkovEquiv {p m m' : ℕ} (N : Fin p → ℕ)
    (w : List (Fin (m - 1) × Bool)) (w' : List (Fin (m' - 1) × Bool)) (c : Fin m → Fin p)
    (c' : Fin m' → Fin p) (hc : ∀ k, c (Braid.strandPerm w k) = c k)
    (h : Braid.LMarkovEquiv (⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w), c⟩ :
        (n : ℕ) × Braid.BraidGroup n × (Fin n → Fin p))
      ⟨m', Braid.BraidGroup.mk m' (FreeGroup.mk w'), c'⟩) :
    quantumTraceB w (fun k => N (c k)) *
        T (Braid.weightedExponent (fun x y => if x = y then (N x : ℤ) ^ 2 - 1 else 0) w c) =
      quantumTraceB w' (fun k => N (c' k)) *
        T (Braid.weightedExponent (fun x y => if x = y then (N x : ℤ) ^ 2 - 1 else 0) w' c') := by
  set φ : Fin p → Fin p → ℤ := fun x y => if x = y then (N x : ℤ) ^ 2 - 1 else 0 with hφ
  refine Braid.rel_of_lMarkovEquiv
    (R := fun x y => quantumTraceB x.2.1 (fun k => N (x.2.2 k)) *
        T (Braid.weightedExponent φ x.2.1 x.2.2) =
      quantumTraceB y.2.1 (fun k => N (y.2.2 k)) * T (Braid.weightedExponent φ y.2.1 y.2.2))
    ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩ ?_ ?_ ?_ w w' c c' hc h
  · -- two words of one braid
    intro n u u' lab hlab hmk
    change quantumTraceB u (fun k => N (lab k)) * T (Braid.weightedExponent φ u lab) =
      quantumTraceB u' (fun k => N (lab k)) * T (Braid.weightedExponent φ u' lab)
    rw [quantumTrace_congr hmk _ (colourAfter_comp_of_forall_strandPerm u N lab hlab),
      Braid.weightedExponent_congr φ hmk lab]
  · -- conjugation
    intro n w₁ w₂ lab lab' hlab hlab'
    change quantumTraceB (w₁ ++ w₂) (fun k => N (lab k)) *
        T (Braid.weightedExponent φ (w₁ ++ w₂) lab) =
      quantumTraceB (w₂ ++ w₁) (fun k => N (lab' k)) *
        T (Braid.weightedExponent φ (w₂ ++ w₁) lab')
    have h2 : colourAfter w₂ (fun k => N (lab k)) = fun k => N (lab' k) := by
      rw [colourAfter_comp_strandPerm]
      funext k
      have e1 := hlab ((Braid.strandPerm w₁)⁻¹ k)
      have e2 := hlab' ((Braid.strandPerm w₁)⁻¹ k)
      have e3 : Braid.strandPerm w₁ ((Braid.strandPerm w₁)⁻¹ k) = k := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      rw [Braid.strandPerm_append, Equiv.Perm.mul_apply, e3] at e1
      rw [e3] at e2
      exact congrArg N (e1.trans e2.symm)
    rw [quantumTraceB_append_comm w₁ w₂ _
      (colourAfter_comp_of_forall_strandPerm (w₁ ++ w₂) N lab hlab), h2,
      Braid.weightedExponent_append_comm φ w₁ w₂ lab lab' hlab hlab']
  · -- stabilisation
    intro n hn u e lab lab' hlab h1 h2
    obtain ⟨m₀, rfl⟩ : ∃ m₀, n = m₀ + 1 := ⟨n - 1, by omega⟩
    set um : List (Fin (m₀ + 1 + 1 - 1) × Bool) :=
      u.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), x.2) with hum
    change quantumTraceB (((⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), e) :: um)
        (fun k => N (lab' k)) *
        T (Braid.weightedExponent φ (((⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), e) :: um)
          lab') =
      quantumTraceB u (fun k => N (lab k)) * T (Braid.weightedExponent φ u lab)
    -- the labelling of the larger word is constant along the new letter and along the old word
    have hlast : lab ⟨m₀ + 1 - 1, by omega⟩ = lab (Fin.last m₀) := rfl
    have hswap : ∀ k, lab' (Braid.strandPerm
        [((⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), e)] k) = lab' k := by
      intro k
      rw [Braid.strandPerm_cons, Braid.strandPerm_nil, one_mul, Braid.BraidGroup.adjSwap,
        Equiv.swap_apply_def]
      split_ifs with ha hb
      · rw [ha]
        have e1 : lab' ⟨m₀ + 1 - 1 + 1, by omega⟩ = lab' (Fin.last (m₀ + 1)) := rfl
        have e0 : lab' ⟨m₀ + 1 - 1, by omega⟩ = lab ⟨m₀ + 1 - 1, by omega⟩ :=
          h1 ⟨m₀ + 1 - 1, by omega⟩
        rw [e1, h2, e0]
      · rw [hb]
        have e1 : lab' ⟨m₀ + 1 - 1 + 1, by omega⟩ = lab' (Fin.last (m₀ + 1)) := rfl
        have e0 : lab' ⟨m₀ + 1 - 1, by omega⟩ = lab ⟨m₀ + 1 - 1, by omega⟩ :=
          h1 ⟨m₀ + 1 - 1, by omega⟩
        rw [e1, h2, e0]
      · rfl
    have hum' : ∀ k, lab' (Braid.strandPerm um k) = lab' k := by
      rw [Braid.forall_strandPerm_iff, hum, ← Braid.BraidGroup.inclSucc_mk_mk]
      intro k
      induction k using Fin.lastCases with
      | last => rw [Braid.BraidGroup.toPerm_inclSucc_last]
      | cast j =>
        rw [Braid.BraidGroup.toPerm_inclSucc_castSucc, h1, h1]
        exact (Braid.forall_strandPerm_iff u lab).1 hlab j
    have hall : ∀ k, lab' (Braid.strandPerm
        ([((⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), e)] ++ um) k) = lab' k := by
      intro k
      rw [Braid.strandPerm_append, Equiv.Perm.mul_apply, hum', hswap]
    have hsnoc : (fun k => N (lab' k)) =
        (Fin.snoc (fun k => N (lab k)) (N (lab (Fin.last m₀))) : Fin (m₀ + 2) → ℕ) := by
      funext k
      induction k using Fin.lastCases with
      | last => rw [Fin.snoc_last, h2, hlast]
      | cast j => rw [Fin.snoc_castSucc, h1]
    have hword : (((⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), e) :: um) =
        [((⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), e)] ++ um := rfl
    have hstabw : um ++ [((⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), e)] = stabWord u e :=
      rfl
    have hq : quantumTraceB (((⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), e) :: um)
        (fun k => N (lab' k)) =
        T (-(((N (lab (Fin.last m₀)) : ℤ) ^ 2 - 1) * (bif e then 1 else -1))) *
          quantumTraceB u (fun k => N (lab k)) := by
      rw [hword, quantumTraceB_append_comm _ um _
        (colourAfter_comp_of_forall_strandPerm _ N lab' hall),
        colourAfter_comp_of_forall_strandPerm um N lab' hum', hstabw, hsnoc]
      exact quantumTraceB_stabWord u e (fun k => N (lab k))
        (colourAfter_comp_of_forall_strandPerm u N lab hlab)
    have hw := Braid.weightedExponent_stab φ hn u e lab lab' h1 h2
    have hφl : φ (lab ⟨m₀ + 1 - 1, by omega⟩) (lab ⟨m₀ + 1 - 1, by omega⟩) =
        (N (lab (Fin.last m₀)) : ℤ) ^ 2 - 1 := by
      rw [hφ]
      simp only [if_true]
      rfl
    rw [hφl] at hw
    rw [hq, hw, T_add, mul_mul_mul_comm, ← mul_assoc, ← T_add]
    have hz : -(((N (lab (Fin.last m₀)) : ℤ) ^ 2 - 1) * (bif e then 1 else -1)) +
        (if e = true then 1 else -1) * ((N (lab (Fin.last m₀)) : ℤ) ^ 2 - 1) = 0 := by
      cases e <;> simp
    rw [mul_comm (T _) (quantumTraceB u _), mul_assoc (quantumTraceB u _), ← T_add, hz, zero_add]

/-! ### Existence and uniqueness -/

/-- A framed link has at most one coloured Jones function.  Two closed braids with the
blackboard framing that present the link are joined by Markov moves respecting the components
(Markov's theorem for links with numbered components); these change the quantum trace by the
factors of the kinks added to each component, and the framing of a component fixes the signed
number of its self-crossings. -/
theorem IsColoredJonesFunction.unique {p : ℕ}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p} {J J' : (Fin p → ℕ) → ℤ[T;T⁻¹]}
    (h : IsColoredJonesFunction L J) (h' : IsColoredJonesFunction L J') : J = J' := by
  obtain ⟨m, w, K, c, hK, hb, hiso, hc, hcK, hJ⟩ := h
  obtain ⟨m', w', K', c', hK', hb', hiso', hc', hcK', hJ'⟩ := h'
  funext N
  rw [hJ, hJ']
  obtain ⟨f, hf⟩ := id hK
  obtain ⟨f', hf'⟩ := id hK'
  have hcf : ∀ j, c (f j) = j := fun j => by
    obtain ⟨t, ht⟩ := hcK (f j)
    exact (K.toLink.injective
      (ht.trans (Braid.ClosedBraid.apply_zero_of_isClosedBraidFrom hf j).symm)).1
  have hcf' : ∀ j, c' (f' j) = j := fun j => by
    obtain ⟨t, ht⟩ := hcK' (f' j)
    exact (K'.toLink.injective
      (ht.trans (Braid.ClosedBraid.apply_zero_of_isClosedBraidFrom hf' j).symm)).1
  have hlab : ∀ k, c (Braid.strandPerm w k) = c k := fun k =>
    ((hc k (Braid.strandPerm w k)).2 ⟨1, by rw [zpow_one]⟩).symm
  have hlab' : ∀ k, c' (Braid.strandPerm w' k) = c' k := fun k =>
    ((hc' k (Braid.strandPerm w' k)).2 ⟨1, by rw [zpow_one]⟩).symm
  have hKK' : K.IsotopicB K' := hiso.trans hiso'.symm
  have hM := Braid.lMarkovEquiv_of_isotopic_closedBraids hf hf' hKK'.toLink hlab hcf hlab' hcf'
  have h1 := quantumTraceB_mul_T_eq_of_lMarkovEquiv N w w' c c' hlab hM
  rw [Braid.weightedExponent_diag_eq_of_framed_isotopic hf hb hf' hb' hKK' hlab hcf hlab' hcf'
    fun x => (N x : ℤ) ^ 2 - 1] at h1
  exact (isUnit_T _).mul_left_inj.1 h1

/-- Every framed oriented link in `ℝ³` has exactly one coloured Jones function.  The link is
isotopic to a closed braid with the blackboard framing (Alexander's theorem for framed links),
which has a coloured Jones function; by `ColoredJones.IsColoredJonesFunction.unique` there is no
other. -/
theorem IsColoredJonesFunction.existsUnique {p : ℕ}
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p) :
    ∃! J : (Fin p → ℕ) → ℤ[T;T⁻¹], IsColoredJonesFunction L J := by
  obtain ⟨L₁, h01, hbr⟩ := L.toLink.exists_isotopic_braided
  obtain ⟨K₁, rfl, hiso₁⟩ := L.exists_isotopic_of_link_isotopic h01
  have hbr₁ : Braid.IsBraided K₁.toLink := hbr
  obtain ⟨k, hk⟩ := K₁.exists_isotopic_twist (Braid.upright K₁.toLink hbr₁) fun _ _ => rfl
  obtain ⟨K₂, h₂, hiso₂⟩ := hbr₁.exists_upright_isotopic_twist k
  obtain ⟨N, w, C, hC, hw, hiso₃⟩ := h₂.exists_isClosedBraid_upright_isotopic
  have hcl : Braid.IsBlackboardClosure (Braid.BraidGroup.mk N (FreeGroup.mk w)) L :=
    ⟨w, Braid.upright C hC, rfl, hw, Braid.isBlackboard_upright C hC,
      (hiso₁.trans (hk.trans (hiso₂.symm.trans hiso₃))).symm⟩
  obtain ⟨J, hJ⟩ := exists_isColoredJonesFunction_of_isBlackboardClosure hcl
  exact ⟨J, hJ, fun J' hJ' => IsColoredJonesFunction.unique hJ' hJ⟩

end ColoredJones
