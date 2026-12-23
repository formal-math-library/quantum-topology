import Mathlib.Computability.MyhillNerode
import Mathlib.Data.List.Shortlex
import Mathlib.Data.Set.Finite.Powerset

/-!
# Languages of padded pairs of words

An automaton with two tapes reads a pair of words `(w, v)` letter by letter; when one word has
ended and the other has not, it reads a padding symbol. Its input is therefore the word
`List.zipWithAll Prod.mk w v` in pairs of optional letters.

## Main results

* `List.take_zipWithAll`, `List.drop_zipWithAll`, `List.zipWithAll_mk_injective`: beginnings and
  ends of padded pairs, and a padded pair determines its two words.
* `Language.IsRegular.map`: the image of a regular language under a map of the letters is regular.
* `Language.shortlexDFA`, `Language.zipWithAll_mem_accepts_shortlexDFA`: an automaton with two
  tapes compares two words in the shortlex order.
-/

namespace List

variable {α β γ : Type*}

theorem take_zipWithAll (f : Option α → Option β → γ) (w : List α) (v : List β) (n : ℕ) :
    (zipWithAll f w v).take n = zipWithAll f (w.take n) (v.take n) := by
  induction n generalizing w v with
  | zero => simp
  | succ n ih => cases w <;> cases v <;> simp [ih]

theorem drop_zipWithAll (f : Option α → Option β → γ) (w : List α) (v : List β) (n : ℕ) :
    (zipWithAll f w v).drop n = zipWithAll f (w.drop n) (v.drop n) := by
  induction n generalizing w v with
  | zero => simp
  | succ n ih => cases w <;> cases v <;> simp [ih]

theorem length_zipWithAll (f : Option α → Option β → γ) (w : List α) (v : List β) :
    (zipWithAll f w v).length = max w.length v.length := by
  induction w generalizing v with
  | nil => simp
  | cons a w ih => cases v <;> simp [ih]

/-- A padded pair determines its two words. -/
theorem zipWithAll_mk_injective {w w' : List α} {v v' : List β}
    (h : zipWithAll Prod.mk w v = zipWithAll Prod.mk w' v') : w = w' ∧ v = v' := by
  have key : ∀ (w : List α) (v : List β) (i : ℕ),
      w[i]? = (zipWithAll Prod.mk w v)[i]?.bind Prod.fst ∧
        v[i]? = (zipWithAll Prod.mk w v)[i]?.bind Prod.snd := by
    intro w v i
    rw [getElem?_zipWithAll]
    cases w[i]? <;> cases v[i]? <;> simp
  constructor <;> refine ext_getElem? fun i => ?_
  · rw [(key w v i).1, h, ← (key w' v' i).1]
  · rw [(key w v i).2, h, ← (key w' v' i).2]

/-- When the second word is not longer, the first tape of a padded pair has no padding. -/
theorem map_fst_zipWithAll {w : List α} {v : List β} (h : v.length ≤ w.length) :
    (zipWithAll Prod.mk w v).map Prod.fst = w.map some := by
  induction w generalizing v with
  | nil =>
    obtain rfl : v = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    rfl
  | cons a w ih =>
    cases v with
    | nil => simp
    | cons b v => simpa using ih (by simpa using h)

end List

namespace Language

/-- The image of a regular language under a map of the letters is regular. -/
theorem IsRegular.map {α β : Type*} {L : Language α} (h : L.IsRegular) (f : α → β) :
    (Language.map f L).IsRegular := by
  refine IsRegular.of_finite_range_leftQuotient ?_
  let Φ : Set (Language α) → Language β := fun S => {y | ∃ K ∈ S, ∃ x ∈ K, x.map f = y}
  refine ((h.finite_range_leftQuotient.finite_subsets).image Φ).subset ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨{K | ∃ q : List α, q.map f = u ∧ L.leftQuotient q = K}, ?_, ?_⟩
  · rintro K ⟨q, -, rfl⟩
    exact ⟨q, rfl⟩
  · ext y
    constructor
    · rintro ⟨_, ⟨q, rfl, rfl⟩, x, hx, rfl⟩
      exact ⟨q ++ x, hx, List.map_append⟩
    · rintro ⟨p, hp, hpy⟩
      obtain ⟨q, x, rfl, hq, hx⟩ := List.map_eq_append_iff.1 hpy
      exact ⟨_, ⟨q, hq, rfl⟩, x, hp, hx⟩

variable {α : Type*} [LinearOrder α]

/-- An automaton that reads a padded pair of words `(w, v)` and accepts it when `v` comes before
`w` in the shortlex order. In the state `some (some o)` both words still run, and the beginning of
`v` compares with the one of `w` as `o`; in the state `some none` the word `v` has ended. -/
def shortlexDFA (α : Type*) [LinearOrder α] :
    DFA (Option α × Option α) (Option (Option Ordering)) where
  step s p := match s, p with
    | some (some o), (some a, some b) => some (some (o.then (compare b a)))
    | some _, (some _, none) => some none
    | _, _ => none
  start := some (some .eq)
  accept := {some none, some (some .lt)}

theorem shortlexDFA_evalFrom_none (p : List (Option α × Option α)) :
    (shortlexDFA α).evalFrom none p = none := by
  induction p with
  | nil => rfl
  | cons a p ih => exact ih

theorem shortlexDFA_evalFrom_map (w : List α) :
    (shortlexDFA α).evalFrom (some none) (w.map fun a => (some a, none)) = some none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

theorem shortlexDFA_evalFrom_mem_iff (w v : List α) (o : Ordering) :
    (shortlexDFA α).evalFrom (some (some o)) (List.zipWithAll Prod.mk w v) ∈
        (shortlexDFA α).accept ↔
      v.length < w.length ∨
        v.length = w.length ∧ (o = .lt ∨ o = .eq ∧ List.Lex (· < ·) v w) := by
  induction w generalizing v o with
  | nil =>
    cases v with
    | nil => simp [shortlexDFA]
    | cons b v =>
      have : (shortlexDFA α).evalFrom (some (some o)) (List.zipWithAll Prod.mk [] (b :: v)) =
          none := shortlexDFA_evalFrom_none _
      rw [this]
      simp [shortlexDFA]
  | cons a w ih =>
    cases v with
    | nil =>
      have : (shortlexDFA α).evalFrom (some (some o)) (List.zipWithAll Prod.mk (a :: w) []) =
          some none := by
        rw [List.zipWithAll_nil]
        exact shortlexDFA_evalFrom_map w
      rw [this]
      simp [shortlexDFA]
    | cons b v =>
      have : (shortlexDFA α).evalFrom (some (some o))
          (List.zipWithAll Prod.mk (a :: w) (b :: v)) =
          (shortlexDFA α).evalFrom (some (some (o.then (compare b a))))
            (List.zipWithAll Prod.mk w v) := rfl
      rw [this, ih, List.cons_lex_cons_iff]
      cases o <;> simp [Ordering.then, compare_lt_iff_lt]

/-- The automaton `shortlexDFA` accepts the padded pair `(w, v)` exactly when `v` comes before `w`
in the shortlex order. -/
theorem zipWithAll_mem_accepts_shortlexDFA (w v : List α) :
    List.zipWithAll Prod.mk w v ∈ (shortlexDFA α).accepts ↔ List.Shortlex (· < ·) v w := by
  rw [DFA.mem_accepts, List.shortlex_def]
  exact (shortlexDFA_evalFrom_mem_iff w v .eq).trans (by simp)

end Language
