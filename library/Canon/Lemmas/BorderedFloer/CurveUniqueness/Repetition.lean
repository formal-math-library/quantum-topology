/-
Repetitions of cyclic words.
-/
import Canon.Lemmas.BorderedFloer.PuncturedTorus.WordCurve

/-!
# Repeated words

The repetition of a reduced word is reduced and its curve runs several times round the curve of
the word.  Every reduced word has, up to homotopy of its curve, a primitive root: it is the
repetition of a reduced word whose curve is no proper power.

## Main definitions

* `BorderedFloer.CurveUniqueness.repeatWord`: the repetition of a word.
* `BorderedFloer.CurveUniqueness.IsPrimitiveWord`: the curve of the word is no proper power.

## Main statements

* `BorderedFloer.CurveUniqueness.holonomy_repeatWord`: the holonomy of a repetition.
* `BorderedFloer.CurveUniqueness.exists_root`: primitive roots.
-/

namespace BorderedFloer.CurveUniqueness

open PuncturedTorus

variable {l : ℕ}

/-- The word repeated `s + 1` times. -/
def repeatWord (v : Fin (l + 1) → ZMod 4) (s : ℕ) : Fin (l + s * (l + 1) + 1) → ZMod 4 :=
  fun i => v (Fin.ofNat (l + 1) i)

/-- The letters of the word are met in cyclic order. -/
theorem ofNat_val_add_one {s : ℕ} (i : Fin (l + s * (l + 1) + 1)) :
    Fin.ofNat (l + 1) ((i + 1 : Fin _) : ℕ) = Fin.ofNat (l + 1) (i : ℕ) + 1 := by
  have hdvd : l + 1 ∣ l + s * (l + 1) + 1 := ⟨s + 1, by ring⟩
  exact Fin.ext (by simp [Fin.val_add, Nat.mod_mod_of_dvd _ hdvd])

/-- A repetition of a reduced word is reduced. -/
theorem isReducedWord_repeatWord {v : Fin (l + 1) → ZMod 4} (hv : IsReducedWord v) (s : ℕ) :
    IsReducedWord (repeatWord v s) := fun i => by
  rw [repeatWord, repeatWord, ofNat_val_add_one]
  exact hv _

/-- The letters of a repetition. -/
theorem wordLetters_repeatWord (v : Fin (l + 1) → ZMod 4) (s : ℕ) :
    wordLetters (repeatWord v s) = (List.replicate (s + 1) (wordLetters v)).flatten := by
  have hq : l + s * (l + 1) + 1 = (s + 1) * (l + 1) := by ring
  rw [wordLetters, List.ofFn_congr hq, List.ofFn_mul, ← List.ofFn_const]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun a => ?_))
  refine congrArg List.ofFn (funext fun j => ?_)
  refine congrArg dirLetter (congrArg v (Fin.ext ?_))
  simp [Nat.mul_add_mod_of_lt j.isLt]

/-- A repeated list stands for a power. -/
theorem mk_flatten_replicate (L : List (Fin 2 × Bool)) :
    ∀ n : ℕ, FreeGroup.mk (List.replicate n L).flatten = FreeGroup.mk L ^ n
  | 0 => by simp [FreeGroup.one_eq_mk]
  | n + 1 => by
    rw [List.replicate_succ', List.flatten_concat, ← FreeGroup.mul_mk, mk_flatten_replicate L n,
      pow_succ]

/-- The curve of a repetition has a power of the holonomy. -/
theorem holonomy_repeatWord (v : Fin (l + 1) → ZMod 4) (s : ℕ) :
    holonomy (wordCurve (repeatWord v s)) =
      ConjClasses.mk (FreeGroup.mk (wordLetters v) ^ (s + 1)) := by
  rw [holonomy_wordCurve, wordLetters_repeatWord, mk_flatten_replicate]

/-- The curve of the word is no proper power in the free homotopy classes. -/
def IsPrimitiveWord (v : Fin (l + 1) → ZMod 4) : Prop :=
  ∀ (g : FreeGroup (Fin 2)) (n : ℕ), 2 ≤ n → holonomy (wordCurve v) ≠ ConjClasses.mk (g ^ n)

/-- Every reduced word is, up to homotopy, a repetition of a primitive one. -/
theorem exists_root {k : ℕ} {w : Fin (k + 1) → ZMod 4} (hw : IsReducedWord w) :
    ∃ (l : ℕ) (v : Fin (l + 1) → ZMod 4) (s : ℕ), IsReducedWord v ∧ IsPrimitiveWord v ∧
      IsFreelyHomotopic (wordCurve w) (wordCurve (repeatWord v s)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hp : IsPrimitiveWord w
    · refine ⟨k, w, 0, hw, hp, (isFreelyHomotopic_iff_holonomy_eq (isClosedCurve_wordCurve w)
        (isClosedCurve_wordCurve _)).2 ?_⟩
      rw [holonomy_repeatWord, pow_one, holonomy_wordCurve]
    simp only [IsPrimitiveWord, not_forall, not_not] at hp
    obtain ⟨g, n, hn, hg⟩ := hp
    obtain ⟨δ, hδ, hδg⟩ := exists_isImmersedCurve_holonomy (ConjClasses.mk g)
    obtain ⟨l₀, v₀, hv₀, hδv⟩ := exists_isReducedWord hδ.1 fun x hx => by
      have h1 := (isNullHomotopic_iff hδ.1).1 ⟨x, hx⟩
      rw [hδg, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left] at h1
      exact holonomy_wordCurve_ne_one hw (by rw [hg, h1, one_pow])
    rw [holonomy_eq_of_isFreelyHomotopic hδv, holonomy_wordCurve,
      ConjClasses.mk_eq_mk_iff_isConj] at hδg
    obtain ⟨a, ha⟩ := isConj_iff.1 hδg.symm
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨hk, -⟩ := exists_rotation_of_isFreelyHomotopic hw
      (isReducedWord_repeatWord hv₀ (m + 1)) ((isFreelyHomotopic_iff_holonomy_eq
        (isClosedCurve_wordCurve w) (isClosedCurve_wordCurve _)).2 (by
          rw [hg, holonomy_repeatWord, ConjClasses.mk_eq_mk_iff_isConj]
          exact isConj_iff.2 ⟨a, by rw [← conj_pow, ha]⟩))
    obtain ⟨l, v, s, hv, hpv, hv₀v⟩ := ih l₀ (by rw [hk]; nlinarith) hv₀
    have h2 := holonomy_eq_of_isFreelyHomotopic hv₀v
    rw [holonomy_wordCurve, holonomy_repeatWord, ConjClasses.mk_eq_mk_iff_isConj] at h2
    obtain ⟨b, hb⟩ := isConj_iff.1 h2
    refine ⟨l, v, (s + 1) * (m + 2) - 1, hv, hpv, (isFreelyHomotopic_iff_holonomy_eq
      (isClosedCurve_wordCurve w) (isClosedCurve_wordCurve _)).2 ?_⟩
    rw [hg, holonomy_repeatWord, ConjClasses.mk_eq_mk_iff_isConj]
    refine isConj_iff.2 ⟨b * a, ?_⟩
    rw [Nat.sub_add_cancel (Nat.mul_pos s.succ_pos (by omega)), pow_mul, ← hb, ← ha,
      ← conj_pow]
    group

end BorderedFloer.CurveUniqueness
