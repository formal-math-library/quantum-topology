/-
Curves that are not periodic and not homotopic to one another give simple families of words.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Words
import Canon.Lemmas.BorderedFloer.PuncturedTorus.WordCurve

/-!
# Simple families from free homotopy

A cyclic word that a proper rotation fixes spells a proper power in the free group.  A reduced
cyclic word is never a rotation of its own reversal, since a step would then equal its opposite or
be followed by it.  So reduced words whose curves are not periodic and not freely homotopic to one
another in either direction form a simple family.

## Main statements

* `BorderedFloer.CurveUniqueness.exists_pow_of_iterate_eq`: a word fixed by a proper rotation is a
  proper power.
* `BorderedFloer.CurveUniqueness.isSimpleFamily_of_not_isFreelyHomotopic`: the criterion for a
  simple family.
-/

noncomputable section

namespace BorderedFloer.CurveUniqueness

open PuncturedTorus

variable {k k' : ℕ} {w : Fin (k + 1) → ZMod 4} {w' : Fin (k' + 1) → ZMod 4}

/-- A word fixed by a proper rotation spells a proper power. -/
theorem exists_pow_of_iterate_eq {s : ℕ} (hs : ¬ (k + 1) ∣ s)
    (h : ∀ i, w ((· + 1)^[s] i) = w i) :
    ∃ (g : FreeGroup (Fin 2)) (n : ℕ), 2 ≤ n ∧ FreeGroup.mk (wordLetters w) = g ^ n := by
  have hd : Nat.gcd s (k + 1) < k + 1 :=
    lt_of_le_of_ne (Nat.gcd_le_right _ (Nat.succ_pos k)) fun e =>
      hs (e ▸ Nat.gcd_dvd_left s (k + 1))
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_gcd hd
  set d := Nat.gcd s (k + 1) with hd'
  have hmul : ∀ (e : ℕ), (∀ i, w ((· + 1)^[e] i) = w i) →
      ∀ (n : ℕ) i, w ((· + 1)^[e * n] i) = w i := by
    intro e he n
    induction n with
    | zero => simp
    | succ n ih => intro i; rw [Nat.mul_succ, Nat.add_comm (e * n), Function.iterate_add_apply, he, ih]
  have hper : ∀ i, w ((· + 1)^[d] i) = w i := fun i => by
    rw [← hmul s h a i]
    congr 1
    exact Fin.ext (by rw [val_add_one_iterate, val_add_one_iterate, Nat.add_mod _ (s * a), ha,
      Nat.mod_eq_of_lt i.isLt])
  set L := wordLetters w
  have hlen : L.length = k + 1 := by simp [L, wordLetters]
  obtain ⟨q, hq⟩ : d ∣ k + 1 := Nat.gcd_dvd_right _ _
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.succ_pos k)
  have hblock : ∀ n < q, (L.drop (d * n)).take d = L.take d := by
    intro n hn
    have hle : d * n + d ≤ k + 1 := hq ▸ Nat.mul_succ d n ▸ Nat.mul_le_mul_left d hn
    refine List.ext_getElem (by simp [hlen]; omega) fun j h1 h2 => ?_
    have hj : j < d := by simp at h1; omega
    simp only [List.getElem_take, List.getElem_drop]
    simp only [L, wordLetters, List.getElem_ofFn]
    rw [← hmul d hper n ⟨j, by omega⟩]
    congr 2
    exact Fin.ext (by
      show d * n + j = _
      rw [val_add_one_iterate]
      show _ = (j + d * n) % (k + 1)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega)
  have hpow : ∀ n ≤ q, FreeGroup.mk (L.take (d * n)) = FreeGroup.mk (L.take d) ^ n := by
    intro n
    induction n with
    | zero => simp [FreeGroup.one_eq_mk]
    | succ n ih =>
      intro hn
      rw [Nat.mul_succ, List.take_add, hblock n hn, ← FreeGroup.mul_mk, ih (by omega), pow_succ]
  refine ⟨_, q, ?_, (Eq.trans ?_ (hpow q le_rfl))⟩
  · rcases q with _ | _ | q
    · simp at hq
    · simp at hq; omega
    · omega
  · rw [List.take_of_length_le (by omega)]

/-- Rotating a list conjugates its product in the free group. -/
theorem isConj_mk_rotate (L : List (Fin 2 × Bool)) (n : ℕ) :
    IsConj (FreeGroup.mk L) (FreeGroup.mk (L.rotate n)) := by
  rw [List.rotate_eq_drop_append_take_mod]
  refine isConj_iff.2 ⟨(FreeGroup.mk (L.take (n % L.length)))⁻¹, ?_⟩
  have e : FreeGroup.mk L = FreeGroup.mk (L.take (n % L.length)) *
      FreeGroup.mk (L.drop (n % L.length)) := by
    rw [FreeGroup.mul_mk, List.take_append_drop]
  rw [← FreeGroup.mul_mk, inv_inv, e]
  group

/-- Words that read the same from two letters have freely homotopic curves. -/
theorem isFreelyHomotopic_of_iterate_eq (hk : k = k') {i : Fin (k + 1)} {i' : Fin (k' + 1)}
    (h : ∀ j, w ((· + 1)^[j] i) = w' ((· + 1)^[j] i')) :
    IsFreelyHomotopic (wordCurve w) (wordCurve w') := by
  refine (isFreelyHomotopic_iff_holonomy_eq (isClosedCurve_wordCurve w)
    (isClosedCurve_wordCurve w')).2 ?_
  rw [holonomy_wordCurve, holonomy_wordCurve, ConjClasses.mk_eq_mk_iff_isConj]
  have e : (wordLetters w).rotate i = (wordLetters w').rotate i' := by
    refine List.ext_getElem (by simp [wordLetters, hk]) fun j h1 h2 => ?_
    simp only [List.getElem_rotate]
    simp only [wordLetters, List.getElem_ofFn, List.length_ofFn]
    refine congrArg dirLetter ((Eq.trans ?_ (h j)).trans ?_) <;>
      refine congrArg _ (Fin.ext ?_) <;>
      simp only [val_add_one_iterate, add_comm j]
  exact (e ▸ isConj_mk_rotate _ _ : IsConj _ (FreeGroup.mk ((wordLetters w').rotate i'))).trans
    (isConj_mk_rotate _ _).symm

/-- A reversed word read forwards is the word read backwards. -/
theorem rev_iterate (i : Fin (k + 1)) (j : ℕ) :
    Fin.rev ((· + 1)^[j] (Fin.rev i)) = (· - 1)^[j] i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Fin.rev_add, ih]

/-- A word read against another one gives the reversed curve of that one. -/
theorem isFreelyHomotopic_of_iterate_eq_sub (hk : k = k') {i : Fin (k + 1)} {i' : Fin (k' + 1)}
    (h : ∀ j, w ((· + 1)^[j] i) = w' ((· - 1)^[j] i') + 2) :
    IsFreelyHomotopic (wordCurve w) fun t => wordCurve w' (-t) :=
  isFreelyHomotopic_trans
    (isFreelyHomotopic_of_iterate_eq (w' := fun t => w' (Fin.rev t) + 2) (i' := Fin.rev i') hk
      fun j => by rw [rev_iterate]; exact h j)
    (isFreelyHomotopic_symm (isFreelyHomotopic_wordCurve_reverse w'))

/-- A reduced word is no rotation of its own reversal. -/
theorem not_iterate_eq_sub_self (hw : IsReducedWord w) (i i' : Fin (k + 1)) :
    ¬ ∀ j, w ((· + 1)^[j] i) = w ((· - 1)^[j] i') + 2 := by
  intro h
  have key : ∀ x, w x = w (i + i' - x) + 2 := by
    intro x
    have hx : (· + 1)^[(x - i).val] i = x := Fin.ext (by
      rw [val_add_one_iterate, ← Fin.val_add, add_sub_cancel])
    have hsum : ∀ j : ℕ, (· + 1)^[j] i + (· - 1)^[j] i' = i + i' := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; abel
    have h' := h (x - i).val
    rw [hx] at h'
    have := hsum (x - i).val
    rw [hx] at this
    rw [← this, add_sub_cancel_left]
    exact h'
  have h22 : ∀ z : ZMod 4, z ≠ z + 2 ∧ ∀ y, z = y + 2 → y = z + 2 := by decide
  generalize hc : i + i' = c at key
  rcases Nat.even_or_odd' c.val with ⟨n, hn | hn⟩
  · have hx : c - ⟨n, by omega⟩ = (⟨n, by omega⟩ : Fin (k + 1)) := by
      rw [sub_eq_iff_eq_add]
      exact Fin.ext (by rw [Fin.val_add]; simp [← two_mul, ← hn, Nat.mod_eq_of_lt c.isLt])
    have := key ⟨n, by omega⟩
    rw [hx] at this
    exact (h22 _).1 this
  · have hlt : n + 1 < k + 1 := by omega
    have e : (⟨n, by omega⟩ : Fin (k + 1)) + 1 = ⟨n + 1, hlt⟩ :=
      Fin.ext (Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp; omega)))
    have hx : c - ⟨n, by omega⟩ = (⟨n, by omega⟩ : Fin (k + 1)) + 1 := by
      rw [e, sub_eq_iff_eq_add]
      refine Fin.ext ?_
      rw [Fin.val_add, Nat.mod_eq_of_lt (by simp; omega)]
      simp
      omega
    have := key ⟨n, by omega⟩
    rw [hx] at this
    exact hw _ ((h22 _).2 _ this)

/-- Reduced words whose curves are not periodic and not freely homotopic to one another in either
direction form a simple family. -/
theorem isSimpleFamily_of_not_isFreelyHomotopic {r : ℕ} {k : Fin r → ℕ}
    (w : ∀ c, Fin (k c + 1) → ZMod 4) (hw : ∀ c, IsReducedWord (w c))
    (hpow : ∀ (c) (g : FreeGroup (Fin 2)) (n : ℕ), 2 ≤ n →
      FreeGroup.mk (wordLetters (w c)) ≠ g ^ n)
    (hne : Pairwise fun a b => ¬ IsFreelyHomotopic (wordCurve (w a)) (wordCurve (w b)) ∧
      ¬ IsFreelyHomotopic (wordCurve (w a)) fun t => wordCurve (w b) (-t)) :
    IsSimpleFamily w := by
  have hdvd : ∀ (c) (s : ℕ), (∀ x, w c ((· + 1)^[s] x) = w c x) → k c + 1 ∣ s := fun c s h =>
    not_not.1 fun hs => by
      obtain ⟨g, n, hn, e⟩ := exists_pow_of_iterate_eq hs h
      exact hpow c g n hn e
  have hreach : ∀ {c} (i x : Fin (k c + 1)), ∃ j, (· + 1)^[j] i = x := fun i x =>
    ⟨(x - i).val, Fin.ext (by rw [val_add_one_iterate, ← Fin.val_add, add_sub_cancel])⟩
  constructor
  · rintro ⟨a, i⟩ ⟨b, i'⟩ h
    dsimp only at h
    have h1 : k a + 1 ∣ k b + 1 := hdvd a _ fun x => by
      obtain ⟨j, rfl⟩ := hreach i x
      rw [← Function.iterate_add_apply, h, Function.iterate_add_apply, add_one_iterate_period, h]
    have h2 : k b + 1 ∣ k a + 1 := hdvd b _ fun x => by
      obtain ⟨j, rfl⟩ := hreach i' x
      rw [← Function.iterate_add_apply, ← h, Function.iterate_add_apply, add_one_iterate_period,
        h]
    rcases eq_or_ne a b with rfl | hab
    · obtain ⟨s, hs⟩ := hreach i i'
      have hs' : k a + 1 ∣ s := hdvd a s fun x => by
        obtain ⟨j, rfl⟩ := hreach i x
        rw [← Function.iterate_add_apply, Nat.add_comm s, Function.iterate_add_apply, hs, ← h]
      obtain ⟨q, rfl⟩ := hs'
      have hi : i' = i := by
        rw [← hs]
        exact Fin.ext (by rw [val_add_one_iterate, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt i.isLt])
      rw [hi]
    · exact absurd (isFreelyHomotopic_of_iterate_eq (by have := Nat.dvd_antisymm h1 h2; omega) h)
        (hne hab).1
  · rintro ⟨a, i⟩ ⟨b, i'⟩ h
    dsimp only at h
    rcases eq_or_ne a b with rfl | hab
    · exact not_iterate_eq_sub_self (hw a) i i' h
    · have h1 : k a + 1 ∣ k b + 1 := hdvd a _ fun x => by
        obtain ⟨j, rfl⟩ := hreach i x
        rw [← Function.iterate_add_apply, h, Function.iterate_add_apply, ← Function.iterate_add_apply,
          Nat.add_comm (k b + 1) j, Function.iterate_add_apply, sub_one_iterate_period, h]
      have h2 : k b + 1 ∣ k a + 1 := hdvd b _ fun x => by
        obtain ⟨j, hj⟩ : ∃ j, (· - 1)^[j] i' = (· + 1)^[k a + 1] x := by
          obtain ⟨j, hj⟩ := hreach ((· + 1)^[k a + 1] x) i'
          refine ⟨j, ?_⟩
          rw [← hj]
          exact Function.LeftInverse.iterate (fun y => add_sub_cancel_right y 1) j _
        have hback : (· - 1)^[k a + 1] ((· + 1)^[k a + 1] x) = x :=
          Function.LeftInverse.iterate (fun y => add_sub_cancel_right y 1) _ _
        have e1 := h j
        have e2 : w a ((· + 1)^[k a + 1] ((· + 1)^[j] i)) =
            w b ((· - 1)^[k a + 1] ((· - 1)^[j] i')) + 2 := by
          simpa only [← Function.iterate_add_apply] using h (k a + 1 + j)
        rw [hj, hback] at e2
        rw [hj] at e1
        have e3 : w a ((· + 1)^[k a + 1] ((· + 1)^[j] i)) = w a ((· + 1)^[j] i) := by
          rw [add_one_iterate_period]
        exact add_right_cancel ((e1.symm.trans e3.symm).trans e2)
      exact absurd (isFreelyHomotopic_of_iterate_eq_sub (by have := Nat.dvd_antisymm h1 h2; omega) h)
        (hne hab).2

end BorderedFloer.CurveUniqueness
