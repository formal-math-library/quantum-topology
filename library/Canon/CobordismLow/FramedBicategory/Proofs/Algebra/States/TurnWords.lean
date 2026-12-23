/-
The words of twists of two linked saddles.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.RigidPastings

/-!
# Words of twists without periods

A word which begins with more positive letters than there are in the rest after them has no
periods, nor has any rotation of it. Three words of given degrees whose first blocks dominate each
other give all the words which occur at two linked saddles.

## Main results

* `CobordismLow.FreeFramed.exists_turnWords`: the words of two linked saddles.
-/

namespace CobordismLow

namespace FreeFramed

/-- A rotation of a word without periods has none. -/
theorem IsAperiodic.isRotated {w w' : List Bool} (h : IsAperiodic w) (e : w ~r w') :
    IsAperiodic w' := by
  obtain ⟨i, rfl⟩ := e
  intro n hn
  rw [List.length_rotate]
  refine h n ((List.rotate_eq_rotate (n := i)).1 ?_)
  rw [List.rotate_rotate, Nat.add_comm]
  exact (List.rotate_rotate w i n).symm.trans hn

/-- A word which begins with more positive letters than there are in the rest after them has no
periods. -/
theorem isAperiodic_block {K : ℕ} {r : List Bool} (hr : r.count true < K) :
    IsAperiodic (List.replicate K true ++ false :: r) := by
  intro n hn
  set w := List.replicate K true ++ false :: r with hwdef
  have hlen : w.length = K + 1 + r.length := by simp [hwdef]; omega
  rw [← List.rotate_mod] at hn
  have hjn : n % w.length < w.length := Nat.mod_lt _ (by omega)
  generalize n % w.length = j at hn hjn ⊢
  have htrue : ∀ {i}, i < K → w[i]? = some true := fun {i} hi ↦ by
    rw [hwdef, List.getElem?_append_left (by simpa using hi), List.getElem?_replicate, if_pos hi]
  have hfalse : w[K]? = some false := by
    rw [hwdef, List.getElem?_append_right (by simp)]
    simp
  have key : ∀ {i}, i < w.length → w[(i + j) % w.length]? = w[i]? := fun {i} hi ↦ by
    conv_rhs => rw [← hn, List.getElem?_rotate hi]
  by_contra h0
  rcases Nat.lt_or_ge K j with hK | hK
  · rcases Nat.lt_or_ge w.length (j + K) with hov | hov
    · have e := key (i := K) (by omega)
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), htrue (by omega), hfalse] at e
      simp at e
    · have e : (r.drop (j - (K + 1))).take K = List.replicate K true := by
        refine List.ext_getElem (by simp; omega) fun i hi hi' ↦ ?_
        have hiK : i < K := by simpa using hi'
        have e := key (i := i) (by omega)
        rw [Nat.mod_eq_of_lt (by omega), htrue hiK, hwdef,
          List.getElem?_append_right (by simp; omega), List.length_replicate,
          show i + j - K = i + (j - (K + 1)) + 1 by omega, List.getElem?_cons_succ] at e
        simp only [List.getElem_take, List.getElem_drop, List.getElem_replicate]
        obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 e
        simpa [Nat.add_comm] using e
      have := ((List.take_sublist K _).trans (List.drop_sublist (j - (K + 1)) r)).count_le
        (l₁ := (r.drop (j - (K + 1))).take K) true
      rw [e, List.count_replicate_self] at this
      omega
  · have e := key (i := K - j) (by omega)
    rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel hK, hfalse, htrue (by omega)] at e
    simp at e

/-- A word of a dominant block, a block of negative letters and a rest has no periods. -/
theorem isAperiodic_blocks {k l : ℕ} {X : List Bool} (hX : X.count true < k) :
    IsAperiodic (List.replicate k true ++ List.replicate (l + 1) false ++ X) := by
  rw [List.replicate_succ, List.append_assoc, List.cons_append]
  exact isAperiodic_block (by simpa [List.count_replicate] using hX)

/-- Words `h`, `g`, `f` of degrees `b`, `a - b` and `-1 - a` such that `h` followed by at most
three positive letters more than `g` and `f` have, `f` followed by at most two more than `g` has,
and `f` after a positive letter have no periods, and `h` is longer than the rest. -/
theorem exists_turnWords (a b : ℤ) :
    ∃ h g f : List Bool, IntPowers.degree h = b ∧ IntPowers.degree g = a - b ∧
      IntPowers.degree f = -1 - a ∧ g.length + f.length + 4 < h.length ∧
      (∀ X : List Bool, X.count true ≤ g.count true + f.count true + 3 → IsAperiodic (h ++ X)) ∧
      (∀ X : List Bool, X.count true ≤ g.count true + 2 → IsAperiodic (f ++ X)) ∧
      IsAperiodic (true :: f) := by
  obtain ⟨m, n, hmn⟩ : ∃ m n : ℕ, (m : ℤ) - n = a - b :=
    ⟨(a - b).toNat, (b - a).toNat, by omega⟩
  obtain ⟨p, q, hpq, hp⟩ : ∃ p q : ℕ, (p : ℤ) - (q + 1) = -1 - a ∧ m + 2 < p :=
    ⟨m + 3 + (-a).toNat, m + 3 + a.toNat, by omega, by omega⟩
  obtain ⟨k, l, hkl, hk⟩ : ∃ k l : ℕ, (k : ℤ) - (l + 1) = b ∧ m + n + p + q + 6 < k :=
    ⟨m + n + p + q + 7 + (b + 1).toNat, m + n + p + q + 7 + (-b - 1).toNat, by omega, by omega⟩
  refine ⟨List.replicate k true ++ List.replicate (l + 1) false,
    List.replicate m true ++ List.replicate n false,
    List.replicate p true ++ List.replicate (q + 1) false, ?_, ?_, ?_, ?_,
    fun X hX ↦ isAperiodic_blocks ?_, fun X hX ↦ isAperiodic_blocks ?_, ?_⟩
  iterate 3
    simp only [IntPowers.degree_append, IntPowers.degree_replicate, IntPowers.sign]
    push_cast
    omega
  · simp; omega
  · simp [List.count_replicate] at hX; omega
  · simp [List.count_replicate] at hX; omega
  · simpa [List.replicate_succ] using isAperiodic_blocks (k := p + 1) (l := q) (X := []) (by simp)

end FreeFramed

end CobordismLow
