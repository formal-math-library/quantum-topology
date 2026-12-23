/-
The braid of a cabled word, read off the slots of the cables.
-/
import Canon.Hecke.JonesWenzl
import Canon.Lemmas.Braid.ConfLoop.Conjugacy

/-!
# Cabling a word through the slots of the cables

Replace the strand `a` of a braid on `n` strands by a cable of `s a` parallel strands.  When the
strands stand in the slots `e`, the cables stand side by side in the same order
(`Braid.cableSlot`).  A letter exchanges two neighbouring cables, and the braid it becomes is the
positive permutation braid of the exchange of the slots, or the inverse of one
(`Braid.cableStep`); their product along a word is `Braid.cableBraid`.

These are the braids between configurations: if on a path every pair of points whose order of
slots is reversed is ordered by height in the same sense, the braid between its ends is a positive
permutation braid or its inverse (`Braid.transport_eq_positivePermBraid`).

## Main definitions

* `Braid.cableSlot`, `Braid.cableStep`, `Braid.cableBraid`.

## Main results

* `Braid.sortBraid_mul_inv_eq_permBraid`, `Braid.transport_eq_positivePermBraid`,
  `Braid.transport_eq_positivePermBraid_inv`.
-/

noncomputable section

namespace Braid

open Garside.Perm

variable {m : ℕ}

/-- If every pair of places whose order is reversed by `v` is ordered upwards by height, the
quotient of the sorting braids before and after `v` is the positive permutation braid of the
inverse of `v`. -/
theorem sortBraid_mul_inv_eq_permBraid {α : Type*} [LinearOrder α] (ζ : Fin (m + 1) → α)
    (v : Equiv.Perm (Fin (m + 1))) (h : ∀ j k, j < k → v k < v j → ζ j < ζ k) :
    sortBraid ζ * (sortBraid (ζ ∘ ⇑v⁻¹))⁻¹ =
      permBraid (fun i : Fin m => BraidGroup.σ (n := m + 1) i) v⁻¹ := by
  induction hn : invCount v using Nat.strong_induction_on generalizing ζ v with
  | _ n ih =>
    by_cases hv : v = 1
    · subst hv
      simp [permBraid_one (braidRel_σ m)]
    · obtain ⟨i, hi⟩ := exists_descent_of_ne_one hv
      have hcount := invCount_mul_adjSwap_of_gt hi
      have hcomp : (ζ ∘ adjSwap i) ∘ ⇑(v * adjSwap i)⁻¹ = ζ ∘ ⇑v⁻¹ := by
        funext k
        simp [mul_inv_rev]
      have hrec := ih (invCount (v * adjSwap i)) (by omega) (ζ ∘ adjSwap i) (v * adjSwap i)
        (fun j k hjk hvjk => by
          have hne : ¬(j = i.castSucc ∧ k = i.succ) := by
            rintro ⟨rfl, rfl⟩
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, adjSwap_succ,
              adjSwap_castSucc] at hvjk
            exact lt_asymm hi hvjk
          exact h _ _ (adjSwap_lt_adjSwap hjk hne) hvjk) rfl
      rw [hcomp] at hrec
      have hlt : ((v * adjSwap i)⁻¹)⁻¹ i.castSucc < ((v * adjSwap i)⁻¹)⁻¹ i.succ := by
        simpa using hi
      have hv' : v⁻¹ = adjSwap i * (v * adjSwap i)⁻¹ := by
        rw [mul_inv_rev, adjSwap_inv, ← mul_assoc, adjSwap_mul_self, one_mul]
      rw [sortBraid_eq_σ_mul ζ i (h _ _ Fin.castSucc_lt_succ hi), mul_assoc, hrec, hv',
        permBraid_mul (braidRel_σ m) (by
          rw [invCount_adjSwap_mul_of_lt hlt, invCount_adjSwap, add_comm]),
        permBraid_adjSwap (braidRel_σ m)]

/-- Let the radii of two configurations be in the strict orders given by the slots `e` and `e'`.
If of two points that exchange their order the outer one of the first configuration is the lower
one there, the braid between the configurations is the positive permutation braid of the exchange
of the slots. -/
theorem transport_eq_positivePermBraid {r z r' z' : Fin (m + 1) → ℝ}
    {e e' : Fin (m + 1) ≃ Fin (m + 1)} (h : ∀ a b, e a < e b → r b < r a)
    (h' : ∀ a b, e' a < e' b → r' b < r' a)
    (hz : ∀ a b, e a < e b → e' b < e' a → z a < z b) :
    transport r z r' z' = Hecke.positivePermBraid (e'.symm.trans e) := by
  have hcomp : z ∘ ⇑e'.symm = (z ∘ ⇑e.symm) ∘ ⇑((e.symm.trans e') : Equiv.Perm _)⁻¹ := by
    funext k
    simp
  rw [transport, slotPerm_eq_of_idle h, slotPerm_eq_of_idle h', hcomp]
  refine (sortBraid_mul_inv_eq_permBraid _ _ fun j k hjk hv => ?_).trans ?_
  · exact hz _ _ (by simpa using hjk) (by simpa using hv)
  · rfl

/-- The same, with the heights ordered downwards: the braid is the inverse of the positive
permutation braid of the opposite exchange of the slots. -/
theorem transport_eq_positivePermBraid_inv {r z r' z' : Fin (m + 1) → ℝ}
    {e e' : Fin (m + 1) ≃ Fin (m + 1)} (h : ∀ a b, e a < e b → r b < r a)
    (h' : ∀ a b, e' a < e' b → r' b < r' a)
    (hz : ∀ a b, e a < e b → e' b < e' a → z b < z a) :
    transport r z r' z' = (Hecke.positivePermBraid (e.symm.trans e'))⁻¹ := by
  have hcomp : z ∘ ⇑e.symm = (z ∘ ⇑e'.symm) ∘ ⇑((e'.symm.trans e) : Equiv.Perm _)⁻¹ := by
    funext k
    simp
  rw [transport, slotPerm_eq_of_idle h, slotPerm_eq_of_idle h', hcomp]
  rw [show ∀ a b : BraidGroup (m + 1), a * b⁻¹ = (b * a⁻¹)⁻¹ from fun a b => by group]
  refine congrArg (·⁻¹) ((sortBraid_mul_inv_eq_permBraid _ _ fun j k hjk hv => ?_).trans ?_)
  · exact hz _ _ (by simpa using hv) (by simpa using hjk)
  · rfl

/-! ### The slots of cables -/

/-- The lexicographic numbering of a sum of finite sets is increasing. -/
theorem finSigmaFinEquiv_lt {n : ℕ} {f : Fin n → ℕ} {x y : Σ i, Fin (f i)}
    (h : x.1 < y.1 ∨ x.1 = y.1 ∧ (x.2 : ℕ) < y.2) : finSigmaFinEquiv x < finSigmaFinEquiv y := by
  let g : ℕ → ℕ := fun j => if hj : j < n then f ⟨j, hj⟩ else 0
  have hsum : ∀ k : Fin n, ∑ j : Fin (k : ℕ), f (Fin.castLE k.isLt.le j) =
      ∑ j ∈ Finset.range k, g j := fun k => by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [g, dif_pos (j.isLt.trans k.isLt)]
    rfl
  rw [Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply, hsum, hsum]
  rcases h with h | ⟨h, h'⟩
  · have hle : ∑ j ∈ Finset.range ((x.1 : ℕ) + 1), g j ≤ ∑ j ∈ Finset.range y.1, g j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        fun _ _ _ => Nat.zero_le _
    rw [Finset.sum_range_succ, show g x.1 = f x.1 from dif_pos x.1.isLt] at hle
    have := x.2.isLt
    omega
  · have h1 : (x.1 : ℕ) = y.1 := congrArg Fin.val h
    rw [h1]
    omega

variable {n : ℕ}

/-- The slot of the strand `j` of the cable `a`, when the cables have `s a` strands and stand in
the slots `e`. -/
def cableSlot (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N) (e : Fin n ≃ Fin n) :
    (Σ a, Fin (s a)) ≃ Fin N :=
  (Equiv.sigmaCongrLeft (β := fun a => Fin (s a)) e.symm).symm.trans
    (finSigmaFinEquiv.trans (finCongr ((Equiv.sum_comp e.symm s).trans hN)))

/-- The slots are ordered as the slots of the cables, and inside a cable as its strands. -/
theorem cableSlot_lt {s : Fin n → ℕ} {N : ℕ} (hN : ∑ a, s a = N) (e : Fin n ≃ Fin n)
    {x y : Σ a, Fin (s a)} (h : e x.1 < e y.1 ∨ x.1 = y.1 ∧ (x.2 : ℕ) < y.2) :
    cableSlot s hN e x < cableSlot s hN e y := by
  obtain ⟨⟨k, i⟩, rfl⟩ := (Equiv.sigmaCongrLeft (β := fun a => Fin (s a)) e.symm).surjective x
  obtain ⟨⟨l, j⟩, rfl⟩ := (Equiv.sigmaCongrLeft (β := fun a => Fin (s a)) e.symm).surjective y
  simp only [cableSlot, Equiv.trans_apply, Equiv.symm_apply_apply, finCongr_apply, Fin.lt_def,
    Fin.val_cast]
  refine Fin.lt_def.1 (finSigmaFinEquiv_lt (h.imp (fun h => ?_) fun h => ⟨?_, ?_⟩))
  · simpa [Equiv.sigmaCongrLeft] using h
  · simpa [Equiv.sigmaCongrLeft] using h.1
  · simpa [Equiv.sigmaCongrLeft] using h.2

/-- A strand in an earlier slot belongs to an earlier cable, or is earlier in the same cable. -/
theorem cableSlot_lt_iff {s : Fin n → ℕ} {N : ℕ} (hN : ∑ a, s a = N) (e : Fin n ≃ Fin n)
    {x y : Σ a, Fin (s a)} :
    cableSlot s hN e x < cableSlot s hN e y ↔ e x.1 < e y.1 ∨ x.1 = y.1 ∧ (x.2 : ℕ) < y.2 := by
  refine ⟨fun h => ?_, cableSlot_lt hN e⟩
  by_contra hc
  rw [not_or, not_and, not_lt] at hc
  rcases eq_or_lt_of_le hc.1 with he | he
  · have ha : y.1 = x.1 := e.injective he
    rcases (not_lt.1 (hc.2 ha.symm)).eq_or_lt with hj | hj
    · obtain ⟨a, i⟩ := x
      obtain ⟨b, j⟩ := y
      obtain rfl : b = a := ha
      obtain rfl : j = i := Fin.ext hj
      exact lt_irrefl _ h
    · exact lt_asymm h (cableSlot_lt hN e (Or.inr ⟨ha, hj⟩))
  · exact lt_asymm h (cableSlot_lt hN e (Or.inl he))

/-- The braid that the letter `(i, b)` becomes when the cables stand in the slots `e`. -/
def cableStep (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N) (e : Fin n ≃ Fin n)
    (l : Fin (n - 1) × Bool) : BraidGroup N :=
  cond l.2
    (Hecke.positivePermBraid ((cableSlot s hN (e.trans (slotSwap l.1))).symm.trans
      (cableSlot s hN e)))
    (Hecke.positivePermBraid ((cableSlot s hN e).symm.trans
      (cableSlot s hN (e.trans (slotSwap l.1)))))⁻¹

/-- The braid of a word on cables of `s a` strands that start in the slots `e`. -/
def cableBraid (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N) :
    List (Fin (n - 1) × Bool) → (Fin n ≃ Fin n) → BraidGroup N
  | [], _ => 1
  | l :: w, e => cableStep s hN e l * cableBraid s hN w (e.trans (slotSwap l.1))

/-- The cabled braid of a concatenation. -/
theorem cableBraid_append (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N) :
    ∀ (u w : List (Fin (n - 1) × Bool)) (e : Fin n ≃ Fin n),
      cableBraid s hN (u ++ w) e = cableBraid s hN u e * cableBraid s hN w (slotsAfter u e)
  | [], _, _ => (one_mul _).symm
  | _ :: u, w, _ => by
    rw [List.cons_append, cableBraid, cableBraid, cableBraid_append s hN u w, slotsAfter,
      mul_assoc]

end Braid
