/-
A permutation of the classes which keeps the residues below `q % P` leaves only multiples of `P`.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.BlockWeights
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Data.Int.Interval

/-!
# The weights in the degree equation of a pair of opposite slopes

For slopes `P / q` and `-P / q` the labels `N : ℤ` carry the degrees `R (N / q)`, moved by `σ N` on
one side and by `1 - 2 ⌊N / q⌋ - σ N` on the other, where `σ` vanishes on `[0, P)` and grows by
`2 ⌊N / q⌋` from `N` to `N + P`.  If the classes of the two sides correspond by a permutation that
keeps the residues below `q % P`, then the difference `2 σ N + 2 ⌊N / q⌋ - 1` summed over these
classes, and over the others, weighted by the sizes of `R`, is zero.  So `R s` is empty unless
`P ∣ s`.

## Main results

* `FarFloer.Cosmetic.shift_reflect`: the reflection `N ↦ q - 1 - N`.
* `FarFloer.Cosmetic.weighted_moment_eq_zero`: the vanishing of the weighted sums.
* `FarFloer.Cosmetic.eq_zero_of_not_dvd`: the conclusion.
-/

open Finset

namespace FarFloer.Cosmetic

variable {P q : ℕ} {σ : ℤ → ℤ}
  (hσ₀ : ∀ N : ℤ, 0 ≤ N → N < P → σ N = 0) (hσ : ∀ N : ℤ, σ (N + P) = σ N + 2 * (N / q))

section Shift

variable (hP : 0 < P)

include hσ₀ hσ hP

/-- At a non-negative label the shift is even and not negative, and it vanishes below `q`. -/
theorem shift_natCast (j : ℕ) : 0 ≤ σ j ∧ σ j = 2 * (σ j / 2) ∧ (j < q → σ j = 0) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases lt_or_ge j P with hj | hj
    · rw [hσ₀ j (by omega) (by exact_mod_cast hj)]
      simp
    · obtain ⟨h₁, h₂, h₃⟩ := ih (j - P) (by omega)
      have h := hσ ((j - P : ℕ) : ℤ)
      rw [show ((j - P : ℕ) : ℤ) + P = j by omega] at h
      rw [h]
      have hd : (0 : ℤ) ≤ ((j - P : ℕ) : ℤ) / q := Int.ediv_nonneg (by omega) (by omega)
      refine ⟨by omega, by omega, fun hjq => ?_⟩
      rw [h₃ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      rfl

/-- **The reflection.**  The shifts at `N` and at `q - 1 - N` differ by twice the block of `N`. -/
theorem shift_reflect (hq : 0 < q) (N : ℤ) :
    σ N + 2 * (N / q) = σ ((q : ℤ) - 1 - N) := by
  have hneg : ∀ y : ℤ, ((q : ℤ) - 1 - y) / q = -(y / q) := fun y => by
    have h₁ := Int.mul_ediv_add_emod y q
    have := Int.emod_nonneg y (show (q : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos y (show (0 : ℤ) < q by omega)
    rw [show (q : ℤ) - 1 - y = (q : ℤ) - 1 - y % q + -(y / q) * q by linear_combination h₁,
      Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
      zero_add]
  have hper : Function.Periodic (fun x : ℤ => σ x + 2 * (x / q) - σ ((q : ℤ) - 1 - x)) (P : ℤ) := by
    intro x
    have h := hσ ((q : ℤ) - 1 - (x + P))
    rw [show (q : ℤ) - 1 - (x + P) + P = (q : ℤ) - 1 - x by ring, hneg (x + P)] at h
    simp only [hσ x, h]
    ring
  have h := hper.int_mul (N / P) (N % P)
  simp only [Int.cast_id] at h
  rw [show N % P + (N / P) * P = N by rw [mul_comm]; exact Int.emod_add_mul_ediv N P] at h
  refine sub_eq_zero.1 (h.trans ?_)
  have hx₀ := Int.emod_nonneg N (show (P : ℤ) ≠ 0 by omega)
  have hx₁ := Int.emod_lt_of_pos N (show (0 : ℤ) < P by omega)
  generalize N % P = x at hx₀ hx₁ ⊢
  show σ x + 2 * (x / q) - σ ((q : ℤ) - 1 - x) = 0
  rw [hσ₀ x hx₀ hx₁]
  rcases lt_or_ge ((q : ℤ) - 1 - x) 0 with hL | hL
  · have h := hσ ((q : ℤ) - 1 - x)
    rw [hσ₀ _ (by omega) (by omega), hneg] at h
    omega
  · obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le hL
    rw [hl, (shift_natCast hσ₀ hσ hP l).2.2 (by omega), Int.ediv_eq_zero_of_lt hx₀ (by omega)]
    rfl

/-- Off the block zero the difference of the two shifts is positive. -/
theorem shift_difference_pos (hq : 0 < q) {N : ℤ} (hN : N / q ≠ 0) :
    0 < 2 * σ N + 2 * (N / q) - 1 := by
  rcases lt_or_gt_of_ne hN with h | h
  · have hN0 : N < 0 := lt_of_not_ge fun h0 =>
      absurd (Int.ediv_nonneg h0 (Int.natCast_nonneg q)) h.not_ge
    obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ (q : ℤ) - 1 - N by omega)
    have := shift_reflect hσ₀ hσ hP hq N
    rw [hl] at this
    have := (shift_natCast hσ₀ hσ hP l).1
    omega
  · obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le
      ((Int.ediv_nonneg_iff_of_pos (by exact_mod_cast hq)).1 h.le)
    have := (shift_natCast hσ₀ hσ hP l).1
    rw [← hl] at this
    omega

end Shift

/-- The labels of the block `s` in the classes selected by `A`. -/
noncomputable def blockLabels (P q : ℕ) (A : ℤ → Prop) (s : ℤ) : Finset ℤ :=
  open Classical in (Ico (s * q) ((s + 1) * q)).filter fun N => A (N % P)

open Classical in
/-- The members of `blockLabels`. -/
theorem mem_blockLabels {A : ℤ → Prop} {s N : ℤ} (hq : 0 < q) :
    N ∈ blockLabels P q A s ↔ N / q = s ∧ A (N % P) := by
  rw [blockLabels, mem_filter, mem_Ico, Int.ediv_eq_iff_of_pos (by exact_mod_cast hq)]
  rw [add_mul, one_mul]

variable {R : ℤ → Multiset ℤ} {W : Finset ℤ} {π : Equiv.Perm (Fin P)}
  (hW : ∀ N : ℤ, R (N / q) ≠ 0 → N ∈ W)
  (hE : ∀ x : Fin P,
    ∑ N ∈ W.filter (fun N => N % (P : ℤ) = (x : ℤ)), (R (N / q)).map (· + σ N) =
      ∑ N ∈ W.filter (fun N => N % (P : ℤ) = ((π x : Fin P) : ℤ)),
        (R (N / q)).map (· + (1 - 2 * (N / q) - σ N)))

include hW hE

open Classical in
/-- **The weighted sum of the differences vanishes** over a set of classes kept by `π`. -/
theorem weighted_moment_eq_zero (hP : 0 < P) (hq : 0 < q) (A : ℤ → Prop)
    (hA : ∀ x : Fin P, A ((π x : Fin P) : ℤ) ↔ A (x : ℤ)) :
    ∑ s ∈ W.image (fun N : ℤ => N / (q : ℤ)), ((R s).card : ℤ) *
      ∑ N ∈ blockLabels P q A s, (2 * σ N + 2 * (N / q) - 1) = 0 := by
  let ι : ℤ → Fin P := fun N =>
    ⟨(N % P).toNat, by
      have := Int.emod_lt_of_pos N (show (0 : ℤ) < P by omega)
      have := Int.emod_nonneg N (show (P : ℤ) ≠ 0 by omega)
      omega⟩
  have hι : ∀ N (x : Fin P), ι N = x ↔ N % (P : ℤ) = (x : ℤ) := fun N x => by
    have := Int.emod_nonneg N (show (P : ℤ) ≠ 0 by omega)
    simp only [ι, Fin.ext_iff]
    omega
  have hcl : ∀ f : ℤ → ℤ, ∑ x ∈ univ.filter (fun x : Fin P => A (x : ℤ)),
      ∑ N ∈ W.filter (fun N => N % (P : ℤ) = (x : ℤ)), f N =
        ∑ N ∈ W.filter (fun N => A (N % P)), f N := fun f => by
    rw [← sum_fiberwise_of_maps_to (g := ι) (t := univ.filter fun x : Fin P => A (x : ℤ))
      (s := W.filter fun N => A (N % P))]
    · refine sum_congr rfl fun x hx => sum_congr ?_ fun _ _ => rfl
      ext N
      simp only [mem_filter, hι, mem_univ, true_and] at hx ⊢
      exact ⟨fun h => ⟨⟨h.1, h.2.symm ▸ hx⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    · intro N hN
      rw [mem_filter] at hN ⊢
      exact ⟨mem_univ _, ((hι N (ι N)).1 rfl) ▸ hN.2⟩
  have hsum : ∀ (M : Multiset ℤ) (c : ℤ), (M.map (· + c)).sum = M.sum + M.card * c := by
    intro M c
    induction M using Multiset.induction with
    | empty => simp
    | cons a M ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons]
      push_cast
      ring
  have hE' : ∀ x : Fin P,
      ∑ N ∈ W.filter (fun N => N % (P : ℤ) = (x : ℤ)),
          ((R (N / q)).sum + (R (N / q)).card * σ N) =
        ∑ N ∈ W.filter (fun N => N % (P : ℤ) = ((π x : Fin P) : ℤ)),
          ((R (N / q)).sum + (R (N / q)).card * (1 - 2 * (N / q) - σ N)) := fun x => by
    simp only [← hsum]
    rw [← Multiset.sum_sum, ← Multiset.sum_sum, hE x]
  have hmove := Finset.sum_equiv π (s := univ.filter fun x : Fin P => A (x : ℤ))
    (t := univ.filter fun x : Fin P => A (x : ℤ))
    (f := fun x => ∑ N ∈ W.filter (fun N => N % (P : ℤ) = ((π x : Fin P) : ℤ)),
      ((R (N / q)).sum + (R (N / q)).card * (1 - 2 * (N / q) - σ N)))
    (g := fun x => ∑ N ∈ W.filter (fun N => N % (P : ℤ) = (x : ℤ)),
      ((R (N / q)).sum + (R (N / q)).card * (1 - 2 * (N / q) - σ N)))
    (fun x => by simp [hA x]) (fun x _ => rfl)
  have htot := (sum_congr rfl fun x _ => hE' x).trans hmove
  rw [hcl, hcl, ← sub_eq_zero, ← sum_sub_distrib] at htot
  refine Eq.trans ?_ htot
  rw [← sum_fiberwise_of_maps_to (g := fun N : ℤ => N / (q : ℤ))
    (t := W.image (fun N : ℤ => N / (q : ℤ))) (s := W.filter fun N => A (N % P))
    fun N hN => mem_image_of_mem _ (mem_filter.1 hN).1]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : R s = 0
  · rw [hs, Multiset.card_zero, Nat.cast_zero, zero_mul]
    refine (sum_eq_zero fun N hN => ?_).symm
    rw [(mem_filter.1 hN).2, hs]
    simp
  · rw [mul_sum]
    refine sum_congr ?_ fun N hN => ?_
    · ext N
      rw [mem_blockLabels hq, mem_filter, mem_filter]
      exact ⟨fun h => ⟨⟨hW N (h.1.symm ▸ hs), h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    · rw [(mem_filter.1 hN).2]
      ring

include hσ₀ hσ

/-- **Only multiples of `P` carry.** -/
theorem eq_zero_of_not_dvd (hP : 0 < P) (hq : 0 < q) (hco : Nat.Coprime P q)
    (hπ : ∀ x : Fin P, (π x : ℕ) < q % P ↔ (x : ℕ) < q % P) {s : ℤ} (hs : ¬ (P : ℤ) ∣ s) :
    R s = 0 := by
  classical
  have hP1 : 1 < P := Nat.lt_of_le_of_ne hP fun h => hs (by simp [← h])
  have hs0 : s ≠ 0 := fun h => hs (h ▸ dvd_zero _)
  by_contra hR
  have hmem : s ∈ W.image fun N : ℤ => N / (q : ℤ) := by
    refine mem_image.2 ⟨s * q, hW _ ?_, ?_⟩ <;>
      rw [Int.mul_ediv_cancel _ (show (q : ℤ) ≠ 0 by omega)]
    exact hR
  have hcard : (0 : ℤ) < (R s).card := by exact_mod_cast Multiset.card_pos.2 hR
  rcases lt_or_ge q P with hqP | hqP
  · -- a class outside has only positive differences
    have hmod : q % P = q := Nat.mod_eq_of_lt hqP
    have h0 := weighted_moment_eq_zero hW hE hP hq (fun x => (q : ℤ) ≤ x) fun x => by
      have := hπ x
      rw [hmod] at this
      omega
    have hpos : ∀ t : ℤ, ∀ N ∈ blockLabels P q (fun x => (q : ℤ) ≤ x) t,
        0 < 2 * σ N + 2 * (N / q) - 1 := fun t N hN => by
      obtain ⟨-, hN₁⟩ := (mem_blockLabels hq).1 hN
      refine shift_difference_pos hσ₀ hσ hP hq fun h => ?_
      have hN₀ := (Int.ediv_eq_iff_of_pos (by exact_mod_cast hq)).1 h
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at hN₁
      omega
    have hterm := (sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (Int.natCast_nonneg _)
      (sum_nonneg fun N hN => (hpos t N hN).le)).1 h0 s hmem
    -- the block of `s` has a label in such a class
    have hne : (blockLabels P q (fun x => (q : ℤ) ≤ x) s).Nonempty := by
      have ha₀ := Int.emod_nonneg (s * q) (show (P : ℤ) ≠ 0 by omega)
      have ha₁ := Int.emod_lt_of_pos (s * q) (show (0 : ℤ) < P by omega)
      have ha : s * q % (P : ℤ) ≠ 0 := fun h => hs <|
        (Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd] using hco)).dvd_of_dvd_mul_right
          (Int.dvd_of_emod_eq_zero h)
      rcases lt_or_ge (s * q % (P : ℤ)) q with hlt | hge
      · refine ⟨s * q + (q - s * q % P), (mem_blockLabels hq).2 ⟨?_, ?_⟩⟩
        · rw [Int.ediv_eq_iff_of_pos (by exact_mod_cast hq)]
          omega
        · rw [Int.add_emod, Int.emod_eq_of_lt (show (0 : ℤ) ≤ q - s * q % P by omega) (by omega),
            show s * q % (P : ℤ) + (q - s * q % P) = q by ring,
            Int.emod_eq_of_lt (by omega) (by omega)]
      · exact ⟨s * q, (mem_blockLabels hq).2 ⟨Int.mul_ediv_cancel _ (by omega), hge⟩⟩
    have := mul_pos hcard (sum_pos (hpos s) hne)
    omega
  · -- the two moments together
    have hPq : P < q := hqP.lt_of_ne fun h => by
      subst h
      have : P = 1 := by simpa using hco
      omega
    set r := q % P with hr
    have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => by
      have := Nat.eq_one_of_dvd_coprimes hco dvd_rfl (Nat.dvd_of_mod_eq_zero h)
      omega
    have hrP : r < P := Nat.mod_lt _ hP
    let Φ : ℕ → ℤ := fun j => σ j / 2
    have hΦ₀ : ∀ j < P, Φ j = 0 := fun j hj => by
      simp [Φ, hσ₀ j (by omega) (by exact_mod_cast hj)]
    have hΦ : ∀ j, Φ (j + P) = Φ j + (j / q : ℕ) := fun j => by
      simp only [Φ]
      push_cast
      rw [hσ]
      omega
    -- the sum of a block at a non-negative height
    have hnat : ∀ (A : ℤ → Prop) (t : ℕ), ∑ N ∈ blockLabels P q A t, (2 * σ N + 2 * (N / q) - 1) =
        ∑ j ∈ (Ico (t * q) ((t + 1) * q)).filter (fun j => A ((j % P : ℕ) : ℤ)),
          (4 * Φ j + (2 * t - 1)) := fun A t => by
      refine sum_nbij' Int.toNat Nat.cast ?_ ?_ ?_ ?_ ?_
      · intro N hN
        simp only [blockLabels, mem_filter, mem_Ico] at hN ⊢
        have : (0 : ℤ) ≤ t * q := by positivity
        refine ⟨⟨by omega, by
          have : ((t + 1) * q : ℕ) = ((t : ℤ) + 1) * q := by push_cast; rfl
          omega⟩, ?_⟩
        rw [Int.natCast_mod, Int.toNat_of_nonneg (by omega)]
        exact hN.2
      · intro j hj
        simp only [blockLabels, mem_filter, mem_Ico, Int.natCast_mod] at hj ⊢
        exact ⟨⟨by exact_mod_cast hj.1.1, by exact_mod_cast hj.1.2⟩, hj.2⟩
      · intro N hN
        simp only [blockLabels, mem_filter, mem_Ico] at hN
        have : (0 : ℤ) ≤ t * q := by positivity
        exact Int.toNat_of_nonneg (by omega)
      · intro j _
        exact Int.toNat_natCast j
      · intro N hN
        obtain ⟨hN₁, -⟩ := (mem_blockLabels hq).1 hN
        obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le
          ((Int.ediv_nonneg_iff_of_pos (a := N) (b := (q : ℤ)) (by omega)).1 (by omega))
        have := (shift_natCast hσ₀ hσ hP l).2.1
        simp only [Int.toNat_natCast, Φ]
        omega
    let I : ℤ → Prop := fun x => x < r
    let J : ℤ → Prop := fun x => (r : ℤ) ≤ x
    let F : (ℤ → Prop) → ℤ → ℤ := fun A t =>
      ∑ N ∈ blockLabels P q A t, (2 * σ N + 2 * (N / q) - 1)
    -- the reflection of a block
    have hneg : ∀ (A : ℤ → Prop), (∀ N : ℤ, A (((q : ℤ) - 1 - N) % P) ↔ A (N % P)) →
        ∀ t : ℤ, F A (-t) = F A t := fun A hA t => by
      refine sum_nbij' (fun N => (q : ℤ) - 1 - N) (fun N => (q : ℤ) - 1 - N) ?_ ?_ ?_ ?_ ?_
      · intro N hN
        simp only [blockLabels, mem_filter, mem_Ico, hA] at hN ⊢
        exact ⟨⟨by linarith [hN.1.2], by linarith [hN.1.1]⟩, hN.2⟩
      · intro N hN
        simp only [blockLabels, mem_filter, mem_Ico, hA] at hN ⊢
        exact ⟨⟨by linarith [hN.1.2], by linarith [hN.1.1]⟩, hN.2⟩
      · intro N _; ring
      · intro N _; ring
      · intro N hN
        have h₁ := shift_reflect hσ₀ hσ hP hq N
        have h₂ := shift_reflect hσ₀ hσ hP hq ((q : ℤ) - 1 - N)
        rw [show (q : ℤ) - 1 - ((q : ℤ) - 1 - N) = N by ring] at h₂
        omega
    have hrefl : ∀ N : ℤ, I (((q : ℤ) - 1 - N) % P) ↔ I (N % P) := fun N => by
      have hx₀ := Int.emod_nonneg N (show (P : ℤ) ≠ 0 by omega)
      have hx₁ := Int.emod_lt_of_pos N (show (0 : ℤ) < P by omega)
      have h : ((q : ℤ) - 1 - N) % P = ((r : ℤ) - 1 - N % P) % P := by
        refine Int.ModEq.sub ?_ (Int.ModEq.symm (Int.emod_emod N P))
        exact (Int.ModEq.symm (by rw [hr, Int.natCast_mod]; exact Int.emod_emod q P)).sub rfl
      simp only [I]
      rw [h]
      rcases lt_or_ge (N % P) (r : ℤ) with hx | hx
      · rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      · rw [show (r : ℤ) - 1 - N % P = (r : ℤ) - 1 - N % P + P + -1 * P by ring,
          Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
    have hreflJ : ∀ N : ℤ, J (((q : ℤ) - 1 - N) % P) ↔ J (N % P) := fun N => by
      simp only [J, ← not_lt]
      exact not_congr (hrefl N)
    let a : ℤ := (q / P : ℕ) * ((P : ℤ) - r)
    let b : ℤ := ((q / P : ℕ) + 1) * (r : ℤ)
    have hnI : ∀ t : ℕ, F I t = ∑ j ∈ (Ico (t * q) ((t + 1) * q)).filter (fun j => j % P < r),
        (4 * Φ j + (2 * t - 1)) := fun t => by
      simp only [F, hnat, I, Nat.cast_lt]
    have hnJ : ∀ t : ℕ, F J t = ∑ j ∈ (Ico (t * q) ((t + 1) * q)).filter (fun j => r ≤ j % P),
        (4 * Φ j + (2 * t - 1)) := fun t => by
      simp only [F, hnat, J, Nat.cast_le]
    have hzero : a * F I 0 = b * F J 0 := by
      have eI := sum_blockWeight_classes hΦ₀ hΦ 0 (S := range r)
        fun x hx => (mem_range.1 hx).trans hrP
      have eJ := sum_blockWeight_classes hΦ₀ hΦ 0 (S := Ico r P) fun x hx => (mem_Ico.1 hx).2
      have fI := hnI 0
      have fJ := hnJ 0
      rw [Nat.cast_zero] at fI fJ eI eJ
      rw [fI, fJ]
      have f₁ : (Ico (0 * q) ((0 + 1) * q)).filter (fun j => j % P < r) =
          (Ico (0 * q) ((0 + 1) * q)).filter (fun j => j % P ∈ range r) :=
        filter_congr fun j _ => mem_range.symm
      have f₂ : (Ico (0 * q) ((0 + 1) * q)).filter (fun j => r ≤ j % P) =
          (Ico (0 * q) ((0 + 1) * q)).filter (fun j => j % P ∈ Ico r P) :=
        filter_congr fun j _ => (mem_Ico.trans (and_iff_left (Nat.mod_lt _ hP))).symm
      rw [f₁, f₂, eI, eJ]
      have h₁ : ∀ i ∈ range r, arcWeight P r (q / P : ℕ) 0 i = -((q / P : ℕ) + 1 : ℤ) := by
        intro i hi
        simp only [arcWeight, Nat.cast_zero, range_zero, sum_empty]
        rw [arc_zero (by omega) (by omega) (by omega) (by simp at hi; omega),
          if_pos (by simp at hi; omega)]
        ring
      have h₂ : ∀ i ∈ Ico r P, arcWeight P r (q / P : ℕ) 0 i = -((q / P : ℕ) : ℤ) := by
        intro i hi
        simp only [arcWeight, Nat.cast_zero, range_zero, sum_empty]
        rw [arc_zero (by omega) (by omega) (by omega) (by simp at hi; omega),
          if_neg (by simp at hi; omega)]
        ring
      rw [sum_congr rfl h₁, sum_congr rfl h₂, sum_const, sum_const, card_range, Nat.card_Ico,
        nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hrP.le]
      simp only [a, b]
      ring
    have hle : ∀ t : ℤ, a * F I t ≤ b * F J t ∧ (¬ (P : ℤ) ∣ t → a * F I t < b * F J t) := by
      have hnn : ∀ t : ℕ,
          a * F I t ≤ b * F J t ∧ (¬ (P : ℤ) ∣ t → a * F I t < b * F J t) := by
        intro t
        rcases Nat.eq_zero_or_pos t with rfl | ht
        · rw [Nat.cast_zero]
          exact ⟨hzero.le, fun h => absurd (dvd_zero _) h⟩
        · have := blockWeight_le_and_lt hP1 hPq hco hΦ₀ hΦ ht
          rw [hnI, hnJ]
          exact ⟨this.1, fun h => this.2 fun h' => h (Int.natCast_dvd_natCast.2 h')⟩
      intro t
      obtain ⟨l, rfl | rfl⟩ := t.eq_nat_or_neg
      · exact hnn l
      · rw [hneg I hrefl, hneg J hreflJ, dvd_neg]
        exact hnn l
    have hI := weighted_moment_eq_zero hW hE hP hq I fun x => by
      simp only [I, Nat.cast_lt]
      exact hπ x
    have hJ := weighted_moment_eq_zero hW hE hP hq J fun x => by
      simp only [J, Nat.cast_le]
      exact not_lt.symm.trans ((not_congr (hπ x)).trans not_lt)
    have hall : ∑ t ∈ W.image (fun N : ℤ => N / (q : ℤ)),
        ((R t).card : ℤ) * (b * F J t - a * F I t) = 0 := by
      simp only [mul_sub, mul_left_comm _ a, mul_left_comm _ b, sum_sub_distrib, ← mul_sum]
      rw [hI, hJ]
      ring
    have hterm := (sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (Int.natCast_nonneg _)
      (sub_nonneg.2 (hle t).1)).1 hall s hmem
    have := mul_pos hcard (sub_pos.2 ((hle s).2 hs))
    omega

end FarFloer.Cosmetic
