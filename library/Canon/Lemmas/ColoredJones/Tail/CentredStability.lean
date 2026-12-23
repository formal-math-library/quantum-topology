/-
Stability of centred state sums.
-/
import Canon.Lemmas.ColoredJones.Tail.CentredStates
import Canon.Lemmas.ColoredJones.Tail.PochhammerExpansion
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators

/-!
# Stability of centred state sums

The sum over the centred states with loads at most `n` of a sign, `q` to the weight and the
factors `∏ (q)_{n - u e} / (q)_{u e}` over the ends and `∏ 1 / (q)_{n - load}` over the crossings
is `k`-stable for every `k` (`isKStable_centredSum`).  The states are split by their set of big
circles: those with least value at least `k + 2` and cost at most `k + 1`.  The circles of such a
set are disjoint, so the sum over their multiplicities factorises into finite geometric sums, and
the remaining data have weight growing like `k + 2` times the load.
-/

open Finset

namespace ColoredJones.Tail

/-- The sum over the multiplicities of one circle: a finite geometric sum with an expansion. -/
theorem exists_circle_expansion {ι : Type*} (s : Finset ι) (a d : ι → ℕ) (k M : ℕ) :
    ∃ t C : ℤ, HasExpansion k t C fun n =>
      ∑ m ∈ Finset.Ico M (n + 1 - s.sup fun i => a i + d i),
        qPow ((m : ℤ) * ((∑ i ∈ s, d i + 1 : ℕ) : ℤ)) *
          ∏ i ∈ s, qp (n - (a i + m)) * qpInv (a i + m) * qpInv (n - (a i + d i + m)) := by
  choose P hdeg hP using fun i => exists_polynomial_qp_ratio (a i) (d i)
  set top := s.sup fun i => a i + d i
  set D := ∑ i ∈ s, d i
  set Q : Polynomial (LaurentSeries ℤ) := ∏ i ∈ s, P i
  have hQ : Q.natDegree < D + 1 :=
    Nat.lt_succ_of_le ((Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun i _ => hdeg i))
  set g : ℕ → LaurentSeries ℤ := fun m => ∏ i ∈ s, qpInv (a i + m)
  have hg : HasExpansion k 0 0 g := by
    have h := hasExpansion_prod (k := k) (t := 0) s (c := fun _ => 0)
      (F := fun i m => qpInv (m + a i)) fun i _ => (hasExpansion_qpInv k).shift_add (a i)
    simpa [g, add_comm] using h
  have hb : ∀ j, VanishBelow (-|(Q.coeff j).order|) (Q.coeff j) := fun j i hi =>
    HahnSeries.coeff_eq_zero_of_lt_order (by have := neg_abs_le (Q.coeff j).order; omega)
  set C : ℤ := ∑ j ∈ range (D + 1), |(Q.coeff j).order| + (D + 1)
  set U : ℕ → ℕ → LaurentSeries ℤ := fun c N => ∑ m ∈ range N, qPow (c * (m : ℤ)) * g m
  refine ⟨(M : ℤ) + top + 1, C, HasExpansion.congr (f := fun n => ∑ j ∈ range (D + 1),
    qPow (j * (n + 1)) * Q.coeff j * (U (D + 1 - j) (n - top + 1) + -U (D + 1 - j) M))
    (hasExpansion_sum _ fun j hj => ?_) fun n hn => ?_⟩
  · have hjD := Finset.mem_range.1 hj
    have hU := hasExpansion_partialSum (c := D + 1 - j) (by omega) hg
    have h1 : HasExpansion k ((M : ℤ) + top + 1) 0 fun n => qPow (j * (n + 1)) := by
      simpa using hasExpansion_monomial (k := k) (t := (M : ℤ) + top + 1) (C := 0) j
        (b := 1) (vanishBelow_one (by
          have : (0 : ℤ) ≤ ((M : ℤ) + top + 1) * j := by positivity
          omega))
    have h2 : HasExpansion k ((M : ℤ) + top + 1) |(Q.coeff j).order| fun _ => Q.coeff j :=
      hasExpansion_const (hb j)
    have h3 : HasExpansion k ((M : ℤ) + top + 1) (0 + ((D + 1 - j : ℕ) : ℤ))
        fun n => U (D + 1 - j) (n - top + 1) :=
      ((hU.shift_add 1).shift_sub le_rfl top).mono le_rfl (by omega) le_rfl
    have h4 : HasExpansion k ((M : ℤ) + top + 1) (0 + ((D + 1 - j : ℕ) : ℤ))
        fun _ => -U (D + 1 - j) M :=
      hasExpansion_const ((hU.vanishBelow (n := M) (by omega)).neg)
    refine ((h1.mul h2).mul (h3.add h4)).mono le_rfl le_rfl ?_
    have := Finset.single_le_sum (f := fun i => |(Q.coeff i).order|)
      (fun i _ => abs_nonneg _) hj
    simp only [C]
    omega
  · have hMn : M ≤ n - top + 1 := by omega
    rw [show n + 1 - top = n - top + 1 by omega]
    have hUd : ∀ c, U c (n - top + 1) + -U c M =
        ∑ m ∈ Finset.Ico M (n - top + 1), qPow (c * (m : ℤ)) * g m := fun c => by
      rw [Finset.sum_Ico_eq_sub _ hMn, sub_eq_add_neg]
    simp only [hUd, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Ico.1 hm
    have hprod : ∏ i ∈ s, qp (n - (a i + m)) * qpInv (a i + m) * qpInv (n - (a i + d i + m)) =
        Q.eval (qPow (((n - m : ℕ) : ℤ) + 1)) * g m := by
      rw [Polynomial.eval_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      have : a i + d i ≤ top := Finset.le_sup (f := fun i => a i + d i) hi
      rw [← hP i (n - m) (by omega), show n - (a i + m) = n - m - a i by omega,
        show n - (a i + d i + m) = n - m - (a i + d i) by omega]
      ring
    rw [hprod, Polynomial.eval_eq_sum_range' hQ, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjD := Finset.mem_range.1 hj
    rw [qPow_pow]
    have e : qPow ((m : ℤ) * ((D + 1 : ℕ) : ℤ)) * qPow ((j : ℤ) * (((n - m : ℕ) : ℤ) + 1)) =
        qPow ((j : ℤ) * ((n : ℤ) + 1)) * qPow (((D + 1 - j : ℕ) : ℤ) * (m : ℤ)) := by
      rw [← qPow_add, ← qPow_add]
      congr 1
      push_cast [show j ≤ D + 1 by omega, show m ≤ n by omega]
      ring
    linear_combination (Q.coeff j * g m) * e

namespace Centred

variable {V : Type*} [Fintype V] {succ : Equiv.Perm (V × Fin 2)}

open Classical in
/-- The centred states with all loads at most `n`. -/
noncomputable def box (succ : Equiv.Perm (V × Fin 2)) (n : ℕ) : Finset (V × Fin 2 → ℕ) :=
  (Fintype.piFinset fun _ => range (n + 1)).filter fun u => IsState succ u ∧ ∀ v, load u v ≤ n

/-- Membership in the box of states. -/
theorem mem_box {n : ℕ} {u : V × Fin 2 → ℕ} :
    u ∈ box succ n ↔ IsState succ u ∧ ∀ v, load u v ≤ n := by
  simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro h e
  have := load_eq u e
  have := h.2 e.1
  omega

/-- The product of the `q`-factors of a state. -/
noncomputable def weightSeries (n : ℕ) (u : V × Fin 2 → ℕ) : LaurentSeries ℤ :=
  (∏ e, qp (n - u e) * qpInv (u e)) * ∏ v, qpInv (n - load u v)

/-- An end represents its crossing: it lies on a chosen circle, or it is the first end and the
other end does not. -/
def IsRep (Pi : Finset (Cyc succ)) (e : V × Fin 2) : Prop :=
  cyc succ e ∈ Pi ∨ e.2 = 0 ∧ cyc succ (other e) ∉ Pi

open Classical in
/-- The factor of one end, with the value raised by `m`. -/
noncomputable def endFactor (Pi : Finset (Cyc succ)) (z : V × Fin 2 → ℕ) (n m : ℕ)
    (e : V × Fin 2) : LaurentSeries ℤ :=
  qp (n - (z e + m)) * qpInv (z e + m) *
    if IsRep Pi e then qpInv (n - (z e + z (other e) + m)) else 1

open Classical in
/-- Sharing the factors of the crossings out among the ends. -/
theorem weightSeries_addCycles {Pi : Finset (Cyc succ)}
    (hPi : ∀ e, cyc succ e ∈ Pi → cyc succ (other e) ∉ Pi) (z : V × Fin 2 → ℕ)
    (m : Cyc succ → ℕ) (hm : ∀ p, p ∉ Pi → m p = 0) (n : ℕ) :
    weightSeries n (addCycles succ z m) =
      ∏ p, ∏ e ∈ ends p, endFactor Pi z n (m p) e := by
  rw [show ∏ p, ∏ e ∈ ends p, endFactor Pi z n (m p) e =
      ∏ e, endFactor Pi z n (m (cyc succ e)) e from
    (Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun e he => by rw [mem_ends.1 he]).trans
      (Finset.prod_fiberwise Finset.univ (cyc succ) fun e => endFactor Pi z n (m (cyc succ e)) e)]
  simp only [weightSeries, endFactor, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hv0 : other (v, (0 : Fin 2)) = (v, 1) := rfl
  have hv1 : other (v, (1 : Fin 2)) = (v, 0) := rfl
  have l : load (addCycles succ z m) v =
      z (v, 0) + z (v, 1) + m (cyc succ (v, 0)) + m (cyc succ (v, 1)) := by
    simp only [load, addCycles]; omega
  rw [Fin.prod_univ_two]
  simp only [hv0, hv1, l]
  by_cases h0 : cyc succ (v, 0) ∈ Pi
  · have h1 : cyc succ (v, 1) ∉ Pi := hPi _ h0
    have r0 : IsRep Pi (v, 0) := Or.inl h0
    have r1 : ¬ IsRep Pi (v, 1) := by simp [IsRep, h1]
    rw [if_pos r0, if_neg r1, mul_one, hm _ h1, add_zero]
  · rw [hm _ h0]
    by_cases h1 : cyc succ (v, 1) ∈ Pi
    · have r0 : ¬ IsRep Pi (v, 0) := by simp [IsRep, h0, hv0, h1]
      have r1 : IsRep Pi (v, 1) := Or.inl h1
      rw [if_neg r0, if_pos r1, one_mul]
      congr 2; omega
    · have r0 : IsRep Pi (v, 0) := Or.inr ⟨rfl, hv0 ▸ h1⟩
      have r1 : ¬ IsRep Pi (v, 1) := by simp [IsRep, h1]
      rw [if_pos r0, if_neg r1, mul_one, hm _ h1, add_zero]

/-- The big circles of a state. -/
noncomputable def big (succ : Equiv.Perm (V × Fin 2)) (k : ℕ) (u : V × Fin 2 → ℕ) :
    Finset (Cyc succ) :=
  Finset.univ.filter fun p => k + 2 ≤ cycMin u p ∧ cost u p ≤ k + 1

/-- The states that remain when the multiplicities of the big circles `Pi` are taken off. -/
def IsReduced (k : ℕ) (Pi : Finset (Cyc succ)) (z : V × Fin 2 → ℕ) : Prop :=
  IsState succ z ∧ (∀ p ∈ Pi, cycMin z p = 0 ∧ cost z p ≤ k + 1) ∧
    ∀ p, p ∉ Pi → cycMin z p < k + 2 ∨ k + 2 ≤ cost z p

/-- A set of circles of which no two meet at a crossing. -/
def IsDisjointSet (Pi : Finset (Cyc succ)) : Prop :=
  ∀ e, cyc succ e ∈ Pi → cyc succ (other e) ∉ Pi

/-- Multiplicities supported on disjoint circles put no load on the other sides of the ends of
such a circle. -/
theorem sum_ends_eq_zero {Pi : Finset (Cyc succ)} (hPi : IsDisjointSet Pi)
    {m : Cyc succ → ℕ} (hm : ∀ p, p ∉ Pi → m p = 0) {p : Cyc succ} (hp : p ∈ Pi) :
    ∑ e ∈ ends p, m (cyc succ (other e)) = 0 :=
  Finset.sum_eq_zero fun e he => hm _ (hPi e ((mem_ends.1 he).symm ▸ hp))

/-- The big circles of a state are disjoint. -/
theorem isDisjointSet_big (k : ℕ) (u : V × Fin 2 → ℕ) : IsDisjointSet (big succ k u) := by
  intro e he he'
  simp only [big, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
  have h1 : cycMin u (cyc succ (other e)) ≤ u (other e) := cycMin_le u _
  have h2 : u (other e) + 1 ≤ cost u (cyc succ e) :=
    Nat.succ_le_succ (Finset.single_le_sum (f := fun f => u (other f)) (fun _ _ => Nat.zero_le _)
      (mem_ends.2 rfl))
  omega

/-- A state minus multiples of circles not exceeding its least values is a state. -/
theorem exists_eq_addCycles {u : V × Fin 2 → ℕ} (hu : IsState succ u) (m : Cyc succ → ℕ)
    (hm : ∀ p, m p ≤ cycMin u p) :
    IsState succ (fun e => u e - m (cyc succ e)) ∧
      addCycles succ (fun e => u e - m (cyc succ e)) m = u := by
  have hle : ∀ e, m (cyc succ e) ≤ u e := fun e => (hm _).trans (cycMin_le u e)
  refine ⟨fun e => ?_, funext fun e => ?_⟩
  · have h1 := hle e
    have h2 := hle (other e)
    have h3 := hle (succ e)
    have h4 := hle (succ (other e))
    have := hu e
    simp only [cyc_succ] at h3 h4 ⊢
    omega
  · have := hle e
    simp only [addCycles]
    omega

open Classical in
/-- The multiplicities summed over for a circle. -/
noncomputable def multRange (k : ℕ) (Pi : Finset (Cyc succ)) (z : V × Fin 2 → ℕ) (n : ℕ)
    (p : Cyc succ) : Finset ℕ :=
  if p ∈ Pi then Finset.Ico (k + 2) (n + 1 - (ends p).sup fun e => z e + z (other e)) else {0}

open Classical in
/-- The contribution of one reduced state. -/
noncomputable def reducedTerm (k : ℕ) (Pi : Finset (Cyc succ)) (sgn : (V × Fin 2 → ℕ) → LaurentSeries ℤ)
    (ω : (V × Fin 2 → ℕ) → ℤ) (z : V × Fin 2 → ℕ) (n : ℕ) : LaurentSeries ℤ :=
  sgn z * qPow (ω z) * ∏ p, ∑ m ∈ multRange k Pi z n p,
    qPow ((m : ℤ) * cost z p) * ∏ e ∈ ends p, endFactor Pi z n m e

variable {sgn : (V × Fin 2 → ℕ) → LaurentSeries ℤ} {L : (V × Fin 2 → ℕ) →+ ℤ}
  {ω : (V × Fin 2 → ℕ) → ℤ}

open Classical in
/-- The states with given big circles are the reduced states with multiples of those circles. -/
theorem sum_big_eq (hω : ∀ u, IsState succ u → 4 * ω u = 2 * (pairing succ u : ℤ) + L u)
    (hL : ∀ p : Cyc succ, L (circleState p) = 4) (hsgn : ∀ z m, sgn (addCycles succ z m) = sgn z)
    (k : ℕ) {Pi : Finset (Cyc succ)} (hPi : IsDisjointSet Pi) (n : ℕ) :
    ∑ u ∈ (box succ n).filter (fun u => big succ k u = Pi), sgn u * qPow (ω u) * weightSeries n u =
      ∑ z ∈ (box succ n).filter (IsReduced k Pi), reducedTerm k Pi sgn ω z n := by
  have hterm : ∀ z ∈ (box succ n).filter (IsReduced k Pi), reducedTerm k Pi sgn ω z n =
      ∑ m ∈ Fintype.piFinset (multRange k Pi z n),
        sgn (addCycles succ z m) * qPow (ω (addCycles succ z m)) *
          weightSeries n (addCycles succ z m) := by
    intro z hz
    have hzs : IsState succ z := (Finset.mem_filter.1 hz).2.1
    rw [reducedTerm, Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : ∀ p, p ∉ Pi → m p = 0 := fun p hp => by
      simpa [multRange, hp] using Fintype.mem_piFinset.1 hm p
    have hmm : ∀ e, m (cyc succ e) * m (cyc succ (other e)) = 0 := fun e => by
      by_cases he : cyc succ e ∈ Pi
      · rw [hm0 _ (hPi e he), mul_zero]
      · rw [hm0 _ he, zero_mul]
    rw [hsgn, weight_addCycles hω hL hzs m hmm, weightSeries_addCycles hPi z m hm0,
      Finset.prod_mul_distrib, qPow_add, qPow_sum]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sigma']
  symm
  refine Finset.sum_nbij' (fun x => addCycles succ x.1 x.2)
    (fun u => ⟨fun e => u e - (if cyc succ e ∈ Pi then cycMin u (cyc succ e) else 0),
      fun p => if p ∈ Pi then cycMin u p else 0⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨z, m⟩ hx
    obtain ⟨hz, hm⟩ := Finset.mem_sigma.1 hx
    obtain ⟨hzb, hzs, hzP, hzN⟩ := Finset.mem_filter.1 hz
    dsimp only at hzb hzs hzP hzN hm ⊢
    have hm' := Fintype.mem_piFinset.1 hm
    have hm0 : ∀ p, p ∉ Pi → m p = 0 := fun p hp => by simpa [multRange, hp] using hm' p
    have hmI : ∀ e, cyc succ e ∈ Pi →
        k + 2 ≤ m (cyc succ e) ∧ z e + z (other e) + m (cyc succ e) ≤ n := fun e he => by
      have h1 := hm' (cyc succ e)
      rw [multRange, if_pos he, Finset.mem_Ico] at h1
      have h2 := Finset.le_sup (f := fun f => z f + z (other f))
        (mem_ends.2 (rfl : cyc succ e = cyc succ e))
      omega
    refine Finset.mem_filter.2 ⟨mem_box.2 ⟨hzs.addCycles m, fun v => ?_⟩, ?_⟩
    · have hl := (mem_box.1 hzb).2 v
      have hv0 : other (v, (0 : Fin 2)) = (v, 1) := rfl
      have hv1 : other (v, (1 : Fin 2)) = (v, 0) := rfl
      simp only [load, addCycles] at hl ⊢
      by_cases h0 : cyc succ (v, 0) ∈ Pi
      · have h1 : cyc succ (v, 1) ∉ Pi := hPi _ h0
        have := (hmI _ h0).2
        rw [hv0] at this
        rw [hm0 _ h1]
        omega
      · rw [hm0 _ h0]
        by_cases h1 : cyc succ (v, 1) ∈ Pi
        · have := (hmI _ h1).2
          rw [hv1] at this
          omega
        · rw [hm0 _ h1]
          omega
    · ext p
      simp only [big, Finset.mem_filter, Finset.mem_univ, true_and, cycMin_addCycles,
        cost_addCycles]
      constructor
      · intro h
        by_contra hp
        rw [hm0 p hp] at h
        rcases hzN p hp with h' | h' <;> omega
      · intro hp
        obtain ⟨e, rfl⟩ : ∃ e, cyc succ e = p := Quotient.mk_surjective p
        rw [sum_ends_eq_zero hPi hm0 hp]
        obtain ⟨h1, h2⟩ := hzP _ hp
        have := (hmI e hp).1
        omega
  · intro u hu
    obtain ⟨hub, hbig⟩ := Finset.mem_filter.1 hu
    obtain ⟨hus, hul⟩ := mem_box.1 hub
    set m : Cyc succ → ℕ := fun p => if p ∈ Pi then cycMin u p else 0
    have hm0 : ∀ p, p ∉ Pi → m p = 0 := fun p hp => if_neg hp
    have hmle : ∀ p, m p ≤ cycMin u p := fun p => by simp only [m]; split <;> omega
    obtain ⟨hzs, hadd⟩ := exists_eq_addCycles hus m hmle
    set z : V × Fin 2 → ℕ := fun e => u e - m (cyc succ e)
    have hmin : ∀ p, cycMin z p + m p = cycMin u p := fun p => by
      rw [← cycMin_addCycles, hadd]
    have hcost : ∀ p, cost z p + ∑ e ∈ ends p, m (cyc succ (other e)) = cost u p := fun p => by
      rw [← cost_addCycles, hadd]
    have hin : ∀ p, p ∈ Pi ↔ k + 2 ≤ cycMin u p ∧ cost u p ≤ k + 1 := fun p => by
      rw [← hbig]; simp [big]
    have hzle : ∀ v, load z v ≤ n := fun v => by
      have := hul v
      simp only [z, load] at this ⊢
      omega
    refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_box.2 ⟨hzs, hzle⟩, hzs, fun p hp => ?_,
      fun p hp => ?_⟩, Fintype.mem_piFinset.2 fun p => ?_⟩
    · dsimp only
      have h1 := hmin p
      have h2 := hcost p
      rw [sum_ends_eq_zero hPi hm0 hp, add_zero] at h2
      simp only [m, if_pos hp] at h1
      exact ⟨by omega, h2 ▸ ((hin p).1 hp).2⟩
    · dsimp only
      have h1 := hmin p
      rw [hm0 p hp, add_zero] at h1
      rw [h1]
      by_cases hadj : ∃ e ∈ ends p, cyc succ (other e) ∈ Pi
      · obtain ⟨e, he, hq⟩ := hadj
        have h3 : cycMin u p ≤ u e := mem_ends.1 he ▸ cycMin_le u e
        have h4 : u (other (other e)) + 1 ≤ cost u (cyc succ (other e)) :=
          Nat.succ_le_succ (Finset.single_le_sum (f := fun f => u (other f))
            (fun _ _ => Nat.zero_le _) (mem_ends.2 rfl))
        rw [other_other] at h4
        have := ((hin _).1 hq).2
        omega
      · have h2 := hcost p
        rw [Finset.sum_eq_zero fun e he => hm0 _ fun h => hadj ⟨e, he, h⟩, add_zero] at h2
        by_contra hcon
        exact hp ((hin p).2 (by omega))
    · show m p ∈ multRange k Pi z n p
      by_cases hp : p ∈ Pi
      · rw [multRange, if_pos hp, Finset.mem_Ico]
        simp only [m, if_pos hp]
        refine ⟨((hin p).1 hp).1, ?_⟩
        have hs : (ends p).sup (fun e => z e + z (other e)) ≤ n - cycMin u p := by
          refine Finset.sup_le fun e he => ?_
          have h1 := load_eq u e
          have h2 := hul e.1
          have h3 : cycMin u p ≤ u e := mem_ends.1 he ▸ cycMin_le u e
          simp only [z, m, mem_ends.1 he, if_pos hp]
          omega
        obtain ⟨e, rfl⟩ : ∃ e, cyc succ e = p := Quotient.mk_surjective p
        have := cycMin_le (succ := succ) u e
        have := load_eq u e
        have := hul e.1
        omega
      · simp [multRange, hp, m]
  · rintro ⟨z, m⟩ hx
    obtain ⟨hz, hm⟩ := Finset.mem_sigma.1 hx
    obtain ⟨-, -, hzP, -⟩ := Finset.mem_filter.1 hz
    have hm' := Fintype.mem_piFinset.1 hm
    have hmeq : ∀ p, (if p ∈ Pi then cycMin (addCycles succ z m) p else 0) = m p := fun p => by
      by_cases hp : p ∈ Pi
      · rw [if_pos hp, cycMin_addCycles, (hzP p hp).1, zero_add]
      · rw [if_neg hp]
        simpa [multRange, hp, eq_comm] using hm' p
    simp only [hmeq]
    congr 1
    funext e
    simp [addCycles]
  · intro u hu
    have hus := (mem_box.1 (Finset.mem_filter.1 hu).1).1
    exact (exists_eq_addCycles hus (fun p => if p ∈ Pi then cycMin u p else 0)
      fun p => by split <;> omega).2

open Classical in
/-- An expansion of the sum over the multiplicities of one circle, with type and offset that
depend only on the values near the circle. -/
theorem exists_uniform_expansion (k : ℕ) (R : ℕ) :
    ∃ T C : ℕ, ∀ (Pi : Finset (Cyc succ)) (p : Cyc succ), p ∈ Pi → ∀ z : V × Fin 2 → ℕ,
      (∀ e ∈ ends p, z e ≤ R ∧ z (other e) ≤ R) → HasExpansion k T C fun n =>
        ∑ m ∈ multRange k Pi z n p, qPow ((m : ℤ) * cost z p) *
          ∏ e ∈ ends p, endFactor Pi z n m e := by
  choose t c h using fun x : Cyc succ × (V × Fin 2 → Fin (R + 1)) =>
    exists_circle_expansion (ends x.1) (fun e => (x.2 e : ℕ)) (fun e => (x.2 (other e) : ℕ)) k
      (k + 2)
  refine ⟨∑ x, (t x).natAbs, ∑ x, (c x).natAbs, fun Pi p hp z hz => ?_⟩
  set x : Cyc succ × (V × Fin 2 → Fin (R + 1)) := (p, fun e => ⟨min (z e) R, by omega⟩)
  refine ((h x).mono le_rfl ?_ ?_).congr fun n _ => ?_
  · exact Int.le_natAbs.trans (Int.ofNat_le.2 (Finset.single_le_sum
      (f := fun x => (t x).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)))
  · exact Int.le_natAbs.trans (Int.ofNat_le.2 (Finset.single_le_sum
      (f := fun x => (c x).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)))
  · have e1 : (ends p).sup (fun e => z e + z (other e)) =
        (ends p).sup fun e => min (z e) R + min (z (other e)) R :=
      Finset.sup_congr rfl fun e he => by have := hz e he; omega
    have e2 : cost z p = ∑ e ∈ ends p, min (z (other e)) R + 1 := by
      rw [cost]
      exact congrArg (· + 1) (Finset.sum_congr rfl fun e he => by have := hz e he; omega)
    rw [multRange, if_pos hp, e1, e2]
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.prod_congr rfl fun e he => ?_)
    have hR : IsRep Pi e := Or.inl ((mem_ends.1 he).symm ▸ hp)
    simp only [endFactor, if_pos hR]
    obtain ⟨h1, h2⟩ := hz e he
    simp only [x, min_eq_left h1, min_eq_left h2]

omit [Fintype V] in
open Classical in
/-- The factor of an end away from the big circles has an expansion. -/
theorem hasExpansion_endFactor (k : ℕ) (Pi : Finset (Cyc succ)) (z : V × Fin 2 → ℕ) {t : ℤ}
    (e : V × Fin 2) (ht : ((load z e.1 : ℕ) : ℤ) + 1 ≤ t) :
    HasExpansion k t 0 fun n => endFactor Pi z n 0 e := by
  have hl := load_eq z e
  have h1 : HasExpansion k t 0 fun n => qp (n - z e) :=
    (hasExpansion_qp_sub k (z e)).mono le_rfl (by omega) le_rfl
  have h2 : HasExpansion k t 0 fun _ => qpInv (z e) :=
    hasExpansion_const (by simpa using vanishBelow_qpInv (z e))
  have h3 : HasExpansion k t 0 fun n =>
      if IsRep Pi e then qpInv (n - (z e + z (other e))) else 1 := by
    by_cases hR : IsRep Pi e
    · simp only [if_pos hR]
      exact (hasExpansion_qpInv_sub k _).mono le_rfl (by omega) le_rfl
    · simp only [if_neg hR]
      exact hasExpansion_const (by simpa using vanishBelow_one le_rfl)
  simpa [endFactor] using (h1.mul h2).mul h3

open Classical in
/-- The contribution of a reduced state has no exponent below its weight. -/
theorem vanishBelow_reducedTerm (hs0 : ∀ u, VanishBelow 0 (sgn u)) (k : ℕ)
    (Pi : Finset (Cyc succ)) (z : V × Fin 2 → ℕ) (n : ℕ) :
    VanishBelow (ω z) (reducedTerm k Pi sgn ω z n) := by
  have hprod : VanishBelow 0 (∏ p, ∑ m ∈ multRange k Pi z n p,
      qPow ((m : ℤ) * cost z p) * ∏ e ∈ ends p, endFactor Pi z n m e) := by
    refine vanishBelow_prod fun p _ => vanishBelow_sum fun m _ => ?_
    refine ((vanishBelow_qPow (d := 0) (by positivity)).mul (vanishBelow_prod (s := ends p)
      fun e _ => ?_)).mono (by simp)
    refine (((vanishBelow_qp _).mul (vanishBelow_qpInv _)).mul (e := 0) ?_).mono (by simp)
    split
    · exact vanishBelow_qpInv _
    · exact vanishBelow_one le_rfl
  simpa [reducedTerm] using ((hs0 z).mul (vanishBelow_qPow (le_refl (ω z)))).mul hprod

open Classical in
/-- **Stability of a centred state sum.** For an adequate system of circles, a weight equal to
half the quadratic part plus a quarter of a linear form with value `4` on each circle, and a sign
unchanged by adding circles, the sum over the states with loads at most `n` of the sign, `q` to
the weight and the `q`-factors is `k`-stable for every `k`. -/
theorem isKStable_centredSum (hA : IsAdequate succ)
    (hω : ∀ u, IsState succ u → 4 * ω u = 2 * (pairing succ u : ℤ) + L u)
    (hL : ∀ p : Cyc succ, L (circleState p) = 4) (hsgn : ∀ z m, sgn (addCycles succ z m) = sgn z)
    (hs0 : ∀ u, VanishBelow 0 (sgn u)) (k : ℕ) :
    IsKStable k fun n => ∑ u ∈ box succ n, sgn u * qPow (ω u) * weightSeries n u := by
  refine IsKStable.congr (f := fun n => ∑ Pi ∈ (Finset.univ : Finset (Finset (Cyc succ))),
    ∑ u ∈ (box succ n).filter (fun u => big succ k u = Pi), sgn u * qPow (ω u) * weightSeries n u)
    (isKStable_sum _ fun Pi _ => ?_) (Filter.Eventually.of_forall fun n =>
      (Finset.sum_fiberwise _ (big succ k) _).symm)
  by_cases hPi : IsDisjointSet Pi
  swap
  · refine IsKStable.congr (f := fun _ => 0) (HasExpansion.isKStable (t := 0) (C := 0)
      hasExpansion_zero) (Filter.Eventually.of_forall fun n => Finset.sum_eq_zero fun u hu => ?_)
    exact absurd ((Finset.mem_filter.1 hu).2 ▸ isDisjointSet_big k u) hPi
  refine IsKStable.congr ?_
    (Filter.Eventually.of_forall fun n => sum_big_eq hω hL hsgn k hPi n)
  obtain ⟨B₁, hB₁⟩ := exists_weight_bound hA hω hL (k + 2)
  obtain ⟨T₀, C₀, hTC⟩ := exists_uniform_expansion (succ := succ) k ((orderOf succ + 1) * (k + 1))
  set Z := {z : V × Fin 2 → ℕ // IsReduced k Pi z}
  set sz : (V × Fin 2 → ℕ) → ℕ := fun z => Finset.univ.sup (load z)
  set B : ℤ := max B₁ (-ω fun _ => 0)
  have hgrow : ∀ z : Z, ((k : ℤ) + 2) * sz z.1 - B ≤ ω z.1 := by
    rintro ⟨z, hzs, hzP, hzN⟩
    rcases isEmpty_or_nonempty V with hV | hV
    · have : z = fun _ => 0 := funext fun e => hV.elim e.1
      subst this
      have := le_max_right B₁ (-ω fun _ => 0)
      simp only [sz, B, Finset.univ_eq_empty, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero,
        mul_zero]
      omega
    · obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (load z)
      have h := hB₁ z hzs (fun p => by
        by_cases hp : p ∈ Pi
        · exact Or.inl (by rw [(hzP p hp).1]; omega)
        · exact hzN p hp) v
      simp only [sz]
      rw [hv]
      push_cast at h
      have := le_max_left B₁ (-ω fun _ => 0)
      omega
  set Cn : ℕ := Fintype.card (Cyc succ) * C₀
  have hsub : IsKStable k fun n =>
      ∑ z ∈ ((box succ n).subtype (IsReduced k Pi)), reducedTerm k Pi sgn ω z.1 n := by
    refine isKStable_family (fun z : Z => (sz z.1 : ℤ) + T₀ + 1) (fun z => ω z.1 - Cn)
      (fun z => reducedTerm k Pi sgn ω z.1) (B + Cn + (k + 1) * (T₀ + 1)) 0 ?_
      (fun z => by positivity) (fun z => ?_) (fun N => ?_) _ (fun n z hz => ?_)
      (fun n z _ _ => (vanishBelow_reducedTerm hs0 k Pi z.1 n).mono (by omega))
    · rintro ⟨z, hzs, hzP, hzN⟩
      simp only [neg_sub]
      have h1 : HasExpansion k ((sz z : ℤ) + T₀ + 1) (-ω z) fun _ => sgn z * qPow (ω z) :=
        hasExpansion_const (by simpa using (hs0 z).mul (vanishBelow_qPow (le_refl (ω z))))
      have h2 := hasExpansion_prod (k := k) (t := (sz z : ℤ) + T₀ + 1) (Finset.univ : Finset (Cyc succ))
        (c := fun _ => (C₀ : ℤ)) (F := fun p n => ∑ m ∈ multRange k Pi z n p,
          qPow ((m : ℤ) * cost z p) * ∏ e ∈ ends p, endFactor Pi z n m e) fun p _ => ?_
      · refine (h1.mul h2).mono le_rfl le_rfl (le_of_eq ?_) |>.congr fun n _ => rfl
        simp [Cn]
        ring
      by_cases hp : p ∈ Pi
      · refine (hTC Pi p hp z fun e he => ?_).mono le_rfl (by omega) le_rfl
        obtain ⟨h0, hc⟩ := hzP p hp
        have h3 : z (other e) ≤ cost z p :=
          (Finset.single_le_sum (f := fun f => z (other f)) (fun _ _ => Nat.zero_le _) he).trans
            (Nat.le_succ _)
        have h4 : z e ≤ orderOf succ * cost z p := by
          have := le_of_cycMin_eq_zero (e := e) hzs (by rw [mem_ends.1 he]; exact h0)
          rwa [mem_ends.1 he] at this
        constructor <;> nlinarith
      · have h5 := hasExpansion_prod (k := k) (t := (sz z : ℤ) + T₀ + 1) (ends p)
          (c := fun _ => (0 : ℤ)) (F := fun e n => endFactor Pi z n 0 e) fun e _ =>
            hasExpansion_endFactor k Pi z e (by
              have := Finset.le_sup (f := load z) (Finset.mem_univ e.1)
              simp only [sz]
              omega)
        refine (h5.mono le_rfl le_rfl (by simp)).congr fun n _ => ?_
        simp [multRange, hp, qPow_zero]
    · have := hgrow z
      have : (0 : ℤ) ≤ sz z.1 := Int.natCast_nonneg _
      linarith
    · refine Set.Finite.subset (((box succ (N + B + Cn + k * (T₀ + 1)).toNat).finite_toSet).preimage
        (Set.injOn_of_injective Subtype.val_injective)) fun z hz => ?_
      refine Finset.mem_coe.2 (mem_box.2 ⟨z.2.1, fun v => ?_⟩)
      have h1 := hgrow z
      have h2 := Finset.le_sup (f := load z.1) (Finset.mem_univ v)
      replace hz : ω z.1 - (Cn : ℤ) - k * ((sz z.1 : ℤ) + T₀ + 1) < N := hz
      simp only [sz] at h1 hz
      have h3 : ((Finset.univ.sup (load z.1) : ℕ) : ℤ) < N + B + Cn + k * (T₀ + 1) := by
        nlinarith [Int.natCast_nonneg (Finset.univ.sup (load z.1))]
      omega
    · refine Finset.mem_subtype.2 (mem_box.2 ⟨z.2.1, fun v => ?_⟩)
      have h2 := Finset.le_sup (f := load z.1) (Finset.mem_univ v)
      simp only [sz] at hz
      omega
  exact hsub.congr (Filter.Eventually.of_forall fun n =>
    (Finset.sum_subtype_eq_sum_filter fun z => reducedTerm k Pi sgn ω z n).symm)

end Centred

end ColoredJones.Tail
