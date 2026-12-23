/-
Centred states on the circles of an adequate state: weights and their growth.
-/
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centred states

Let `V` be a finite set of crossings.  Each crossing has two incoming ends, the elements of
`V × Fin 2`, and a permutation `succ` takes an incoming end to the next one along its circle; the
circles are the cycles of `succ`, and adequacy says that the two ends at a crossing lie on
different circles.  A centred state gives a natural number to each end so that at each crossing
the incoming and the outgoing values have the same sum.  Its weight is half of
`∑ e, u e * u (succ (other e))` plus a quarter of a linear form with value `4` on each circle.

Adding multiples of circles changes the weight by an explicit amount
(`pairing_addCycles`), and the weight grows at least like `k + 2` times the largest load at a
crossing away from the circles of small cost (`exists_weight_bound`).
-/

open Finset

namespace ColoredJones.Tail.Centred

variable {V : Type*}

/-- The other incoming end at the same crossing. -/
def other (e : V × Fin 2) : V × Fin 2 := (e.1, e.2.rev)

/-- The other end of the other end is the end. -/
theorem other_other (e : V × Fin 2) : other (other e) = e := by simp [other]

/-- Exchanging the two ends at each crossing, as a permutation. -/
def otherEquiv : Equiv.Perm (V × Fin 2) :=
  ⟨other, other, other_other, other_other⟩

variable (succ : Equiv.Perm (V × Fin 2))

/-- No circle passes twice through one crossing. -/
def IsAdequate : Prop := ∀ v : V, ¬ succ.SameCycle (v, 0) (v, 1)

/-- The circles: the cycles of `succ`. -/
def Cyc : Type _ := Quotient (Equiv.Perm.SameCycle.setoid succ)

/-- The circle through an end. -/
def cyc (e : V × Fin 2) : Cyc succ := Quotient.mk _ e

noncomputable instance : DecidableEq (Cyc succ) := Classical.decEq _

noncomputable instance [Fintype V] : Fintype (Cyc succ) :=
  Fintype.ofSurjective (cyc succ) Quotient.mk_surjective

/-- An end and the next one lie on one circle. -/
theorem cyc_succ (e : V × Fin 2) : cyc succ (succ e) = cyc succ e :=
  Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left)

variable {succ}

/-- The two ends at one crossing lie on different circles. -/
theorem IsAdequate.cyc_other_ne (h : IsAdequate succ) (e : V × Fin 2) :
    cyc succ (other e) ≠ cyc succ e := by
  obtain ⟨v, i⟩ := e
  intro he
  have he' : succ.SameCycle (other (v, i)) (v, i) := Quotient.exact he
  fin_cases i
  · exact h v he'.symm
  · exact h v he'

/-- The load of a crossing. -/
def load (u : V × Fin 2 → ℕ) (v : V) : ℕ := u (v, 0) + u (v, 1)

/-- The load of a crossing is the sum over its two ends. -/
theorem load_eq (u : V × Fin 2 → ℕ) (e : V × Fin 2) : load u e.1 = u e + u (other e) := by
  obtain ⟨v, i⟩ := e
  fin_cases i <;> simp [load, other, add_comm]

variable (succ)

/-- A centred state: incoming and outgoing values balance at every crossing. -/
def IsState (u : V × Fin 2 → ℕ) : Prop :=
  ∀ e, u e + u (other e) = u (succ e) + u (succ (other e))

/-- Adding a multiple of each circle. -/
def addCycles (z : V × Fin 2 → ℕ) (m : Cyc succ → ℕ) : V × Fin 2 → ℕ :=
  fun e => z e + m (cyc succ e)

variable {succ}

/-- Adding circles preserves states. -/
theorem IsState.addCycles {z : V × Fin 2 → ℕ} (hz : IsState succ z) (m : Cyc succ → ℕ) :
    IsState succ (addCycles succ z m) := fun e => by
  simp only [Centred.addCycles, cyc_succ]
  have := hz e
  omega

variable [Fintype V]

/-- Twice the quadratic part of the weight: the sum over the angles of the mixed type. -/
def pairing (succ : Equiv.Perm (V × Fin 2)) (u : V × Fin 2 → ℕ) : ℕ :=
  ∑ e, u e * u (succ (other e))

/-- The ends on a circle. -/
noncomputable def ends (p : Cyc succ) : Finset (V × Fin 2) :=
  Finset.univ.filter fun e => cyc succ e = p

/-- An end belongs to the circle it lies on. -/
theorem mem_ends {p : Cyc succ} {e : V × Fin 2} : e ∈ ends p ↔ cyc succ e = p := by simp [ends]

/-- Every circle has an end. -/
theorem ends_nonempty (p : Cyc succ) : (ends p).Nonempty := by
  obtain ⟨e, rfl⟩ := Quotient.mk_surjective p
  exact ⟨e, mem_ends.2 rfl⟩

/-- The cost of a circle: one more than the sum of the values entering it from the side. -/
noncomputable def cost (u : V × Fin 2 → ℕ) (p : Cyc succ) : ℕ := ∑ e ∈ ends p, u (other e) + 1

/-- The least value on a circle. -/
noncomputable def cycMin (u : V × Fin 2 → ℕ) (p : Cyc succ) : ℕ :=
  (ends p).inf' (ends_nonempty p) u

/-- The minimum of a circle is at most each of its values. -/
theorem cycMin_le (u : V × Fin 2 → ℕ) (e : V × Fin 2) : cycMin u (cyc succ e) ≤ u e :=
  Finset.inf'_le _ (mem_ends.2 rfl)

/-- The minimum of a circle is attained. -/
theorem exists_eq_cycMin (u : V × Fin 2 → ℕ) (p : Cyc succ) :
    ∃ e, cyc succ e = p ∧ u e = cycMin u p := by
  obtain ⟨e, he, h⟩ := (ends p).exists_mem_eq_inf' (ends_nonempty p) u
  exact ⟨e, mem_ends.1 he, h.symm⟩

/-- Adding a constant to each circle adds it to the minima. -/
theorem cycMin_addCycles (z : V × Fin 2 → ℕ) (m : Cyc succ → ℕ) (p : Cyc succ) :
    cycMin (addCycles succ z m) p = cycMin z p + m p := by
  obtain ⟨e, rfl, he⟩ := exists_eq_cycMin z p
  refine le_antisymm ((cycMin_le _ e).trans (by simp [addCycles, he])) ?_
  obtain ⟨f, hf, hfe⟩ := exists_eq_cycMin (addCycles succ z m) (cyc succ e)
  have := cycMin_le (succ := succ) z f
  rw [hf] at this
  rw [← hfe, addCycles, hf]
  omega

/-- A state minus its least values on the circles is again a state. -/
theorem isState_sub_cycMin {u : V × Fin 2 → ℕ} (hu : IsState succ u) :
    IsState succ fun e => u e - cycMin u (cyc succ e) := fun e => by
  have h1 := cycMin_le (succ := succ) u e
  have h2 := cycMin_le (succ := succ) u (other e)
  have h3 := cycMin_le (succ := succ) u (succ e)
  have h4 := cycMin_le (succ := succ) u (succ (other e))
  have := hu e
  simp only [cyc_succ] at h3 h4 ⊢
  omega

/-- A sum over circles of a sum over their ends is a sum over all ends. -/
theorem sum_ends {M : Type*} [AddCommMonoid M] (f : Cyc succ → V × Fin 2 → M) :
    ∑ p, ∑ e ∈ ends p, f p e = ∑ e, f (cyc succ e) e := by
  rw [← Finset.sum_fiberwise Finset.univ (cyc succ) fun e => f (cyc succ e) e]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e he => ?_
  rw [mem_ends.1 he]

/-- The weighted costs as a sum over ends. -/
theorem sum_mul_cost (z : V × Fin 2 → ℕ) (m : Cyc succ → ℕ) :
    ∑ p, m p * cost z p = ∑ e, m (cyc succ e) * z (other e) + ∑ p, m p := by
  simp only [cost, mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
  rw [sum_ends fun p e => m p * z (other e)]

/-- The quadratic part of the weight of a state plus multiples of circles. -/
theorem pairing_addCycles {z : V × Fin 2 → ℕ} (hz : IsState succ z) (m : Cyc succ → ℕ) :
    pairing succ (addCycles succ z m) + 2 * ∑ p, m p =
      pairing succ z + 2 * ∑ p, m p * cost z p +
        ∑ e, m (cyc succ e) * m (cyc succ (other e)) := by
  have h1 : ∑ e, z e * m (cyc succ (other e)) = ∑ e, m (cyc succ e) * z (other e) :=
    Fintype.sum_equiv otherEquiv _ _ fun e => by
      show _ = m (cyc succ (other e)) * z (other (other e))
      rw [other_other, mul_comm]
  have h2 : ∑ e, m (cyc succ e) * z (succ e) = ∑ e, m (cyc succ e) * z e :=
    Fintype.sum_equiv succ _ _ fun e => by rw [cyc_succ]
  have h3 : ∑ e, m (cyc succ e) * z (succ e) + ∑ e, m (cyc succ e) * z (succ (other e)) =
      ∑ e, m (cyc succ e) * z e + ∑ e, m (cyc succ e) * z (other e) := by
    simp only [← Finset.sum_add_distrib, ← mul_add, hz _]
  have h4 : pairing succ (addCycles succ z m) = pairing succ z +
      ∑ e, z e * m (cyc succ (other e)) + ∑ e, m (cyc succ e) * z (succ (other e)) +
      ∑ e, m (cyc succ e) * m (cyc succ (other e)) := by
    simp only [pairing, addCycles, cyc_succ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [sum_mul_cost]
  omega

/-- The cost of a circle of a state plus multiples of circles. -/
theorem cost_addCycles (z : V × Fin 2 → ℕ) (m : Cyc succ → ℕ) (p : Cyc succ) :
    cost (addCycles succ z m) p = cost z p + ∑ e ∈ ends p, m (cyc succ (other e)) := by
  simp only [cost, addCycles, Finset.sum_add_distrib]
  omega

/-- The largest value of a state with a zero on every circle is bounded by the square root of the
quadratic part, up to the order of `succ`. -/
theorem sq_le_pairing {r : V × Fin 2 → ℕ} (hr : IsState succ r) (hzero : ∀ p : Cyc succ, cycMin r p = 0)
    (e : V × Fin 2) : r e ^ 2 ≤ orderOf succ ^ 2 * pairing succ r := by
  obtain ⟨e', he', hz⟩ := exists_eq_cycMin r (cyc succ e)
  rw [hzero] at hz
  have hs : succ.SameCycle e e' := (Quotient.exact he'.symm :)
  obtain ⟨i, hi, hie⟩ := hs.exists_pow_eq'
  set D := Nat.sqrt (pairing succ r)
  have hdrop : ∀ f, r f ≤ r (succ f) + D := by
    intro f
    rcases le_or_gt (r f) (r (succ f)) with h | h
    · omega
    · have h1 := hr f
      have h2 : (r f - r (succ f)) * (r f - r (succ f)) ≤ r f * r (succ (other f)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h3 : r f * r (succ (other f)) ≤ pairing succ r :=
        Finset.single_le_sum (f := fun e => r e * r (succ (other e))) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ f)
      have := Nat.le_sqrt.2 (h2.trans h3)
      omega
  have hpow : ∀ l : ℕ, r e ≤ r ((succ ^ l) e) + l * D := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      have := hdrop ((succ ^ l) e)
      rw [pow_succ', Equiv.Perm.mul_apply, add_mul, one_mul]
      omega
  have h := hpow i
  rw [hie, hz, zero_add] at h
  have h' : r e ≤ orderOf succ * D := h.trans (Nat.mul_le_mul_right _ hi.le)
  calc r e ^ 2 ≤ (orderOf succ * D) ^ 2 := Nat.pow_le_pow_left h' 2
    _ ≤ orderOf succ ^ 2 * pairing succ r := by
      rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.sqrt_le' _)

/-- On a circle with a zero the values are bounded by its cost. -/
theorem le_of_cycMin_eq_zero {z : V × Fin 2 → ℕ} (hz : IsState succ z) {e : V × Fin 2}
    (h0 : cycMin z (cyc succ e) = 0) : z e ≤ orderOf succ * cost z (cyc succ e) := by
  obtain ⟨e', he', hze⟩ := exists_eq_cycMin z (cyc succ e)
  rw [h0] at hze
  have hs : succ.SameCycle e' e := (Quotient.exact he' :)
  obtain ⟨i, hi, hie⟩ := hs.exists_pow_eq'
  have hcyc : ∀ l : ℕ, cyc succ ((succ ^ l) e') = cyc succ e := by
    intro l
    induction l with
    | zero => simpa using he'
    | succ l ih => rw [pow_succ', Equiv.Perm.mul_apply, cyc_succ, ih]
  have hpow : ∀ l : ℕ, z ((succ ^ l) e') ≤ l * cost z (cyc succ e) := by
    intro l
    induction l with
    | zero => simp [hze]
    | succ l ih =>
      have h1 := hz ((succ ^ l) e')
      have h2 : z (other ((succ ^ l) e')) ≤ cost z (cyc succ e) :=
        (Finset.single_le_sum (f := fun f => z (other f)) (fun _ _ => Nat.zero_le _)
          (mem_ends.2 (hcyc l))).trans (Nat.le_succ _)
      rw [pow_succ', Equiv.Perm.mul_apply, add_mul, one_mul]
      omega
  have h := hpow i
  rw [hie] at h
  exact h.trans (Nat.mul_le_mul_right _ hi.le)

/-- A linear form commutes with natural multiples. -/
theorem map_natMul {W : Type*} (L : (W → ℕ) →+ ℤ) (n : ℕ) (x : W → ℕ) :
    L (n • x) = (n : ℤ) * L x := by
  induction n with
  | zero => rw [zero_smul, map_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [add_smul, one_smul, map_add, ih]
    push_cast
    ring

/-- A linear form on `V × Fin 2 → ℕ` is bounded by the largest value of its argument. -/
theorem exists_linear_bound (L : (V × Fin 2 → ℕ) →+ ℤ) :
    ∃ Λ : ℕ, ∀ (u : V × Fin 2 → ℕ) (A : ℕ), (∀ e, u e ≤ A) → -((Λ * A : ℕ) : ℤ) ≤ L u := by
  classical
  refine ⟨∑ e, (L (Pi.single e 1)).natAbs, fun u A hA => ?_⟩
  have hu : u = ∑ e, u e • Pi.single e 1 := by
    funext f
    rw [Finset.sum_apply, Finset.sum_eq_single f (fun e _ he => by simp [he.symm])
      (fun h => absurd (Finset.mem_univ f) h)]
    simp
  conv_rhs => rw [hu, map_sum]
  simp only [map_natMul]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have h1 : (u e : ℤ) * |L (Pi.single e 1)| ≤ A * |L (Pi.single e 1)| :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hA e) (abs_nonneg _)
  have h2 : (u e : ℤ) * -|L (Pi.single e 1)| ≤ u e * L (Pi.single e 1) :=
    mul_le_mul_of_nonneg_left (neg_abs_le _) (Int.natCast_nonneg _)
  linarith

open Classical in
/-- The indicator of a circle. -/
noncomputable def circleState (p : Cyc succ) : V × Fin 2 → ℕ :=
  fun e => if cyc succ e = p then 1 else 0

/-- A linear form with a fixed value on every circle, on a state plus multiples of circles. -/
theorem map_addCycles (L : (V × Fin 2 → ℕ) →+ ℤ) {a : ℤ}
    (hL : ∀ p : Cyc succ, L (circleState p) = a) (z : V × Fin 2 → ℕ) (m : Cyc succ → ℕ) :
    L (addCycles succ z m) = L z + a * ∑ p, (m p : ℤ) := by
  have h : addCycles succ z m = z + ∑ p, m p • circleState p := by
    funext e
    simp only [addCycles, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, circleState]
    rw [Finset.sum_eq_single (cyc succ e) (fun p _ hp => by simp [Ne.symm hp])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  rw [h, map_add, map_sum, Finset.mul_sum]
  simp only [map_natMul, hL, mul_comm]

variable {L : (V × Fin 2 → ℕ) →+ ℤ} {ω : (V × Fin 2 → ℕ) → ℤ}

/-- The weight of a state plus multiples of pairwise disjoint circles. -/
theorem weight_addCycles (hω : ∀ u, IsState succ u → 4 * ω u = 2 * (pairing succ u : ℤ) + L u)
    (hL : ∀ p : Cyc succ, L (circleState p) = 4) {z : V × Fin 2 → ℕ} (hz : IsState succ z)
    (m : Cyc succ → ℕ) (hm : ∀ e, m (cyc succ e) * m (cyc succ (other e)) = 0) :
    ω (addCycles succ z m) = ω z + ∑ p, (m p : ℤ) * cost z p := by
  have h1 := hω _ (hz.addCycles m)
  have h2 := hω _ hz
  have h3 : ((pairing succ (addCycles succ z m) : ℤ)) + 2 * ∑ p, (m p : ℤ) =
      pairing succ z + 2 * ∑ p, (m p : ℤ) * cost z p +
        ∑ e, ((m (cyc succ e) * m (cyc succ (other e)) : ℕ) : ℤ) := by
    exact_mod_cast pairing_addCycles hz m
  rw [map_addCycles L hL] at h1
  simp only [hm, Nat.cast_zero, Finset.sum_const_zero, add_zero] at h3
  linarith

/-- **Growth of the weight.** If every circle has least value below `M` or cost at least `M`,
the weight is at least `M` times the load of any crossing, up to a constant. -/
theorem exists_weight_bound (hA : IsAdequate succ)
    (hω : ∀ u, IsState succ u → 4 * ω u = 2 * (pairing succ u : ℤ) + L u)
    (hL : ∀ p : Cyc succ, L (circleState p) = 4) (M : ℕ) :
    ∃ B : ℤ, ∀ z, IsState succ z → (∀ p : Cyc succ, cycMin z p < M ∨ M ≤ cost z p) →
      ∀ v, (M : ℤ) * load z v - B ≤ ω z := by
  classical
  obtain ⟨Λ, hΛ⟩ := exists_linear_bound L
  refine ⟨(orderOf succ : ℤ) ^ 2 * (Λ + 4 * M) ^ 2 + 2 * (M : ℤ) ^ 2, fun z hz hcond v => ?_⟩
  set r : V × Fin 2 → ℕ := fun e => z e - cycMin z (cyc succ e)
  set m : Cyc succ → ℕ := cycMin z
  have hzr : z = addCycles succ r m := by
    funext e
    simp only [addCycles, r, m]
    have := cycMin_le (succ := succ) z e
    omega
  have hr : IsState succ r := isState_sub_cycMin hz
  have hr0 : ∀ p : Cyc succ, cycMin r p = 0 := by
    intro p
    have := cycMin_addCycles r m p
    rw [← hzr] at this
    simp only [m] at this
    omega
  have : Nonempty (V × Fin 2) := ⟨(v, 0)⟩
  obtain ⟨e₀, he₀⟩ := Finite.exists_max r
  set A := r e₀
  have hB : A ^ 2 ≤ orderOf succ ^ 2 * pairing succ r := sq_le_pairing hr hr0 e₀
  have hLr := hΛ r A he₀
  set p := cyc succ (v, 0)
  set q := cyc succ (v, 1)
  have hload : load z v = r (v, 0) + r (v, 1) + m p + m q := by
    rw [hzr, load, addCycles, addCycles]
    ring
  set S := ∑ e, m (cyc succ e) * m (cyc succ (other e))
  set T := 2 * ∑ a, m a * cost r a + S
  have hT : 2 * M * (m p + m q) ≤ T + 4 * M ^ 2 := by
    have key : ∀ (i : Fin 2), M ≤ m (cyc succ (v, i)) →
        2 * (m (cyc succ (v, i)) * cost z (cyc succ (v, i))) ≤ T := by
      intro i _
      set a := cyc succ (v, i)
      have h1 : m a * cost r a ≤ ∑ b, m b * cost r b :=
        Finset.single_le_sum (f := fun b => m b * cost r b) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)
      have h2 : cost z a = cost r a + ∑ e ∈ ends a, m (cyc succ (other e)) := by
        conv_lhs => rw [hzr]
        exact cost_addCycles r m a
      have h3 : 2 * (m a * ∑ e ∈ ends a, m (cyc succ (other e))) ≤ S := by
        have ha : m a * ∑ e ∈ ends a, m (cyc succ (other e)) =
            ∑ e ∈ ends a, m (cyc succ e) * m (cyc succ (other e)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e he => by rw [mem_ends.1 he]
        have hb : ∑ e ∈ ends a, m (cyc succ e) * m (cyc succ (other e)) =
            ∑ e ∈ (ends a).image other, m (cyc succ e) * m (cyc succ (other e)) := by
          rw [Finset.sum_image fun x _ y _ h => by simpa [other_other] using congrArg other h]
          exact Finset.sum_congr rfl fun e _ => by rw [other_other, mul_comm]
        have hd : Disjoint (ends a) ((ends a).image other) := by
          rw [Finset.disjoint_left]
          intro e he he'
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he'
          exact hA.cyc_other_ne f ((mem_ends.1 he).trans (mem_ends.1 hf).symm)
        rw [ha, two_mul]
        conv_lhs => arg 2; rw [hb]
        rw [← Finset.sum_union hd]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [h2, mul_add]
      omega
    have hpq : 2 * (m p * m q) ≤ T := by
      have h := Finset.sum_le_sum_of_subset (f := fun e => m (cyc succ e) * m (cyc succ (other e)))
        (Finset.subset_univ ({(v, 0), (v, 1)} : Finset (V × Fin 2)))
      rw [Finset.sum_pair (by simp), show other (v, (0 : Fin 2)) = (v, 1) from rfl,
        show other (v, (1 : Fin 2)) = (v, 0) from rfl, mul_comm (m (cyc succ (v, 1)))] at h
      change m p * m q + m p * m q ≤ S at h
      simp only [T]
      omega
    rcases le_or_gt M (m p) with hp | hp <;> rcases le_or_gt M (m q) with hq | hq
    · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hp
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hq
      rw [ha, hb] at hpq ⊢
      nlinarith
    · have hc : M ≤ cost z p := (hcond p).resolve_left (not_lt.2 hp)
      nlinarith [key 0 hp, Nat.mul_le_mul_left (m p) hc]
    · have hc : M ≤ cost z q := (hcond q).resolve_left (not_lt.2 hq)
      nlinarith [key 1 hq, Nat.mul_le_mul_left (m q) hc]
    · nlinarith
  have hω2 : 4 * ω z = 2 * (pairing succ r : ℤ) + L r + 2 * (T : ℤ) := by
    rw [hω z hz, hzr, map_addCycles L hL]
    have h3 : ((pairing succ (addCycles succ r m) : ℤ)) + 2 * ∑ a, (m a : ℤ) =
        pairing succ r + 2 * ∑ a, (m a : ℤ) * cost r a + (S : ℤ) := by
      exact_mod_cast pairing_addCycles hr m
    simp only [T]
    push_cast
    linarith
  have hTz : 2 * (M : ℤ) * ((m p : ℤ) + m q) ≤ T + 4 * (M : ℤ) ^ 2 := by exact_mod_cast hT
  have hBz : (A : ℤ) ^ 2 ≤ (orderOf succ : ℤ) ^ 2 * pairing succ r := by exact_mod_cast hB
  have hload' : (load z v : ℤ) ≤ 2 * A + m p + m q := by
    rw [hload]; have := he₀ (v, 0); have := he₀ (v, 1); push_cast; omega
  set K : ℤ := (orderOf succ : ℤ)
  set b : ℤ := (Λ : ℤ) + 4 * M
  have hK : 1 ≤ K := by
    have := orderOf_pos succ
    omega
  have hJ : -(K ^ 2 * b ^ 2) ≤ (pairing succ r : ℤ) - b * A := by
    by_contra hlt
    have h6 := mul_lt_mul_of_pos_left (not_le.1 hlt) (show (0 : ℤ) < K ^ 2 by positivity)
    have h7 : (0 : ℤ) ≤ K ^ 2 * b * A :=
      mul_nonneg (mul_nonneg (sq_nonneg K) (by positivity)) (Int.natCast_nonneg A)
    nlinarith [sq_nonneg ((A : ℤ) - K ^ 2 * b)]
  have hLr' : -((Λ : ℤ) * A) ≤ L r := by exact_mod_cast hLr
  have h5 := mul_le_mul_of_nonneg_left hload' (show (0 : ℤ) ≤ 2 * M by positivity)
  nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg b)]

end ColoredJones.Tail.Centred
