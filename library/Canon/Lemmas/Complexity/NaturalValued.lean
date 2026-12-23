import Canon.Complexity.BQP
import Canon.Lemmas.Complexity.CircuitAcceptance.Basics
import Canon.Lemmas.Complexity.PolyTime.NatDiv
import Canon.Lemmas.Complexity.PolyTime.RawCircuit
import Canon.Lemmas.Quantum.Register.Measure

/-!
# The numbers of ancillary and garbage qubits in BQP

`Complexity.InBQP` takes the numbers `a(n)` of ancillary qubits and `g(n)` of garbage qubits among
the polynomials with natural values, such as `n (n + 1) / 2`. `Complexity.InBQP.SolvedWith`, in
terms of which the promise problems in BQP are defined, takes them among the polynomials with
natural coefficients. The second form implies the first. The first implies the second for every
problem whose answers on inputs of length `n` have a length `m(n)` given by a polynomial with
integer coefficients, as for all promise problems, where `m = 1`: the steps of the circuits that
do not fit into the register are removed, which a machine does in polynomial time, and further
idle qubits join the ancillary qubits and the garbage.

## Main results

* `Quantum.Register.measureProb_place_zero`: a matrix on the first qubits of a larger register
  gives every event on these qubits the same probability as on its own register.
* `Complexity.InBQP.SolvedWith.inBQP`: polynomials with natural coefficients are enough for a
  problem to be in BQP.
* `Complexity.inFP_filter_fits`: removing the steps that do not fit keeps a family of circuits
  uniform.
* `Complexity.InBQP.SolvedWith.of_natural_values`: from polynomials with natural values to
  polynomials with natural coefficients.
* `Complexity.InBQP.solvedWith`: the case of the problems in BQP.
-/

namespace Quantum.Register

/-- A matrix on the first qubits of a larger register gives an event the probability that the
matrix gives, on its own register, to the outcomes that the event allows when the other qubits keep
their values. -/
theorem measureProb_place_zero {w W : ℕ} (U : Matrix (Fin w → Bool) (Fin w → Bool) ℂ)
    (hW : 0 + w ≤ W) (x : Fin W → Bool) (A : Set (Fin W → Bool)) :
    measureProb (place U W 0 hW) x A = measureProb U (window hW x) {u | splice 0 x u ∈ A} := by
  classical
  have hsum (y : Fin W → Bool) : A.indicator (fun y => Complex.normSq (place U W 0 hW y x)) y =
      if ∀ i : Fin W, (i : ℕ) < 0 ∨ 0 + w ≤ (i : ℕ) → x i = y i then
        (if y ∈ A then Complex.normSq (U (window hW y) (window hW x)) else 0)
      else 0 := by
    have e : (∀ i : Fin W, (i : ℕ) < 0 ∨ 0 + w ≤ (i : ℕ) → y i = x i) ↔
        ∀ i : Fin W, (i : ℕ) < 0 ∨ 0 + w ≤ (i : ℕ) → x i = y i := by
      simp only [eq_comm]
    rw [Set.indicator_apply, place_apply, if_congr e rfl rfl]
    split_ifs <;> simp
  unfold measureProb
  rw [Finset.sum_congr rfl fun y _ => hsum y, sum_agree hW]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Set.indicator_apply, window_splice]
  rfl

end Quantum.Register

namespace Complexity

open Quantum Quantum.Register

variable {N : ℕ} {G : Fin N → Gate} {R : List Bool → List Bool → Prop}

/-- A polynomial with natural coefficients is a polynomial with natural values. -/
theorem natCast_eval_eq (p : Polynomial ℕ) (n : ℕ) :
    ((p.eval n : ℕ) : ℚ) = (p.map (Nat.castRingHom ℚ)).eval (n : ℚ) := by
  simp

/-- A problem that is solved with probability at least `3/4`, the numbers of ancillary and garbage
qubits being polynomials with natural coefficients, is in BQP. -/
theorem InBQP.SolvedWith.inBQP (h : InBQP.SolvedWith G (1 - 1 / 4) R) : InBQP G R := by
  obtain ⟨a, g, δ, hg, hδ, hR⟩ := h
  exact ⟨fun n => a.eval n, fun n => g.eval n, fun n => n + a.eval n - g.eval n, _, _, δ,
    natCast_eval_eq a, natCast_eval_eq g, fun n => (Nat.sub_add_cancel (hg n)).symm, hδ,
    fun x => (by norm_num : (3 / 4 : ℝ) = 1 - 1 / 4).trans_le (hR x)⟩

/-- A circuit on `w` qubits, on a register with `W ≥ w` qubits, is its matrix placed on the first
`w` qubits. -/
theorem circuitMatrix_eq_place_of_fits (G : Fin N → Gate) {w W : ℕ} (hW : 0 + w ≤ W)
    (c : List (Fin N × ℕ)) (hc : ∀ s ∈ c, s.2 + (G s.1).1 ≤ w) :
    circuitMatrix G W c = place (circuitMatrix G w c) W 0 hW := by
  induction c with
  | nil => exact (place_one hW).symm
  | cons s c ih =>
    have h₁ : s.2 + (G s.1).1 ≤ w := hc s List.mem_cons_self
    have h₂ : s.2 + (G s.1).1 ≤ W := by omega
    change circuitMatrix G W c * stepMatrix G W s =
      place (circuitMatrix G w c * stepMatrix G w s) W 0 hW
    rw [ih fun t ht => hc t (List.mem_cons_of_mem _ ht), place_mul,
      show stepMatrix G W s = place (G s.1).2.1 W s.2 h₂ from dif_pos h₂,
      show stepMatrix G w s = place (G s.1).2.1 w s.2 h₁ from dif_pos h₁, place_place]
    congr 2
    exact (zero_add _).symm

/-- The steps of a circuit whose gates do not fit into the register can be removed. -/
theorem circuitMatrix_filter_fits (G : Fin N → Gate) (w : ℕ) (c : List (Fin N × ℕ)) :
    circuitMatrix G w (c.filter fun s => decide (s.2 + (G s.1).1 ≤ w)) = circuitMatrix G w c := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    by_cases hs : s.2 + (G s.1).1 ≤ w
    · rw [List.filter_cons_of_pos (by simpa using hs)]
      change circuitMatrix G w _ * _ = circuitMatrix G w c * _
      rw [ih]
    · rw [List.filter_cons_of_neg (by simpa using hs), ih]
      change _ = circuitMatrix G w c * stepMatrix G w s
      rw [show stepMatrix G w s = 1 from dif_neg hs, mul_one]

/-- The first letters of a register whose first qubits are replaced. -/
theorem take_ofFn_splice {w W k : ℕ} (hW : 0 + w ≤ W) (x : Fin W → Bool) (u : Fin w → Bool)
    (hk : k ≤ w) : (List.ofFn (splice 0 x u)).take k = (List.ofFn u).take k := by
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
  have hi : i < w := by
    simp only [List.length_take, List.length_ofFn] at h₂
    omega
  simp [splice, hi]

/-- The values of a polynomial with integer coefficients at the natural numbers are the differences
of the values of two polynomials with natural coefficients. -/
theorem exists_eval_eq_sub (m : Polynomial ℤ) :
    ∃ P Q : Polynomial ℕ, ∀ n : ℕ,
      m.eval (n : ℤ) = ((P.eval n : ℕ) : ℤ) - ((Q.eval n : ℕ) : ℤ) := by
  induction m using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, Q, h⟩ := hp
    obtain ⟨P', Q', h'⟩ := hq
    refine ⟨P + P', Q + Q', fun n => ?_⟩
    simp only [Polynomial.eval_add, h, h', Nat.cast_add]
    ring
  | monomial k z =>
    refine ⟨Polynomial.monomial k z.toNat, Polynomial.monomial k (-z).toNat, fun n => ?_⟩
    simp only [Polynomial.eval_monomial, Nat.cast_mul, Nat.cast_pow]
    rw [← sub_mul, Int.toNat_sub_toNat_neg]

/-- The values of a polynomial with rational coefficients at the natural numbers are the differences
of the values of two polynomials with natural coefficients, divided by a positive number. -/
theorem exists_mul_eval_eq_sub (p : Polynomial ℚ) :
    ∃ (D : ℕ) (P Q : Polynomial ℕ), 0 < D ∧ ∀ n : ℕ,
      (D : ℚ) * p.eval (n : ℚ) = ((P.eval n : ℕ) : ℚ) - ((Q.eval n : ℕ) : ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D, P, Q, hD, h⟩ := hp
    obtain ⟨D', P', Q', hD', h'⟩ := hq
    refine ⟨D * D', D' • P + D • P', D' • Q + D • Q', Nat.mul_pos hD hD', fun n => ?_⟩
    have h₁ := h n
    have h₂ := h' n
    simp only [Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul, Nat.cast_mul, Nat.cast_add]
    linear_combination (D' : ℚ) * h₁ + (D : ℚ) * h₂
  | monomial k z =>
    refine ⟨z.den, Polynomial.monomial k z.num.toNat, Polynomial.monomial k (-z.num).toNat, z.pos,
      fun n => ?_⟩
    have hz : (z.den : ℚ) * z = (z.num.toNat : ℚ) - ((-z.num).toNat : ℚ) := by
      have h := Int.toNat_sub_toNat_neg z.num
      have h' := congrArg (Int.cast (R := ℚ)) h
      push_cast at h'
      rw [h', Rat.den_mul_eq_num]
    simp only [Polynomial.eval_monomial, Nat.cast_mul, Nat.cast_pow]
    rw [← sub_mul, ← hz, mul_assoc]

/-- A polynomial with natural values, multiplied by a positive number, is the difference of two
polynomials with natural coefficients. -/
theorem exists_mul_add_eval_eq {a : ℕ → ℕ} (p : Polynomial ℚ)
    (ha : ∀ n : ℕ, (a n : ℚ) = p.eval (n : ℚ)) :
    ∃ (D : ℕ) (P Q : Polynomial ℕ), 0 < D ∧ ∀ n : ℕ, D * a n + Q.eval n = P.eval n := by
  obtain ⟨D, P, Q, hD, h⟩ := exists_mul_eval_eq_sub p
  refine ⟨D, P, Q, hD, fun n => ?_⟩
  have h' := h n
  rw [← ha, eq_sub_iff_add_eq] at h'
  exact_mod_cast h'

/-- A polynomial with natural values is bounded by a polynomial with natural coefficients. -/
theorem exists_le_eval {a : ℕ → ℕ} (p : Polynomial ℚ) (ha : ∀ n : ℕ, (a n : ℚ) = p.eval (n : ℚ)) :
    ∃ A : Polynomial ℕ, ∀ n, a n ≤ A.eval n := by
  obtain ⟨D, P, Q, hD, h⟩ := exists_mul_add_eval_eq p ha
  exact ⟨P, fun n =>
    (Nat.le_mul_of_pos_left (a n) hD).trans ((Nat.le_add_right _ _).trans_eq (h n))⟩

/-- A polynomial with natural values is computed in polynomial time from a number given in
unary. -/
theorem polyTime_of_eval_eq {a : ℕ → ℕ} (p : Polynomial ℚ)
    (ha : ∀ n : ℕ, (a n : ℚ) = p.eval (n : ℚ)) : PolyTime fun l : List Unit => a l.length := by
  obtain ⟨D, P, Q, hD, h⟩ := exists_mul_add_eval_eq p ha
  have hP (P : Polynomial ℕ) : PolyTime fun l : List Unit => P.eval l.length :=
    PolyTime.of_unary (polyTime_unary_eval P)
  refine (((hP P).natSub (hP Q)).natDiv (polyTime_const D)).congr fun l => ?_
  rw [← h l.length, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hD]

/-- A uniform family of circuits stays uniform when the steps whose gates do not fit into
`n + a(n)` qubits are removed, for a polynomial `a` with natural values. -/
theorem inFP_filter_fits (G : Fin N → Gate) {a : ℕ → ℕ} (p : Polynomial ℚ)
    (ha : ∀ n : ℕ, (a n : ℚ) = p.eval (n : ℚ)) {δ : ℕ → List (Fin N × ℕ)}
    (hδ : InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ) :
    InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode
      fun n => (δ n).filter fun s => decide (s.2 + (G s.1).1 ≤ n + a n) := by
  refine inFP_circuitCode_of_polyTime ?_
  have ha' := polyTime_of_eval_eq p ha
  have hG : PolyTime fun i : Fin N => (G i).1 := PolyTime.of_fin _
  have hp : PolyTime fun q : List Unit × (Fin N × List Unit) =>
      decide (q.2.2.length + (G q.2.1).1 ≤ q.1.length + a q.1.length) := by
    refine PolyTime.natLE (PolyTime.add ?_ ?_) (PolyTime.add ?_ (ha'.comp PolyTime.fst'))
    · fun_prop
    · exact hG.comp (PolyTime.fst'.comp PolyTime.snd')
    · fun_prop
  refine (PolyTime.filter (p := fun (l : List Unit) (s : Fin N × List Unit) =>
    decide (s.2.length + (G s.1).1 ≤ l.length + a l.length)) hp
    (polyTime_circuit_of_inFP hδ)).congr fun l => ?_
  rw [List.filter_map]
  congr 2
  funext s
  simp

/-- **Polynomials with natural values give what polynomials with natural coefficients give.** Let
a uniform family of circuits `δ n` on `n + a n` qubits, for a polynomial `a` with natural values,
solve a problem with probability at least `θ`, the answer being read off the first `m n` qubits. If
all valid answers on an input of length `n` have length `k n`, for a polynomial `k` with integer
coefficients, or the input accepts every answer, then the problem is solved with probability at
least `θ` with numbers of ancillary and garbage qubits that are polynomials with natural
coefficients. -/
theorem InBQP.SolvedWith.of_natural_values {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) {a m k : ℕ → ℕ}
    (p : Polynomial ℚ) (ha : ∀ n : ℕ, (a n : ℚ) = p.eval (n : ℚ)) (hm : ∀ n, m n ≤ n + a n)
    (r : Polynomial ℤ) (hk : ∀ n : ℕ, (k n : ℤ) = r.eval (n : ℤ)) {δ : ℕ → List (Fin N × ℕ)}
    (hδ : InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ)
    (h : ∀ x : List Bool, θ ≤ measureProb
      (circuitMatrix G (x.length + a x.length) (δ x.length)) (fun i => x.getD i false)
      {y | R x ((List.ofFn y).take (m x.length))})
    (hR : ∀ x, (∀ y, R x y) ∨ ∀ y, R x y → y.length = k x.length) : InBQP.SolvedWith G θ R := by
  obtain ⟨A, haA⟩ := exists_le_eval p ha
  obtain ⟨P, Q, hPQ⟩ := exists_eval_eq_sub r
  have hkPQ (n : ℕ) : k n + Q.eval n = P.eval n := by
    have := hPQ n
    rw [← hk] at this
    omega
  refine ⟨A + P, Polynomial.X + A + Q, _, fun n => ?_, inFP_filter_fits G p ha hδ, fun x => ?_⟩
  · have := hkPQ n
    simp only [Polynomial.eval_add, Polynomial.eval_X]
    omega
  have hlen : x.length + (A + P).eval x.length - (Polynomial.X + A + Q).eval x.length =
      k x.length := by
    have := hkPQ x.length
    simp only [Polynomial.eval_add, Polynomial.eval_X]
    omega
  rw [hlen]
  rcases hR x with hall | hall
  · rw [Set.eq_univ_of_forall fun y => hall _]
    exact hθ'.trans_eq (CircuitAcceptance.measureProb_univ
      (CircuitAcceptance.circuitMatrix_mem_unitaryGroup G _) _).symm
  · have hW : 0 + (x.length + a x.length) ≤ x.length + (A + P).eval x.length := by
      have := haA x.length
      simp only [Polynomial.eval_add]
      omega
    have hmk : m x.length = k x.length := by
      by_contra hne
      have hempty : {y : Fin (x.length + a x.length) → Bool |
          R x ((List.ofFn y).take (m x.length))} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun y hy => hne ?_
        have h₁ := hall _ hy
        have h₂ := hm x.length
        simpa [h₂] using h₁
      have h₁ := h x
      rw [hempty] at h₁
      simp only [measureProb, Set.indicator_empty, Finset.sum_const_zero] at h₁
      linarith
    refine (h x).trans_eq ?_
    rw [circuitMatrix_eq_place_of_fits G hW _ fun s hs => by simpa using (List.mem_filter.1 hs).2,
      measureProb_place_zero, circuitMatrix_filter_fits, hmk]
    congr 1
    · funext i
      simp [window]
    · ext u
      change R x _ ↔ R x _
      rw [take_ofFn_splice hW _ _ (hmk ▸ hm _)]

/-- A problem in BQP is solved with probability at least `3/4` with numbers of ancillary and garbage
qubits that are polynomials with natural coefficients, if all valid answers on an input of length
`n` have length `k n`, for a polynomial `k` with integer coefficients, or the input accepts every
answer. -/
theorem InBQP.solvedWith (h : InBQP G R) {k : ℕ → ℕ} (r : Polynomial ℤ)
    (hk : ∀ n : ℕ, (k n : ℤ) = r.eval (n : ℤ))
    (hR : ∀ x, (∀ y, R x y) ∨ ∀ y, R x y → y.length = k x.length) :
    InBQP.SolvedWith G (1 - 1 / 4) R := by
  obtain ⟨a, g, m, P, Q, δ, ha, -, hm, hδ, h⟩ := h
  exact InBQP.SolvedWith.of_natural_values (by norm_num) (by norm_num) P ha
    (fun n => by have := hm n; omega) r hk hδ
    (fun x => (by norm_num : (1 - 1 / 4 : ℝ) = 3 / 4).trans_le (h x)) hR

end Complexity
