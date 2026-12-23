/-
BQP for functions, in terms of amplitudes.
-/
import Canon.Complexity.BQP

/-!
# Functions in BQP

A function is in BQP when a polynomial-time family of circuits sends every input `x` to a state in
which the basis states `|f(x), z⟩`, with any garbage `z`, have together the weight `3/4` or more.

## Main results

* `Quantum.measureProb_take_eq`: the probability of the first measured bits, by amplitudes.
* `Complexity.inBQP_eq_iff_amplitudes`: the functions in BQP, by amplitudes.
-/

namespace Quantum

/-- The probability that the first measured bits form the word `v` is the sum, over the strings `z`
of the other bits, of the squared absolute values of the amplitudes of `|v, z⟩`. -/
theorem measureProb_take_eq {K g : ℕ} (U : Matrix (Fin K → Bool) (Fin K → Bool) ℂ)
    (x : Fin K → Bool) (v : List Bool) (hK : v.length + g = K) :
    measureProb U x {y | (List.ofFn y).take v.length = v} =
      ∑ z : Fin g → Bool, Complex.normSq (U (fun i => (v ++ List.ofFn z).getD i false) x) := by
  subst hK
  have h (u : Fin v.length → Bool) (z : Fin g → Bool) :
      (List.ofFn (Fin.append u z)).take v.length = v ↔ u = fun i => v[i] := by
    rw [List.ofFn_fin_append, List.take_left' (by simp)]
    exact ⟨fun h => List.ofFn_injective (h.trans List.ofFn_getElem.symm), fun h => by simp [h]⟩
  rw [measureProb, ← (Fin.appendEquiv _ _).sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single (fun i => v[i])]
  · refine Finset.sum_congr rfl fun z _ => ?_
    have e : v ++ List.ofFn z = List.ofFn (Fin.append (fun i => v[i]) z) := by
      rw [List.ofFn_fin_append]
      exact congrArg (· ++ _) List.ofFn_getElem.symm
    rw [Set.indicator_of_mem (by exact (h _ z).2 rfl), e]
    refine congrArg (fun y => Complex.normSq (U y x)) (funext fun i => ?_)
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rfl
  · refine fun u _ hu => Finset.sum_eq_zero fun z _ => ?_
    rw [Set.indicator_of_notMem]
    exact fun hz => hu ((h u z).1 hz)
  · exact fun hv => absurd (Finset.mem_univ _) hv

end Quantum

namespace Complexity

/-- **Functions in BQP.** Let the values of `f` on words of length `n` have length `m(n)`. Then `f`
is in BQP over the gate set `G` exactly when there are polynomials `a` and `g` with natural values,
`n + a(n) = m(n) + g(n)`, and a polynomial-time family `δ` of circuits such that in the state
`U_{δ(n)} |x, 0^{a(n)}⟩` the sum of the squared absolute values of the amplitudes of `|f(x), z⟩`,
over all strings `z` of `g(n)` bits, is at least `3/4`. -/
theorem inBQP_eq_iff_amplitudes {N : ℕ} (G : Fin N → Quantum.Gate) (f : List Bool → List Bool)
    (m : ℕ → ℕ) (hf : ∀ x, (f x).length = m x.length) :
    InBQP G (fun x y => y = f x) ↔
      ∃ (a g : ℕ → ℕ) (P Q : Polynomial ℚ) (δ : ℕ → List (Fin N × ℕ)),
        (∀ n : ℕ, (a n : ℚ) = P.eval (n : ℚ)) ∧ (∀ n : ℕ, (g n : ℚ) = Q.eval (n : ℚ)) ∧
        (∀ n, n + a n = m n + g n) ∧
        InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ ∧
        ∀ x : List Bool, 3 / 4 ≤ ∑ z : Fin (g x.length) → Bool,
          Complex.normSq (Quantum.circuitMatrix G (x.length + a x.length) (δ x.length)
            (fun i => (f x ++ List.ofFn z).getD i false)
            (fun i => (x ++ List.replicate (a x.length) false).getD i false)) := by
  have hx (x : List Bool) (k : ℕ) :
      (fun i : Fin (x.length + k) => (x ++ List.replicate k false).getD i false) =
        fun i : Fin (x.length + k) => x.getD i false := funext fun i => by
    rcases lt_or_ge (i : ℕ) x.length with hi | hi
    · rw [List.getD_append _ _ _ _ hi]
    · rw [List.getD_append_right _ _ _ _ hi, List.getD_eq_default _ _ hi]
      simp
  have hp (x : List Bool) {a g : ℕ} (h : x.length + a = m x.length + g)
      (U : Matrix (Fin (x.length + a) → Bool) (Fin (x.length + a) → Bool) ℂ)
      (y : Fin (x.length + a) → Bool) :
      Quantum.measureProb U y {y | (List.ofFn y).take (m x.length) = f x} =
        ∑ z : Fin g → Bool, Complex.normSq (U (fun i => (f x ++ List.ofFn z).getD i false) y) := by
    rw [← Quantum.measureProb_take_eq U y (f x) (by rw [hf, h]), hf]
  simp only [hx]
  constructor
  · rintro ⟨a, g, m', P, Q, δ, ha, hg, hm, hδ, h⟩
    have hlen (x : List Bool) : m' x.length = m x.length := by
      obtain ⟨y, hy⟩ : {y : Fin (x.length + a x.length) → Bool |
          (List.ofFn y).take (m' x.length) = f x}.Nonempty := by
        by_contra hA
        have hx := h x
        rw [Set.not_nonempty_iff_eq_empty.1 hA] at hx
        norm_num [Quantum.measureProb] at hx
      rw [← hf, ← hy, List.length_take, List.length_ofFn, hm, min_eq_left (Nat.le_add_right _ _)]
    obtain rfl : m' = m := funext fun n => by simpa using hlen (List.replicate n false)
    exact ⟨a, g, P, Q, δ, ha, hg, hm, hδ, fun x => (h x).trans_eq (hp x (hm _) _ _)⟩
  · rintro ⟨a, g, P, Q, δ, ha, hg, hm, hδ, h⟩
    exact ⟨a, g, m, P, Q, δ, ha, hg, hm, hδ, fun x => (h x).trans_eq (hp x (hm _) _ _).symm⟩

end Complexity
