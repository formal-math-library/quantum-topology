import Canon.Lemmas.Complexity.UniversalBQP.Amplify
import Canon.Lemmas.Complexity.UniversalBQP.Classical

/-!
# BQP does not depend on the gate set and on the threshold

Let a problem have, on every input, at most one valid answer, or accept every answer there, as the
problems of computing a function and the promise problems do. If uniform circuits over a finite gate
set with efficiently computable entries solve it with a probability above `1 / 2`, then uniform
circuits over every universal gate set with efficiently computable entries solve it with every
probability below `1`.

## Main results

* `Complexity.InBQP.SolvedWith.of_half_lt`: the result.
* `Complexity.InBQP.of_isUniversalGateSet`: the problem of computing a function stays in BQP when
  the gate set changes.
-/

namespace Complexity

open Quantum Quantum.Wire

variable {K N : ℕ} {H : Fin K → Gate} {G : Fin N → Gate} {R : List Bool → List Bool → Prop}
  {m : ℕ → ℕ}

/-- If two words agree on their first letters, then so do the majorities of their letters and those
of a third word. -/
theorem take_ofFn_majority {k l : ℕ} {u v : Fin k → Bool} (w : Fin k → Bool)
    (h : (List.ofFn u).take l = (List.ofFn v).take l) :
    (List.ofFn fun i => majority (u i) (v i) (w i)).take l = (List.ofFn u).take l := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hi := List.getElem_of_eq h h₂
  simp only [List.getElem_take, List.getElem_ofFn] at hi ⊢
  rw [← hi]
  cases u _ <;> simp [majority]

/-- One round of amplification. Let uniform circuits over a gate set with efficiently computable
entries solve with probability at least `p` a problem that has, on every input of length `n`, at
most one valid answer, of length `m n`, or accepts every answer there. Then uniform circuits over
every universal gate set with efficiently computable entries find a word that starts with a valid
answer with every probability less than `3 p ^ 2 - 2 p ^ 3`. -/
theorem InBQP.SolvedWith.of_round (hG : IsUniversalGateSet G)
    (hGc : ∀ j a b, IsEfficientlyComputable ((G j).2.1 a b))
    (hHc : ∀ j a b, IsEfficientlyComputable ((H j).2.1 a b))
    (hR : ∀ x, (∀ y, R x y) ∨ ∃ z, z.length = m x.length ∧ ∀ y, R x y → y = z) {w m' : ℕ → ℕ}
    (hw : PolyTime fun l : List Unit => List.replicate (w l.length) ())
    (hm' : PolyTime fun l : List Unit => List.replicate (m' l.length) ()) (hnw : ∀ n, n ≤ w n)
    (hmw : ∀ n, m' n ≤ w n) (hmm : ∀ n, m' n ≤ m n) {δ : ℕ → List (Fin K × ℕ)}
    (hδ : InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ) {p θ : ℝ} (hp : 0 ≤ p)
    (hθ : θ < 3 * p ^ 2 - 2 * p ^ 3)
    (h : ∀ x : List Bool, p ≤ measureProb (circuitMatrix H (w x.length) (δ x.length))
      (fun i => x.getD i false) {y | R x ((List.ofFn y).take (m' x.length))}) :
    InBQP.SolvedWith G θ fun x y => R x (y.take (m x.length)) := by
  obtain ⟨M, hM⟩ := hm'.exists_le_eval_of_unary
  obtain ⟨a, g, δ', hg, hδ', h'⟩ := InBQP.SolvedWith.of_majority hG hGc
    (fun i a b => .of_isEfficientlyComputable (hHc i a b)) hw hm' hnw hmw hδ (R := R)
    (fun x k u v w hu hv => by
      rcases hR x with hall | ⟨z, -, hz⟩
      · exact hall _
      · rwa [take_ofFn_majority w ((hz _ hu).trans (hz _ hv).symm)]) hp hθ h M hM
  refine ⟨a, g, δ', hg, hδ', fun x => (h' x).trans
    (CircuitAcceptance.measureProb_mono _ _ fun y hy => ?_)⟩
  rcases hR x with hall | ⟨z, hz₁, hz⟩
  · exact hall _
  · have h₁ := congrArg List.length (hz _ hy)
    have h₂ := hmm x.length
    have h₃ : m' x.length = m x.length := by
      rw [List.length_take, hz₁] at h₁
      omega
    change R x (List.take (m x.length) _)
    rw [← h₃]
    exact hy

/-- **Amplification.** Let a problem have, on every input of length `n`, at most one valid answer,
of length `m n`, or accept every answer there. If uniform circuits over a gate set with efficiently
computable entries solve it with probability at least `p > 1 / 2`, then uniform circuits over every
universal gate set with efficiently computable entries find a word that starts with a valid answer
with every probability less than `1`. -/
theorem InBQP.SolvedWith.take_of_half_lt (hG : IsUniversalGateSet G)
    (hGc : ∀ j a b, IsEfficientlyComputable ((G j).2.1 a b))
    (hHc : ∀ j a b, IsEfficientlyComputable ((H j).2.1 a b))
    (hR : ∀ x, (∀ y, R x y) ∨ ∃ z, z.length = m x.length ∧ ∀ y, R x y → y = z)
    (hm : PolyTime fun l : List Unit => List.replicate (m l.length) ()) {w m' : ℕ → ℕ}
    (hw : PolyTime fun l : List Unit => List.replicate (w l.length) ())
    (hm' : PolyTime fun l : List Unit => List.replicate (m' l.length) ()) (hnw : ∀ n, n ≤ w n)
    (hmw : ∀ n, m' n ≤ w n) (hmm : ∀ n, m' n ≤ m n) {δ : ℕ → List (Fin K × ℕ)}
    (hδ : InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ) {p θ : ℝ}
    (hp : 1 / 2 < p) (hθ : θ < 1)
    (h : ∀ x : List Bool, p ≤ measureProb (circuitMatrix H (w x.length) (δ x.length))
      (fun i => x.getD i false) {y | R x ((List.ofFn y).take (m' x.length))}) :
    InBQP.SolvedWith G θ fun x y => R x (y.take (m x.length)) := by
  have hp₁ : p ≤ 1 := (h []).trans (CircuitAcceptance.measureProb_le_one
    (CircuitAcceptance.circuitMatrix_mem_unitaryGroup H _) _ _)
  have hbase {q : ℝ} (hq : q < 3 * p ^ 2 - 2 * p ^ 3) :
      InBQP.SolvedWith G q fun x y => R x (y.take (m x.length)) :=
    InBQP.SolvedWith.of_round hG hGc hHc hR hw hm' hnw hmw hmm hδ (by linarith) hq h
  have hstep {q q' : ℝ} (hq : 0 ≤ q) (hq' : q' < 3 * q ^ 2 - 2 * q ^ 3)
      (h : InBQP.SolvedWith G q fun x y => R x (y.take (m x.length))) :
      InBQP.SolvedWith G q' fun x y => R x (y.take (m x.length)) := by
    obtain ⟨a, g, δ', hg, hδ', h'⟩ := h
    have hu : PolyTime fun l : List Unit => List.replicate (l.length + a.eval l.length) () :=
      (polyTime_unary_eval (Polynomial.X + a)).congr fun l => by simp
    have hg' : PolyTime fun l : List Unit => g.eval l.length :=
      PolyTime.of_unary (polyTime_unary_eval g)
    refine InBQP.SolvedWith.of_round hG hGc hGc hR hu
      (m' := fun n => min (n + a.eval n - g.eval n) (m n))
      (((PolyTime.of_unary hu).natSub hg').unaryMin hm) (fun n => Nat.le_add_right _ _)
      (fun n => (min_le_left _ _).trans (Nat.sub_le _ _)) (fun n => min_le_right _ _) hδ' hq hq'
      fun x => (h' x).trans_eq ?_
    congr 1
    ext y
    change R x _ ↔ R x _
    rw [List.take_take, min_comm]
  rcases lt_or_ge θ (3 * p ^ 2 - 2 * p ^ 3) with hθp | hθp
  · exact hbase hθp
  have hp₁' : p < 1 := lt_of_le_of_ne hp₁ fun h₁ => by
    subst h₁
    norm_num at hθp
    linarith
  have hpθ : p ≤ θ := by nlinarith [mul_pos (sub_pos.2 hp₁') (sub_pos.2 hp)]
  obtain ⟨c, hc⟩ : ∃ c, c = p * (1 - θ) * (2 * p - 1) / 2 := ⟨_, rfl⟩
  have hc₀ : 0 < c := by
    rw [hc]
    have := mul_pos (mul_pos (by linarith : 0 < p) (sub_pos.2 hθ)) (by linarith : 0 < 2 * p - 1)
    linarith
  have key (k : ℕ) :
      InBQP.SolvedWith G (min θ (p + k * c)) fun x y => R x (y.take (m x.length)) := by
    induction k with
    | zero =>
      refine hbase ((min_le_right _ _).trans_lt ?_)
      have := mul_pos (mul_pos (by linarith : 0 < p) (sub_pos.2 hp₁')) (by linarith : 0 < 2 * p - 1)
      rw [Nat.cast_zero, zero_mul, add_zero]
      linarith
    | succ k ih =>
      obtain ⟨q, hq⟩ : ∃ q, q = min θ (p + k * c) := ⟨_, rfl⟩
      have hpq : p ≤ q := hq ▸ le_min hpθ (le_add_of_nonneg_right (by positivity))
      have hqθ : q ≤ θ := hq ▸ min_le_left _ _
      have hle : min θ (p + (k + 1 : ℕ) * c) ≤ q + c := by
        rw [hq, ← min_add_add_right]
        refine min_le_min (by linarith) (le_of_eq ?_)
        push_cast
        ring
      have h₁ : p * (1 - θ) ≤ q * (1 - q) :=
        mul_le_mul hpq (by linarith) (by linarith) (by linarith)
      have h₂ : p * (1 - θ) * (2 * p - 1) ≤ q * (1 - q) * (2 * q - 1) :=
        mul_le_mul h₁ (by linarith) (by linarith)
          (mul_nonneg (by linarith) (by linarith))
      rw [← hq] at ih
      refine hstep (by linarith) (hle.trans_lt ?_) ih
      linarith
  obtain ⟨k, hk⟩ := exists_nat_ge ((θ - p) / c)
  have := key k
  rwa [min_eq_left] at this
  rw [div_le_iff₀ hc₀] at hk
  linarith

/-- A problem whose answers on inputs of length `n` have length `m n`, for a polynomial `m` with
integer coefficients, or that accepts every answer on an input, is solved as soon as words that
start with a valid answer are found. -/
theorem InBQP.SolvedWith.of_take (r : Polynomial ℤ) (hr : ∀ n : ℕ, (m n : ℤ) = r.eval (n : ℤ))
    (hR : ∀ x, (∀ y, R x y) ∨ ∀ y, R x y → y.length = m x.length) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ ≤ 1) (h : InBQP.SolvedWith G θ fun x y => R x (y.take (m x.length))) :
    InBQP.SolvedWith G θ R := by
  obtain ⟨a, g, δ, hg, hδ, h⟩ := h
  refine InBQP.SolvedWith.of_natural_values hθ hθ' (a := fun n => a.eval n)
    (m := fun n => min (m n) (n + a.eval n - g.eval n)) _ (natCast_eval_eq a)
    (fun n => (min_le_right _ _).trans (Nat.sub_le _ _)) r hr hδ (fun x => (h x).trans_eq ?_) hR
  congr 1
  ext y
  change R x _ ↔ R x _
  rw [List.take_take]

/-- **BQP does not depend on the gate set and on the threshold.** Let a problem have, on every input
of length `n`, at most one valid answer, of length `m n` for a polynomial `m` with integer
coefficients, or accept every answer there. If it is solved with a probability above `1 / 2` over a
gate set with efficiently computable entries, then it is solved with every probability below `1`
over every universal gate set with efficiently computable entries. -/
theorem InBQP.SolvedWith.of_half_lt (hG : IsUniversalGateSet G)
    (hGc : ∀ j a b, IsEfficientlyComputable ((G j).2.1 a b))
    (hHc : ∀ j a b, IsEfficientlyComputable ((H j).2.1 a b)) (r : Polynomial ℤ)
    (hr : ∀ n : ℕ, (m n : ℤ) = r.eval (n : ℤ))
    (hR : ∀ x, (∀ y, R x y) ∨ ∃ z, z.length = m x.length ∧ ∀ y, R x y → y = z) {p θ : ℝ}
    (hp : 1 / 2 < p) (hθ : θ < 1) (h : InBQP.SolvedWith H p R) : InBQP.SolvedWith G θ R := by
  obtain ⟨a, g, δ, hg, hδ, h⟩ := h
  have hm : PolyTime fun l : List Unit => List.replicate (m l.length) () := by
    have hr' (n : ℕ) : (m n : ℚ) = (r.map (Int.castRingHom ℚ)).eval (n : ℚ) := by
      rw [← Int.cast_natCast (m n), hr]
      simp
    obtain ⟨M, hM⟩ := exists_le_eval _ hr'
    exact (polyTime_of_eval_eq _ hr').unary_of_le (polyTime_unary_eval M) fun l => hM _
  have hu : PolyTime fun l : List Unit => List.replicate (l.length + a.eval l.length) () :=
    (polyTime_unary_eval (Polynomial.X + a)).congr fun l => by simp
  have hg' : PolyTime fun l : List Unit => g.eval l.length :=
    PolyTime.of_unary (polyTime_unary_eval g)
  have h' : InBQP.SolvedWith G (max θ (1 / 2)) R := by
    refine .of_take r hr (fun x => (hR x).imp_right fun ⟨z, hz, h⟩ y hy => by rw [h y hy, hz])
      (lt_max_of_lt_right (by norm_num)) (max_le hθ.le (by norm_num))
      (.take_of_half_lt hG hGc hHc hR hm hu
        (m' := fun n => min (n + a.eval n - g.eval n) (m n))
        (((PolyTime.of_unary hu).natSub hg').unaryMin hm) (fun n => Nat.le_add_right _ _)
        (fun n => (min_le_left _ _).trans (Nat.sub_le _ _)) (fun n => min_le_right _ _) hδ hp
        (max_lt hθ (by norm_num)) fun x => (h x).trans
          (CircuitAcceptance.measureProb_mono _ _ fun y hy => ?_))
    rcases hR x with hall | ⟨z, hz₁, hz⟩
    · exact hall _
    · have h₁ := congrArg List.length (hz _ hy)
      rw [List.length_take, List.length_ofFn, hz₁] at h₁
      change R x (List.take (min _ _) _)
      rw [min_eq_left (by omega)]
      exact hy
  obtain ⟨a, g, δ, hg, hδ, h⟩ := h'
  exact ⟨a, g, δ, hg, hδ, fun x => (le_max_left _ _).trans (h x)⟩

/-- **The class of the functions in BQP does not depend on the gate set.** -/
theorem InBQP.of_isUniversalGateSet (hG : IsUniversalGateSet G)
    (hGc : ∀ j a b, IsEfficientlyComputable ((G j).2.1 a b))
    (hHc : ∀ j a b, IsEfficientlyComputable ((H j).2.1 a b)) {f : List Bool → List Bool}
    (h : InBQP H fun x y => y = f x) : InBQP G fun x y => y = f x := by
  obtain ⟨a, g, m, P, Q, δ, ha, hg, hm, hδ, h⟩ := h
  have hmw (n : ℕ) : m n ≤ n + a n := by
    have := hm n
    omega
  have hP (n : ℕ) : (m n : ℚ) = (Polynomial.X + P - Q).eval (n : ℚ) := by
    have h₁ := congrArg (Nat.cast (R := ℚ)) (hm n)
    push_cast at h₁
    rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, ← ha, ← hg]
    linarith
  have hf (x : List Bool) : (f x).length = m x.length := by
    by_contra hne
    have h₁ := h x
    rw [Set.eq_empty_of_forall_notMem
      (s := {y : Fin (x.length + a x.length) → Bool | (List.ofFn y).take (m x.length) = f x})
      fun y hy => hne ?_] at h₁
    · simp only [measureProb, Set.indicator_empty, Finset.sum_const_zero] at h₁
      norm_num at h₁
    · have h₂ : (List.ofFn y).take (m x.length) = f x := hy
      rw [← h₂, List.length_take, List.length_ofFn, min_eq_left (hmw _)]
  have hu : PolyTime fun l : List Unit => List.replicate (l.length + a l.length) () := by
    obtain ⟨A, hA⟩ := exists_le_eval P ha
    have hl : PolyTime fun l : List Unit => l.length := by fun_prop
    exact (hl.add (polyTime_of_eval_eq P ha)).unary_of_le
      ((polyTime_unary_eval (Polynomial.X + A)).congr fun l => by simp)
      fun l => Nat.add_le_add_left (hA _) _
  have hm' : PolyTime fun l : List Unit => List.replicate (m l.length) () :=
    (polyTime_of_eval_eq _ hP).unary_of_le hu fun l => hmw _
  refine (InBQP.SolvedWith.take_of_half_lt (R := fun x y => y = f x) hG hGc hHc
    (fun x => Or.inr ⟨f x, hf x, fun y hy => hy⟩) hm' hu hm' (fun n => Nat.le_add_right _ _) hmw
      (fun _ => le_rfl) hδ (by norm_num) (by norm_num) h).inBQP_of_take _ hP
        fun x y hy => ⟨?_, hy⟩
  rw [← hf, ← hy, List.length_take]
  exact min_le_right _ _

end Complexity
