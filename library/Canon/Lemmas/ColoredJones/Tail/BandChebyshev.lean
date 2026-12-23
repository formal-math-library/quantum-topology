/-
Bands of strands of colour one weighted by a Chebyshev polynomial.
-/
import Canon.Lemmas.ColoredJones.Tail.BandConjugation
import Canon.Lemmas.LinkPoly.ChebyshevBasis
import Canon.Lemmas.LinkPoly.PolynomialExpansion

/-!
# Chebyshev polynomials of bands

A band of `n` strands of colour `1` splits with the colours of the expansion of `X ^ n` in
Chebyshev polynomials.  As these are linearly independent, the band sums of the cables of a code,
weighted by the coefficients of `S_N`, add up to its vertex sum of colour `N`.

## Main results

* `Diagram.PD.exists_splitsInto_replicate`: the splitting of strands of colour `1`.
* `Diagram.PD.sum_piFinset_chebyshevS_mul_bandSum`: the weighted sum is the vertex sum.
-/

open Finset PowerSeries Matrix

namespace Diagram

namespace PD

variable {R : Type*} [CommRing R] {η A : Rˣ} {φ : PowerSeries ℤ →+* R}

/-- A strand of colour `0` under another one. -/
theorem crossingKernel_zero_left (pos : Bool) (l u v x y : ℕ) (hu : u = 0) (hx : x = 0)
    (hv : v ≤ l) :
    crossingKernel η A φ pos 0 l u v x y = if v = y then 1 else 0 := by
  subst hu hx
  split_ifs with h
  · subst h
    rw [crossingKernel_of_eq (k := 0) (w := l - v) (z := 0) pos
      (by omega) (by omega) (by omega) (by omega),
      crossingValue, crossingRatio_transfer_zero]
    cases pos <;> simp [crossingExponent, monomialAt_zero]
  · exact crossingKernel_eq_zero pos (by omega)

/-- A strand of colour `0` over another one. -/
theorem crossingKernel_zero_right (pos : Bool) (i u v x y : ℕ) (hv : v = 0) (hy : y = 0)
    (hx : x ≤ i) :
    crossingKernel η A φ pos i 0 u v x y = if u = x then 1 else 0 := by
  subst hv hy
  split_ifs with h
  · subst h
    rw [crossingKernel_of_eq (k := 0) (w := 0) (z := i - u) pos
      (by omega) (by omega) (by omega) (by omega),
      crossingValue, crossingRatio_transfer_zero]
    cases pos <;> simp [crossingExponent, monomialAt_zero]
  · exact crossingKernel_eq_zero pos (by omega)

/-- A strand of colour `0` passes the band unchanged. -/
theorem strandKernel_zero (pos : Bool) :
    ∀ (M : List ℕ) (u x : Fin 1) (v y : BandState M),
      strandKernel η A φ pos 0 M u v x y = if v = y then 1 else 0
  | [], u, x, v, y => by simp [strandKernel, Subsingleton.elim u x]
  | l :: M, u, x, v, y => by
    have h : ∀ c d : Fin 1, crossingKernel η A φ pos 0 l c v.1 d y.1 =
        if v.1 = y.1 then 1 else 0 := fun c d => by
      rw [crossingKernel_zero_left pos l _ _ _ _ (by omega) (by omega) (Nat.le_of_lt_succ v.1.2)]
      simp [Fin.ext_iff]
    cases pos <;>
      simp only [strandKernel, strandKernel_zero _ M, h, cond_true, cond_false,
        Fintype.sum_subsingleton _ u] <;>
      simp [Prod.ext_iff, ite_and]
    split_ifs <;> rfl

/-- A band of one strand of colour `0` has one state. -/
instance instSubsingletonBandStateZero : Subsingleton (BandState [0]) :=
  inferInstanceAs (Subsingleton (Fin 1 × Unit))

/-- A band crossed by one strand of colour `0` is unchanged. -/
theorem bandKernel_zero_right (pos : Bool) :
    ∀ (M : List ℕ) (u x : BandState M) (v y : BandState [0]),
      bandKernel η A φ pos M [0] u v x y = if u = x then 1 else 0
  | [], u, x, v, y => by simp [bandKernel, Subsingleton.elim v y]
  | i :: M, u, x, v, y => by
    have h : ∀ c d : BandState [0], strandKernel η A φ pos i [0] u.1 c x.1 d =
        if u.1 = x.1 then 1 else 0 := fun c d => by
      rw [← bandKernel_singleton_left pos i [0] (u.1, ()) (x.1, ()), bandKernel_singleton,
        crossingKernel_zero_right pos i _ _ _ _ (by omega) (by omega) (Nat.le_of_lt_succ x.1.2)]
      simp [Fin.ext_iff]
    cases pos <;>
      simp only [bandKernel, bandKernel_zero_right _ M, h, cond_true, cond_false,
        Fintype.sum_subsingleton _ v] <;>
      simp [Prod.ext_iff, ite_and]
    split_ifs <;> rfl

/-- A band without strands is a strand of colour `0`. -/
theorem splitsInto_nil : SplitsInto η A φ [] fun _ : Unit => 0 := by
  have : Subsingleton (Σ _ : Unit, BandState [0]) := ⟨fun a b =>
    Sigma.ext (Subsingleton.elim _ _) (heq_of_eq (Subsingleton.elim a.2 b.2))⟩
  refine ⟨Matrix.of fun _ _ => 1, Matrix.of fun _ _ => 1, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩⟩
  · ext s s'
    simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim s s']
  · ext u u'
    simp [Matrix.mul_apply]
  · intro pos M u v t y
    simp [bandKernel, strandKernel_zero, Subsingleton.elim u ()]
  · intro pos M u v x t
    simp [bandKernel_nil_right, bandKernel_zero_right]
  · intro u t h
    refine absurd ?_ h
    simp [bandCharge]

/-- **Strands of colour `1`** split with the colours of the expansion of `X ^ n`. -/
theorem exists_splitsInto_replicate (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (e : ι → ℕ),
      SplitsInto η A φ (List.replicate n 1) e ∧
        ∑ k, Polynomial.Chebyshev.S ℤ (e k) = Polynomial.X ^ n := by
  rcases n with _ | n
  · exact ⟨Unit, inferInstance, inferInstance, _, splitsInto_nil, by simp⟩
  · obtain ⟨ι, _, _, e, he, hpoly⟩ := exists_splitsInto (η := η) hφ n 1
    exact ⟨ι, inferInstance, inferInstance, e, he, by rw [hpoly, pow_succ']; simp⟩

/-- The first Chebyshev polynomials are linearly independent. -/
theorem eq_zero_of_sum_chebyshevS_eq_zero (q : ℕ → ℤ) : ∀ B : ℕ,
    ∑ j ∈ range B, Polynomial.C (q j) * Polynomial.Chebyshev.S ℤ (j : ℤ) = 0 →
      ∀ j < B, q j = 0
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | B + 1, h, j, hj => by
    have hB : q B = 0 := by
      have := congrArg (fun p => Polynomial.coeff p B) h
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at this
      rwa [sum_range_succ, LinkPoly.coeff_chebyshevS_self, mul_one,
        sum_eq_zero fun i hi => by
          rw [LinkPoly.coeff_chebyshevS_eq_zero_of_lt i B (mem_range.1 hi), mul_zero],
        zero_add] at this
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [sum_range_succ, hB, map_zero, zero_mul, add_zero] at h
      exact eq_zero_of_sum_chebyshevS_eq_zero q B h j hj
    · exact hB

variable (D : PD) (o : D.Orientation) (τ : D.Dart → ℤ)

/-- **The weighted band sums add up to the vertex sum.** -/
theorem sum_piFinset_chebyshevS_mul_bandSum (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R))
    (hτ : ∀ d, τ (D.edge d) = -τ d) (N : ℕ) :
    ∑ m ∈ Fintype.piFinset fun _ : D.Component => range (N + 1),
      (∏ i, (Polynomial.Chebyshev.S R (N : ℤ)).coeff (m i)) *
        D.bandSum o η A φ τ (fun i => List.replicate (m i) 1) = D.vertexSum η A φ τ N := by
  classical
  choose ι hι hι' e he hpoly using exists_splitsInto_replicate (η := η) (A := A) (φ := φ) hφ
  let B : ℕ := ((range (N + 1)).sup fun n => univ.sup (e n)) + N + 1
  have hB : ∀ n ∈ range (N + 1), ∀ k, e n k < B := fun n hn k => by
    have h1 := le_sup (f := e n) (mem_univ k)
    have h2 := le_sup (f := fun n => univ.sup (e n)) hn
    omega
  let cnt : ℕ → ℕ → ℤ := fun n j => ((univ.filter fun k => e n k = j).card : ℤ)
  let a : ℕ → ℤ := fun n => (Polynomial.Chebyshev.S ℤ (N : ℤ)).coeff n
  have hq : ∀ j < B, ∑ n ∈ range (N + 1), a n * cnt n j = if j = N then 1 else 0 := by
    have hexp : ∀ n ∈ range (N + 1), ∑ j ∈ range B,
        Polynomial.C (cnt n j) * Polynomial.Chebyshev.S ℤ (j : ℤ) = Polynomial.X ^ n :=
      fun n hn => by
      rw [← hpoly n, ← sum_fiberwise_of_maps_to (t := range B) (g := e n)
        fun k _ => mem_range.2 (hB n hn k)]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]]
      simp [cnt]
    refine fun j hj => sub_eq_zero.1 (eq_zero_of_sum_chebyshevS_eq_zero (fun j =>
      ∑ n ∈ range (N + 1), a n * cnt n j - if j = N then 1 else 0) B ?_ j hj)
    simp only [map_sub, sub_mul, sum_sub_distrib, map_sum, map_mul, sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum]
    have hN : ∑ i ∈ range B, Polynomial.C (if i = N then (1 : ℤ) else 0) *
        Polynomial.Chebyshev.S ℤ (i : ℤ) = Polynomial.Chebyshev.S ℤ (N : ℤ) := by
      rw [sum_eq_single N (fun j _ hj => by simp [hj])
        (fun h => absurd (mem_range.2 (by omega)) h), if_pos rfl, map_one, one_mul]
    rw [sum_congr rfl fun n hn => by rw [hexp n hn], hN, sub_eq_zero]
    conv_rhs => rw [Polynomial.as_sum_range' (Polynomial.Chebyshev.S ℤ (N : ℤ)) (N + 1)
      (by rw [LinkPoly.natDegree_chebyshevS]; omega)]
    simp only [a, Polynomial.C_mul_X_pow_eq_monomial]
  have hsplit : ∀ m ∈ Fintype.piFinset fun _ : D.Component => range (N + 1),
      D.bandSum o η A φ τ (fun i => List.replicate (m i) 1) =
        ∑ j ∈ Fintype.piFinset fun _ : D.Component => range B,
          (∏ i, (cnt (m i) (j i) : R)) * D.bandSum o η A φ τ fun i => [j i] := by
    intro m hm
    rw [Fintype.mem_piFinset] at hm
    rw [bandSum_eq_sum_splitting fun i => he (m i),
      ← sum_fiberwise_of_maps_to (t := Fintype.piFinset fun _ : D.Component => range B)
        (g := fun k i => e (m i) (k i))
        fun k _ => Fintype.mem_piFinset.2 fun i => mem_range.2 (hB _ (hm i) _)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl fun k hk => by rw [show (fun i => [e (m i) (k i)]) = fun i => [j i] from
        funext fun i => by rw [← congrFun (mem_filter.1 hk).2 i]], sum_const, nsmul_eq_mul]
    congr 1
    simp only [cnt, Int.cast_natCast]
    rw [← Nat.cast_prod, ← Fintype.card_piFinset]
    congr 2
    ext k
    simp [funext_iff]
  have hcoe : ∀ n, (Polynomial.Chebyshev.S R (N : ℤ)).coeff n = (a n : R) := fun n => by
    rw [← Polynomial.Chebyshev.map_S (Int.castRingHom R), Polynomial.coeff_map]
    rfl
  rw [sum_congr rfl fun m hm => by rw [hsplit m hm, mul_sum]]
  rw [sum_comm]
  simp only [← mul_assoc, ← sum_mul, hcoe, ← prod_mul_distrib]
  rw [sum_eq_single (fun _ => N)]
  · rw [sum_prod_piFinset _ fun i n => (a n : R) * (cnt n N : R)]
    have h1 := hq N (by omega)
    rw [if_pos rfl] at h1
    simp [← Int.cast_mul, ← Int.cast_sum, h1, D.bandSum_singleton o η A φ hτ N]
  · intro j hj hne
    obtain ⟨i, hi⟩ : ∃ i, j i ≠ N := not_forall.1 fun h => hne (funext h)
    rw [sum_prod_piFinset _ fun i n => (a n : R) * (cnt n (j i) : R)]
    have h1 := hq (j i) (mem_range.1 (Fintype.mem_piFinset.1 hj i))
    rw [if_neg hi] at h1
    rw [prod_eq_zero (mem_univ i) (by
      rw [← show ((∑ n ∈ range (N + 1), a n * cnt n (j i) : ℤ) : R) =
      ∑ n ∈ range (N + 1), (a n : R) * (cnt n (j i) : R) by push_cast; rfl, h1, Int.cast_zero]),
      zero_mul]
  · exact fun h => absurd (Fintype.mem_piFinset.2 fun _ => mem_range.2 (by omega)) h

end PD

end Diagram
