/-
Elimination along the projective line: projections from `𝔸ⁿ × ℙ¹` are closed maps.
-/
import Canon.AffineVariety.Zariski
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Elimination along the projective line

Over an algebraically closed field, a family of polynomials in one variable of bounded degrees has
a common zero on the projective line exactly when no bounded combination of them gives every
power of the variable.  If the coefficients are polynomials in further variables this is a closed
condition on those variables.

## Main results

* `AffineVariety.isAlgebraicSet_exists_root`: elimination for bounded degrees, the point at
  infinity being a common zero when all the top coefficients vanish.
* `AffineVariety.isAlgebraicSet_exists_root_of_charts`: the projection of a closed subset of the
  product with the projective line, given in its two charts, is closed.
-/

open Polynomial

namespace AffineVariety

variable {k : Type*} [Field k] {σ ι κ : Type*}

/-- A family of polynomials without common zero, one of which is non-zero, generates the unit
ideal. -/
theorem span_range_eq_top [IsAlgClosed k] {g : ι → k[X]} {i₀ : ι} (h0 : g i₀ ≠ 0)
    (h : ∀ s, ∃ i, (g i).eval s ≠ 0) : Ideal.span (Set.range g) = ⊤ := by
  obtain ⟨c, hc⟩ := IsPrincipalIdealRing.principal (Ideal.span (Set.range g))
  rw [hc, ← Ideal.span, Ideal.span_singleton_eq_top]
  by_contra hu
  have hdvd : ∀ i, c ∣ g i := fun i => by
    rw [← Ideal.mem_span_singleton, Ideal.span, ← hc]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hc0 : c ≠ 0 := fun he => h0 (zero_dvd_iff.1 (he ▸ hdvd i₀))
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root c fun hdeg =>
    hu (Polynomial.isUnit_iff_degree_eq_zero.2 hdeg)
  obtain ⟨i, hi⟩ := h s
  obtain ⟨r, hr⟩ := hdvd i
  exact hi (by rw [hr, eval_mul, hs.eq_zero, zero_mul])

variable (f : ι → (MvPolynomial σ k)[X]) (d : ι → ℕ)

/-- The combination of the family with given constant coefficients. -/
noncomputable def combination (q : ι →₀ k[X]) : (MvPolynomial σ k)[X] :=
  q.sum fun i r => r.map MvPolynomial.C * f i

/-- The determinants of the coefficients of bounded combinations of the family. -/
def eliminants : Set (MvPolynomial σ k) :=
  {p | ∃ (e : ℕ) (q : Fin (e + 1) → ι →₀ k[X]),
    (∀ j i, q j i ≠ 0 → (q j i).natDegree + d i ≤ e) ∧
      p = (Matrix.of fun l j : Fin (e + 1) => (combination f (q j)).coeff l).det}

/-- Specialising a combination. -/
theorem map_eval_combination (q : ι →₀ k[X]) (y : σ → k) :
    Polynomial.map (MvPolynomial.eval y) (combination f q) = q.sum fun i r =>
        r * Polynomial.map (MvPolynomial.eval y) (f i) := by
  simp only [combination, Finsupp.sum, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [show (MvPolynomial.eval y).comp MvPolynomial.C = RingHom.id k from RingHom.ext fun a =>
    MvPolynomial.eval_C a, Polynomial.map_id]

/-- A family of polynomials of bounded degree has a common zero on the projective line, the point
at infinity included, on a closed set of parameters. -/
theorem isAlgebraicSet_exists_root [IsAlgClosed k] (hd : ∀ i, (f i).natDegree ≤ d i) :
    IsAlgebraicSet
        {y : σ → k | (∃ s, ∀ i, (Polynomial.map (MvPolynomial.eval y) (f i)).eval s = 0) ∨
      ∀ i, MvPolynomial.eval y ((f i).coeff (d i)) = 0} := by
  classical
  have hd' : ∀ y i, (Polynomial.map (MvPolynomial.eval y) (f i)).natDegree ≤ d i := fun y i =>
      natDegree_map_le.trans (hd i)
  refine ⟨eliminants f d, Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩
  · rintro hy p ⟨e, q, hq, rfl⟩
    rw [RingHom.map_det]
    set B := (MvPolynomial.eval y).mapMatrix
      (Matrix.of fun l j : Fin (e + 1) => (combination f (q j)).coeff l) with hB
    have hB' : ∀ l j, B l j = ((q j).sum fun i r =>
        r * Polynomial.map (MvPolynomial.eval y) (f i)).coeff (l : ℕ) := fun l j => by
      rw [← map_eval_combination, coeff_map]
      rfl
    rcases hy with ⟨s, hs⟩ | hs
    · refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun l => s ^ (l : ℕ),
        Function.ne_iff.2 ⟨0, by simp⟩, funext fun j => ?_⟩
      have hdeg : ((q j).sum fun i r => r * Polynomial.map (MvPolynomial.eval y) (f i)).natDegree <
          e + 1 :=
        Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun i hi =>
          natDegree_mul_le.trans ((Nat.add_le_add_left (hd' y i) _).trans
            (hq j i (Finsupp.mem_support_iff.1 hi))))
      calc Matrix.vecMul (fun l : Fin (e + 1) => s ^ (l : ℕ)) B j
          = ∑ l : Fin (e + 1), ((q j).sum fun i r =>
              r * Polynomial.map (MvPolynomial.eval y) (f i)).coeff (l : ℕ) * s ^ (l : ℕ) := by
            simp only [Matrix.vecMul, dotProduct]
            exact Finset.sum_congr rfl fun l _ => by rw [hB', mul_comm]
        _ = ((q j).sum fun i r => r * Polynomial.map (MvPolynomial.eval y) (f i)).eval s := by
            rw [eval_eq_sum_range' hdeg, Fin.sum_univ_eq_sum_range
              fun l => ((q j).sum fun i r => r * Polynomial.map (MvPolynomial.eval y) (f i)).coeff
                  l * s ^ l]
        _ = 0 := by
            rw [Finsupp.sum, eval_finsetSum]
            exact Finset.sum_eq_zero fun i _ => by rw [eval_mul, hs i, mul_zero]
    · refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last e) fun j => ?_
      rw [hB', Fin.val_last, Finsupp.sum, finsetSum_coeff]
      refine Finset.sum_eq_zero fun i hi => ?_
      have h1 := hq j i (Finsupp.mem_support_iff.1 hi)
      rw [← Nat.sub_add_cancel (show d i ≤ e by omega),
        coeff_mul_add_eq_of_natDegree_le (by omega) (hd' y i), coeff_map, hs i, mul_zero]
  · by_contra hne
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_forall] at hne
    obtain ⟨hroot, i₀, htop⟩ := hne
    let g : ι → k[X] := fun i => Polynomial.map (MvPolynomial.eval y) (f i)
    have hg0 : (g i₀).coeff (d i₀) ≠ 0 := by rwa [coeff_map]
    have hne0 : g i₀ ≠ 0 := fun h => hg0 (by rw [h, coeff_zero])
    have hdeg0 : (g i₀).natDegree = d i₀ :=
      le_antisymm (hd' y i₀) (le_natDegree_of_ne_zero hg0)
    have h1 : (1 : k[X]) ∈ Ideal.span (Set.range g) :=
      span_range_eq_top hne0 hroot ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
    set e := d i₀ + a.support.sup fun i => (a i).natDegree + d i with he
    let quo : Fin (e + 1) → k[X] := fun j => X ^ (j : ℕ) / g i₀
    let rem : Fin (e + 1) → k[X] := fun j => X ^ (j : ℕ) % g i₀
    have hrem : ∀ j, (rem j).natDegree ≤ d i₀ := fun j =>
      hdeg0 ▸ natDegree_le_natDegree (degree_mod_lt _ hne0).le
    have hquo : ∀ j, quo j ≠ 0 → (quo j).natDegree + d i₀ ≤ e := fun j hj => by
      have hmul : g i₀ * quo j = X ^ (j : ℕ) - rem j :=
        eq_sub_of_add_eq (EuclideanDomain.div_add_mod _ _)
      have hdeg := congrArg natDegree hmul
      rw [natDegree_mul hne0 hj, hdeg0] at hdeg
      have hj' := j.isLt
      have := (natDegree_sub_le (X ^ (j : ℕ)) (rem j)).trans
        (max_le ((natDegree_X_pow_le _).trans (show (j : ℕ) ≤ e by omega))
          ((hrem j).trans (he ▸ Nat.le_add_right _ _)))
      omega
    let q : Fin (e + 1) → ι →₀ k[X] := fun j => rem j • a + Finsupp.single i₀ (quo j)
    have hq : ∀ j i, q j i ≠ 0 → (q j i).natDegree + d i ≤ e := fun j i hi => by
      have hsum : q j i = rem j * a i + Finsupp.single i₀ (quo j) i := by
        simp [q]
      have ha' : rem j * a i ≠ 0 → (rem j * a i).natDegree + d i ≤ e := fun hne' => by
        have hi' : i ∈ a.support := Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hne')
        have h2 := Finset.le_sup (f := fun i => (a i).natDegree + d i) hi'
        have := (natDegree_mul_le (p := rem j) (q := a i))
        have := hrem j
        omega
      rw [hsum] at hi ⊢
      by_cases hii : i₀ = i
      · subst hii
        rw [Finsupp.single_eq_same] at hi ⊢
        by_cases hra : rem j * a i₀ = 0
        · rw [hra, zero_add] at hi ⊢
          exact hquo j hi
        by_cases hqz : quo j = 0
        · rw [hqz, add_zero]
          exact ha' hra
        have := natDegree_add_le (rem j * a i₀) (quo j)
        have := ha' hra
        have := hquo j hqz
        omega
      · rw [Finsupp.single_eq_of_ne' hii, add_zero] at hi ⊢
        exact ha' hi
    have hcomb : ∀ j, Polynomial.map (MvPolynomial.eval y) (combination f (q j)) = X ^ (j : ℕ) :=
        fun j => by
      rw [map_eval_combination, Finsupp.sum_add_index' (by simp) (fun i r r' => add_mul r r' _),
        Finsupp.sum_single_index (by simp), Finsupp.sum_smul_index' (by simp)]
      simp only [smul_eq_mul, mul_assoc]
      rw [← Finsupp.mul_sum]
      simp only [← smul_eq_mul]
      rw [ha, smul_eq_mul, mul_one, smul_eq_mul, mul_comm]
      exact (add_comm _ _).trans (EuclideanDomain.div_add_mod _ _)
    have hzero := hy _ ⟨e, q, hq, rfl⟩
    rw [RingHom.map_det] at hzero
    refine one_ne_zero (α := k) ?_
    rw [← hzero, ← Matrix.det_one (n := Fin (e + 1))]
    congr 1
    ext l j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← coeff_map]
    refine Eq.trans ?_ (congrArg (fun p => Polynomial.coeff p (l : ℕ)) (hcomb j)).symm
    rw [coeff_X_pow, Matrix.one_apply]
    simp [Fin.ext_iff]

/-- The projection to `𝔸ⁿ` of a closed subset of `𝔸ⁿ × ℙ¹`, given by its equations in the two
charts of the projective line, is closed. -/
theorem isAlgebraicSet_exists_root_of_charts [IsAlgClosed k] (g : κ → (MvPolynomial σ k)[X])
    (hfg : ∀ y : σ → k, ∀ s ≠ (0 : k),
      (∀ i, (Polynomial.map (MvPolynomial.eval y) (f i)).eval s = 0) ↔ ∀ j,
          (Polynomial.map (MvPolynomial.eval y) (g j)).eval s⁻¹ = 0) :
    IsAlgebraicSet
        {y : σ → k | (∃ s, ∀ i, (Polynomial.map (MvPolynomial.eval y) (f i)).eval s = 0) ∨
      ∀ j, MvPolynomial.eval y ((g j).coeff 0) = 0} := by
  let h : ι ⊕ κ → (MvPolynomial σ k)[X] :=
    Sum.elim f fun j => X * (g j).reflect (g j).natDegree
  let D : ι ⊕ κ → ℕ := Sum.elim (fun i => (f i).natDegree + 1) fun j => (g j).natDegree + 1
  have hD : ∀ i, (h i).natDegree ≤ D i := by
    rintro (i | j)
    · exact Nat.le_succ _
    · refine natDegree_mul_le.trans ?_
      have := (natDegree_reflect_le (p := g j) (N := (g j).natDegree))
      have := (natDegree_X_le (R := MvPolynomial σ k))
      simp only [D, Sum.elim_inr]
      omega
  convert isAlgebraicSet_exists_root h D hD using 1
  ext y
  simp only [Set.mem_ofPred_eq, Sum.forall, h, D, Sum.elim_inl, Sum.elim_inr]
  have hinr : ∀ (j : κ) (s : k), s ≠ 0 →
      ((Polynomial.map (MvPolynomial.eval y) (X * (g j).reflect (g j).natDegree)).eval s = 0 ↔
          (Polynomial.map (MvPolynomial.eval y) (g j)).eval s⁻¹ = 0) := by
    intro j s hs
    let _ : Invertible s⁻¹ := invertibleOfNonzero (inv_ne_zero hs)
    rw [Polynomial.map_mul, Polynomial.map_X, eval_mul, eval_X, mul_eq_zero_iff_left hs,
      ← Polynomial.reflect_map, eval, eval,
      ← eval₂_reflect_eq_zero_iff (RingHom.id k) s⁻¹ (g j).natDegree _ natDegree_map_le]
    simp
  have htop : ∀ j : κ, (X * (g j).reflect (g j).natDegree).coeff ((g j).natDegree + 1) =
      (g j).coeff 0 := fun j => by
    rw [coeff_X_mul, coeff_reflect, revAt_le le_rfl, Nat.sub_self]
  have hinl : ∀ i, MvPolynomial.eval y ((f i).coeff ((f i).natDegree + 1)) = 0 := fun i => by
    rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), map_zero]
  refine ⟨?_, ?_⟩
  · rintro (⟨s, hs⟩ | hs)
    · refine Or.inl ⟨s, hs, fun j => ?_⟩
      by_cases hs0 : s = 0
      · subst hs0; simp
      · exact (hinr j s hs0).2 ((hfg y s hs0).1 hs j)
    · exact Or.inr ⟨hinl, fun j => by rw [htop]; exact hs j⟩
  · rintro (⟨s, hs, -⟩ | ⟨-, hs⟩)
    · exact Or.inl ⟨s, hs⟩
    · exact Or.inr fun j => by rw [← htop]; exact hs j

end AffineVariety
