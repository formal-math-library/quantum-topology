import Canon.Lemmas.ComplementaryLemmas.GeneralizedBernoulli.Conjugates
import Canon.Lemmas.ComplementaryLemmas.GeneralizedBernoulli.EulerProduct
import Canon.Lemmas.ComplementaryLemmas.GeneralizedBernoulli.LValue

/-!
# Stein's procedure finds the exact value

For a primitive Dirichlet character `χ ≠ 1` and an integer `n > 1` with `χ(-1) = (-1) ^ n`, the
procedure that rounds the approximations by Euler products over the primes up to `P` returns the
algebraic integer `d B_{n,χ} / n` for all large `P`.

See more: Stein, *Modular Forms: A Computational Approach*, §5.2.2.

## Main results

* `ComplementaryLemmas.GeneralizedBernoulli.tendsto_approxBernoulli`: the approximations converge.
* `ComplementaryLemmas.GeneralizedBernoulli.eventually_scaledBernoulliViaEulerProduct_eq`: the procedure
  returns the exact value.
-/

open Filter Polynomial Topology

namespace ComplementaryLemmas.GeneralizedBernoulli

/-- The coefficients of a product of factors `X - v` depend continuously on the `v`. -/
theorem tendsto_coeff_prod {ι α : Type*} {l : Filter α} (t : Finset ι) {u : α → ι → ℂ} {v : ι → ℂ}
    (h : ∀ i ∈ t, Tendsto (fun a => u a i) l (𝓝 (v i))) (j : ℕ) :
    Tendsto (fun a => (∏ i ∈ t, (X - C (u a i))).coeff j) l
      (𝓝 ((∏ i ∈ t, (X - C (v i))).coeff j)) := by
  classical
  induction t using Finset.induction_on generalizing j with
  | empty => simpa using tendsto_const_nhds
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi, coeff_mul]
    refine tendsto_finsetSum _ fun x _ => Tendsto.mul ?_ (ih (fun i hi => h i
      (Finset.mem_insert_of_mem hi)) _)
    simp only [coeff_sub, coeff_C]
    refine Tendsto.const_sub _ ?_
    split_ifs
    · exact h i (Finset.mem_insert_self i t)
    · exact tendsto_const_nhds

/-- The polynomials found by rounding the coefficients of approximations to a polynomial with
integral coefficients. -/
theorem eventually_roundCoeffs_eq {α : Type*} {l : Filter α} {P : α → ℂ[X]} {Q : ℤ[X]} {d : ℕ}
    (hP : ∀ a, (P a).natDegree = d) (hQ : Q.natDegree = d)
    (h : ∀ j, Tendsto (fun a => (P a).coeff j) l (𝓝 (Q.coeff j : ℂ))) :
    ∀ᶠ a in l, (P a).roundCoeffs = Q := by
  have hround : ∀ j, ∀ᶠ a in l, round ((P a).coeff j).re = Q.coeff j := fun j => by
    have hre := (Complex.continuous_re.tendsto _).comp (h j)
    rw [Complex.intCast_re] at hre
    have hmem : Set.Ioo ((Q.coeff j : ℝ) - 1 / 2) (Q.coeff j + 1 / 2) ∈ 𝓝 (Q.coeff j : ℝ) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hre hmem] with a ha
    exact round_eq_iff.2 ⟨ha.1.le, ha.2⟩
  have hall : ∀ᶠ a in l, ∀ j ∈ Finset.range (d + 1), round ((P a).coeff j).re = Q.coeff j :=
    (Finset.range (d + 1)).eventually_all.2 fun j _ => hround j
  filter_upwards [hall] with a ha
  rw [roundCoeffs, hP, Q.as_sum_range, hQ]
  exact Finset.sum_congr rfl fun j hj => by rw [ha j hj]

/-- The complex root of a polynomial nearest to an approximation of a root is this root, if the
approximation is good enough. -/
theorem eventually_nearestComplexRoot_eq {α : Type*} {l : Filter α} {Q : ℤ[X]} (hQ : Q ≠ 0) {z : ℂ}
    (hz : (Q.map (Int.castRingHom ℂ)).IsRoot z) {u : α → ℂ} (hu : Tendsto u l (𝓝 z)) :
    ∀ᶠ a in l, Q.nearestComplexRoot (u a) = z := by
  classical
  set t := (Q.map (Int.castRingHom ℂ)).roots.toFinset with ht
  have hQ' : Q.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hQ
  have hzt : z ∈ t := Multiset.mem_toFinset.2 ((mem_roots hQ').2 hz)
  have hne : t.Nonempty := ⟨z, hzt⟩
  have hsep : ∀ᶠ a in l, ∀ r ∈ t.erase z, ‖z - u a‖ < ‖r - u a‖ :=
    (t.erase z).eventually_all.2 fun r hr => by
      have h1 : Tendsto (fun a => ‖z - u a‖) l (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := z)).sub hu).norm
      have h2 : Tendsto (fun a => ‖r - u a‖) l (𝓝 ‖r - z‖) := (tendsto_const_nhds.sub hu).norm
      exact h1.eventually_lt h2 (norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hr)))
  filter_upwards [hsep] with a ha
  rw [nearestComplexRoot, dif_pos hne]
  have hspec := (Finset.exists_min_image t (fun r => ‖r - u a‖) hne).choose_spec
  by_contra hr
  exact (ha _ (Finset.mem_erase.2 ⟨hr, hspec.1⟩)).not_ge (hspec.2 z hzt)

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {n : ℕ}

/-- The approximations by Euler products over the primes up to `P` tend to `d B_{n,χ} / n`. -/
theorem tendsto_approxBernoulli (h : IsPrimitiveOfParity χ n) (hn : 1 < n) :
    Tendsto (fun P => χ.approxBernoulli n h (χ⁻¹.eulerProductUpTo n P)) atTop
      (𝓝 (χ.carlitzDenominator n / n * χ.bernoulli n)) := by
  rw [← bernoulliLValueFactor_mul_LFunction h.isPrimitive h.ne_one h.pos h.map_neg_one]
  exact (((tendsto_eulerProductUpTo_natCast χ⁻¹ hn).const_mul _).div_const _).const_mul _

/-- **Stein's procedure** returns the algebraic integer `d B_{n,χ} / n` itself, for all large bounds
`P`. -/
theorem eventually_scaledBernoulliViaEulerProduct_eq (h : IsPrimitiveOfParity χ n) (hn : 1 < n) :
    ∀ᶠ P in atTop, χ.scaledBernoulliViaEulerProduct n h P =
      χ.carlitzDenominator n / n * χ.bernoulli n := by
  obtain ⟨Q, hQ⟩ := exists_map_eq_prod_galoisConjugates h
  set v : DirichletCharacter ℂ N → ℂ := fun ψ => ψ.carlitzDenominator n / n * ψ.bernoulli n with hv
  set u : ℕ → {ψ // ψ ∈ χ.galoisConjugates} → ℂ := fun P ψ =>
    ψ.1.approxBernoulli n (h.of_mem_galoisConjugates ψ.2) (ψ.1⁻¹.eulerProductUpTo n P) with hu
  rw [← Finset.prod_attach] at hQ
  have hdeg : ∀ w : {ψ // ψ ∈ χ.galoisConjugates} → ℂ,
      (∏ ψ ∈ χ.galoisConjugates.attach, (X - C (w ψ))).natDegree = χ.galoisConjugates.card :=
    fun w => by rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_attach]
  have hQdeg : Q.natDegree = χ.galoisConjugates.card := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ)), hQ]
    exact hdeg fun ψ => v ψ
  have hround : ∀ᶠ P in atTop,
      (∏ ψ ∈ χ.galoisConjugates.attach, (X - C (u P ψ))).roundCoeffs = Q := by
    refine eventually_roundCoeffs_eq (fun P => hdeg (u P)) hQdeg fun j => ?_
    have hj := tendsto_coeff_prod χ.galoisConjugates.attach (u := u) (v := fun ψ => v ψ)
      (fun ψ _ => tendsto_approxBernoulli (h.of_mem_galoisConjugates ψ.2) hn) j
    rwa [← hQ, coeff_map] at hj
  have hχ : χ ∈ χ.galoisConjugates :=
    mem_galoisConjugates.2 ⟨1, Nat.coprime_one_left _, pow_one χ⟩
  have hroot : (Q.map (Int.castRingHom ℂ)).IsRoot (v χ) := by
    rw [hQ, IsRoot.def, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_attach _ ⟨χ, hχ⟩) (by simp [hv])
  have hQ0 : Q ≠ 0 := fun h0 => by
    rw [h0, Polynomial.map_zero] at hQ
    exact (monic_prod_of_monic _ _ fun ψ _ => monic_X_sub_C _).ne_zero hQ.symm
  filter_upwards [hround, eventually_nearestComplexRoot_eq hQ0 hroot (tendsto_approxBernoulli h hn)]
    with P h1 h2
  refine Eq.trans ?_ h2
  rw [← h1]
  rfl

end ComplementaryLemmas.GeneralizedBernoulli
