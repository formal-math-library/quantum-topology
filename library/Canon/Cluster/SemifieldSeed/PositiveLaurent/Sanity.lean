/-
Tests of the Laurent polynomials with nonnegative coefficients in a cluster.
-/
import Canon.Cluster.SemifieldSeed.PositiveLaurent
import Canon.Lemmas.Cluster.SemifieldSeed.RankOneCoeff
import Canon.Lemmas.Cluster.SemifieldSeed.RankOneExample

/-!
# Tests of positive Laurent polynomials in a cluster
-/

namespace Cluster.PositiveLaurentTest

open ClusterAlgebra SemifieldSeed

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {ι : Type*} [Fintype ι] (S : SemifieldSeed P F ι)

/-- The coefficient times a monomial with integer exponents. -/
noncomputable def term (p : P) (e : ι → ℤ) : F := coeff p * ∏ i, S.x i ^ e i

theorem term_mul (p q : P) (e f : ι → ℤ) :
    term S p e * term S q f = term S (p * q) (e + f) := by
  simp [term, zpow_add₀ (S.algebraicIndependent.ne_zero _), Finset.prod_mul_distrib]
  ring

theorem term_mem (p : P) (e : ι → ℤ) : term S p e ∈ S.positiveLaurent := by
  refine mul_mem (Subsemiring.subset_closure (.inl (.inl ⟨p, rfl⟩)))
    (prod_mem fun i _ => ?_)
  obtain ⟨n, hn | hn⟩ := (e i).eq_nat_or_neg
  · rw [hn, zpow_natCast]
    exact pow_mem (Subsemiring.subset_closure (.inl (.inr ⟨i, rfl⟩))) _
  · rw [hn, zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem (Subsemiring.subset_closure (.inr ⟨i, rfl⟩)) _

/-- The source's description: a positive Laurent polynomial is exactly a finite sum of products
of a coefficient and a monomial with integer exponents. -/
theorem mem_iff (z : F) : z ∈ S.positiveLaurent ↔
    ∃ (k : ℕ) (p : Fin k → P) (e : Fin k → ι → ℤ), z = ∑ a, term S (p a) (e a) := by
  constructor
  · intro hz
    have hz' : z ∈ AddSubmonoid.closure (Set.range fun q : P × (ι → ℤ) => term S q.1 q.2) := by
      let G := Set.range fun q : P × (ι → ℤ) => term S q.1 q.2
      have h1 : (1 : F) ∈ G := ⟨(1, 0), by simp [term]⟩
      induction hz using Subsemiring.closure_induction with
      | mem z hz =>
        classical
        refine AddSubmonoid.subset_closure ?_
        rcases hz with (⟨p, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
        · exact ⟨(p, 0), by simp [term]⟩
        · exact ⟨(1, Pi.single i 1), by simp [term, Pi.single_apply, Finset.prod_ite_eq']⟩
        · exact ⟨(1, Pi.single i (-1)), by
            simp [term, Pi.single_apply, Finset.prod_ite_eq']⟩
      | zero => exact zero_mem _
      | one => exact AddSubmonoid.subset_closure h1
      | add a b _ _ ha hb => exact add_mem ha hb
      | mul a b ha' hb' ha hb =>
        clear ha' hb'
        induction ha using AddSubmonoid.closure_induction with
        | mem a ha =>
          induction hb using AddSubmonoid.closure_induction with
          | mem b hb =>
            obtain ⟨q, rfl⟩ := ha
            obtain ⟨r, rfl⟩ := hb
            exact AddSubmonoid.subset_closure
              ⟨(q.1 * r.1, q.2 + r.2), (term_mul S q.1 r.1 q.2 r.2).symm⟩
          | zero => simp
          | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
        | zero => simp
        | add a c _ _ ha hc => rw [add_mul]; exact add_mem ha hc
    obtain ⟨l, hl, rfl⟩ := AddSubmonoid.exists_list_of_mem_closure hz'
    choose q hq using fun a : Fin l.length => hl l[a.1] (List.getElem_mem _)
    exact ⟨l.length, fun a => (q a).1, fun a => (q a).2, by
      simp [hq, Fin.sum_univ_getElem]⟩
  · rintro ⟨k, p, e, rfl⟩
    exact sum_mem fun a _ => term_mem S _ _

omit [Fintype ι] in
/-- A positive Laurent polynomial is a Laurent polynomial over `ℤP`. -/
theorem le_laurentRing {z : F} (hz : z ∈ S.positiveLaurent) : z ∈ S.laurentRing := by
  induction hz using Subsemiring.closure_induction with
  | mem z hz =>
    rcases hz with (⟨p, rfl⟩ | h) | h
    · exact S.laurentRing.algebraMap_mem _
    · exact Algebra.subset_adjoin (.inl h)
    · exact Algebra.subset_adjoin (.inr h)
  | zero => exact zero_mem _
  | one => exact one_mem _
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | mul _ _ _ _ ha hb => exact mul_mem ha hb

/-- One mutation gives a positive Laurent polynomial: the exchange variable. -/
theorem exchangeVariable_mem (k : ι) : S.exchangeVariable k ∈ S.positiveLaurent := by
  have hp : ∀ p : P, (coeff p : F) ∈ S.positiveLaurent := fun p =>
    Subsemiring.subset_closure (.inl (.inl ⟨p, rfl⟩))
  have hx : ∀ i, S.x i ∈ S.positiveLaurent := fun i =>
    Subsemiring.subset_closure (.inl (.inr ⟨i, rfl⟩))
  rw [exchangeVariable, div_eq_mul_inv, mul_inv]
  refine mul_mem (add_mem (mul_mem (hp _) (prod_mem fun i _ => pow_mem (hx i) _))
    (prod_mem fun i _ => pow_mem (hx i) _))
    (mul_mem ?_ (Subsemiring.subset_closure (.inr ⟨k, rfl⟩)))
  have h : (coeff (S.y k + 1) : F)⁻¹ = coeff (S.y k + 1)⁻¹ := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← map_mul, mul_inv_cancel, map_one]
  exact h ▸ hp _

omit [Fintype ι] in
/-- After multiplying by a monomial a positive Laurent polynomial is a polynomial, and its
coefficients are natural numbers if every element of `P` is read as `1`. -/
theorem exists_natPolynomial {z : F} (hz : z ∈ S.positiveLaurent) :
    ∃ (p : MvPolynomial ι (MonoidAlgebra ℤ P)) (m : ι →₀ ℕ),
      z * MvPolynomial.aeval S.x (MvPolynomial.monomial m (1 : MonoidAlgebra ℤ P)) =
        MvPolynomial.aeval S.x p ∧
      p.map (MonoidAlgebra.lift ℤ ℤ P (1 : P →* ℤ)).toRingHom ∈
        (MvPolynomial.map (σ := ι) (Nat.castRingHom ℤ)).rangeS := by
  induction hz using Subsemiring.closure_induction with
  | mem z hz =>
    rcases hz with (⟨p, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨MvPolynomial.C (MonoidAlgebra.of ℤ P p), 0, by simp [coeff], 1, by simp⟩
    · exact ⟨MvPolynomial.X i, 0, by simp, MvPolynomial.X i, by simp⟩
    · exact ⟨1, Finsupp.single i 1, by
        simp [MvPolynomial.aeval_monomial, inv_mul_cancel₀ (S.algebraicIndependent.ne_zero i)],
        1, by simp⟩
  | zero => exact ⟨0, 0, by simp, 0, by simp⟩
  | one => exact ⟨1, 0, by simp, 1, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨p, m, hp, hp0⟩ := ha
    obtain ⟨q, n, hq, hq0⟩ := hb
    refine ⟨p * MvPolynomial.monomial n 1 + q * MvPolynomial.monomial m 1, m + n, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, ← hp, ← hq,
        ← one_mul (1 : MonoidAlgebra ℤ P), ← MvPolynomial.monomial_mul, map_mul, one_mul]
      ring
    · rw [map_add, map_mul, map_mul]
      exact add_mem (mul_mem hp0 ⟨.monomial n 1, by simp⟩) (mul_mem hq0 ⟨.monomial m 1, by simp⟩)
  | mul a b _ _ ha hb =>
    obtain ⟨p, m, hp, hp0⟩ := ha
    obtain ⟨q, n, hq, hq0⟩ := hb
    refine ⟨p * q, m + n, ?_, ?_⟩
    · rw [map_mul, ← hp, ← hq,
        ← one_mul (1 : MonoidAlgebra ℤ P), ← MvPolynomial.monomial_mul, map_mul, one_mul]
      ring
    · rw [map_mul]
      exact mul_mem hp0 hq0

omit [Fintype ι] in
/-- The sum of the coefficients of a positive Laurent polynomial, read with every variable and
every element of `P` set to `1`, is a natural number: after multiplying by a monomial it is a
polynomial whose value at `1` is not negative. -/
theorem eps_nonneg {z : F} (hz : z ∈ S.positiveLaurent) :
    ∃ (p : MvPolynomial ι (MonoidAlgebra ℤ P)) (m : ι →₀ ℕ),
      z * MvPolynomial.aeval S.x (MvPolynomial.monomial m (1 : MonoidAlgebra ℤ P)) =
        MvPolynomial.aeval S.x p ∧
      0 ≤ MvPolynomial.eval₂Hom (MonoidAlgebra.lift ℤ ℤ P (1 : P →* ℤ)).toRingHom
        (fun _ => 1) p := by
  obtain ⟨p, m, hp, q, hq⟩ := exists_natPolynomial S hz
  refine ⟨p, m, hp, ?_⟩
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq_eval_map, ← hq]
  exact (MvPolynomial.map_eval (Nat.castRingHom ℤ) (fun _ => 1) q).subst
    (motive := fun a => 0 ≤ a) (Int.natCast_nonneg _)

omit [Fintype ι] in
/-- Positivity excludes subtraction: `-1` is no positive Laurent polynomial. -/
theorem neg_one_notMem : (-1 : F) ∉ S.positiveLaurent := by
  intro h
  obtain ⟨p, m, hp, hp0⟩ := eps_nonneg S h
  have hpm : p = -MvPolynomial.monomial m 1 := S.algebraicIndependent (by
    rw [map_neg, ← hp, neg_one_mul])
  simp [hpm] at hp0

/-- In rank one with trivial coefficients both cluster variables `x` and `2 / x` are positive. -/
theorem rankOne_mem : ∀ z ∈ RankOneExample.seed.clusterVariables,
    z ∈ RankOneExample.seed.positiveLaurent := by
  rw [RankOneExample.clusterVariables_eq]
  rintro z (rfl | rfl)
  · exact Subsemiring.subset_closure (.inl (.inr ⟨0, rfl⟩))
  · rw [div_eq_mul_inv, ← one_add_one_eq_two]
    exact mul_mem (add_mem (one_mem _) (one_mem _)) (Subsemiring.subset_closure (.inr ⟨0, rfl⟩))

end Cluster.PositiveLaurentTest

namespace Cluster.PositiveLaurentTest

open ClusterAlgebra SemifieldSeed

/-- The inverse of a cluster variable is allowed: the exponents are arbitrary integers. -/
theorem x_inv_mem {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    (S : SemifieldSeed P F (Fin 1)) : (S.x 0)⁻¹ ∈ S.positiveLaurent :=
  Subsemiring.subset_closure (.inr ⟨0, rfl⟩)

/-- In rank one the inverse of the variable is positive. -/
theorem rankOne_x_inv_mem :
    (RankOneExample.seed.x 0)⁻¹ ∈ RankOneExample.seed.positiveLaurent :=
  x_inv_mem _

/-- In rank one `-1` is not positive. -/
theorem rankOne_neg_one_notMem :
    (-1 : RankOneExample.F) ∉ RankOneExample.seed.positiveLaurent :=
  neg_one_notMem _

/-- Positive values are not enough: `x² - x + 1`, the quotient of `x³ + 1` by `x + 1`, is no
positive Laurent polynomial. -/
theorem rankOne_sq_sub_notMem :
    (RankOneExample.seed.x 0 ^ 2 - RankOneExample.seed.x 0 + 1 : RankOneExample.F) ∉
      RankOneExample.seed.positiveLaurent := by
  intro h
  obtain ⟨p, m, hp, q, hq⟩ := exists_natPolynomial _ h
  have hpm : p = (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 + 1) * MvPolynomial.monomial m 1 :=
    RankOneExample.seed.algebraicIndependent (by simp [← hp])
  rw [hpm] at hq
  have h0 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  have h1 := congrArg (MvPolynomial.coeff (Finsupp.single 0 1 + m)) hq
  simp [MvPolynomial.coeff_map, MvPolynomial.coeff_mul_monomial, MvPolynomial.coeff_X_pow,
    MvPolynomial.coeff_one, h0] at h1

/-- With one generator of the coefficient group the generator is positive: the coefficients are not
numbers alone. -/
theorem rankOneCoeff_gen_mem :
    (coeff RankOneCoeff.gen : RankOneCoeff.F) ∈ (RankOneCoeff.seed 1).positiveLaurent :=
  Subsemiring.subset_closure (.inl (.inl ⟨_, rfl⟩))

end Cluster.PositiveLaurentTest
