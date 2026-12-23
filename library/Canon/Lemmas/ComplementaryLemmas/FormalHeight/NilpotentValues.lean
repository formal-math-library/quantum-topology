import Canon.AlgebraicTopology.ComplexOriented.QuillenFormalGroup
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-!
# Values of power series at nilpotent elements

## Main definitions

* `ComplementaryLemmas.nilpotentEval`: the evaluation of power series in finitely many variables at
  nilpotent elements of an algebra.

## Main results

* `ComplementaryLemmas.nilpotentEval_subst`: the values of composites.
* `ComplementaryLemmas.eq_of_nilpotentEval`: a power series is determined by these values.
* `ComplementaryLemmas.evalNilpotent_eq`: the sum of two nilpotent elements for a formal group law.
-/

open MvPowerSeries

noncomputable section

namespace ComplementaryLemmas

variable {A B C : Type*} [CommRing A] [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]
  {σ τ : Type*} [Finite σ] [Finite τ]

/-- Finitely many nilpotent elements of a discrete ring are topologically nilpotent. -/
theorem hasEval_of_isNilpotent [UniformSpace B] [DiscreteUniformity B] {b : σ → B}
    (hb : ∀ i, IsNilpotent (b i)) : HasEval b :=
  ⟨fun i => (hb i).isTopologicallyNilpotent, by
    simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot]⟩

variable (A) in
/-- The values of the power series at nilpotent elements. -/
def nilpotentEval (b : σ → B) (hb : ∀ i, IsNilpotent (b i)) : MvPowerSeries σ A →ₐ[A] B :=
  letI : UniformSpace A := ⊥
  letI : UniformSpace B := ⊥
  haveI : ContinuousSMul A B := ⟨continuous_of_discreteTopology⟩
  MvPowerSeries.aeval (hasEval_of_isNilpotent hb)

/-- The values in terms of the evaluation for discrete rings. -/
theorem nilpotentEval_eq_eval₂ (b : σ → B) (hb : ∀ i, IsNilpotent (b i)) (f : MvPowerSeries σ A) :
    letI : UniformSpace A := ⊥
    letI : UniformSpace B := ⊥
    nilpotentEval A b hb f = eval₂ (algebraMap A B) b f := by
  let : UniformSpace A := ⊥
  let : UniformSpace B := ⊥
  have : ContinuousSMul A B := ⟨continuous_of_discreteTopology⟩
  exact congrFun (coe_aeval (hasEval_of_isNilpotent hb)) f

/-- The values depend only on the elements. -/
theorem nilpotentEval_congr {b c : σ → B} {hb : ∀ i, IsNilpotent (b i)}
    {hc : ∀ i, IsNilpotent (c i)} (h : ∀ i, b i = c i) (f : MvPowerSeries σ A) :
    nilpotentEval A b hb f = nilpotentEval A c hc f := by
  obtain rfl : b = c := funext h
  rfl

/-- The value of a variable. -/
@[simp]
theorem nilpotentEval_X (b : σ → B) (hb : ∀ i, IsNilpotent (b i)) (i : σ) :
    nilpotentEval A b hb (X i) = b i := by
  let : UniformSpace A := ⊥
  let : UniformSpace B := ⊥
  exact (nilpotentEval_eq_eval₂ b hb _).trans (eval₂_X _ _ _)

/-- The value of a composite of power series. -/
theorem nilpotentEval_subst {a : σ → MvPowerSeries τ A} (ha : HasSubst a) (b : τ → B)
    (hb : ∀ i, IsNilpotent (b i)) (h : ∀ i, IsNilpotent (nilpotentEval A b hb (a i)))
    (f : MvPowerSeries σ A) : nilpotentEval A b hb (f.subst a) =
      nilpotentEval A (fun i => nilpotentEval A b hb (a i)) h f := by
  let : UniformSpace A := ⊥
  let : UniformSpace B := ⊥
  refine (nilpotentEval_eq_eval₂ b hb _).trans ((eval₂_subst ha (hasEval_of_isNilpotent hb) f).trans
    (Eq.trans ?_ (nilpotentEval_eq_eval₂ _ h f).symm))
  congr 1
  exact funext fun i => (nilpotentEval_eq_eval₂ b hb _).symm

/-- Homomorphisms of algebras preserve the values of power series. -/
theorem map_nilpotentEval (φ : B →ₐ[A] C) (b : σ → B) (hb : ∀ i, IsNilpotent (b i))
    (f : MvPowerSeries σ A) :
    φ (nilpotentEval A b hb f) = nilpotentEval A (fun i => φ (b i)) (fun i => (hb i).map φ) f := by
  let : UniformSpace A := ⊥
  let : UniformSpace B := ⊥
  let : UniformSpace C := ⊥
  refine (congrArg φ (nilpotentEval_eq_eval₂ b hb f)).trans (Eq.trans ?_
    (nilpotentEval_eq_eval₂ _ _ f).symm)
  refine (congrFun (comp_eval₂ (φ := algebraMap A B) continuous_of_discreteTopology
    (hasEval_of_isNilpotent hb) (ε := (φ : B →+* C)) continuous_of_discreteTopology) f).trans ?_
  rw [AlgHom.comp_algebraMap_of_tower]
  rfl

/-- The value at zero. -/
theorem nilpotentEval_zero (f : MvPowerSeries σ A) :
    nilpotentEval A (fun _ => (0 : B)) (fun _ => IsNilpotent.zero) f =
      algebraMap A B (constantCoeff f) := by
  let : UniformSpace A := ⊥
  let : UniformSpace B := ⊥
  refine (nilpotentEval_eq_eval₂ _ _ f).trans ((hasSum_eval₂ continuous_of_discreteTopology
    (hasEval_of_isNilpotent fun _ : σ => IsNilpotent.zero) f).unique ?_)
  have h := hasSum_single (f := fun d : σ →₀ ℕ => algebraMap A B (coeff d f) *
    (d.prod fun _ e => (0 : B) ^ e)) 0 fun d hd => ?_
  · simpa using h
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) (zero_pow hi))

/-- The values of the series with nilpotent constant term are nilpotent. -/
theorem isNilpotent_nilpotentEval (b : σ → B) (hb : ∀ i, IsNilpotent (b i)) {f : MvPowerSeries σ A}
    (hf : IsNilpotent (constantCoeff f)) : IsNilpotent (nilpotentEval A b hb f) := by
  let φ : B →ₐ[A] B ⧸ nilradical B := Ideal.Quotient.mkₐ A _
  have h0 (i : σ) : φ (b i) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hb i)
  have h : φ (nilpotentEval A b hb f) = algebraMap A _ (constantCoeff f) := by
    rw [map_nilpotentEval, ← nilpotentEval_zero]
    simp only [h0]
  obtain ⟨n, hn⟩ := hf
  have h1 : φ (nilpotentEval A b hb f ^ n) = 0 := by
    rw [map_pow, h, ← map_pow, hn, map_zero]
  exact IsNilpotent.of_pow (Ideal.Quotient.eq_zero_iff_mem.1 h1)

open Classical in
/-- The value of a power series is the value of a truncation. -/
theorem nilpotentEval_truncTotal (φ : MvPolynomial σ A →ₐ[A] B) {n : ℕ}
    (hφ : ∀ p ∈ MvPolynomial.idealOfVars σ A ^ n, φ p = 0)
    (hb : ∀ i, IsNilpotent (φ (MvPolynomial.X i))) (f : MvPowerSeries σ A) :
    nilpotentEval A _ hb f = φ (f.truncTotal n) := by
  let : UniformSpace A := ⊥
  let : UniformSpace B := ⊥
  refine (nilpotentEval_eq_eval₂ _ _ f).trans ((hasSum_eval₂ continuous_of_discreteTopology
    (hasEval_of_isNilpotent hb) f).unique ?_)
  have h (d : σ →₀ ℕ) : algebraMap A B (coeff d f) * (d.prod fun i e => φ (MvPolynomial.X i) ^ e) =
      φ (MvPolynomial.monomial d (coeff d f)) := by
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, φ.commutes,
      map_finsuppProd]
    simp only [map_pow]
  simp only [h]
  rw [truncTotal, truncFinset_apply, map_sum]
  refine hasSum_sum_of_ne_finset_zero fun d hd => hφ _
    ((MvPolynomial.mem_pow_idealOfVars_iff' ..).2 fun x hx => ?_)
  rw [MvPolynomial.coeff_monomial, if_neg]
  rintro rfl
  exact hd ((Finsupp.finite_of_degree_lt n).mem_toFinset.2 hx)

/-- Power series with the same values at all nilpotent elements are equal. -/
theorem eq_of_nilpotentEval {f g : MvPowerSeries σ A}
    (h : ∀ (n : ℕ) (hb : ∀ i : σ, IsNilpotent (Ideal.Quotient.mkₐ A
      (MvPolynomial.idealOfVars σ A ^ n) (MvPolynomial.X i))),
      nilpotentEval A _ hb f = nilpotentEval A _ hb g) : f = g := by
  ext d
  have h0 (p : MvPolynomial σ A) (hp : p ∈ MvPolynomial.idealOfVars σ A ^ (d.degree + 1)) :
      Ideal.Quotient.mkₐ A (MvPolynomial.idealOfVars σ A ^ (d.degree + 1)) p = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 hp
  have hb (i : σ) : IsNilpotent (Ideal.Quotient.mkₐ A
      (MvPolynomial.idealOfVars σ A ^ (d.degree + 1)) (MvPolynomial.X i)) :=
    ⟨d.degree + 1, (map_pow _ _ _).symm.trans (h0 _ (Ideal.pow_mem_pow
      (Ideal.subset_span (Set.mem_range_self i)) _))⟩
  have h1 := h (d.degree + 1) hb
  rw [nilpotentEval_truncTotal _ h0, nilpotentEval_truncTotal _ h0] at h1
  have h2 := (MvPolynomial.mem_pow_idealOfVars_iff' ..).1 (Ideal.Quotient.eq.1 h1) d
    d.degree.lt_succ_self
  rwa [MvPolynomial.coeff_sub, sub_eq_zero, coeff_truncTotal _ d.degree.lt_succ_self,
    coeff_truncTotal _ d.degree.lt_succ_self] at h2

/-- The sum of two nilpotent elements for a formal group law is its value. -/
theorem evalNilpotent_eq (F : FormalGroup A) {x : Fin 2 → B} (hx : ∀ i, IsNilpotent (x i)) :
    F.evalNilpotent (x 0) (x 1) = nilpotentEval A x hx F.toPowerSeries := by
  let : UniformSpace A := ⊥
  let : UniformSpace B := ⊥
  have h := hasSum_eval₂ (φ := algebraMap A B) continuous_of_discreteTopology
    (hasEval_of_isNilpotent hx) F.toPowerSeries
  have hp (d : Fin 2 →₀ ℕ) : (d.prod fun i e => x i ^ e) = x 0 ^ d 0 * x 1 ^ d 1 := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [hp] at h
  exact (tsum_eq_finsum (L := .unconditional _)
    h.summable.hasFiniteSupport_of_discreteTopology).symm.trans
      (h.tsum_eq.trans (nilpotentEval_eq_eval₂ x hx _).symm)

end ComplementaryLemmas
