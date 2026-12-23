/-
Values of power series at nilpotent elements.
-/
import Canon.AlgebraicTopology.ComplexOriented.QuillenFormalGroup
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# Values of power series at nilpotent elements

A power series over `R` in finitely many variables has values at nilpotent elements of an algebra
`B` over `R`.  Natural operations on nilpotent elements are given by power series.  A natural group
structure on the nilpotent elements is therefore given by a formal group law.

## Main definitions and results

* `ComplementaryLemmas.NilpotentValues.value`: the values.
* `ComplementaryLemmas.NilpotentValues.exists_series`: natural operations are power series.
* `ComplementaryLemmas.NilpotentValues.exists_formalGroup`: natural group structures are formal group laws.
-/

open MvPowerSeries

noncomputable section

namespace ComplementaryLemmas.NilpotentValues

section Value

variable {σ τ R B C : Type*} [Finite σ] [Finite τ] [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra R C] {b : σ → B} (hb : ∀ i, IsNilpotent (b i))

/-- The values of power series at nilpotent elements. -/
def value : MvPowerSeries σ R →ₐ[R] B :=
  letI : UniformSpace R := ⊥
  letI : UniformSpace B := ⊥
  haveI : ContinuousSMul R B := ⟨continuous_of_discreteTopology⟩
  MvPowerSeries.aeval (a := b) ⟨fun i => (hb i).isTopologicallyNilpotent, by
    simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot]⟩

/-- The value of a polynomial. -/
theorem value_coe (p : MvPolynomial σ R) : value hb (p : MvPowerSeries σ R) = p.aeval b :=
  letI : UniformSpace R := ⊥
  letI : UniformSpace B := ⊥
  haveI : ContinuousSMul R B := ⟨continuous_of_discreteTopology⟩
  MvPowerSeries.aeval_coe _ p

/-- The value of a variable. -/
theorem value_X (i : σ) : value hb (X i : MvPowerSeries σ R) = b i := by
  rw [← MvPolynomial.coe_X, value_coe, MvPolynomial.aeval_X]

/-- Homomorphisms of algebras commute with values. -/
theorem map_value (φ : B →ₐ[R] C) (P : MvPowerSeries σ R) :
    φ (value hb P) = value (fun i => (hb i).map φ) P := by
  let _ : UniformSpace R := ⊥
  let _ : UniformSpace B := ⊥
  let _ : UniformSpace C := ⊥
  have : ContinuousSMul R B := ⟨continuous_of_discreteTopology⟩
  have : ContinuousSMul R C := ⟨continuous_of_discreteTopology⟩
  exact DFunLike.congr_fun (MvPowerSeries.comp_aeval (a := b)
    ⟨fun i => (hb i).isTopologicallyNilpotent, by
      simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot]⟩
    (ε := φ) continuous_of_discreteTopology) P

/-- Values at equal elements are equal. -/
theorem value_congr {b' : σ → B} (e : ∀ i, b i = b' i) (hb' : ∀ i, IsNilpotent (b' i))
    (P : MvPowerSeries σ R) : value hb P = value hb' P := by
  obtain rfl := funext e
  rfl

/-- The value of a substitution. -/
theorem value_subst {a : τ → MvPowerSeries σ R} (ha : HasSubst a)
    (h : ∀ i, IsNilpotent (value hb (a i))) (P : MvPowerSeries τ R) :
    value hb (P.subst a) = value h P := by
  let _ : UniformSpace R := ⊥
  let _ : UniformSpace B := ⊥
  have : ContinuousSMul R B := ⟨continuous_of_discreteTopology⟩
  have hb' : HasEval b := ⟨fun i => (hb i).isTopologicallyNilpotent, by
    simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot]⟩
  exact comp_subst_apply ha (MvPowerSeries.continuous_aeval hb') P

/-- The value is zero if all terms vanish. -/
theorem value_eq_zero {P : MvPowerSeries σ R}
    (h : ∀ d : σ →₀ ℕ, coeff d P • (d.prod fun i e => b i ^ e) = 0) : value hb P = 0 := by
  let _ : UniformSpace R := ⊥
  let _ : UniformSpace B := ⊥
  have : ContinuousSMul R B := ⟨continuous_of_discreteTopology⟩
  have hb' : HasEval b := ⟨fun i => (hb i).isTopologicallyNilpotent, by
    simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot]⟩
  exact (hasSum_aeval hb' P).unique ((funext h) ▸ hasSum_zero)

end Value

section Jets

variable (σ R : Type*) [CommRing R] (N : ℕ)

/-- Polynomials modulo the monomials of degree at least `N`. -/
abbrev Jet : Type _ := MvPolynomial σ R ⧸ MvPolynomial.idealOfVars σ R ^ N

variable {σ}

/-- The class of a variable. -/
def jetVar (i : σ) : Jet σ R N :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

/-- The classes of the variables are nilpotent. -/
theorem isNilpotent_jetVar (i : σ) : IsNilpotent (jetVar R N i) :=
  ⟨N, (map_pow _ _ N).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) N))⟩

variable {R N} [Finite σ]

/-- The value of a power series at the variables is its truncation. -/
theorem value_jetVar (P : MvPowerSeries σ R) :
    value (isNilpotent_jetVar R N) P = Ideal.Quotient.mk _ (truncTotal N P) := by
  have h₁ : (truncTotal N P).aeval (jetVar R N) = Ideal.Quotient.mk _ (truncTotal N P) :=
    (DFunLike.congr_fun (MvPolynomial.mkₐ_eq_aeval (MvPolynomial.idealOfVars σ R ^ N)) _).symm
  rw [← h₁, ← value_coe (isNilpotent_jetVar R N), ← sub_eq_zero, ← map_sub]
  refine value_eq_zero _ fun d => ?_
  by_cases hd : Finsupp.degree d < N
  · rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hd, sub_self, zero_smul]
  · have h₂ : (d.prod fun i e => jetVar R N i ^ e) = 0 := by
      have e : (d.prod fun i e => jetVar R N i ^ e) =
          Ideal.Quotient.mk _ (MvPolynomial.monomial d (1 : R)) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd]
        exact Finsupp.prod_congr fun i _ => (map_pow _ _ _).symm
      rw [e, Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_pow_idealOfVars_iff']
      intro x hx
      classical
      rw [MvPolynomial.coeff_monomial, if_neg]
      rintro rfl
      exact hd hx
    rw [h₂, smul_zero]

/-- Power series with the same values at the variables are equal. -/
theorem ext_value {P Q : MvPowerSeries σ R}
    (h : ∀ N, value (isNilpotent_jetVar R N) P = value (isNilpotent_jetVar R N) Q) : P = Q := by
  ext d
  have := h (Finsupp.degree d + 1)
  rw [value_jetVar, value_jetVar, Ideal.Quotient.eq, MvPolynomial.mem_pow_idealOfVars_iff'] at this
  have h' := this d (Nat.lt_succ_self _)
  rwa [MvPolynomial.coeff_sub, coeff_truncTotal _ (Nat.lt_succ_self _),
    coeff_truncTotal _ (Nat.lt_succ_self _), sub_eq_zero] at h'

end Jets

section Operations

universe u

open CategoryTheory

variable {σ : Type} [Finite σ] {R : Type u} [CommRing R]

/-- **Natural operations on nilpotent elements are power series.** -/
theorem exists_series (op : ∀ (B : CommAlgCat.{u} R) (b : σ → B), (∀ i, IsNilpotent (b i)) → B)
    (hop : ∀ (B C : CommAlgCat.{u} R) (φ : B →ₐ[R] C) (b) (hb : ∀ i, IsNilpotent (b i)),
      op C (fun i => φ (b i)) (fun i => (hb i).map φ) = φ (op B b hb)) :
    ∃ P : MvPowerSeries σ R, ∀ (B : CommAlgCat.{u} R) (b : σ → B) (hb : ∀ i, IsNilpotent (b i)),
      op B b hb = value hb P := by
  choose p hp using fun N => Ideal.Quotient.mk_surjective
    (op (.of R (Jet σ R N)) (jetVar R N) (isNilpotent_jetVar R N))
  have hle {M N : ℕ} (h : M ≤ N) (d : σ →₀ ℕ) (hd : Finsupp.degree d < M) :
      (p N).coeff d = (p M).coeff d := by
    have h₁ := hop (.of R (Jet σ R N)) (.of R (Jet σ R M))
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h)) (jetVar R N) (isNilpotent_jetVar R N)
    have h₂ : Ideal.Quotient.mk (MvPolynomial.idealOfVars σ R ^ M) (p M) =
        Ideal.Quotient.mk (MvPolynomial.idealOfVars σ R ^ M) (p N) :=
      (hp M).trans (h₁.trans (congrArg _ (hp N).symm))
    rw [Ideal.Quotient.eq, MvPolynomial.mem_pow_idealOfVars_iff'] at h₂
    have h₃ := h₂ d hd
    rw [MvPolynomial.coeff_sub, sub_eq_zero] at h₃
    exact h₃.symm
  let P : MvPowerSeries σ R := fun d => (p (Finsupp.degree d + 1)).coeff d
  have hP (N : ℕ) : op (.of R (Jet σ R N)) (jetVar R N) (isNilpotent_jetVar R N) =
      value (isNilpotent_jetVar R N) P := by
    rw [value_jetVar]
    refine (hp N).symm.trans ?_
    rw [Ideal.Quotient.eq, MvPolynomial.mem_pow_idealOfVars_iff']
    intro d hd
    rw [MvPolynomial.coeff_sub, coeff_truncTotal _ hd, sub_eq_zero]
    exact hle hd d (Nat.lt_succ_self _)
  refine ⟨P, fun B b hb => ?_⟩
  obtain ⟨N, hN⟩ : IsNilpotent (Ideal.span (Set.range b)) :=
    (Ideal.FG.isNilpotent_iff_le_nilradical (Submodule.fg_span (Set.finite_range b))).2
      (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hb i))
  let φ : Jet σ R N →ₐ[R] B := Ideal.Quotient.liftₐ _ (MvPolynomial.aeval b) fun a ha => by
    have h₁ : Ideal.map (MvPolynomial.aeval b) (MvPolynomial.idealOfVars σ R ^ N) = ⊥ := by
      rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
      refine Eq.trans ?_ hN
      congr 3
      funext i
      exact MvPolynomial.aeval_X b i
    exact (Ideal.mem_bot).1 (h₁ ▸ Ideal.mem_map_of_mem _ ha)
  have hφ (i) : φ (jetVar R N i) = b i := MvPolynomial.aeval_X b i
  have h₁ := hop (.of R (Jet σ R N)) B φ (jetVar R N) (isNilpotent_jetVar R N)
  have h₂ := map_value (isNilpotent_jetVar R N) φ P
  rw [hP] at h₁
  have h₃ := h₁.trans h₂
  simp only [hφ] at h₃
  exact h₃

/-- The operations of a formal group law are its values. -/
theorem evalNilpotent_eq_value (F : FormalGroup R) {B : Type*} [CommRing B] [Algebra R B]
    {b : Fin 2 → B} (hb : ∀ i, IsNilpotent (b i)) :
    F.evalNilpotent (b 0) (b 1) = value hb F.toPowerSeries := by
  let _ : UniformSpace R := ⊥
  let _ : UniformSpace B := ⊥
  have : ContinuousSMul R B := ⟨continuous_of_discreteTopology⟩
  have hb' : HasEval b := ⟨fun i => (hb i).isTopologicallyNilpotent, by
    simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot]⟩
  have hn' := hb
  choose n hn using hn'
  have h : Function.support (fun d : Fin 2 →₀ ℕ => algebraMap R B
      (MvPowerSeries.coeff d F.toPowerSeries) * (b 0 ^ d 0 * b 1 ^ d 1)) ⊆
        ↑(Finset.Iic (Finsupp.equivFunOnFinite.symm n)) := by
    intro d hd
    rw [Finset.coe_Iic, Set.mem_Iic, Finsupp.le_iff]
    intro i _
    by_contra hi
    rw [not_le, Finsupp.coe_equivFunOnFinite_symm] at hi
    refine hd ?_
    dsimp only
    match i with
    | 0 => rw [pow_eq_zero_of_le hi.le (hn 0), zero_mul, mul_zero]
    | 1 => rw [pow_eq_zero_of_le hi.le (hn 1), mul_zero, mul_zero]
  rw [FormalGroup.evalNilpotent, finsum_eq_sum_of_support_subset _ h]
  refine HasSum.unique (hasSum_sum_of_ne_finset_zero fun d hd => ?_)
    ((hasSum_aeval hb' F.toPowerSeries).congr_fun fun d => ?_)
  · exact Function.notMem_support.1 fun h' => hd (h h')
  · rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Algebra.smul_def]

/-- The value of a power series at an element with square zero. -/
theorem value_eps {b : Fin 2 → DualNumber R} (hb : ∀ i, IsNilpotent (b i)) {i j : Fin 2}
    (hij : i ≠ j) (hi : b i = DualNumber.eps) (hj : b j = 0) (P : MvPowerSeries (Fin 2) R) :
    value hb P = TrivSqZeroExt.inl (coeff 0 P) +
      TrivSqZeroExt.inr (coeff (Finsupp.single i 1) P) := by
  obtain ⟨p, hp⟩ : ∃ p : MvPolynomial (Fin 2) R, p = MvPolynomial.C (coeff 0 P) +
      MvPolynomial.C (coeff (Finsupp.single i 1) P) * MvPolynomial.X i := ⟨_, rfl⟩
  have h₁ : value hb (p : MvPowerSeries (Fin 2) R) = TrivSqZeroExt.inl (coeff 0 P) +
      TrivSqZeroExt.inr (coeff (Finsupp.single i 1) P) := by
    rw [value_coe, hp, map_add, map_mul, MvPolynomial.aeval_X, hi, MvPolynomial.aeval_C,
      MvPolynomial.aeval_C]
    change TrivSqZeroExt.inl _ + TrivSqZeroExt.inl _ * TrivSqZeroExt.inr 1 = _
    rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
    rfl
  rw [← h₁, ← sub_eq_zero, ← map_sub]
  refine value_eq_zero hb fun d => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  by_cases hj' : d j = 0
  · have hd : d = Finsupp.single i (d i) := Finsupp.ext fun k => by
      rcases (by decide : ∀ i j : Fin 2, i ≠ j → ∀ k, k = i ∨ k = j) i j hij k with rfl | rfl
      · rw [Finsupp.single_eq_same]
      · rw [hj', Finsupp.single_eq_of_ne hij.symm]
    rcases Nat.lt_or_ge (d i) 2 with h₂ | h₂
    · have h₃ : MvPowerSeries.coeff d (P - (p : MvPowerSeries (Fin 2) R)) = 0 := by
        rw [map_sub, MvPolynomial.coeff_coe, hp, MvPolynomial.coeff_add, MvPolynomial.coeff_C,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        rcases Nat.lt_succ_iff_lt_or_eq.1 h₂ with h₃ | h₃
        · obtain rfl : d = 0 := by rw [hd, Nat.lt_one_iff.1 h₃, Finsupp.single_zero]
          simp
        · rw [h₃] at hd
          subst hd
          simp [eq_comm (a := (0 : Fin 2 →₀ ℕ))]
      rw [h₃, zero_smul]
    · rw [Finset.prod_eq_zero (Finset.mem_univ i), smul_zero]
      rw [hi]
      exact pow_eq_zero_of_le h₂ ((pow_two _).trans DualNumber.eps_mul_eps)
  · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, zero_pow hj']), smul_zero]

/-- The first coefficients of a power series that is `X` or `Y` at elements with square zero. -/
theorem coeff_of_value_eq_eps {b : Fin 2 → DualNumber R} {hb : ∀ i, IsNilpotent (b i)} {i j : Fin 2}
    (hij : i ≠ j) (hi : b i = DualNumber.eps) (hj : b j = 0) {P : MvPowerSeries (Fin 2) R}
    (h : value hb P = DualNumber.eps) :
    constantCoeff P = 0 ∧ coeff (Finsupp.single i 1) P = 1 := by
  rw [value_eps hb hij hi hj] at h
  have h₁ := congrArg TrivSqZeroExt.fst h
  have h₂ := congrArg TrivSqZeroExt.snd h
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero] at h₁
  rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at h₂
  exact ⟨h₁, h₂⟩

/-- **Natural group structures on nilpotent elements are formal group laws.** -/
theorem exists_formalGroup
    (op : ∀ B : CommAlgCat.{u} R, {b : B // IsNilpotent b} → {b : B // IsNilpotent b} →
      {b : B // IsNilpotent b})
    (map_op : ∀ (B C : CommAlgCat.{u} R) (φ : B →ₐ[R] C) (x y : {b : B // IsNilpotent b}),
      (op C ⟨φ x.1, x.2.map φ⟩ ⟨φ y.1, y.2.map φ⟩).1 = φ (op B x y).1)
    (zero_op : ∀ (B : CommAlgCat.{u} R) x, op B ⟨0, IsNilpotent.zero⟩ x = x)
    (op_zero : ∀ (B : CommAlgCat.{u} R) x, op B x ⟨0, IsNilpotent.zero⟩ = x)
    (op_assoc : ∀ (B : CommAlgCat.{u} R) x y z, op B (op B x y) z = op B x (op B y z)) :
    ∃ F : FormalGroup R, ∀ (B : CommAlgCat.{u} R) x y,
      (op B x y).1 = F.evalNilpotent (x.1 : B) y.1 := by
  obtain ⟨P, hP⟩ := exists_series (σ := Fin 2)
    (fun B b hb => (op B ⟨b 0, hb 0⟩ ⟨b 1, hb 1⟩).1)
    fun B C φ b hb => map_op B C φ ⟨b 0, hb 0⟩ ⟨b 1, hb 1⟩
  have hop {B : CommAlgCat.{u} R} {b : Fin 2 → B} (hb : ∀ i, IsNilpotent (b i)) (x y)
      (hx : b 0 = x.1) (hy : b 1 = y.1) : value hb P = (op B x y).1 := by
    obtain ⟨x, hx'⟩ := x
    obtain ⟨y, hy'⟩ := y
    obtain rfl := hx
    obtain rfl := hy
    exact (hP B b hb).symm
  let ε : {b : DualNumber R // IsNilpotent b} :=
    ⟨DualNumber.eps, 2, (pow_two _).trans DualNumber.eps_mul_eps⟩
  let D : CommAlgCat.{u} R := .of R (DualNumber R)
  have h₁ := hop (B := D) (b := ![ε.1, 0]) (fun i => by
    fin_cases i
    exacts [ε.2, IsNilpotent.zero]) ε ⟨0, IsNilpotent.zero⟩ rfl rfl
  have h₂ := hop (B := D) (b := ![0, ε.1]) (fun i => by
    fin_cases i
    exacts [IsNilpotent.zero, ε.2]) ⟨0, IsNilpotent.zero⟩ ε rfl rfl
  rw [op_zero] at h₁
  rw [zero_op] at h₂
  obtain ⟨h₀, h₁⟩ := coeff_of_value_eq_eps (by decide : (0 : Fin 2) ≠ 1) rfl rfl h₁
  obtain ⟨-, h₂⟩ := coeff_of_value_eq_eps (by decide : (1 : Fin 2) ≠ 0) rfl rfl h₂
  refine ⟨⟨P, h₀, h₁, h₂, ext_value fun N => ?_⟩, fun B x y => ?_⟩
  · let J : CommAlgCat.{u} R := .of R (Jet (Fin 3) R N)
    let v (i : Fin 3) : {b : J // IsNilpotent b} := ⟨jetVar R N i, isNilpotent_jetVar R N i⟩
    have key {a : Fin 2 → MvPowerSeries (Fin 3) R} (ha : HasSubst a)
        (x y : {b : J // IsNilpotent b})
        (hx : value (isNilpotent_jetVar R N) (a 0) = x.1)
        (hy : value (isNilpotent_jetVar R N) (a 1) = y.1) :
        value (isNilpotent_jetVar R N) (P.subst a) = (op J x y).1 := by
      refine (value_subst _ ha (fun i => ?_) P).trans (hop _ x y hx hy)
      match i with
      | 0 => exact hx ▸ x.2
      | 1 => exact hy ▸ y.2
    refine (key (.cons_subst_zero_left 0 1 2 h₀) (op J (v 0) (v 1)) (v 2)
      (key .X_X (v 0) (v 1) (value_X _ 0) (value_X _ 1)) (value_X _ 2)).trans ?_
    rw [op_assoc]
    exact (key (.cons_subst_zero_right 0 1 2 h₀) (v 0) (op J (v 1) (v 2)) (value_X _ 0)
      (key .X_X (v 1) (v 2) (value_X _ 1) (value_X _ 2))).symm
  · refine (hop (b := ![x.1, y.1]) (fun i => ?_) x y rfl rfl).symm.trans
      (evalNilpotent_eq_value ⟨P, h₀, h₁, h₂, _⟩ _).symm
    match i with
    | 0 => exact x.2
    | 1 => exact y.2

end Operations

end ComplementaryLemmas.NilpotentValues
