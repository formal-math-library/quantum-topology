/-
Cluster algebras of finite type have finitely many seeds.
-/
import Canon.Cluster.SemifieldSeed

/-!
# Finite type by seeds

The source calls a cluster algebra of finite type when it has finitely many cluster variables, and
goes on to say that it has then only finitely many seeds, hence finitely many exchange matrices.
Here this is proved for coefficients in any semifield: the cluster of a seed together with its
exchange variables determines each column of the exchange matrix up to a sign.  Some authors take
the finiteness of the set of seeds as the definition.

## Main results

* `Checks.ClusterFiniteType.isFiniteType_iff_finite_seeds`: finite type means finitely many seeds.
* `Checks.ClusterFiniteType.finite_exchangeMatrices`: there are finitely many exchange matrices.
-/

open ClusterAlgebra Cluster

namespace Checks.ClusterFiniteType

/-- Two formal sums of two elements agree only when the elements do, up to their order. -/
theorem eq_or_eq_of_indicator {α : Type*} [DecidableEq α] {a b c d : α}
    (h : ∀ t, (if a = t then (1 : ℤ) else 0) + (if b = t then 1 else 0) =
      (if c = t then 1 else 0) + if d = t then 1 else 0) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha := h a
  have hb := h b
  have hc := h c
  have hd := h d
  by_cases h1 : a = c
  · subst h1
    refine Or.inl ⟨rfl, by_contra fun h2 => ?_⟩
    simp [Ne.symm h2] at hb
  · have h2 : a = d := by
      by_contra h2
      simp [Ne.symm h1, Ne.symm h2] at ha
      split_ifs at ha <;> omega
    subst h2
    refine Or.inr ⟨rfl, by_contra fun h3 => ?_⟩
    simp [Ne.symm h3] at hb

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The coefficients of a monomial whose coefficient is an element of the semifield. -/
theorem coeff_monomial_of [DecidableEq ι] [DecidableEq P] (m : ι →₀ ℕ) (p : P)
    (t : (ι →₀ ℕ) × P) :
    (MvPolynomial.coeff t.1 (MvPolynomial.monomial m (MonoidAlgebra.of ℤ P p))).coeff t.2 =
      if (m, p) = t then 1 else 0 := by
  obtain ⟨n, r⟩ := t
  rw [MvPolynomial.coeff_monomial]
  by_cases h1 : m = n <;> by_cases h2 : p = r <;>
    simp [h1, h2, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]

/-- The polynomial in the cluster that the exchange relation in direction `k` equals. -/
noncomputable def exchangePolynomial (S : SemifieldSeed P F ι) (k : ι) :
    MvPolynomial ι (MonoidAlgebra ℤ P) :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (S.B i k).toNat)
      (MonoidAlgebra.of ℤ P (S.y k * (S.y k + 1)⁻¹)) +
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (-S.B i k).toNat)
      (MonoidAlgebra.of ℤ P (S.y k + 1)⁻¹)

/-- The exchange relation as a value of this polynomial. -/
theorem aeval_exchangePolynomial (S : SemifieldSeed P F ι) (k : ι) :
    MvPolynomial.aeval S.x (exchangePolynomial S k) = S.x k * S.exchangeVariable k := by
  have h1 : (SemifieldSeed.coeff (S.y k + 1) : F) ≠ 0 :=
    ((Group.isUnit _).map SemifieldSeed.coeff).ne_zero
  have h2 : S.x k ≠ 0 := S.algebraicIndependent.ne_zero k
  have hc : ∀ p : P, algebraMap (MonoidAlgebra ℤ P) F (MonoidAlgebra.of ℤ P p) =
      SemifieldSeed.coeff p := fun _ => rfl
  rw [exchangePolynomial, map_add, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, hc, hc,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    map_mul, map_inv, SemifieldSeed.exchangeVariable]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  field_simp

/-- The coefficients of the exchange polynomial: it is a sum of two monomials with coefficients in
the semifield. -/
theorem coeff_exchangePolynomial [DecidableEq ι] [DecidableEq P] (S : SemifieldSeed P F ι) (k : ι)
    (t : (ι →₀ ℕ) × P) :
    (MvPolynomial.coeff t.1 (exchangePolynomial S k)).coeff t.2 =
      (if (Finsupp.equivFunOnFinite.symm fun i => (S.B i k).toNat, S.y k * (S.y k + 1)⁻¹) = t
        then 1 else 0) +
      if (Finsupp.equivFunOnFinite.symm fun i => (-S.B i k).toNat, (S.y k + 1)⁻¹) = t
        then 1 else 0 := by
  rw [exchangePolynomial, MvPolynomial.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_monomial_of, coeff_monomial_of]

/-- Two seeds with the same cluster and the same exchange variable in direction `k` have the same
coefficient and column there, or the inverse coefficient and the opposite column. -/
theorem column_eq_or_eq_neg {S T : SemifieldSeed P F ι} (hx : S.x = T.x) {k : ι}
    (hk : S.exchangeVariable k = T.exchangeVariable k) :
    (S.y k = T.y k ∧ ∀ i, S.B i k = T.B i k) ∨ (S.y k = (T.y k)⁻¹ ∧ ∀ i, S.B i k = -T.B i k) := by
  classical
  have hpoly : exchangePolynomial S k = exchangePolynomial T k := by
    refine S.algebraicIndependent ?_
    rw [aeval_exchangePolynomial, hk, hx, aeval_exchangePolynomial]
  have key := eq_or_eq_of_indicator fun t => (coeff_exchangePolynomial S k t).symm.trans
    ((congrArg (fun p => (MvPolynomial.coeff t.1 p).coeff t.2) hpoly).trans
      (coeff_exchangePolynomial T k t))
  have hy : ∀ y : P, y = y * (y + 1)⁻¹ * ((y + 1)⁻¹)⁻¹ := fun y => by group
  have hB : ∀ b : ℤ, b = (b.toNat : ℤ) - (-b).toNat := fun b => b.toNat_sub_toNat_neg.symm
  have hm : ∀ {f g : ι → ℕ},
      (Finsupp.equivFunOnFinite.symm f : ι →₀ ℕ) = Finsupp.equivFunOnFinite.symm g →
        ∀ i, f i = g i := fun h i => congrFun (Finsupp.equivFunOnFinite.symm.injective h) i
  simp only [Prod.mk.injEq] at key
  rcases key with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩
  · refine Or.inl ⟨?_, fun i => ?_⟩
    · rw [hy (S.y k), h2, h4, ← hy]
    · rw [hB (S.B i k), hm h1 i, hm h3 i, ← hB]
  · refine Or.inr ⟨?_, fun i => ?_⟩
    · rw [hy (S.y k), h2, h4]
      group
    · rw [hB (S.B i k), hm h1 i, hm h3 i]
      have := hB (T.B i k)
      omega

variable [DecidableEq ι]

/-- The cluster variables of a reachable seed and of the seeds next to it are cluster variables. -/
theorem mem_clusterVariables {S₀ S : SemifieldSeed P F ι} (h : S₀.Reachable S) (k : ι) :
    S.x k ∈ S₀.clusterVariables ∧ S.exchangeVariable k ∈ S₀.clusterVariables :=
  ⟨Set.mem_iUnion₂.2 ⟨S, h, Set.mem_range_self k⟩,
    Set.mem_iUnion₂.2 ⟨S.mutate k, h.tail ⟨k, rfl⟩, k, Function.update_self k _ _⟩⟩

/-- **Finite type by seeds**: a cluster algebra has finitely many cluster variables exactly when it
has finitely many seeds. -/
theorem isFiniteType_iff_finite_seeds (S₀ : SemifieldSeed P F ι) :
    S₀.IsFiniteType ↔ {S | S₀.Reachable S}.Finite := by
  classical
  refine ⟨fun h => ?_, fun h => h.biUnion fun S _ => Set.finite_range S.x⟩
  refine Set.Finite.of_finite_fibers (fun S => (S.x, S.exchangeVariable)) ?_ ?_
  · refine ((Set.Finite.pi' fun _ => h).prod (Set.Finite.pi' fun _ => h)).subset ?_
    rintro _ ⟨S, hS, rfl⟩
    exact ⟨fun k => (mem_clusterVariables hS k).1, fun k => (mem_clusterVariables hS k).2⟩
  · rintro _ ⟨S, hS, rfl⟩
    -- the seeds in a fibre are told apart by the signs of the columns
    refine Set.Finite.of_finite_image (f := fun T : SemifieldSeed P F ι =>
      fun k => T.y k = S.y k ∧ ∀ i, T.B i k = S.B i k) (Set.toFinite _) ?_
    rintro T ⟨-, hT⟩ T' ⟨-, hT'⟩ hTT'
    have hxT := (Prod.ext_iff.1 hT).1
    have hxT' := (Prod.ext_iff.1 hT').1
    have key : ∀ k, T.y k = T'.y k ∧ ∀ i, T.B i k = T'.B i k := fun k => by
      have h1 := column_eq_or_eq_neg hxT (congrFun (Prod.ext_iff.1 hT).2 k)
      have h2 := column_eq_or_eq_neg hxT' (congrFun (Prod.ext_iff.1 hT').2 k)
      have h3 := congrFun hTT' k
      simp only [eq_iff_iff] at h3
      by_cases h4 : T.y k = S.y k ∧ ∀ i, T.B i k = S.B i k
      · have h5 := h3.1 h4
        exact ⟨h4.1.trans h5.1.symm, fun i => (h4.2 i).trans (h5.2 i).symm⟩
      · have h5 := h1.resolve_left h4
        have h6 := h2.resolve_left fun h => h4 (h3.2 h)
        exact ⟨h5.1.trans h6.1.symm, fun i => (h5.2 i).trans (h6.2 i).symm⟩
    exact SemifieldSeed.ext (hxT.trans hxT'.symm) (funext fun k => (key k).1)
      (Matrix.ext fun i k => (key k).2 i)

/-- A cluster algebra of finite type has only finitely many exchange matrices. -/
theorem finite_exchangeMatrices {S₀ : SemifieldSeed P F ι} (h : S₀.IsFiniteType) :
    {B | ∃ S, S₀.Reachable S ∧ S.B = B}.Finite :=
  (((isFiniteType_iff_finite_seeds S₀).1 h).image fun S => S.B).subset
    fun _ ⟨S, hS, hB⟩ => ⟨S, hS, hB⟩

end Checks.ClusterFiniteType
