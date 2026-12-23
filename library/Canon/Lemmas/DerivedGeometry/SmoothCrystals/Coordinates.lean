import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Operators
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Coordinates on principal parts

When `R` is formally étale over a polynomial algebra, the monomials of degree at most `n` in the
differences `e_i` of the two images of the variables form a basis of the principal parts of
order `n`. The coordinates of the second image of `r` are the values of differential operators
`D_α` that do not depend on `n`, these form a basis of all operators of finite order, and the
second image of `r` is `∑ D_α r • e ^ α`.

## Main definitions and results

* `PrincipalParts.monomialBasis`: the monomials in the differences;
* `PrincipalParts.sum_coordinateOperator_smul`: the expansion of the second structure map;
* `coordinateBasis`: the coordinate operators form a basis of the operators of finite order.
-/

noncomputable section

open TensorProduct MvPolynomial

namespace DerivedGeometry.SmoothCrystals

universe u v w

/-- The exponents of degree at most `n`. -/
abbrev BoundedExponent (σ : Type w) (n : ℕ) : Type w := {d : σ →₀ ℕ // d.degree ≤ n}

instance instFiniteBoundedExponent (σ : Type w) [Finite σ] (n : ℕ) :
    Finite (BoundedExponent σ n) :=
  (Finsupp.finite_of_degree_le n).to_subtype

/-- The exponents of degree at most `n` as a finite type, made an instance where it is used. -/
@[implicit_reducible]
def fintypeBoundedExponent (σ : Type w) [Finite σ] (n : ℕ) :
    Fintype (BoundedExponent σ n) :=
  Fintype.ofFinite _

attribute [local instance] fintypeBoundedExponent

namespace Truncated

variable (σ : Type w) (A : Type v) [CommRing A] (n : ℕ)

/-- The monomials of degree at most `n` as a basis of truncated polynomials. -/
def monomialBasis : Module.Basis (BoundedExponent σ n) A (Truncated σ A n) :=
  (basisRestrictSupport A {d : σ →₀ ℕ | d.degree ≤ n}).map
    ((Submodule.quotientEquivOfIsCompl _ _ (isCompl_pow_idealOfVars σ A n)).symm ≪≫ₗ
      Submodule.Quotient.restrictScalarsEquiv A _)

/-- The basis elements are the classes of the monomials. -/
theorem monomialBasis_apply (d : BoundedExponent σ n) :
    monomialBasis σ A n d = mk σ A n (monomial d.1 1) := by
  have e : (basisRestrictSupport A {e : σ →₀ ℕ | e.degree ≤ n} d).1 = monomial d.1 1 := by
    exact congrArg Subtype.val ((basisRestrictSupport A {e : σ →₀ ℕ | e.degree ≤ n}).repr.symm_apply_eq
      (y := ⟨monomial d.1 1, (monomial_mem_restrictSupport A).2 (Or.inl d.2)⟩) |>.2 (by
        classical
        ext e
        simp [basisRestrictSupport, AddMonoidAlgebra.supportedEquivFinsupp, Finsupp.single_apply,
          Subtype.ext_iff]
        exact (coeff_monomial e.1 d.1 (1 : A)).symm))
  exact congrArg (Submodule.Quotient.mk (p := idealOfVars σ A ^ (n + 1))) e

end Truncated

namespace PrincipalParts

variable (k : Type u) [CommRing k] (σ : Type w) {R : Type v} [CommRing R] [Algebra k R]
  [Algebra (MvPolynomial σ k) R]

/-- The difference of the two images of a variable. -/
def difference (R : Type v) [CommRing R] [Algebra k R] [Algebra (MvPolynomial σ k) R] (n : ℕ)
    (i : σ) : PrincipalParts k R n :=
  incl k R n (algebraMap (MvPolynomial σ k) R (X i)) -
    algebraMap R (PrincipalParts k R n) (algebraMap (MvPolynomial σ k) R (X i))

/-- A monomial in the differences. -/
def differenceMonomial (R : Type v) [CommRing R] [Algebra k R] [Algebra (MvPolynomial σ k) R]
    (n : ℕ) (d : σ →₀ ℕ) : PrincipalParts k R n :=
  d.prod fun i m => difference k σ R n i ^ m

/-- The restriction of principal parts to a lower order. -/
def truncation (R : Type v) [CommRing R] [Algebra k R] {m n : ℕ} (h : n ≤ m) :
    PrincipalParts k R m →ₐ[R] PrincipalParts k R n :=
  liftAlgebra (incl k R n) (le_bot_iff.1 ((Ideal.pow_le_pow_right (Nat.succ_le_succ h)).trans
    (span_incl_sub_pow (k := k) (R := R) (n := n)).le))

variable {k σ}

/-- Restriction on the second structure map. -/
@[simp]
theorem truncation_incl {m n : ℕ} (h : n ≤ m) (r : R) :
    truncation k R h (incl k R m r) = incl k R n r :=
  liftAlgebra_incl _ _ r

/-- Restriction keeps the monomials in the differences. -/
@[simp]
theorem truncation_differenceMonomial {m n : ℕ} (h : n ≤ m) (d : σ →₀ ℕ) :
    truncation k R h (differenceMonomial k σ R m d) = differenceMonomial k σ R n d := by
  simp [differenceMonomial, difference, Finsupp.prod]

/-- A monomial of degree above the order vanishes. -/
theorem differenceMonomial_eq_zero {n : ℕ} {d : σ →₀ ℕ} (h : n < d.degree) :
    differenceMonomial k σ R n d = 0 := by
  let I : Ideal (PrincipalParts k R n) :=
    Ideal.span (Set.range fun r => incl k R n r - algebraMap R (PrincipalParts k R n) r)
  have hmem : differenceMonomial k σ R n d ∈ I ^ d.degree := by
    rw [differenceMonomial, Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (Ideal.subset_span
      (show difference k σ R n i ∈ Set.range fun r => incl k R n r - algebraMap R _ r from
        ⟨algebraMap (MvPolynomial σ k) R (X i), rfl⟩)) _
  have h0 := Ideal.pow_le_pow_right (I := I) (Nat.succ_le_of_lt h) hmem
  rwa [span_incl_sub_pow, Ideal.mem_bot] at h0

variable [IsScalarTower k (MvPolynomial σ k) R] [Algebra.FormallyEtale (MvPolynomial σ k) R]

variable (k σ R) in
/-- The monomials of degree at most `n` in the differences form a basis. -/
def monomialBasis (n : ℕ) : Module.Basis (BoundedExponent σ n) R (PrincipalParts k R n) :=
  (((Truncated.monomialBasis σ (MvPolynomial σ k) n).map
    (polynomialEquiv k σ n).symm.toLinearEquiv).baseChange R).map
      (baseChangeEquiv k (MvPolynomial σ k) R n).toLinearEquiv

/-- The basis elements are the monomials in the differences. -/
theorem monomialBasis_apply (n : ℕ) (d : BoundedExponent σ n) :
    monomialBasis k σ R n d = differenceMonomial k σ R n d.1 := by
  rw [monomialBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply, Module.Basis.map_apply,
    Truncated.monomialBasis_apply]
  change baseChangeHom k (MvPolynomial σ k) R n
    ((1 : R) ⊗ₜ ofTruncated k σ n (Truncated.mk σ _ n (monomial d.1 1))) = _
  rw [baseChangeHom_one_tmul, ofTruncated, Truncated.lift_mk, aeval_monomial, map_one, one_mul,
    map_finsuppProd]
  simp [differenceMonomial, difference, IsScalarTower.algebraMap_apply (MvPolynomial σ k) R
    (PrincipalParts k R n)]

variable (k σ R) in
/-- The coordinate of a monomial, zero above the order. -/
def coordinate (n : ℕ) (d : σ →₀ ℕ) : PrincipalParts k R n →ₗ[R] R :=
  if h : d.degree ≤ n then (monomialBasis k σ R n).coord ⟨d, h⟩ else 0

/-- The coordinate of a monomial on a monomial. -/
theorem coordinate_differenceMonomial {n : ℕ} {d : σ →₀ ℕ} (h : d.degree ≤ n) (e : σ →₀ ℕ)
    [Decidable (e = d)] :
    coordinate k σ R n d (differenceMonomial k σ R n e) = if e = d then 1 else 0 := by
  classical
  rw [coordinate, dif_pos h]
  by_cases he : e.degree ≤ n
  · rw [show differenceMonomial k σ R n e = monomialBasis k σ R n ⟨e, he⟩ from
      (monomialBasis_apply n ⟨e, he⟩).symm, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    split_ifs <;> simp_all [Subtype.ext_iff]
  · rw [differenceMonomial_eq_zero (lt_of_not_ge he), map_zero, if_neg]
    rintro rfl
    exact he h

/-- Restriction keeps the coordinates in range. -/
theorem coordinate_truncation {m n : ℕ} (h : n ≤ m) {d : σ →₀ ℕ} (hd : d.degree ≤ n)
    (y : PrincipalParts k R m) :
    coordinate k σ R n d (truncation k R h y) = coordinate k σ R m d y := by
  classical
  refine DFunLike.congr_fun ((monomialBasis k σ R m).ext
    (f₁ := coordinate k σ R n d ∘ₗ (truncation k R h).toLinearMap)
    (f₂ := coordinate k σ R m d) fun e => ?_) y
  simp [monomialBasis_apply, coordinate_differenceMonomial hd,
    coordinate_differenceMonomial (hd.trans h)]

end PrincipalParts

open PrincipalParts

variable (k : Type u) [CommRing k] (σ : Type w) (R : Type v) [CommRing R] [Algebra k R]
  [Algebra (MvPolynomial σ k) R] [IsScalarTower k (MvPolynomial σ k) R]
  [Algebra.FormallyEtale (MvPolynomial σ k) R]

/-- The operator reading the coordinate of a monomial of the second structure map. -/
def coordinateOperator (d : σ →₀ ℕ) : operators k R R :=
  ⟨(operatorEquiv k R R d.degree (coordinate k σ R d.degree d)).1,
    operatorsLE_le k R R d.degree (operatorEquiv k R R d.degree _).2⟩

variable {k σ R}

/-- A coordinate operator reads the coordinate in every order from the degree on. -/
theorem coordinateOperator_apply {n : ℕ} {d : σ →₀ ℕ} (h : d.degree ≤ n) (r : R) :
    (coordinateOperator k σ R d).1 r = coordinate k σ R n d (incl k R n r) := by
  rw [← coordinate_truncation h le_rfl, truncation_incl]
  rfl

/-- **Taylor expansion.** The second image of `r` is the sum of the values of the coordinate
operators times the monomials. -/
theorem PrincipalParts.sum_coordinateOperator_smul [Finite σ] (n : ℕ) (r : R) :
    ∑ d : BoundedExponent σ n,
      (coordinateOperator k σ R d.1).1 r • differenceMonomial k σ R n d.1 = incl k R n r := by
  refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) ((monomialBasis k σ R n).sum_repr _)
  rw [coordinateOperator_apply d.2, monomialBasis_apply, coordinate, dif_pos d.2]
  rfl

/-- The coordinate operators are independent. -/
theorem linearIndependent_coordinateOperator :
    LinearIndependent R (coordinateOperator k σ R) := by
  classical
  refine LinearIndependent.of_comp (operators k R R).subtype
    (linearIndependent_iff'.2 fun s c hs e he => ?_)
  let N := s.sup fun d => d.degree
  have h : restrictSecond (k := k) N (∑ d ∈ s, c d • coordinate k σ R N d) = 0 := by
    refine LinearMap.ext fun r => ?_
    have := DFunLike.congr_fun hs r
    simp only [restrictSecond_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [LinearMap.sum_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun d hd => ?_) this
    rw [← coordinateOperator_apply (Finset.le_sup (f := fun d : σ →₀ ℕ => d.degree) hd)]
    rfl
  have h' := DFunLike.congr_fun ((restrictSecond_bijOn (k := k) (R := R) (N := R) N).1
    (h.trans (map_zero _).symm)) (differenceMonomial k σ R N e)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at h'
  rw [Finset.sum_eq_single e (fun d hd hne => ?_) (fun h => absurd he h)] at h'
  · rwa [coordinate_differenceMonomial (Finset.le_sup (f := fun d : σ →₀ ℕ => d.degree) he),
      if_pos rfl, smul_eq_mul, mul_one] at h'
  · rw [coordinate_differenceMonomial (Finset.le_sup (f := fun d : σ →₀ ℕ => d.degree) hd),
      if_neg (Ne.symm hne), smul_zero]

/-- The coordinate operators span. -/
theorem span_coordinateOperator [Finite σ] :
    ⊤ ≤ Submodule.span R (Set.range (coordinateOperator k σ R)) := by
  rintro P -
  obtain ⟨n, hn⟩ := (mem_operators k R R).1 P.2
  obtain ⟨φ, hφ⟩ := (operatorEquiv k R R n).surjective ⟨P.1, hn⟩
  have hP : P = ∑ d : BoundedExponent σ n,
      φ (differenceMonomial k σ R n d.1) • coordinateOperator k σ R d.1 := by
    refine Subtype.ext (LinearMap.ext fun r => ?_)
    rw [show P.1 r = φ (incl k R n r) from
      (DFunLike.congr_fun (congrArg Subtype.val hφ) r).symm,
      ← sum_coordinateOperator_smul (σ := σ), map_sum, Submodule.coe_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [mul_comm]
  rw [hP]
  exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

variable (k σ R) in
/-- The coordinate operators as a basis of the operators of finite order. -/
def coordinateBasis [Finite σ] : Module.Basis (σ →₀ ℕ) R (operators k R R) :=
  .mk linearIndependent_coordinateOperator span_coordinateOperator

/-- The basis elements are the coordinate operators. -/
@[simp]
theorem coordinateBasis_apply [Finite σ] (d : σ →₀ ℕ) :
    coordinateBasis k σ R d = coordinateOperator k σ R d :=
  Module.Basis.mk_apply _ _ d

end DerivedGeometry.SmoothCrystals
