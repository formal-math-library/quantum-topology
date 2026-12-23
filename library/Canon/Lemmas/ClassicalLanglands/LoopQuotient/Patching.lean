/-
Splitting points of an affine group over the overlap of two basic open sets.
-/
import Canon.RingTheory.HopfAlgebra.Points
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Splitting points over an overlap

Let `f` and `h` generate the unit ideal of `A`.  A point of an affine group of finite presentation
over `A[1/(fh)]` that a family over the affine line joins to the unit is the product of a point over
`A[1/f]` and a point over `A[1/h]`.  This is Quillen's argument: such a family has, after a
substitution `z ↦ fᴺ z`, no denominators `f`.

## Main definitions

* `HopfAlgebra.PolynomialLoop.HasDenominators`: a map of rings whose target consists of fractions
  with powers of one element as denominators.
* `HopfAlgebra.PolynomialLoop.IsPatchingSquare`: the functions on two basic open sets that cover a
  spectrum, and on their overlap.

## Main results

* `HopfAlgebra.PolynomialLoop.HasDenominators.exists_lift`: clearing the denominators of a family.
* `HopfAlgebra.PolynomialLoop.exists_mul_eq`: the splitting.
-/

noncomputable section

universe u

open Polynomial WithConv

namespace HopfAlgebra.PolynomialLoop

/-- The elements of the target are fractions with powers of `f` as denominators, and those of the
source with trivial image are killed by powers of `f`. -/
structure HasDenominators {B B' : Type*} [CommRing B] [CommRing B'] (φ : B →+* B') (f : B) :
    Prop where
  /-- Every element of the target is a fraction. -/
  exists_pow_mul : ∀ z, ∃ N : ℕ, ∃ b, φ b = φ f ^ N * z
  /-- Every element with trivial image is killed by a power. -/
  exists_pow_mul_eq_zero : ∀ b, φ b = 0 → ∃ N : ℕ, f ^ N * b = 0

/-- A localization has denominators. -/
theorem HasDenominators.of_isLocalization {B B' : Type*} [CommRing B] [CommRing B'] [Algebra B B']
    (f : B) [IsLocalization.Away f B'] : HasDenominators (algebraMap B B') f where
  exists_pow_mul z := by
    obtain ⟨N, b, h⟩ := IsLocalization.Away.surj f z
    exact ⟨N, b, by rw [← h, mul_comm]⟩
  exists_pow_mul_eq_zero b hb := by
    obtain ⟨N, h⟩ := IsLocalization.Away.exists_of_eq f (hb.trans (map_zero _).symm)
    exact ⟨N, h.trans (mul_zero _)⟩

namespace HasDenominators

variable {B B' : Type*} [CommRing B] [CommRing B'] {φ : B →+* B'} {f : B}
  (hφ : HasDenominators φ f)
include hφ

/-- Finitely many elements have a common denominator. -/
theorem exists_pow_mul_finite {ι : Type*} [Finite ι] (z : ι → B') :
    ∃ N : ℕ, ∀ i, ∃ b, φ b = φ f ^ N * z i := by
  have := Fintype.ofFinite ι
  choose N b hb using fun i => hφ.exists_pow_mul (z i)
  refine ⟨∑ i, N i, fun i => ?_⟩
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := N)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
  exact ⟨f ^ e * b i, by rw [map_mul, map_pow, hb, he, pow_add]; ring⟩

/-- Finitely many elements with trivial image are killed by one power. -/
theorem exists_pow_mul_eq_zero_finite {ι : Type*} (s : Finset ι) (b : ι → B)
    (hb : ∀ i ∈ s, φ (b i) = 0) : ∃ N : ℕ, ∀ i ∈ s, f ^ N * b i = 0 := by
  choose! N hN using fun i hi => hφ.exists_pow_mul_eq_zero (b i) (hb i hi)
  refine ⟨∑ i ∈ s, N i, fun i hi => ?_⟩
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := N)
    (fun j _ => Nat.zero_le _) hi)
  rw [he, pow_add, mul_right_comm, hN i hi, zero_mul]

/-- Polynomials have the same denominators as their coefficients. -/
theorem polynomial : HasDenominators (mapRingHom φ) (C f) where
  exists_pow_mul q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨N, a, ha⟩ := hp
      obtain ⟨M, b, hb⟩ := hq
      refine ⟨N + M, C f ^ M * a + C f ^ N * b, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ha, hb]
      ring
    | monomial n a =>
      obtain ⟨N, b, hb⟩ := hφ.exists_pow_mul a
      refine ⟨N, monomial n b, ?_⟩
      rw [coe_mapRingHom, map_monomial, hb, map_C, ← C_pow, C_mul_monomial]
  exists_pow_mul_eq_zero p hp := by
    obtain ⟨N, hN⟩ := hφ.exists_pow_mul_eq_zero_finite p.support p.coeff fun i _ => by
      have := congrArg (fun q => q.coeff i) hp
      simpa using this
    refine ⟨N, Polynomial.ext fun i => ?_⟩
    rw [← C_pow, coeff_C_mul, coeff_zero]
    by_cases hi : i ∈ p.support
    · exact hN i hi
    · rw [notMem_support_iff.1 hi, mul_zero]

end HasDenominators

section Lift

variable {k H B B' : Type*} [CommRing k] [CommRing H] [Algebra k H] [Algebra.FinitePresentation k H]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']

/-- The substitution `z ↦ r z` in polynomials. -/
def rescale (k : Type*) [CommRing k] {B : Type*} [CommRing B] [Algebra k B] (r : B) :
    B[X] →ₐ[k] B[X] :=
  (aeval (C r * X : B[X])).restrictScalars k

/-- The coefficients after the substitution. -/
theorem coeff_rescale (r : B) (p : B[X]) (n : ℕ) : (rescale k r p).coeff n = p.coeff n * r ^ n :=
  comp_C_mul_X_coeff

/-- **Clearing denominators**: a family of points over `B'[z]` whose value at `z = 0` has no
denominators has none after a substitution `z ↦ fᴺ z`. -/
theorem HasDenominators.exists_lift {φ : B →ₐ[k] B'} {f : B}
    (hφ : HasDenominators (φ : B →+* B') f) (ψ : H →ₐ[k] B'[X]) (e : H →ₐ[k] B)
    (he : ∀ x, (ψ x).coeff 0 = φ (e x)) :
    ∃ (N : ℕ) (ψ' : H →ₐ[k] B[X]), (mapAlgHom φ).comp ψ' = (rescale k (φ f ^ N)).comp ψ := by
  obtain ⟨n, π, hπ, S, hS⟩ := Algebra.FinitePresentation.out (R := k) (A := H)
  -- the coordinates
  obtain ⟨N, hN⟩ := hφ.polynomial.exists_pow_mul_finite fun i => divX (ψ (π (MvPolynomial.X i)))
  choose q hq using hN
  let P : MvPolynomial (Fin n) k →ₐ[k] B[X] := MvPolynomial.aeval fun i =>
    C (e (π (MvPolynomial.X i))) + X * rescale k (f ^ N) (q i)
  have hP : (mapAlgHom φ).comp P = ((rescale k (φ f ^ N)).comp ψ).comp π := by
    refine MvPolynomial.algHom_ext fun i => Polynomial.ext fun j => ?_
    simp only [P, AlgHom.comp_apply, MvPolynomial.aeval_X, coe_mapAlgHom, coeff_map]
    rcases j with _ | j
    · simp [coeff_rescale, he]
    · have hi := congrArg (fun p => p.coeff j) (hq i)
      simp only [coe_mapRingHom, coeff_map, map_C, ← C_pow, coeff_C_mul, coeff_divX] at hi
      rw [coeff_add, coeff_C_succ, zero_add, coeff_X_mul, coeff_rescale, coeff_rescale, map_mul, hi]
      simp only [RingHom.coe_coe, map_pow]
      ring
  have hP0 : ∀ r, (P r).coeff 0 = e (π r) := fun r => by
    have h : ((aeval (0 : B)).restrictScalars k).comp P = e.comp π :=
      MvPolynomial.algHom_ext fun i => by simp [P]
    simpa [coeff_zero_eq_aeval_zero] using DFunLike.congr_fun h r
  -- the relations
  have hrel : ∀ r ∈ S, π r = 0 := fun r hr =>
    (hS ▸ Submodule.subset_span hr : r ∈ RingHom.ker π.toRingHom)
  obtain ⟨M, hM⟩ := hφ.polynomial.exists_pow_mul_eq_zero_finite S (fun r => divX (P r))
    fun r hr => Polynomial.ext fun j => by
      have h := congrArg (fun p => p.coeff (j + 1)) (DFunLike.congr_fun hP r)
      simpa [hrel r hr] using h
  let P' := (rescale k (f ^ M)).comp P
  have hP' : RingHom.ker π.toRingHom ≤ RingHom.ker P'.toRingHom := by
    rw [← hS, Submodule.span_le]
    intro r hr
    refine Polynomial.ext fun j => ?_
    change (rescale k (f ^ M) (P r)).coeff j = 0
    rw [coeff_rescale]
    rcases j with _ | j
    · rw [hP0, hrel r hr, map_zero, zero_mul]
    · have h := congrArg (fun p => p.coeff j) (hM r hr)
      simp only [← C_pow, coeff_C_mul, coeff_divX, coeff_zero] at h
      rw [pow_succ, mul_left_comm, mul_comm _ (f ^ M), h, mul_zero]
  refine ⟨N + M, AlgHom.liftOfSurjective π hπ P' hP', AlgHom.ext fun x => ?_⟩
  obtain ⟨r, rfl⟩ := hπ x
  have h := DFunLike.congr_fun hP r
  rw [AlgHom.comp_apply, AlgHom.liftOfSurjective_apply]
  refine Polynomial.ext fun j => ?_
  have hj := congrArg (fun p => p.coeff j) h
  simp only [AlgHom.comp_apply, coe_mapAlgHom, coeff_map, coeff_rescale] at hj
  simp only [P', AlgHom.comp_apply, coe_mapAlgHom, coeff_map, coeff_rescale, map_mul, hj]
  simp only [RingHom.coe_coe, map_pow]
  ring

end Lift

section Split

variable {k : Type*} [CommRing k]

/-- The value of a polynomial, over a smaller ground ring. -/
def evalAt (k : Type*) [CommRing k] {B : Type*} [CommRing B] [Algebra k B] (r : B) : B[X] →ₐ[k] B :=
  (aeval r).restrictScalars k

/-- Values after a change of coefficients. -/
theorem evalAt_mapAlgHom {B B' : Type*} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    (φ : B →ₐ[k] B') (r : B) (p : B[X]) : evalAt k (φ r) (mapAlgHom φ p) = φ (evalAt k r p) := by
  simp only [evalAt, AlgHom.restrictScalars_apply, coe_aeval_eq_eval]
  exact eval_map_apply (φ : B →+* B') r

/-- Values after a substitution. -/
theorem evalAt_rescale {B : Type*} [CommRing B] [Algebra k B] (r s : B) (p : B[X]) :
    evalAt k s (rescale k r p) = evalAt k (r * s) p := by
  simp only [evalAt, rescale, AlgHom.restrictScalars_apply, coe_aeval_eq_eval]
  exact eval_comp.trans (by simp)

variable {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- Points with equal values agree. -/
theorem points_ext {R : Type*} [CommRing R] [Algebra k R] {a b : Points k H R}
    (h : ∀ x, a.val.ofConv x = b.val.ofConv x) : a = b :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext h))

/-- The constant terms of a family of points that passes through the unit. -/
theorem coeff_zero_of_evalAt_eq_one {B : Type*} [CommRing B] [Algebra k B] {Φ : Points k H B[X]}
    (hΦ : pointsMap k H (evalAt k 0) Φ = 1) (x : H) :
    (Φ.val.ofConv x).coeff 0 = algebraMap k B (Coalgebra.counit x) := by
  have := congrArg (fun a => a.val.ofConv x) hΦ
  rw [coeff_zero_eq_eval_zero, ← coe_aeval_eq_eval]
  exact this

variable [Algebra.FinitePresentation k H] {A A₁ A₂ A₁₂ : Type*} [CommRing A] [Algebra k A]
  [CommRing A₁] [Algebra k A₁] [CommRing A₂] [Algebra k A₂] [CommRing A₁₂] [Algebra k A₁₂]

/-- **Splitting over an overlap**: let `f` and `h` generate the unit ideal. A point over the overlap
of the open sets of `f` and `h` that a family over the affine line joins to the unit is the product
of a point over the second and a point over the first open set. -/
theorem exists_mul_eq {α₁ : A →ₐ[k] A₁} {α₂ : A →ₐ[k] A₂} {β₁ : A₁ →ₐ[k] A₁₂} {β₂ : A₂ →ₐ[k] A₁₂}
    (hαβ : ∀ r, β₁ (α₁ r) = β₂ (α₂ r)) {f h : A} (hfh : IsCoprime f h)
    (h₁ : HasDenominators (β₁ : A₁ →+* A₁₂) (α₁ h))
    (h₂ : HasDenominators (β₂ : A₂ →+* A₁₂) (α₂ f)) (Θ : Points k H A₁₂[X])
    (hΘ : pointsMap k H (evalAt k 0) Θ = 1) :
    ∃ (a : Points k H A₁) (b : Points k H A₂),
      pointsMap k H (evalAt k 1) Θ = pointsMap k H β₁ a * pointsMap k H β₂ b := by
  obtain ⟨N, ψ₁, hψ₁⟩ := h₁.exists_lift Θ.val.ofConv
    ((Algebra.ofId k A₁).comp (Bialgebra.counitAlgHom k H)) fun x => by
      rw [coeff_zero_of_evalAt_eq_one hΘ]; simp [Algebra.ofId_apply]
  -- the difference of two members of the family
  let σ₁ : A₁₂[X] →ₐ[k] A₁₂[X][X] := (aeval (C X)).restrictScalars k
  let σ₂ : A₁₂[X] →ₐ[k] A₁₂[X][X] := (aeval (C X + X)).restrictScalars k
  let Ψ : Points k H A₁₂[X][X] := (pointsMap k H σ₁ Θ)⁻¹ * pointsMap k H σ₂ Θ
  have hΨ : pointsMap k H (evalAt k 0) Ψ = 1 := by
    have h1 : (evalAt k (0 : A₁₂[X])).comp σ₁ = (evalAt k (0 : A₁₂[X])).comp σ₂ :=
      Polynomial.algHom_ext' (by ext; simp [σ₁, σ₂]) (by simp [σ₁, σ₂, evalAt])
    rw [map_mul, map_inv, inv_mul_eq_one]
    exact congrArg (fun g => pointsMap k H g Θ) h1
  obtain ⟨M, ψ₂, hψ₂⟩ := HasDenominators.exists_lift (φ := mapAlgHom β₂) (f := C (α₂ f))
    h₂.polynomial Ψ.val.ofConv ((Algebra.ofId k A₂[X]).comp (Bialgebra.counitAlgHom k H))
    fun x => by rw [coeff_zero_of_evalAt_eq_one hΨ]; simp [Algebra.ofId_apply]
  obtain ⟨x, y, hxy⟩ := hfh.pow (m := M) (n := N)
  refine ⟨Points.ofAlgHom k H ((evalAt k (α₁ y)).comp ψ₁),
    Points.ofAlgHom k H ((evalAt k (α₂ (y * h ^ N))).comp ((evalAt k (C (α₂ x))).comp ψ₂)), ?_⟩
  set w := β₂ (α₂ (y * h ^ N)) with hw
  have ha : pointsMap k H β₁ (Points.ofAlgHom k H ((evalAt k (α₁ y)).comp ψ₁)) =
      pointsMap k H (evalAt k w) Θ := points_ext fun r => by
    have e : mapAlgHom β₁ (ψ₁ r) = rescale k _ (Θ.val.ofConv r) := DFunLike.congr_fun hψ₁ r
    change β₁ (evalAt k (α₁ y) (ψ₁ r)) = evalAt k w (Θ.val.ofConv r)
    rw [← evalAt_mapAlgHom, e, evalAt_rescale, ← map_pow, ← map_pow, ← map_mul, ← map_mul, hαβ,
      mul_comm]
  let E : A₁₂[X][X] →ₐ[k] A₁₂ := (evalAt k w).comp (evalAt k (C (β₂ (α₂ (x * f ^ M)))))
  have h₁ : E.comp σ₁ = evalAt k w := Polynomial.algHom_ext' (by ext; simp [E, σ₁, evalAt])
    (by simp [E, σ₁, evalAt])
  have h₂ : E.comp σ₂ = evalAt k 1 := by
    refine Polynomial.algHom_ext' (by ext; simp [E, σ₂, evalAt]) ?_
    have : w + β₂ (α₂ (x * f ^ M)) = 1 := by rw [hw, ← map_add, ← map_add, add_comm, hxy]; simp
    simpa [E, σ₂, evalAt] using this
  have hb : pointsMap k H β₂ (Points.ofAlgHom k H ((evalAt k (α₂ (y * h ^ N))).comp
      ((evalAt k (C (α₂ x))).comp ψ₂))) = pointsMap k H E Ψ := points_ext fun r => by
    have e : mapAlgHom (mapAlgHom β₂) (ψ₂ r) = rescale k _ (Ψ.val.ofConv r) :=
      DFunLike.congr_fun hψ₂ r
    change β₂ (evalAt k _ (evalAt k _ (ψ₂ r))) = evalAt k w (evalAt k _ (Ψ.val.ofConv r))
    rw [← evalAt_mapAlgHom, ← evalAt_mapAlgHom, e, evalAt_rescale]
    simp [hw, mul_comm]
  rw [ha, hb, map_mul, map_inv, ← h₂, ← h₁]
  exact (mul_inv_cancel_left _ _).symm

end Split

section Square

variable {k R R₁ R₂ R₁₂ : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing R₁]
  [Algebra k R₁] [CommRing R₂] [Algebra k R₂] [CommRing R₁₂] [Algebra k R₁₂]

/-- The rings of functions on two basic open sets that cover a spectrum, and on their overlap. -/
structure IsPatchingSquare (α₁ : R →ₐ[k] R₁) (α₂ : R →ₐ[k] R₂) (β₁ : R₁ →ₐ[k] R₁₂)
    (β₂ : R₂ →ₐ[k] R₁₂) (f h : R) : Prop where
  /-- The two restrictions to the overlap agree. -/
  comm : ∀ r, β₁ (α₁ r) = β₂ (α₂ r)
  /-- The open sets cover the spectrum. -/
  isCoprime : IsCoprime f h
  /-- The first function is invertible on its open set. -/
  isUnit₁ : IsUnit (α₁ f)
  /-- The second function is invertible on its open set. -/
  isUnit₂ : IsUnit (α₂ h)
  /-- The functions on the first open set. -/
  denominators₁ : HasDenominators (α₁ : R →+* R₁) f
  /-- The functions on the second open set. -/
  denominators₂ : HasDenominators (α₂ : R →+* R₂) h
  /-- The overlap as an open subset of the first one. -/
  denominators₁₂ : HasDenominators (β₁ : R₁ →+* R₁₂) (α₁ h)
  /-- The overlap as an open subset of the second one. -/
  denominators₂₁ : HasDenominators (β₂ : R₂ →+* R₁₂) (α₂ f)

/-- Two elements that generate the unit ideal give such a square. -/
theorem exists_isPatchingSquare (k : Type*) {R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {f h : R} (hfh : IsCoprime f h) :
    ∃ (R₁ R₂ R₁₂ : Type u) (_ : CommRing R₁) (_ : Algebra k R₁) (_ : CommRing R₂) (_ : Algebra k R₂)
      (_ : CommRing R₁₂) (_ : Algebra k R₁₂) (α₁ : R →ₐ[k] R₁) (α₂ : R →ₐ[k] R₂)
      (β₁ : R₁ →ₐ[k] R₁₂) (β₂ : R₂ →ₐ[k] R₁₂), IsPatchingSquare α₁ α₂ β₁ β₂ f h := by
  let R₁ := Localization.Away f
  let R₂ := Localization.Away h
  let R₁₂ := Localization.Away (algebraMap R R₁ h)
  let γ : R →ₐ[k] R₁₂ := (IsScalarTower.toAlgHom k R₁ R₁₂).comp (IsScalarTower.toAlgHom k R R₁)
  have hγ : ∀ y : Submonoid.powers h, IsUnit (γ y) := by
    rintro ⟨_, N, rfl⟩
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := R₁₂) (algebraMap R R₁ h)).pow N
  let β₂ : R₂ →ₐ[k] R₁₂ := IsLocalization.liftAlgHom hγ
  have hβ₂ : ∀ r, β₂ (algebraMap R R₂ r) = γ r := fun r => IsLocalization.lift_eq hγ r
  let : Algebra R₂ R₁₂ := β₂.toRingHom.toAlgebra
  have : IsScalarTower R R₂ R₁₂ := .of_algebraMap_eq fun r => (hβ₂ r).symm
  have := IsLocalization.Away.commutes R₂ R₁ R₁₂ h f
  exact ⟨R₁, R₂, R₁₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, IsScalarTower.toAlgHom k R R₁, IsScalarTower.toAlgHom k R R₂,
    IsScalarTower.toAlgHom k R₁ R₁₂, β₂, fun r => (hβ₂ r).symm, hfh,
    IsLocalization.Away.algebraMap_isUnit f, IsLocalization.Away.algebraMap_isUnit h,
    .of_isLocalization f, .of_isLocalization h, .of_isLocalization (algebraMap R R₁ h),
    .of_isLocalization (algebraMap R R₂ f)⟩

variable {α₁ : R →ₐ[k] R₁} {α₂ : R →ₐ[k] R₂} {β₁ : R₁ →ₐ[k] R₁₂} {β₂ : R₂ →ₐ[k] R₁₂} {f h : R}
  (hs : IsPatchingSquare α₁ α₂ β₁ β₂ f h)
include hs

/-- An element that vanishes on both open sets is zero. -/
theorem IsPatchingSquare.eq_zero {r : R} (h₁ : α₁ r = 0) (h₂ : α₂ r = 0) : r = 0 := by
  obtain ⟨N, hN⟩ := hs.denominators₁.exists_pow_mul_eq_zero r h₁
  obtain ⟨M, hM⟩ := hs.denominators₂.exists_pow_mul_eq_zero r h₂
  obtain ⟨x, y, hxy⟩ := hs.isCoprime.pow (m := N) (n := M)
  linear_combination x * hN + y * hM - r * hxy

/-- Functions on the two open sets that agree on the overlap come from one function. -/
theorem IsPatchingSquare.exists_eq {a₁ : R₁} {a₂ : R₂} (ha : β₁ a₁ = β₂ a₂) :
    ∃ r, α₁ r = a₁ ∧ α₂ r = a₂ := by
  obtain ⟨N₁, x, hx⟩ := hs.denominators₁.exists_pow_mul a₁
  obtain ⟨N₂, y, hy⟩ := hs.denominators₂.exists_pow_mul a₂
  simp only [RingHom.coe_coe] at hx hy
  obtain ⟨M, hM⟩ := hs.denominators₁₂.exists_pow_mul_eq_zero (α₁ (h ^ N₂ * x - f ^ N₁ * y)) (by
    simp only [RingHom.coe_coe, map_sub, map_mul, map_pow, hx, ha, hs.comm y, hy]
    rw [hs.comm f, hs.comm h]
    ring)
  rw [← map_pow, ← map_mul] at hM
  obtain ⟨L, hL⟩ := hs.denominators₁.exists_pow_mul_eq_zero _ hM
  obtain ⟨u, v, huv⟩ := hs.isCoprime.pow (m := N₁ + L) (n := N₂ + M)
  have h₁ : f ^ (N₁ + L) * (u * (f ^ L * x) + v * (h ^ M * y)) = f ^ L * x := by
    linear_combination (f ^ L * x) * huv - v * hL
  have h₂ : h ^ (N₂ + M) * (u * (f ^ L * x) + v * (h ^ M * y)) = h ^ M * y := by
    linear_combination (h ^ M * y) * huv + u * hL
  refine ⟨u * (f ^ L * x) + v * (h ^ M * y), (hs.isUnit₁.pow (N₁ + L)).mul_left_cancel ?_,
    (hs.isUnit₂.pow (N₂ + M)).mul_left_cancel ?_⟩
  · rw [← map_pow, ← map_mul, h₁, map_mul, hx, map_pow, map_pow, pow_add]
    ring
  · rw [← map_pow, ← map_mul, h₂, map_mul, hy, map_pow, map_pow, pow_add]
    ring

end Square

end HopfAlgebra.PolynomialLoop

end
