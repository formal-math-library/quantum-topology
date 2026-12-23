import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.InvertibleModule
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ChartFinite
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor
import Mathlib.FieldTheory.Fixed
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Points of a two-chart curve over a field

A point is an algebra map to `k` from the functions on the overlap; `k` is algebraically closed,
so there are infinitely many, and a non-zero function over an extension field `K` vanishes at
finitely many of them. Hence the rings of the charts over `K` are domains; their quotients by
non-zero elements are finite dimensional.
-/

open Polynomial
open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

variable {k : Type u} [Field k]

/-- A domain finite over the polynomials in `t` has finite dimensional quotients by non-zero
elements. -/
theorem finite_quotient_span_of_finite_aeval {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
    {t : A} (hfin : (aeval t : k[X] →ₐ[k] A).toRingHom.Finite) {a : A} (ha : a ≠ 0) :
    Module.Finite k (A ⧸ Ideal.span {a}) := by
  let := (aeval t : k[X] →ₐ[k] A).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : Module.Finite k[X] A := hfin
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.comap_ne_bot_of_integral_mem (R := k[X]) ha (Ideal.mem_span_singleton_self a)
      (Algebra.IsIntegral.isIntegral a))
  have hq : p * C p.leadingCoeff⁻¹ ∈ (Ideal.span {a}).comap (algebraMap k[X] A) :=
    Ideal.mul_mem_right _ _ hp
  have : Module.Finite k (k[X] ⧸ Ideal.span {p * C p.leadingCoeff⁻¹}) :=
    (monic_mul_leadingCoeff_inv hp0).finite_quotient
  let N : Submodule k[X] A := (Ideal.span {a}).restrictScalars k[X]
  have := finite_quotient_of_forall_smul_mem (k := k) N (p * C p.leadingCoeff⁻¹) fun m ↦ by
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ hq
  exact Module.Finite.equiv ((Submodule.quotEquivOfEq (N.restrictScalars k)
    ((Ideal.span {a}).restrictScalars k) (Submodule.ext fun _ ↦ Iff.rfl)) ≪≫ₗ
      Submodule.Quotient.restrictScalarsEquiv k (Ideal.span {a}))

namespace TwoChartCurve

variable (C : TwoChartCurve k) {K : Type u} [Field K] [Algebra k K]

/-- The value at a point of a function on the overlap over `K`. -/
noncomputable abbrev evalAt (e : C.A →ₐ[k] k) : K ⊗[k] C.A →ₐ[K] K :=
  Algebra.TensorProduct.lift (Algebra.ofId K K) ((Algebra.ofId k K).comp e)
    fun _ _ ↦ Commute.all _ _

/-- The value of a function on the first chart at a point of the overlap. -/
noncomputable abbrev evalAt₀ (e : C.A →ₐ[k] k) : K ⊗[k] C.A₀ →ₐ[K] K :=
  (C.evalAt e).comp (C.res₀ K)

/-- The value of a function on the second chart at a point of the overlap. -/
noncomputable abbrev evalAt₁ (e : C.A →ₐ[k] k) : K ⊗[k] C.A₁ →ₐ[K] K :=
  (C.evalAt e).comp (C.res₁ K)

/-- The coordinate does not vanish at a point of the overlap. -/
theorem evalAt_coord_ne_zero (e : C.A →ₐ[k] k) : C.evalAt (K := K) e (C.coord K) ≠ 0 :=
  ((C.coord K).isUnit.map (C.evalAt (K := K) e)).ne_zero

/-- The inverse coordinate does not vanish at a point of the overlap. -/
theorem evalAt_coord_inv_ne_zero (e : C.A →ₐ[k] k) :
    C.evalAt (K := K) e (↑(C.coord K)⁻¹ : K ⊗[k] C.A) ≠ 0 :=
  ((C.coord K)⁻¹.isUnit.map (C.evalAt (K := K) e)).ne_zero

variable (K) in
/-- Two points are separated by a function. -/
theorem exists_evalAt_eq_zero_and_ne_zero {e e' : C.A →ₐ[k] k} (h : e ≠ e') :
    ∃ b, C.evalAt (K := K) e b = 0 ∧ C.evalAt (K := K) e' b ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, e a ≠ e' a := by
    by_contra! hall
    exact h (AlgHom.ext hall)
  exact ⟨(1 : K) ⊗ₜ (a - algebraMap k C.A (e a)), by simp, by
    simpa [sub_eq_zero, eq_comm (a := e a)] using Ne.symm ha⟩

/-- A non-zero function on the curve vanishes at finitely many points. -/
theorem finite_setOf_apply_eq_zero {a : C.A} (ha : a ≠ 0) :
    {e : C.A →ₐ[k] k | e a = 0}.Finite := by
  obtain ⟨n, a₀, ha₀ : C.i₀ a₀ = _⟩ := C.exists_pow₀ a
  have hu : IsUnit (C.i₀ C.t) := IsUnit.of_mul_eq_one _ C.mul_eq_one
  have ha₀0 : a₀ ≠ 0 := fun h ↦ by
    rw [h, map_zero] at ha₀
    exact ha ((hu.pow n).mul_right_eq_zero.1 ha₀.symm)
  have := finite_quotient_span_of_finite_aeval C.finite₀ ha₀0
  have : Finite ((C.A₀ ⧸ Ideal.span {a₀}) →ₐ[k] k) :=
    Cardinal.lt_aleph0_iff_finite.1 ((cardinalMk_algHom k _ k).trans_lt Cardinal.natCast_lt_aleph0)
  let P : (C.A →ₐ[k] k) → (C.A₀ →ₐ[k] k) := fun e ↦ e.comp C.i₀
  have hP : Function.Injective P := fun e e' h ↦ AlgHom.ext fun x ↦ by
    obtain ⟨m, y, hy : C.i₀ y = _⟩ := C.exists_pow₀ x
    have h₁ : e (C.i₀ C.t) = e' (C.i₀ C.t) := AlgHom.congr_fun h C.t
    have h₂ : e (C.i₀ y) = e' (C.i₀ y) := AlgHom.congr_fun h y
    rw [hy, map_mul, map_mul, map_pow, map_pow, h₁] at h₂
    exact mul_left_cancel₀ (pow_ne_zero _ (hu.map e').ne_zero) h₂
  refine (((Set.finite_range fun φ : (C.A₀ ⧸ Ideal.span {a₀}) →ₐ[k] k ↦
    φ.comp (Ideal.Quotient.mkₐ k _)).preimage hP.injOn)).subset fun e he ↦ ?_
  refine ⟨Ideal.Quotient.liftₐ _ (P e) fun y hy ↦ ?_, Ideal.Quotient.liftₐ_comp _ _ _⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  rw [map_mul, show P e a₀ = 0 from ?_, mul_zero]
  change e (C.i₀ a₀) = 0
  rw [ha₀, map_mul, show e a = 0 from he, mul_zero]

/-- A non-zero function over `K` vanishes at finitely many points. -/
theorem finite_setOf_evalAt_eq_zero {x : K ⊗[k] C.A} (hx : x ≠ 0) :
    {e : C.A →ₐ[k] k | C.evalAt e x = 0}.Finite := by
  classical
  let b := Module.Free.chooseBasis k K
  obtain ⟨i, hi⟩ : ∃ i, TensorProduct.equivFinsuppOfBasisLeft b x i ≠ 0 :=
    Finsupp.ne_iff.1 ((LinearEquiv.map_ne_zero_iff _).2 hx)
  refine (C.finite_setOf_apply_eq_zero hi).subset fun e he ↦ ?_
  have key : ∀ y, b.repr (C.evalAt e y) i = e (TensorProduct.equivFinsuppOfBasisLeft b y i) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp [hy, hz]
    | tmul c a =>
      have : C.evalAt (K := K) e (c ⊗ₜ a) = e a • c := by
        rw [Algebra.smul_def, mul_comm]
        simp [Algebra.ofId_apply]
      simp [this, mul_comm]
  change e _ = 0
  rw [← key, show C.evalAt e x = 0 from he, map_zero, Finsupp.zero_apply]

/-- There are infinitely many points. -/
theorem infinite_point [IsAlgClosed k] : Infinite (C.A →ₐ[k] k) := by
  classical
  by_contra hinf
  have : Finite (C.A →ₐ[k] k) := not_infinite_iff_finite.1 hinf
  let := Fintype.ofFinite (C.A →ₐ[k] k)
  have := C.finiteType
  have : IsJacobsonRing C.A := isJacobsonRing_of_finiteType (A := k)
  have hmax : ∀ m : Ideal C.A, m.IsMaximal →
      ∃ e : C.A →ₐ[k] k, RingHom.ker e.toRingHom = m := fun m hm ↦ by
    let := Ideal.Quotient.field m
    have := finite_of_finite_type_of_isJacobsonRing k (C.A ⧸ m)
    let q : k ≃ₐ[k] C.A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k _)
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    refine ⟨q.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), Ideal.ext fun a ↦ ?_⟩
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    exact q.symm.map_eq_zero_iff
  have hbot : Finset.univ.inf (fun e : C.A →ₐ[k] k ↦ RingHom.ker e.toRingHom) ≤ ⊥ := by
    rw [← IsJacobsonRing.out (inferInstanceAs (IsJacobsonRing C.A)) (I := ⊥)
      Ideal.isPrime_bot.isRadical]
    refine le_sInf fun m hm ↦ ?_
    obtain ⟨e, rfl⟩ := hmax m hm.2
    exact Finset.inf_le (Finset.mem_univ e)
  obtain ⟨e, -, he⟩ := Ideal.isPrime_bot.inf_le'.1 hbot
  have he' : Function.Injective e :=
    (RingHom.injective_iff_ker_eq_bot e.toRingHom).2 (le_bot_iff.1 he)
  exact C.not_finite (Module.Finite.of_injective e.toLinearMap he')

variable [IsAlgClosed k]

/-- The functions on the overlap over `K` form a domain. -/
theorem isDomain : IsDomain (K ⊗[k] C.A) := by
  have := C.infinite_point
  have : Nontrivial (K ⊗[k] C.A) :=
    (C.evalAt (K := K) (Classical.arbitrary (C.A →ₐ[k] k))).toRingHom.domain_nontrivial
  have : NoZeroDivisors (K ⊗[k] C.A) := ⟨fun {x y} hxy ↦ by
    by_contra! h
    refine Set.infinite_univ (((C.finite_setOf_evalAt_eq_zero h.1).union
      (C.finite_setOf_evalAt_eq_zero h.2)).subset fun e _ ↦ ?_)
    exact mul_eq_zero.1 (by rw [← map_mul, hxy, map_zero] :
      C.evalAt e x * C.evalAt e y = 0)⟩
  exact NoZeroDivisors.to_isDomain _

/-- The functions on the first chart over `K` form a domain. -/
theorem isDomain₀ : IsDomain (K ⊗[k] C.A₀) :=
  have := C.isDomain (K := K)
  (C.res₀_injective K).isDomain (C.res₀ K)

/-- The functions on the second chart over `K` form a domain. -/
theorem isDomain₁ : IsDomain (K ⊗[k] C.A₁) :=
  have := C.isDomain (K := K)
  (C.res₁_injective K).isDomain (C.res₁ K)

/-- A non-zero function on the first chart has finite dimensional zero locus. -/
theorem finite_quotient₀ {x : K ⊗[k] C.A₀} (hx : x ≠ 0) :
    Module.Finite K ((K ⊗[k] C.A₀) ⧸ Ideal.span {x}) :=
  have := C.isDomain₀ (K := K)
  finite_quotient_span_of_finite_aeval (finite_aeval_tensor C.finite₀ C.transcendental₀) hx

/-- A non-zero function on the second chart has finite dimensional zero locus. -/
theorem finite_quotient₁ {x : K ⊗[k] C.A₁} (hx : x ≠ 0) :
    Module.Finite K ((K ⊗[k] C.A₁) ⧸ Ideal.span {x}) :=
  have := C.isDomain₁ (K := K)
  finite_quotient_span_of_finite_aeval (finite_aeval_tensor C.finite₁ C.transcendental₁) hx

/-- A non-zero function on the overlap has finite dimensional zero locus. -/
theorem finite_quotient {x : K ⊗[k] C.A} (hx : x ≠ 0) :
    Module.Finite K ((K ⊗[k] C.A) ⧸ Ideal.span {x}) := by
  have := C.isDomain (K := K)
  obtain ⟨n, x₀, hx₀ : C.res₀ K x₀ = _⟩ := C.exists_pow_res₀ K x
  have hx₀0 : x₀ ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hx₀
    exact hx ((((C.coord K) ^ n).isUnit).mul_right_eq_zero.1
      (by rw [Units.val_pow_eq_pow_val, ← hx₀]))
  have := C.finite_quotient₀ hx₀0
  let mk : K ⊗[k] C.A →ₐ[K] (K ⊗[k] C.A) ⧸ Ideal.span {x} := Ideal.Quotient.mkₐ K _
  let g : K ⊗[k] C.A₀ →ₐ[K] (K ⊗[k] C.A) ⧸ Ideal.span {x} := mk.comp (C.res₀ K)
  have hle : Ideal.span {x₀} ≤ RingHom.ker g.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change mk (C.res₀ K x₀) = 0
    rw [hx₀]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x))
  let G : (K ⊗[k] C.A₀) ⧸ Ideal.span {x₀} →ₐ[K] (K ⊗[k] C.A) ⧸ Ideal.span {x} :=
    Ideal.Quotient.liftₐ _ g hle
  let T : ((K ⊗[k] C.A) ⧸ Ideal.span {x}) →ₗ[K] (K ⊗[k] C.A) ⧸ Ideal.span {x} :=
    LinearMap.mulLeft K (mk (C.coord K))
  have hT : ∀ (m : ℕ) y, T^[m] y = mk (C.coord K) ^ m * y := fun m y ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]; rfl
  have htop : LinearMap.range G.toLinearMap = ⊤ :=
    eq_top_of_forall_exists_iterate_mem _ T
      (((C.coord K).isUnit.map mk).mul_right_injective)
      (fun y ⟨z, hz⟩ ↦ ⟨Ideal.Quotient.mk _ (1 ⊗ₜ C.t) * z, by
        change G _ = mk _ * y
        rw [map_mul, ← hz]
        exact congrArg (· * _) (congrArg mk (C.res₀_tmul_t K))⟩)
      fun y ↦ by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨m, y₀, hy₀ : C.res₀ K y₀ = _⟩ := C.exists_pow_res₀ K y
        refine ⟨m, Ideal.Quotient.mk _ y₀, ?_⟩
        change mk (C.res₀ K y₀) = _
        rw [hT, hy₀, map_mul, map_pow]
        rfl
  exact Module.Finite.of_surjective G.toLinearMap (LinearMap.range_eq_top.1 htop)

end TwoChartCurve

end ClassicalLanglands.Picard
