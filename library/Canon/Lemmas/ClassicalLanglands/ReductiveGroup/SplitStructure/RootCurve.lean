/-
The exponential of a root vector as a root homomorphism.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Exponential
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Sl2Points
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.WeightMatrix
import Canon.Lemmas.RingTheory.OpenOrbit
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Exponential root homomorphisms

A point derivation `ξ` with locally nilpotent invariant derivation gives the curve
`s ↦ exp (s ξ)`.  It is a homomorphism from the additive group, a closed embedding when `ξ ≠ 0`,
and when `ξ` has weight `α` under a torus it is a root homomorphism for `α`.

## Main results

* `HopfAlgebra.Points.ext_of_forall_point`: a point with values in a reduced algebra of finite
  type is known at the points of that algebra.
* `HopfAlgebra.rootPoint_expCurve_add`: the curve is additive.
* `HopfAlgebra.expCurve_surjective`: it is a closed embedding.
* `HopfAlgebra.isRootHom_expCurve`: it is a root homomorphism.
-/

noncomputable section

open Coalgebra WithConv
open Multiplicative (ofAdd)

universe u

namespace HopfAlgebra

/-- A point with values in a reduced algebra of finite type is known at the points of that
algebra. -/
theorem Points.ext_of_forall_point {k : Type*} [Field k] [IsAlgClosed k] {H : Type*} [CommRing H]
    [HopfAlgebra k H] {R : Type*} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [IsReduced R] {p q : Points k H R}
    (h : ∀ χ : R →ₐ[k] k, pointsMap k H χ p = pointsMap k H χ q) : p = q := by
  refine Points.toAlgHom_injective (AlgHom.ext fun a ↦ sub_eq_zero.1
    (OpenOrbit.eq_zero_of_forall_point (k := k) _ fun χ ↦ ?_))
  rw [map_sub, sub_eq_zero]
  exact congrArg (fun g ↦ Points.toAlgHom g a) (h χ)

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ξ : PointDerivation k H) (hξ : ∀ f, ∃ n, (invariantDerivation k H ξ)^[n] f = 0)

/-- The invariant derivation becomes the derivative along the curve. -/
theorem expCurve_invariantDerivation (f : H) :
    expCurve ξ hξ (invariantDerivation k H ξ f) = (expCurve ξ hξ f).derivative := by
  refine Polynomial.ext fun n ↦ ?_
  rw [Polynomial.coeff_derivative, coeff_expCurve, coeff_expCurve, invariantDerivation_apply,
    apply_formTranslate, ← pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have : ((n : k) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  push_cast
  field_simp

/-- Iterated invariant derivations become iterated derivatives. -/
theorem expCurve_iterate_invariantDerivation (i : ℕ) (f : H) :
    expCurve ξ hξ ((invariantDerivation k H ξ)^[i] f) =
      Polynomial.derivative^[i] (expCurve ξ hξ f) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', expCurve_invariantDerivation,
      ih]

/-- The curve at a scalar is the exponential. -/
theorem rootPoint_expCurve_eq (s : k) :
    rootPoint (expCurve ξ hξ) s = Points.ofAlgHom k H (expPoint ξ hξ s) :=
  rfl

/-- **The curve is a closed embedding.** -/
theorem expCurve_surjective (h0 : ξ ≠ 0) : Function.Surjective (expCurve ξ hξ) := by
  obtain ⟨f, hf⟩ : ∃ f, PointDerivation.toForm k H ξ f ≠ 0 := by
    by_contra! h
    exact h0 (PointDerivation.ext fun a ↦ by simp [h a])
  have h1 : (expCurve ξ hξ f).coeff 1 ≠ 0 := by
    simpa [coeff_expCurve] using hf
  suffices h : ∀ d, ∀ p ∈ (expCurve ξ hξ).range, p.natDegree = d → 1 ≤ d →
      Polynomial.X ∈ (expCurve ξ hξ).range by
    have hX := h _ _ ⟨f, rfl⟩ rfl (Polynomial.le_natDegree_of_ne_zero h1)
    intro p
    have hle : Algebra.adjoin k {(Polynomial.X : Polynomial k)} ≤ (expCurve ξ hξ).range :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 hX)
    rw [Polynomial.adjoin_X] at hle
    exact hle Algebra.mem_top
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hp hd h1d
    rcases eq_or_lt_of_le h1d with rfl | hlt
    · obtain ⟨a, ha, b, rfl⟩ := Polynomial.natDegree_eq_one.1 hd
      have : Polynomial.X = a⁻¹ • ((Polynomial.C a * Polynomial.X + Polynomial.C b) -
          algebraMap k (Polynomial k) b) := by
        rw [Polynomial.algebraMap_eq, add_sub_cancel_right, Polynomial.smul_eq_C_mul, ← mul_assoc,
          ← Polynomial.C_mul, inv_mul_cancel₀ ha, Polynomial.C_1, one_mul]
      rw [this]
      exact Subalgebra.smul_mem _ (sub_mem hp (Subalgebra.algebraMap_mem _ b)) _
    · obtain ⟨g, rfl⟩ := hp
      change (expCurve ξ hξ g).natDegree = d at hd
      have hne : (expCurve ξ hξ g).natDegree ≠ 0 := by omega
      refine ih (expCurve ξ hξ g).derivative.natDegree ?_ _
        ⟨_, expCurve_invariantDerivation ξ hξ g⟩ rfl ?_
      · exact hd ▸ Polynomial.natDegree_derivative_lt hne
      · refine Polynomial.le_natDegree_of_ne_zero ?_ |>.trans' (show 1 ≤ d - 1 by omega)
        rw [Polynomial.coeff_derivative, show d - 1 + 1 = (expCurve ξ hξ g).natDegree by omega]
        refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 fun h ↦ hne (by simp [h])) ?_
        exact Nat.cast_add_one_ne_zero _

variable [IsAlgClosed k] [Algebra.FiniteType k H]

/-- The exponentials of one vector multiply by adding the parameters. -/
theorem rootPoint_expCurve_add_apply (s t : k) :
    rootPoint (expCurve ξ hξ) (s + t) =
      rootPoint (expCurve ξ hξ) s * rootPoint (expCurve ξ hξ) t := by
  refine Points.toConvForm_injective (WithConv.ofConv_injective (LinearMap.ext fun f ↦ ?_))
  rw [Points.toConvForm_mul, ← apply_formTranslate]
  obtain ⟨N, hN⟩ := hξ f
  set p := expCurve ξ hξ f
  have hp : p.natDegree < N + 1 := by
    refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_)
    rw [coeff_expCurve, ← counit_formTranslate, ← iterate_invariantDerivation]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [show N + m + 1 = (m + 1) + N by omega, Function.iterate_add_apply, hN, iterate_map_zero,
      map_zero, mul_zero]
  have hN1 : (invariantDerivation k H ξ)^[N + 1] f = 0 := by
    rw [Function.iterate_succ_apply', hN, map_zero]
  have htr : formTranslate k H (Points.toConvForm (rootPoint (expCurve ξ hξ) t)) f =
      ∑ i ∈ Finset.range (N + 1), ((i.factorial : k)⁻¹ * t ^ i) •
        (invariantDerivation k H ξ)^[i] f :=
    formTranslate_expPoint ξ hξ hN1 t
  rw [htr]
  change expPoint ξ hξ (s + t) f = expPoint ξ hξ s (∑ i ∈ Finset.range (N + 1),
    ((i.factorial : k)⁻¹ * t ^ i) • (invariantDerivation k H ξ)^[i] f)
  rw [map_sum, expPoint_apply]
  rw [add_comm, ← Polynomial.taylor_eval, Polynomial.eval_eq_sum_range' (n := N + 1)
    (by rwa [Polynomial.natDegree_taylor])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, expPoint_apply, expCurve_iterate_invariantDerivation, Polynomial.taylor_coeff,
    ← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply, Polynomial.eval_smul,
    nsmul_eq_mul, smul_eq_mul]
  have : (i.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
  field_simp

/-- **The curve is additive.** -/
theorem rootPoint_expCurve_add :
    rootPoint (expCurve ξ hξ) (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) k) =
      rootPoint (expCurve ξ hξ) (MvPolynomial.X 0) *
        rootPoint (expCurve ξ hξ) (MvPolynomial.X 1) :=
  Points.ext_of_forall_point fun χ ↦ by
    rw [map_mul, pointsMap_rootPoint, pointsMap_rootPoint, pointsMap_rootPoint, map_add,
      rootPoint_expCurve_add_apply]

variable {X : Type*} [AddCommGroup X] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}

omit [IsAlgClosed k] in
/-- A point of the torus scales a vector of weight `α` by the value of `α`. -/
theorem toConvForm_torusPoint_mul {α : X} (hα : ∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = l α • ξ)
    (t : Multiplicative X →* k) :
    (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t).toConvForm *
        toConv (PointDerivation.toForm k H ξ) =
      t (ofAdd α) • (toConv (PointDerivation.toForm k H ξ) *
        (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t).toConvForm) := by
  obtain ⟨n, -, V, -⟩ := exists_weightRep φ
  set g := torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t
  have hAd : PointDerivation.adjoint g.toAlgHom ξ = t (ofAdd α) • ξ := by
    refine V.ext_formMat ?_
    have hinv : toConv (pointInv g.toAlgHom).toLinearMap = g⁻¹.toConvForm := rfl
    rw [PointDerivation.toConv_toForm_adjoint, hinv, ← Points.toConvForm, map_smul, toConv_smul,
      map_smul, V.formMat_mul, V.formMat_mul, ← V.mat_eq_formMat, ← V.mat_eq_formMat]
    have e : V.mat g * V.formMat (toConv (PointDerivation.toForm k H ξ)) =
        t (ofAdd α) • V.formMat (toConv (PointDerivation.toForm k H ξ)) * V.mat g := by
      ext i j
      rw [WeightRep.mat_torusPoint, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
        smul_eq_mul]
      rcases V.formMat_eq_zero_or hα i j with h | h
      · simp [h]
      · rw [h, ofAdd_add, map_mul]; ring
    rw [e, mul_assoc, V.mat_mul_inv, mul_one]
  have h := congrArg (fun x ↦ x * g.toConvForm)
    (PointDerivation.toConv_toForm_adjoint g.toAlgHom ξ)
  simp only [hAd, map_smul, toConv_smul, smul_mul_assoc] at h
  rw [h, mul_assoc]
  change g.toConvForm * _ = g.toConvForm * _ * (g⁻¹.toConvForm * g.toConvForm)
  rw [← Points.toConvForm_mul, inv_mul_cancel, Points.toConvForm_one, mul_one]

omit [IsAlgClosed k] in
/-- Conjugation by a point of the torus scales the parameter of the curve. -/
theorem conj_rootPoint_expCurve {α : X} (hα : ∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = l α • ξ)
    (t : Multiplicative X →* k) (s : k) :
    torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t * rootPoint (expCurve ξ hξ) s *
        (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t)⁻¹ =
      rootPoint (expCurve ξ hξ) (t (ofAdd α) * s) := by
  set g := torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t
  have hpow : ∀ n : ℕ, g.toConvForm * toConv (PointDerivation.toForm k H ξ) ^ n =
      t (ofAdd α) ^ n • (toConv (PointDerivation.toForm k H ξ) ^ n * g.toConvForm) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc,
        toConvForm_torusPoint_mul ξ hα, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ,
        ← pow_succ]
  refine Points.toConvForm_injective (WithConv.ofConv_injective (LinearMap.ext fun f ↦ ?_))
  rw [Points.toConvForm_mul, Points.toConvForm_mul]
  have key : ∀ ψ : WithConv (H →ₗ[k] k), (g.toConvForm * ψ * g⁻¹.toConvForm).ofConv f =
      ψ.ofConv (leftShift g.toAlgHom (formTranslate k H g⁻¹.toConvForm f)) := fun ψ ↦ by
    rw [← apply_formTranslate, apply_leftShift_linear]
    rfl
  rw [key]
  set f' := leftShift g.toAlgHom (formTranslate k H g⁻¹.toConvForm f)
  change expPoint ξ hξ s f' = expPoint ξ hξ (t (ofAdd α) * s) f
  have he : expCurve ξ hξ f' =
      (expCurve ξ hξ f).comp (Polynomial.C (t (ofAdd α)) * Polynomial.X) := by
    refine Polynomial.ext fun n ↦ ?_
    rw [Polynomial.comp_C_mul_X_coeff, coeff_expCurve, coeff_expCurve, ← key, hpow,
      smul_mul_assoc, mul_assoc, ← Points.toConvForm_mul, mul_inv_cancel, Points.toConvForm_one,
      mul_one, ofConv_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [expPoint_apply, expPoint_apply, he, Polynomial.eval_comp]
  simp

/-- **The curve of a vector of weight `α` is a root homomorphism for `α`.** -/
theorem isRootHom_expCurve [Module.Finite ℤ X] {α : X} (h0 : ξ ≠ 0)
    (hα : ∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = l α • ξ) :
    IsRootHom (φ : H →ₐ[k] AddMonoidAlgebra k X) α (expCurve ξ hξ) := by
  refine ⟨expCurve_surjective ξ hξ h0, rootPoint_expCurve_add ξ hξ, ?_⟩
  have : UniqueSums X :=
    (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  have : IsDomain (AddMonoidAlgebra k X) := NoZeroDivisors.to_isDomain _
  have : Algebra.FiniteType k (AddMonoidAlgebra k X) :=
    AddMonoidAlgebra.finiteType_iff_fg.2 (AddGroup.fg_iff_addMonoid_fg.1
      (Module.Finite.iff_addGroup_fg.1 inferInstance))
  refine Points.ext_of_forall_point fun χ ↦ ?_
  rw [map_mul, map_mul, map_inv, pointsMap_torusPoint, pointsMap_rootPoint, pointsMap_rootPoint,
    conj_rootPoint_expCurve ξ hξ hα]
  congr 1
  rw [map_mul]
  rfl

end HopfAlgebra
