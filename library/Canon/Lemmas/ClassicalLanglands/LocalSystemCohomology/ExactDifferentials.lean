import Canon.Lemmas.LaurentPolynomial.LogDeRham
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct

/-!
# Differentials modulo exact ones

The module of differentials modulo exact ones commutes with extension of scalars.  In
characteristic zero it vanishes for polynomials in one variable, and for Laurent polynomials it
consists of the multiples of `dT/T`.

## Main results

* `KaehlerDifferential.nonempty_modExact_equiv`: extension of scalars.
* `KaehlerDifferential.subsingleton_modExact_polynomial`,
  `KaehlerDifferential.nonempty_modExact_laurent`.
-/

noncomputable section

open TensorProduct LaurentPolynomial

namespace KaehlerDifferential

/-- The differentials of `C` over `k` modulo exact ones. -/
abbrev ModExact (k C : Type*) [CommRing k] [CommRing C] [Algebra k C] :=
  Ω[C⁄k] ⧸ LinearMap.range (D k C).toLinearMap

section BaseChange

variable (k R C B : Type*) [CommRing k] [CommRing R] [CommRing C] [CommRing B]
  [Algebra k R] [Algebra k C] [Algebra k B] [Algebra R B] [Algebra C B]
  [IsScalarTower k R B] [IsScalarTower k C B]

/-- **Differentials modulo exact ones commute with extension of scalars.** -/
theorem nonempty_modExact_equiv [h : Algebra.IsPushout k R C B] :
    Nonempty (ModExact R B ≃ₗ[R] R ⊗[k] ModExact k C) := by
  let e := (tensorKaehlerEquivBase k R C B).symm
  let q := (LinearMap.range (D k C).toLinearMap).mkQ.baseChange R
  have hq : Function.Surjective q := LinearMap.lTensor_surjective R (Submodule.mkQ_surjective _)
  have hex : Function.Exact ((D k C).toLinearMap.baseChange R) q :=
    lTensor_exact R (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)
  have he : ∀ c : C, e (D R B (algebraMap C B c)) = 1 ⊗ₜ D k C c := fun c =>
    (LinearEquiv.symm_apply_eq _).2 (by
      rw [tensorKaehlerEquivBase_tmul, one_smul, map_D])
  have key : (LinearMap.range (D R B).toLinearMap).map e.toLinearMap = LinearMap.ker q := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      change q (e (D R B b)) = 0
      induction b using h.1.inductionOn with
      | zero => simp
      | tmul c =>
        have hc : (LinearMap.range (D k C).toLinearMap).mkQ (D k C c) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).2 ⟨c, rfl⟩
        exact (congrArg q (he c)).trans ((LinearMap.baseChange_tmul _ _ _).trans
          ((congrArg (1 ⊗ₜ[k] ·) hc).trans (tmul_zero _ _)))
      | smul r b hb => rw [Derivation.map_smul, map_smul, map_smul, hb, smul_zero]
      | add b b' hb hb' => rw [map_add, map_add, map_add, hb, hb', add_zero]
    · obtain ⟨y, rfl⟩ := (hex x).1 hx
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul r c =>
        refine ⟨_, ⟨r • algebraMap C B c, rfl⟩, ?_⟩
        change e (D R B _) = r ⊗ₜ D k C c
        rw [Derivation.map_smul, map_smul, he, smul_tmul', smul_eq_mul, mul_one]
      | add y y' hy hy' =>
        rw [map_add]
        exact add_mem (hy ((hex _).2 ⟨y, rfl⟩)) (hy' ((hex _).2 ⟨y', rfl⟩))
  exact ⟨(Submodule.Quotient.equiv _ _ e key).trans (q.quotKerEquivOfSurjective hq)⟩

end BaseChange

section Polynomial

open Polynomial

/-- **On the affine line every differential is exact**, in characteristic zero. -/
theorem subsingleton_modExact_polynomial (k : Type*) [CommRing k] [Algebra ℚ k] :
    Subsingleton (ModExact k k[X]) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun ω _ => ?_)
  obtain ⟨p, rfl⟩ := (polynomialEquiv k).symm.surjective ω
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem (hp trivial) (hq trivial)
  | monomial n a =>
    refine ⟨monomial (n + 1) (a * algebraMap ℚ k ((n + 1 : ℕ) : ℚ)⁻¹),
      (polynomialEquiv k).injective ((polynomialEquiv_D k _).trans ?_)⟩
    have h : algebraMap ℚ k ((n + 1 : ℕ) : ℚ)⁻¹ * ((n + 1 : ℕ) : k) = 1 := by
      rw [← map_natCast (algebraMap ℚ k), ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero), map_one]
    rw [LinearEquiv.apply_symm_apply, derivative_monomial, mul_assoc, h, mul_one,
      Nat.add_sub_cancel]

end Polynomial

section Laurent

variable (k : Type*) [CommRing k]

/-- Derivations of Laurent polynomials that agree on the coordinate are equal. -/
theorem derivation_laurent_ext {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module k M]
    [Module k[T;T⁻¹] M] {D₁ D₂ : Derivation k k[T;T⁻¹] M} (h : D₁ (T 1) = D₂ (T 1)) :
    D₁ = D₂ := by
  have h' : D₁ (T (-1)) = D₂ (T (-1)) := by
    have hT : (T (-1) : k[T;T⁻¹]) * T 1 = 1 := by rw [← T_add, neg_add_cancel, T_zero]
    rw [D₁.leibniz_of_mul_eq_one hT, D₂.leibniz_of_mul_eq_one hT, h]
  have hn : ∀ n : ℤ, D₁ (T n) = D₂ (T n) := fun n => by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [← mul_one (m : ℤ), ← T_pow, D₁.leibniz_pow, D₂.leibniz_pow, h]
    · rw [← mul_neg_one (m : ℤ), ← T_pow, D₁.leibniz_pow, D₂.leibniz_pow, h']
  refine Derivation.ext fun f => ?_
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a => rw [← smul_eq_C_mul, D₁.map_smul, D₂.map_smul, hn]

/-- The derivation `T d/dT`. -/
def eulerDerivation : Derivation k k[T;T⁻¹] k[T;T⁻¹] :=
  Derivation.mk' (logDeriv k) fun f g => by
    simp only [logDeriv, LinearMap.comp_apply, LinearMap.mulLeft_apply, derivative_mul, smul_eq_mul]
    ring

theorem eulerDerivation_T : eulerDerivation k (T 1) = T 1 := by
  refine (logDeriv_single k 1 1).trans ?_
  rw [Int.cast_one, mul_one]
  rfl

/-- The differential `dT/T`. -/
def logForm : Ω[k[T;T⁻¹]⁄k] :=
  (T (-1) : k[T;T⁻¹]) • D k k[T;T⁻¹] (T 1)

/-- The differential of a Laurent polynomial in the frame `dT/T`. -/
theorem D_laurent (f : k[T;T⁻¹]) : D k k[T;T⁻¹] f = eulerDerivation k f • logForm k := by
  refine DFunLike.congr_fun (derivation_laurent_ext (D₂ := (LinearMap.toSpanSingleton k[T;T⁻¹] _
    (logForm k)).compDer (eulerDerivation k)) ?_) f
  refine Eq.trans ?_ (congrArg (· • logForm k) (eulerDerivation_T k)).symm
  rw [logForm, smul_smul, ← T_add, add_neg_cancel, T_zero, one_smul]

/-- Every differential is a multiple of `dT/T`. -/
theorem eq_smul_logForm (ω : Ω[k[T;T⁻¹]⁄k]) :
    ω = (eulerDerivation k).liftKaehlerDifferential ω • logForm k := by
  induction (span_range_derivation k k[T;T⁻¹] ▸ Submodule.mem_top :
    ω ∈ Submodule.span k[T;T⁻¹] (Set.range (D k k[T;T⁻¹]))) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    rw [Derivation.liftKaehlerDifferential_comp_D, ← D_laurent]
  | zero => rw [map_zero, zero_smul]
  | add x y _ _ hx hy => rw [map_add, add_smul, ← hx, ← hy]
  | smul a x _ hx => rw [map_smul, smul_eq_mul, mul_smul, ← hx]

/-- **On the multiplicative group the differentials modulo exact ones are the multiples of
`dT/T`**, in characteristic zero. -/
theorem nonempty_modExact_laurent [Algebra ℚ k] : Nonempty (ModExact k k[T;T⁻¹] ≃ₗ[k] k) := by
  let r : Ω[k[T;T⁻¹]⁄k] →ₗ[k] k :=
    constantCoeff k ∘ₗ (eulerDerivation k).liftKaehlerDifferential.restrictScalars k
  have hr : Function.Surjective r := fun a => ⟨a • logForm k, by
    have h : (eulerDerivation k).liftKaehlerDifferential (logForm k) = 1 := by
      rw [logForm, map_smul, Derivation.liftKaehlerDifferential_comp_D, eulerDerivation_T,
        smul_eq_mul, ← T_add, neg_add_cancel, T_zero]
    rw [map_smul, LinearMap.comp_apply, LinearMap.restrictScalars_apply, h]
    exact (congrArg (a • ·) ((constantCoeff_single k 0 1).trans (if_pos rfl))).trans (mul_one a)⟩
  have hker : LinearMap.range (D k k[T;T⁻¹]).toLinearMap = LinearMap.ker r := by
    refine le_antisymm ?_ fun ω hω => ?_
    · rintro _ ⟨f, rfl⟩
      exact (congrArg (constantCoeff k) (Derivation.liftKaehlerDifferential_comp_D _ f)).trans
        (LinearMap.congr_fun (constantCoeff_comp_logDeriv k) f)
    · have h := LinearMap.congr_fun (logDeriv_comp_inv k)
        ((eulerDerivation k).liftKaehlerDifferential ω)
      have h2 : constantCoeff k ((eulerDerivation k).liftKaehlerDifferential ω) = 0 := hω
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, h2, map_zero,
        add_zero] at h
      exact ⟨logDerivInv k ((eulerDerivation k).liftKaehlerDifferential ω), (D_laurent k _).trans
        ((congrArg (· • logForm k) h).trans (eq_smul_logForm k ω).symm)⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (r.quotKerEquivOfSurjective hr)⟩

end Laurent

end KaehlerDifferential
