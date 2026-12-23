/-
The formal part of a deformation theorem over `ℂ[q^{±1}, t^{±1}]`.
-/
import Canon.DAHA.RankOne.DeformationRing
import Canon.DAHA.RankOne.InducedModule
import Canon.DAHA.RankOne.Operators
import Canon.Lemmas.DAHA.RankOne.CoefficientExtension
import Canon.Lemmas.DAHA.RankOne.FreeExtension
import Canon.Lemmas.DAHA.RankOne.SpecialisedAction
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Stability

/-!
# Deforming a module from a divisibility

Let a module `M` over the symmetric quantum torus over `ℂ[q^{±1}]` have a nonsymmetric module that
is free over the Laurent polynomials in `X`, and let `1 - q² X²` divide the image of `1 - s Y` in
every such module. Then the extension to `ℂ[q^{±1}, t^{±1}]` carries the action of the deformed
algebra at `(t, 1)`, its symmetric part is flat over `ℂ[t^{±1}]`, and it specialises to `M`.

## Main results

* `DAHA.RankOne.formalDeformation_exists`, `DAHA.RankOne.formalDeformation`
-/

open Skein LaurentPolynomial
open scoped TensorProduct

noncomputable section

namespace DAHA.RankOne

/-- A Laurent polynomial less its value at `1` is a multiple of `T - 1`. -/
theorem sub_C_eval_one_dvd {R : Type*} [CommRing R] (f : R[T;T⁻¹]) :
    (T 1 - 1 : R[T;T⁻¹]) ∣ f - C (LaurentPolynomial.eval₂ (RingHom.id R) 1 f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | C_mul_T n a =>
    have h : (T 1 - 1 : R[T;T⁻¹]) ∣ T n - 1 := by
      induction n using Int.induction_on with
      | zero => simp
      | succ i hi =>
        rw [T_add, show T (i : ℤ) * T 1 - 1 = (T (i : ℤ) - 1) * T 1 + (T 1 - 1 : R[T;T⁻¹]) by ring]
        exact dvd_add (hi.mul_right _) dvd_rfl
      | pred i hi =>
        have h1 : (T 1 : R[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
        rw [sub_eq_add_neg (-(i : ℤ)), T_add, show T (-(i : ℤ)) * T (-1) - 1 =
          (T (-(i : ℤ)) - 1) * T (-1) - (T 1 - 1 : R[T;T⁻¹]) * T (-1) by linear_combination h1]
        exact dvd_sub (hi.mul_right _) (dvd_mul_right _ _)
    rw [map_mul, LaurentPolynomial.eval₂_C, RingHom.id_apply, eval₂_T, one_zpow, Units.val_one,
      mul_one, ← mul_sub_one]
    exact h.mul_left _

/-- A ring isomorphism with the Laurent polynomials carrying `C` to `φ` makes the target free
along `φ`. -/
theorem free_of_laurentPolynomial_equiv {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (σ : R[T;T⁻¹] ≃+* S) (h : ∀ r, σ (C r) = φ r) : letI := φ.toAlgebra; Module.Free R S := by
  let _ := φ.toAlgebra
  let σ' : R[T;T⁻¹] ≃ₐ[R] S := AlgEquiv.ofRingEquiv (f := σ) h
  exact Module.Free.of_equiv σ'.toLinearEquiv

/-- A module flat over a free extension is flat along it. -/
theorem flat_compHom {R S M : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module S M]
    [Module.Flat S M] (φ : R →+* S) (h : letI := φ.toAlgebra; Module.Free R S) :
    letI := Module.compHom M φ; Module.Flat R M := by
  let _ := φ.toAlgebra
  let _ : Module R M := Module.compHom M φ
  have : IsScalarTower R S M := ⟨fun r s x => mul_smul (φ r) s x⟩
  have : Module.Free R S := h
  exact Module.Flat.trans R S M

/-- `ℂ[q^{±1}, t^{±1}]` is free over `ℂ[t^{±1}]`. -/
theorem free_oneParameterRing (t : OneParameterRingˣ) (ht : (t : OneParameterRing) = T 1) :
    @Module.Free ℂ[T;T⁻¹] OneParameterRing _ _
      (LaurentPolynomial.eval₂ (algebraMap ℂ OneParameterRing) t).toAlgebra.toModule := by
  set φ := LaurentPolynomial.eval₂ (algebraMap ℂ OneParameterRing) t
  let q : OneParameterRingˣ := Units.map C.toMonoidHom (isUnit_T (R := ℂ) 1).unit
  let σ : OneParameterRing →+* OneParameterRing := LaurentPolynomial.eval₂ φ q
  have hC : ∀ n : ℤ, φ (T n) = T n := fun n => by
    have ht' : t = (isUnit_T (R := ℂ[T;T⁻¹]) 1).unit := Units.ext ht
    rw [eval₂_T, ht']
    induction n using Int.induction_on with
    | zero => simp
    | succ i hi => rw [zpow_add_one, Units.val_mul, hi, IsUnit.unit_spec, ← T_add]
    | pred i hi =>
      rw [zpow_sub_one, Units.val_mul, hi, T_sub, T_mul, ← Units.inv_eq_of_mul_eq_one_right
        (show ((isUnit_T (R := ℂ[T;T⁻¹]) 1).unit : OneParameterRing) * T (-1) = 1 by
          rw [IsUnit.unit_spec, ← T_add]; simp)]
      exact mul_comm _ _
  have hq : ∀ n : ℤ, ((q ^ n : OneParameterRingˣ) : OneParameterRing) = C (T n) := fun n => by
    rw [← map_zpow]
    show C (((isUnit_T (R := ℂ) 1).unit ^ n : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = _
    congr 1
    induction n using Int.induction_on with
    | zero => simp
    | succ i hi => rw [zpow_add_one, Units.val_mul, hi, IsUnit.unit_spec, ← T_add]
    | pred i hi =>
      rw [zpow_sub_one, Units.val_mul, hi, sub_eq_add_neg, T_add, Units.inv_eq_of_mul_eq_one_right
        (show ((isUnit_T (R := ℂ) 1).unit : ℂ[T;T⁻¹]) * T (-1) = 1 by
          rw [IsUnit.unit_spec, ← T_add]; simp)]
  have hσ : ∀ x, σ (σ x) = x := fun x => by
    induction x using LaurentPolynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | C_mul_T j c =>
      induction c using LaurentPolynomial.induction_on' with
      | add f g hf hg => rw [map_add, add_mul, map_add, map_add, hf, hg]
      | C_mul_T i a =>
        simp only [σ, map_mul, eval₂_C, eval₂_T, hC, hq, φ]
        rw [show algebraMap ℂ OneParameterRing a = C (C a) from rfl, eval₂_C]
        rw [eval₂_C, show algebraMap ℂ OneParameterRing a = C (C a) from rfl]
  exact free_of_laurentPolynomial_equiv φ
    { toFun := σ
      invFun := σ
      left_inv := hσ
      right_inv := hσ
      map_mul' := map_mul σ
      map_add' := map_add σ } fun r => LaurentPolynomial.eval₂_C _ _ r

section Main

variable {A : (ℂ[T;T⁻¹])ˣ} {q t : OneParameterRingˣ}
  (hq : (q : OneParameterRing) = algebraMap ℂ[T;T⁻¹] _ (A : ℂ[T;T⁻¹]))
  (ht : (t : OneParameterRing) = T 1)
  {P : Type} [AddCommGroup P] [Module ℂ[T;T⁻¹] P]
  {ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ[T;T⁻¹]] Module.End ℂ[T;T⁻¹] P}

include hq in
/-- A free nonsymmetric module has an extension of coefficients. -/
theorem formalDeformation_exists (M : Type) [AddCommGroup M]
    [Module (CrossedProduct ℂ[T;T⁻¹] A) M] [Module ℂ[T;T⁻¹] M]
    [IsScalarTower ℂ[T;T⁻¹] (CrossedProduct ℂ[T;T⁻¹] A) M] :
    ∃ (M' : Type) (_ : AddCommGroup M') (_ : Module (CrossedProduct OneParameterRing q) M')
      (_ : Module OneParameterRing M') (_ : Module ℂ[T;T⁻¹] M')
      (_ : IsScalarTower OneParameterRing (CrossedProduct OneParameterRing q) M')
      (_ : IsScalarTower ℂ[T;T⁻¹] OneParameterRing M') (ψ : M →ₗ[ℂ[T;T⁻¹]] M'),
      IsCoefficientExtension (q := A) q ψ :=
  exists_isCoefficientExtension M hq

variable {M : Type} [AddCommGroup M] [Module (CrossedProduct ℂ[T;T⁻¹] A) M] [Module ℂ[T;T⁻¹] M]
  [IsScalarTower ℂ[T;T⁻¹] (CrossedProduct ℂ[T;T⁻¹] A) M] {η : P →ₗ[ℂ[T;T⁻¹]] M}
  {M' : Type} [AddCommGroup M'] [Module (CrossedProduct OneParameterRing q) M']
  [Module OneParameterRing M'] [Module ℂ[T;T⁻¹] M']
  [IsScalarTower OneParameterRing (CrossedProduct OneParameterRing q) M']
  [IsScalarTower ℂ[T;T⁻¹] OneParameterRing M'] {ψ : M →ₗ[ℂ[T;T⁻¹]] M'}
  (hη : IsNonsymmetricModule ρ η) (hfree : IsFreeOverX A M)
include hη hfree

/-- The symmetric part of a free nonsymmetric module is projective. -/
theorem projective_symmetricPart : Module.Projective ℂ[T;T⁻¹] P := by
  obtain ⟨π, hπ, -⟩ := exists_linearMap_retraction hη
  let _ : Module ℂ[T;T⁻¹][T;T⁻¹] M := Module.compHom M (evalX A).toRingHom
  have : Module.Free ℂ[T;T⁻¹][T;T⁻¹] M := hfree
  have : IsScalarTower ℂ[T;T⁻¹] ℂ[T;T⁻¹][T;T⁻¹] M := ⟨fun r f x => by
    show evalX A (r • f) • x = r • evalX A f • x
    rw [map_smul, smul_assoc]⟩
  have : Module.Free ℂ[T;T⁻¹] M := Module.Free.trans (S := ℂ[T;T⁻¹][T;T⁻¹])
  exact Module.Projective.of_split η π (LinearMap.ext hπ)

include hq ht in
/-- **The formal part of the deformation theorem.** -/
theorem formalDeformation
    (hdiv : ∀ x : M, ∃ d, (1 - algebraMap ℂ[T;T⁻¹] (CrossedProduct ℂ[T;T⁻¹] A)
        (((A ^ 2 : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹])) * X A * X A) • d = x - (s A * Y A) • x)
    (hψ : IsCoefficientExtension (q := A) q ψ) :
    Function.Injective (localizationMap A M) ∧
    Function.Injective (localizationMap q M') ∧
    (∀ a ∈ deformedAlgebra q t 1, ∀ x : M', ∃ y,
      a • localizationMap q M' x = localizationMap q M' y) ∧
    (letI : Module ℂ[T;T⁻¹] (OneParameterRing ⊗[ℂ[T;T⁻¹]] P) :=
      Module.compHom _ (LaurentPolynomial.eval₂ (algebraMap ℂ OneParameterRing) t)
    Module.Flat ℂ[T;T⁻¹] (OneParameterRing ⊗[ℂ[T;T⁻¹]] P)) ∧
    ∃ (act : sphericalAlgebra q t 1 →ₙₐ[OneParameterRing]
        Module.End OneParameterRing (OneParameterRing ⊗[ℂ[T;T⁻¹]] P))
      (sp : OneParameterRing ⊗[ℂ[T;T⁻¹]] P →ₗ[ℂ[T;T⁻¹]] P),
      Function.Injective ((ψ.comp η).liftBaseChange OneParameterRing) ∧
      (∀ y, y ∈ LinearMap.range ((ψ.comp η).liftBaseChange OneParameterRing) ↔
        symmetrizer q • y = y) ∧
      (∀ a x, localizationMap q M' ((ψ.comp η).liftBaseChange OneParameterRing (act a x)) =
        (a : DifferenceAlgebra OneParameterRing q) • localizationMap q M'
          ((ψ.comp η).liftBaseChange OneParameterRing x)) ∧
      (∃ he, act ⟨toDifferenceAlgebra q (symmetrizer q), he⟩ = 1) ∧
      Function.Surjective sp ∧
      (∀ x, sp x = 0 ↔ ∃ y, x = ((t : OneParameterRing) - 1) • y) ∧
      (∀ x, sp ((1 : OneParameterRing) ⊗ₜ[ℂ[T;T⁻¹]] x) = x) ∧
      ∀ v : ℤ × ℤ, ∃ hv, ∀ x, sp (act ⟨deformedThreaded q t 1 v, hv⟩ x) =
        ρ (QuantumTorus.threaded A detForm v) (sp x) := by
  have hdiv' : ∀ x : M, ∃ d : M, x - (s A * Y A) • x =
      evalX A (1 - C ((A : ℂ[T;T⁻¹]) ^ 2) * T 2) • d := fun x => by
    obtain ⟨d, hd⟩ := hdiv x
    refine ⟨d, hd.symm.trans ?_⟩
    rw [map_sub (evalX A), map_one, map_mul,
        show (T 2 : ℂ[T;T⁻¹][T;T⁻¹]) = T 1 * T 1 from T_add 1 1,
      map_mul, evalX_T_one, ← mul_assoc,
      show (C ((A : ℂ[T;T⁻¹]) ^ 2) : ℂ[T;T⁻¹][T;T⁻¹]) = algebraMap _ _ ((A : ℂ[T;T⁻¹]) ^ 2) from
          rfl,
      AlgHom.commutes,
      Units.val_pow_eq_pow_val]
  have hM' : IsFreeOverX q M' := isFreeOverX_of_isCoefficientExtension hψ hfree
  have hinj' := localizationMap_injective hM'
  have hdivM' := exists_sub_smul_eq_of_isCoefficientExtension hψ hq hdiv'
  have hpres : ∀ a ∈ deformedAlgebra q t 1, ∀ x : M', ∃ y,
      a • localizationMap q M' x = localizationMap q M' y :=
    fun a ha => exists_smul_localizationMap_eq t hdivM' ha
  obtain ⟨π, hπj, hjπ⟩ := exists_linearMap_symmetricPart hη hψ
  set j := (ψ.comp η).liftBaseChange OneParameterRing
  obtain ⟨act, hact, hone⟩ := exists_sphericalAction (t₁ := t) (t₂ := 1)
    (P := OneParameterRing ⊗[ℂ[T;T⁻¹]] P) hinj' hpres j π hπj hjπ
  let ev : OneParameterRing →ₐ[ℂ[T;T⁻¹]] ℂ[T;T⁻¹] :=
    { LaurentPolynomial.eval₂ (RingHom.id ℂ[T;T⁻¹]) 1 with
      commutes' := fun r => LaurentPolynomial.eval₂_C _ _ r }
  have hevt : ev (t : OneParameterRing) = 1 := by
    rw [ht]
    show LaurentPolynomial.eval₂ (RingHom.id ℂ[T;T⁻¹]) 1 (T 1) = 1
    simp
  let contract : ∀ (N : Type) [AddCommGroup N] [Module ℂ[T;T⁻¹] N],
      OneParameterRing ⊗[ℂ[T;T⁻¹]] N →ₗ[ℂ[T;T⁻¹]] N := fun N _ _ =>
    (TensorProduct.lid ℂ[T;T⁻¹] N).toLinearMap ∘ₗ ev.toLinearMap.rTensor N
  have hcontract : ∀ (N : Type) [AddCommGroup N] [Module ℂ[T;T⁻¹] N] (r : OneParameterRing)
      (x : OneParameterRing ⊗[ℂ[T;T⁻¹]] N), contract N (r • x) = ev r • contract N x := by
    intro N _ _ r x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s m => simp [contract, TensorProduct.smul_tmul', map_mul, mul_smul]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  let sN : M' →ₗ[ℂ[T;T⁻¹]] M :=
    contract M ∘ₗ (hψ.1.equiv.symm.restrictScalars ℂ[T;T⁻¹]).toLinearMap
  have hsN : ∀ x, sN (ψ x) = x := fun x => by
    show contract M (hψ.1.equiv.symm (ψ x)) = x
    rw [show hψ.1.equiv.symm (ψ x) = (1 : OneParameterRing) ⊗ₜ[ℂ[T;T⁻¹]] x from
      hψ.1.equiv.symm_apply_eq.2 (by rw [IsBaseChange.equiv_tmul, one_smul])]
    simp [contract]
  have hev : ∀ (r : OneParameterRing) y, sN (r • y) = ev r • sN y := fun r y => by
    show contract M (hψ.1.equiv.symm (r • y)) = _
    rw [map_smul, hcontract]
    rfl
  have hsNj : ∀ x, sN (j x) = η (contract P x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r m =>
      rw [LinearMap.liftBaseChange_tmul, hev]
      change ev r • sN (ψ (η m)) = _
      rw [hsN]
      simp [contract]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  refine ⟨localizationMap_injective hfree, hinj', hpres, ?_, act, contract P,
    Function.LeftInverse.injective hπj, fun y => ⟨?_, fun h => ⟨π y, by rw [hjπ, h]⟩⟩, hact, hone,
    fun x => ⟨(1 : OneParameterRing) ⊗ₜ[ℂ[T;T⁻¹]] x, by simp [contract]⟩,
    fun x => ⟨fun hx => ?_, ?_⟩, fun x => by simp [contract], fun v => ?_⟩
  · have := projective_symmetricPart hη hfree
    exact flat_compHom (M := OneParameterRing ⊗[ℂ[T;T⁻¹]] P) _ (free_oneParameterRing t ht)
  · rintro ⟨x, rfl⟩
    rw [← hjπ, hπj]
  · have key : ∀ z, ∃ y, z - (1 : OneParameterRing) ⊗ₜ[ℂ[T;T⁻¹]] contract P z =
        ((t : OneParameterRing) - 1) • y := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul r m =>
        obtain ⟨g, hg⟩ := sub_C_eval_one_dvd r
        refine ⟨g ⊗ₜ[ℂ[T;T⁻¹]] m, ?_⟩
        rw [TensorProduct.smul_tmul', smul_eq_mul, ht, ← hg, TensorProduct.sub_tmul]
        congr 1
        show (1 : OneParameterRing) ⊗ₜ[ℂ[T;T⁻¹]] (ev r • m) = _
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        rfl
      | add z w hz hw =>
        obtain ⟨a, ha⟩ := hz
        obtain ⟨b, hb⟩ := hw
        exact ⟨a + b, by rw [map_add, TensorProduct.tmul_add, smul_add, ← ha, ← hb]; abel⟩
    obtain ⟨y, hy⟩ := key x
    refine ⟨y, ?_⟩
    rw [← hy, hx, TensorProduct.tmul_zero]
    exact (sub_zero x).symm
  · rintro ⟨y, rfl⟩
    rw [hcontract, map_sub, map_one, hevt, sub_self, zero_smul]
  · have hv : deformedThreaded q t 1 v ∈ sphericalAlgebra q t 1 := by
      have hX : ∀ n : ℤ, toDifferenceAlgebra q (evalX q (T n)) ∈ deformedAlgebra q t 1 := fun n
          => by
        induction n using Int.induction_on with
        | zero => simp
        | succ i hi =>
          rw [T_add, map_mul, map_mul, evalX_T_one]
          exact mul_mem hi (Algebra.subset_adjoin (by simp))
        | pred i hi =>
          rw [sub_eq_add_neg, T_add, map_mul, map_mul, evalX_T_neg_one]
          exact mul_mem hi (Algebra.subset_adjoin (by simp))
      have hY : ((deformedY q t 1 : (DifferenceAlgebra OneParameterRing q)ˣ) :
          DifferenceAlgebra OneParameterRing q) ∈ deformedAlgebra q t 1 :=
        mul_mem (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (.inr (.inr (.inr rfl))))
      have hYi : (↑(deformedY q t 1)⁻¹ : DifferenceAlgebra OneParameterRing q) ∈
          deformedAlgebra q t 1 :=
        mul_mem (sub_mem (Algebra.subset_adjoin (.inr (.inr (.inr rfl))))
          (Subalgebra.algebraMap_mem _ _)) (Algebra.subset_adjoin (by simp))
      have hYn : ∀ n : ℤ, ((deformedY q t 1 ^ n : (DifferenceAlgebra OneParameterRing q)ˣ) :
          DifferenceAlgebra OneParameterRing q) ∈ deformedAlgebra q t 1 := fun n => by
        induction n using Int.induction_on with
        | zero => simp
        | succ i hi => rw [zpow_add_one, Units.val_mul]; exact mul_mem hi hY
        | pred i hi => rw [zpow_sub_one, Units.val_mul]; exact mul_mem hi hYi
      exact ⟨_, Subalgebra.smul_mem _
        (add_mem (mul_mem (hX _) (hYn _)) (mul_mem (hX _) (hYn _))) _, rfl⟩
    have hmono : ∀ x, contract P (act ⟨_, hv⟩ x) =
        ρ (QuantumTorus.threaded A detForm v) (contract P x) := fun x => hη.1 (by
      obtain ⟨y, hy, hy'⟩ := exists_specialisation_smul hψ hsN hev hq hevt hdiv' v (j x)
      have hjy : j (act ⟨_, hv⟩ x) = y := hinj' ((hact ⟨_, hv⟩ x).trans hy)
      rw [← hsNj, hjy, hy', hsNj, hη.2.2, mul_smul, mul_smul,
        (hη.2.1 _).1 ⟨_, rfl⟩, ← hη.2.2, (hη.2.1 _).1 ⟨_, rfl⟩])
    exact ⟨hv, hmono⟩

end Main

end DAHA.RankOne

end
