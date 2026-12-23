import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Kernels of quotients supported on a divisor in one variable

Let `A` be an algebra over `R`, let `x : A` be flat (`R[X] → A` is flat) and let `Q` be an
`A`-module killed by `f`, where every element of `A` is congruent modulo `f` to a polynomial in
`x`.  Then `0 → A ⊗[R] Q → A ⊗[R] Q → Q → 0` is exact, the first map being
`x ⊗ 1 - 1 ⊗ x`.  Hence, if `Q` is projective over `R`, the kernel of every surjection onto `Q`
from a projective `A`-module is projective: lattices below a fixed lattice correspond to
quotients that are projective over the base.
-/

noncomputable section

namespace BeilinsonDrinfeldGrassmannian

open Polynomial
open scoped TensorProduct

variable {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A]
variable {Q : Type*} [AddCommGroup Q] [Module R Q]

/-- The operator `x ⊗ 1 - 1 ⊗ g` on `A ⊗[R] Q`. -/
def shiftSub (x : A) (g : Q →ₗ[R] Q) : A ⊗[R] Q →ₗ[A] A ⊗[R] Q :=
  x • LinearMap.id - g.baseChange A

theorem shiftSub_tmul (x : A) (g : Q →ₗ[R] Q) (a : A) (q : Q) :
    shiftSub x g (a ⊗ₜ q) = (x * a) ⊗ₜ q - a ⊗ₜ g q := by
  simp [shiftSub, TensorProduct.smul_tmul']

/-- `X ⊗ 1 - 1 ⊗ g` is injective on `R[X] ⊗[R] Q`, as it raises the degree by one. -/
theorem shiftSub_X_injective (g : Q →ₗ[R] Q) : Function.Injective (shiftSub (X : R[X]) g) := by
  classical
  let e : R[X] ⊗[R] Q ≃ₗ[R] ℕ →₀ Q :=
    TensorProduct.congr (Polynomial.basisMonomials R).repr (LinearEquiv.refl R Q) ≪≫ₗ
      TensorProduct.finsuppScalarLeft R Q ℕ
  have he : ∀ (p : R[X]) (q : Q) (i : ℕ), e (p ⊗ₜ q) i = p.coeff i • q := by
    intro p q i
    simp [e, Polynomial.basisMonomials]
    rfl
  have hstep : ∀ (z : R[X] ⊗[R] Q) (i : ℕ),
      e (shiftSub X g z) (i + 1) = e z i - g (e z (i + 1)) := by
    intro z i
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [shiftSub_tmul, map_sub, he, Polynomial.coeff_X_mul]
    | add a b ha hb =>
      simp only [map_add, Finsupp.add_apply, ha, hb]
      abel
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hrec : ∀ i, e z i = g (e z (i + 1)) := fun i => by
    have := hstep z i
    rw [hz, map_zero, Finsupp.zero_apply] at this
    exact sub_eq_zero.1 this.symm
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, N ≤ i → e z i = 0 := by
    refine ⟨(e z).support.sup id + 1, fun i hi => ?_⟩
    by_contra h
    have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
    simp at this
    omega
  have hall : ∀ d i, N ≤ i + d → e z i = 0 := by
    intro d
    induction d with
    | zero => exact fun i hi => hN i hi
    | succ d ih => exact fun i hi => by rw [hrec, ih (i + 1) (by omega), map_zero]
  apply e.injective
  ext i
  simp [hall N i (by omega)]

/-- Along a flat `R[X] → A`, `x ⊗ 1 - 1 ⊗ g` stays injective. -/
theorem shiftSub_injective (x : A)
    (hflat : (Polynomial.aeval x : R[X] →ₐ[R] A).toRingHom.Flat) (g : Q →ₗ[R] Q) :
    Function.Injective (shiftSub x g) := by
  let : Algebra R[X] A := (Polynomial.aeval x : R[X] →ₐ[R] A).toRingHom.toAlgebra
  have : IsScalarTower R R[X] A :=
    IsScalarTower.of_algebraMap_eq fun r => ((Polynomial.aeval x).commutes r).symm
  have : Module.Flat R[X] A := hflat
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange R R[X] A A Q
  have hcomm : shiftSub x g ∘ₗ e.toLinearMap =
      e.toLinearMap ∘ₗ TensorProduct.AlgebraTensorModule.lTensor A A (shiftSub (X : R[X]) g) := by
    refine TensorProduct.AlgebraTensorModule.ext fun a z => ?_
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [e, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, shiftSub_tmul,
        TensorProduct.AlgebraTensorModule.lTensor_tmul, TensorProduct.tmul_sub, map_sub]
      congr 2
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      change x * _ = (Polynomial.aeval x) X * _ * a
      rw [Polynomial.aeval_X]
      ring
    | add b c hb hc =>
      simp only [TensorProduct.tmul_add, map_add] at *
      rw [hb, hc]
  have hinj : Function.Injective ((shiftSub (X : R[X]) g).lTensor A) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (shiftSub_X_injective g)
  intro a b hab
  obtain ⟨a', rfl⟩ := e.surjective a
  obtain ⟨b', rfl⟩ := e.surjective b
  have := congrArg (fun h : _ →ₗ[A] _ => h a') hcomm
  have h2 := congrArg (fun h : _ →ₗ[A] _ => h b') hcomm
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at this h2
  rw [this, h2] at hab
  exact congrArg e (hinj (e.injective hab))

variable [Module A Q] [IsScalarTower R A Q]

/-- If every element of `A` is a polynomial in `x` modulo `f` and `f` kills `Q`, the kernel of
`A ⊗[R] Q → Q` is the image of `x ⊗ 1 - 1 ⊗ x`. -/
theorem range_shiftSub (x f : A) (hsurj : ∀ a : A, ∃ (p : R[X]) (b : A), a = aeval x p + f * b)
    (p₀ : R[X]) (hp₀ : aeval x p₀ = f) (hf : ∀ q : Q, f • q = 0) :
    LinearMap.range (shiftSub x (DistribSMul.toLinearMap R Q x)) =
      LinearMap.ker (LinearMap.liftBaseChange A (LinearMap.id : Q →ₗ[R] Q)) := by
  set φ := shiftSub x (DistribSMul.toLinearMap R Q x) with hφ
  apply le_antisymm
  · rw [LinearMap.range_le_ker_iff]
    ext q
    simp [hφ, shiftSub_tmul]
  · intro z hz
    have key : ∀ (p : R[X]) (a : A) (q : Q),
        (aeval x p * a) ⊗ₜ[R] q - a ⊗ₜ[R] (aeval x p • q) ∈ LinearMap.range φ := by
      intro p
      induction p using Polynomial.induction_on with
      | C r =>
        intro a q
        rw [aeval_C, algebraMap_smul, ← Algebra.smul_def, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', sub_self]
        exact zero_mem _
      | add p p' h h' =>
        intro a q
        have := add_mem (h a q) (h' a q)
        rwa [sub_add_sub_comm, ← TensorProduct.add_tmul, ← TensorProduct.tmul_add, ← add_mul,
          ← add_smul, ← map_add] at this
      | monomial n r h =>
        intro a q
        have hx : x * (aeval x (C r * X ^ n) * a) = aeval x (C r * X ^ (n + 1)) * a := by
          simp [pow_succ]; ring
        have h2 : φ ((aeval x (C r * X ^ n) * a) ⊗ₜ[R] q) =
            (aeval x (C r * X ^ (n + 1)) * a) ⊗ₜ[R] q -
              (aeval x (C r * X ^ n) * a) ⊗ₜ[R] (x • q) := by
          rw [hφ, shiftSub_tmul, hx]; rfl
        have h1 := h a (x • q)
        have hxq : aeval x (C r * X ^ n) • x • q = aeval x (C r * X ^ (n + 1)) • q := by
          rw [← mul_smul]; congr 1; simp [pow_succ]; ring
        rw [hxq] at h1
        have := add_mem h1 (LinearMap.mem_range_self φ ((aeval x (C r * X ^ n) * a) ⊗ₜ[R] q))
        rw [h2] at this
        convert this using 1
        abel
    have hgen : ∀ (a : A) (q : Q), a ⊗ₜ[R] q - 1 ⊗ₜ[R] (a • q) ∈ LinearMap.range φ := by
      intro a q
      obtain ⟨p, b, rfl⟩ := hsurj a
      have h1 := key p 1 q
      have h2 := key p₀ b q
      rw [hp₀, hf q, TensorProduct.tmul_zero, sub_zero] at h2
      have := add_mem h1 h2
      rw [mul_one] at this
      convert this using 1
      rw [TensorProduct.add_tmul, add_smul, mul_comm f b, mul_smul, hf q, smul_zero, add_zero,
        mul_comm b f]
      abel
    have hz' : z - 1 ⊗ₜ[R] (LinearMap.liftBaseChange A (LinearMap.id : Q →ₗ[R] Q) z) ∈
        LinearMap.range φ := by
      clear hz
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a q => simpa using hgen a q
      | add a b ha hb =>
        have := add_mem ha hb
        rwa [sub_add_sub_comm, ← TensorProduct.tmul_add, ← map_add] at this
    rwa [LinearMap.mem_ker.1 hz, TensorProduct.tmul_zero, sub_zero] at hz'

variable {P : Type*} [AddCommGroup P] [Module A P]

/-- A form of Schanuel's lemma: if `μ : F → Q` is surjective with projective `F` and projective
kernel, then every surjection onto `Q` from a projective module has projective kernel, finite
if `F`, the source and the kernel of `μ` are finite. -/
theorem schanuel_ker {F : Type*} [AddCommGroup F] [Module A F] [Module.Projective A F]
    (μ : F →ₗ[A] Q) (hμ : Function.Surjective μ) [Module.Projective A P] (π : P →ₗ[A] Q)
    (hπ : Function.Surjective π) :
    ∃ (i : LinearMap.ker π →ₗ[A] LinearMap.ker μ × P) (r : LinearMap.ker μ × P →ₗ[A] LinearMap.ker π),
      r.comp i = LinearMap.id := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π μ hπ
  obtain ⟨h, hh⟩ := Module.projective_lifting_property μ π hμ
  have hs' : ∀ v, π (s v) = μ v := fun v => LinearMap.congr_fun hs v
  have hh' : ∀ v, μ (h v) = π v := fun v => LinearMap.congr_fun hh v
  let i : LinearMap.ker π →ₗ[A] LinearMap.ker μ × P :=
    LinearMap.prod ((h ∘ₗ (LinearMap.ker π).subtype).codRestrict _ fun v => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, hh']; exact v.2)
      (LinearMap.ker π).subtype
  let r : LinearMap.ker μ × P →ₗ[A] LinearMap.ker π :=
    (LinearMap.snd A _ P - s ∘ₗ (h ∘ₗ LinearMap.snd A _ P -
      (LinearMap.ker μ).subtype ∘ₗ LinearMap.fst A _ P)).codRestrict _ fun v => by
        simp [hs', hh']
  refine ⟨i, r, ?_⟩
  ext v
  simp [i, r]

/-- **Kernels of quotients supported on `f = 0` are projective.**  Let `R[X] → A` be flat, let
every element of `A` be a polynomial in `x` modulo `f`, and let `f` itself be such a polynomial.
If `Q` is killed by `f` and projective over `R`, then the kernel of every surjection to `Q` from
a projective `A`-module is projective. -/
theorem projective_ker (x f : A) (hflat : (Polynomial.aeval x : R[X] →ₐ[R] A).toRingHom.Flat)
    (hsurj : ∀ a : A, ∃ (p : R[X]) (b : A), a = aeval x p + f * b)
    (p₀ : R[X]) (hp₀ : aeval x p₀ = f) (hf : ∀ q : Q, f • q = 0) [Module.Projective R Q]
    [Module.Projective A P] (π : P →ₗ[A] Q) (hπ : Function.Surjective π) :
    Module.Projective A (LinearMap.ker π) := by
  set μ := LinearMap.liftBaseChange A (LinearMap.id : Q →ₗ[R] Q)
  have hμ : Function.Surjective μ := fun q => ⟨1 ⊗ₜ q, by simp [μ]⟩
  let e : A ⊗[R] Q ≃ₗ[A] LinearMap.ker μ :=
    LinearEquiv.ofInjective _ (shiftSub_injective x hflat _) ≪≫ₗ
      LinearEquiv.ofEq _ _ (range_shiftSub x f hsurj p₀ hp₀ hf)
  have : Module.Projective A (LinearMap.ker μ) := Module.Projective.of_equiv e
  obtain ⟨i, r, hir⟩ := schanuel_ker μ hμ π hπ
  exact Module.Projective.of_split i r hir

/-- The kernels of `projective_ker` are finite when `Q` is finite over `R` and the projective
module is finite. -/
theorem finite_ker (x f : A) (hflat : (Polynomial.aeval x : R[X] →ₐ[R] A).toRingHom.Flat)
    (hsurj : ∀ a : A, ∃ (p : R[X]) (b : A), a = aeval x p + f * b)
    (p₀ : R[X]) (hp₀ : aeval x p₀ = f) (hf : ∀ q : Q, f • q = 0) [Module.Projective R Q]
    [Module.Finite R Q] [Module.Finite A P]
    [Module.Projective A P] (π : P →ₗ[A] Q) (hπ : Function.Surjective π) :
    Module.Finite A (LinearMap.ker π) := by
  set μ := LinearMap.liftBaseChange A (LinearMap.id : Q →ₗ[R] Q)
  have hμ : Function.Surjective μ := fun q => ⟨1 ⊗ₜ q, by simp [μ]⟩
  let e : A ⊗[R] Q ≃ₗ[A] LinearMap.ker μ :=
    LinearEquiv.ofInjective _ (shiftSub_injective x hflat _) ≪≫ₗ
      LinearEquiv.ofEq _ _ (range_shiftSub x f hsurj p₀ hp₀ hf)
  have : Module.Finite A (LinearMap.ker μ) := Module.Finite.equiv e
  obtain ⟨i, r, hir⟩ := schanuel_ker μ hμ π hπ
  exact Module.Finite.of_surjective r fun v => ⟨i v, LinearMap.congr_fun hir v⟩

end BeilinsonDrinfeldGrassmannian
