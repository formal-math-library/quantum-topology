import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Two affine charts of a curve

The algebra of a smooth projective curve cut by a finite map to the projective line: the
coordinate rings of the two preimages of the affine lines and of their intersection. Over every
algebra `R` the rings of the charts are finite free over the polynomials in the coordinate.
-/

open Polynomial
open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

/-- The coordinate rings of the two standard charts of a finite map from a curve to the
projective line, with the coordinates `t`, `s = t⁻¹` and the restrictions to the overlap. -/
structure TwoChartCurve (k : Type u) [Field k] where
  /-- The functions on the first chart. -/
  A₀ : Type u
  /-- The functions on the second chart. -/
  A₁ : Type u
  /-- The functions on the overlap. -/
  A : Type u
  [commRing₀ : CommRing A₀]
  [commRing₁ : CommRing A₁]
  [commRing : CommRing A]
  [algebra₀ : Algebra k A₀]
  [algebra₁ : Algebra k A₁]
  [algebra : Algebra k A]
  [isDedekind₀ : IsDedekindDomain A₀]
  [isDedekind₁ : IsDedekindDomain A₁]
  [isDedekind : IsDedekindDomain A]
  /-- The coordinate on the first chart. -/
  t : A₀
  /-- The coordinate on the second chart. -/
  s : A₁
  /-- Restriction from the first chart to the overlap. -/
  i₀ : A₀ →ₐ[k] A
  /-- Restriction from the second chart to the overlap. -/
  i₁ : A₁ →ₐ[k] A
  injective₀ : Function.Injective i₀
  injective₁ : Function.Injective i₁
  exists_pow₀ : ∀ a, ∃ n : ℕ, i₀ t ^ n * a ∈ i₀.range
  exists_pow₁ : ∀ a, ∃ n : ℕ, i₁ s ^ n * a ∈ i₁.range
  mul_eq_one : i₀ t * i₁ s = 1
  finite₀ : (aeval t : k[X] →ₐ[k] A₀).toRingHom.Finite
  finite₁ : (aeval s : k[X] →ₐ[k] A₁).toRingHom.Finite
  transcendental₀ : Transcendental k t
  transcendental₁ : Transcendental k s

instance {k : Type u} [Field k] (C : TwoChartCurve k) : CommRing C.A₀ := C.commRing₀

instance {k : Type u} [Field k] (C : TwoChartCurve k) : CommRing C.A₁ := C.commRing₁

instance {k : Type u} [Field k] (C : TwoChartCurve k) : CommRing C.A := C.commRing

instance {k : Type u} [Field k] (C : TwoChartCurve k) : Algebra k C.A₀ := C.algebra₀

instance {k : Type u} [Field k] (C : TwoChartCurve k) : Algebra k C.A₁ := C.algebra₁

instance {k : Type u} [Field k] (C : TwoChartCurve k) : Algebra k C.A := C.algebra

instance {k : Type u} [Field k] (C : TwoChartCurve k) : IsDedekindDomain C.A₀ := C.isDedekind₀

instance {k : Type u} [Field k] (C : TwoChartCurve k) : IsDedekindDomain C.A₁ := C.isDedekind₁

instance {k : Type u} [Field k] (C : TwoChartCurve k) : IsDedekindDomain C.A := C.isDedekind

variable {k : Type u} [Field k]

/-- A domain finite over the polynomials in a transcendental element `t` becomes, over every
algebra `R`, finite free over the polynomials over `R` in `1 ⊗ t`. -/
theorem exists_basis_aeval_tensor {A : Type u} [CommRing A] [IsDomain A] [Algebra k A] {t : A}
    (hfin : (aeval t : k[X] →ₐ[k] A).toRingHom.Finite) (ht : Transcendental k t)
    (R : Type u) [CommRing R] [Algebra k R] :
    let := (aeval (R := R) ((1 : R) ⊗ₜ[k] t)).toRingHom.toAlgebra
    ∃ n, Nonempty (Module.Basis (Fin n) R[X] (R ⊗[k] A)) := by
  intro alg
  let := (aeval (R := k) t).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : Module.Finite k[X] A := hfin
  have hinj : Function.Injective (algebraMap k[X] A) := transcendental_iff_injective.1 ht
  have : Module.IsTorsionFree k[X] A := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  obtain ⟨n, ⟨c⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) k[X] A) :=
    ⟨_, ⟨Module.finBasis k[X] A⟩⟩
  have hmap : ∀ f, algebraMap R[X] (R ⊗[k] A) f = aeval ((1 : R) ⊗ₜ[k] t) f := fun _ ↦ rfl
  have : IsScalarTower R R[X] (R ⊗[k] A) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    simp [hmap]
  let e : (Fin n → R[X]) →ₗ[R[X]] R ⊗[k] A :=
    Fintype.linearCombination R[X] fun i ↦ (1 : R) ⊗ₜ[k] c i
  let bk : Module.Basis (ℕ × Fin n) k A := (basisMonomials k).smulTower c
  let bR : Module.Basis (ℕ × Fin n) R (R ⊗[k] A) := Algebra.TensorProduct.basis R bk
  let bX : Module.Basis (ℕ × Fin n) R (Fin n → R[X]) :=
    (basisMonomials R).smulTower (Pi.basisFun R[X] (Fin n))
  have he : e.restrictScalars R = (bX.equiv bR (Equiv.refl _)).toLinearMap := by
    refine bX.ext fun p ↦ ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply,
      LinearMap.restrictScalars_apply]
    rw [show bX p = monomial p.1 (1 : R) • Pi.single p.2 1 by
        simp [bX, Module.Basis.smulTower_apply, coe_basisMonomials],
      show bR p = (1 : R) ⊗ₜ[k] bk p from Algebra.TensorProduct.basis_apply bk p,
      show bk p = monomial p.1 (1 : k) • c p.2 by
        simp [bk, Module.Basis.smulTower_apply, coe_basisMonomials],
      map_smul, Fintype.linearCombination_apply_single, one_smul, Algebra.smul_def, hmap,
      Algebra.smul_def, show algebraMap k[X] A (monomial p.1 1) = t ^ p.1 by
        simp [RingHom.algebraMap_toAlgebra],
      aeval_monomial, map_one, one_mul, Algebra.TensorProduct.tmul_pow, one_pow,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hbij : Function.Bijective e := by
    have h : ⇑e = ⇑(bX.equiv bR (Equiv.refl _)) :=
      funext fun v ↦ LinearMap.congr_fun he v
    rw [h]
    exact LinearEquiv.bijective _
  exact ⟨n, ⟨(Pi.basisFun R[X] (Fin n)).map (LinearEquiv.ofBijective e hbij)⟩⟩

namespace TwoChartCurve

variable (C : TwoChartCurve k) (R : Type u) [CommRing R] [Algebra k R]

/-- Restriction of functions from the first chart over `R` to the overlap. -/
noncomputable abbrev res₀ : R ⊗[k] C.A₀ →ₐ[R] R ⊗[k] C.A :=
  Algebra.TensorProduct.map (AlgHom.id R R) C.i₀

/-- Restriction of functions from the second chart over `R` to the overlap. -/
noncomputable abbrev res₁ : R ⊗[k] C.A₁ →ₐ[R] R ⊗[k] C.A :=
  Algebra.TensorProduct.map (AlgHom.id R R) C.i₁

theorem res₀_injective : Function.Injective (C.res₀ R) := by
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := R) C.i₀.toLinearMap
    C.injective₀
  have he : ∀ x, C.res₀ R x = C.i₀.toLinearMap.lTensor R x := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul r a => simp
  exact fun x y hxy ↦ h (by rw [← he, ← he, hxy])

theorem res₁_injective : Function.Injective (C.res₁ R) := by
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := R) C.i₁.toLinearMap
    C.injective₁
  have he : ∀ x, C.res₁ R x = C.i₁.toLinearMap.lTensor R x := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul r a => simp
  exact fun x y hxy ↦ h (by rw [← he, ← he, hxy])

/-- The coordinate on the overlap over `R`, a unit. -/
noncomputable def coord : (R ⊗[k] C.A)ˣ where
  val := 1 ⊗ₜ C.i₀ C.t
  inv := 1 ⊗ₜ C.i₁ C.s
  val_inv := by simp [C.mul_eq_one, Algebra.TensorProduct.one_def]
  inv_val := by simp [mul_comm, C.mul_eq_one, Algebra.TensorProduct.one_def]

theorem res₀_tmul_t : C.res₀ R (1 ⊗ₜ C.t) = C.coord R := by
  simp [coord]

theorem res₁_tmul_s : C.res₁ R (1 ⊗ₜ C.s) = ↑(C.coord R)⁻¹ := by
  simp [coord]

end TwoChartCurve

end ClassicalLanglands.Picard
