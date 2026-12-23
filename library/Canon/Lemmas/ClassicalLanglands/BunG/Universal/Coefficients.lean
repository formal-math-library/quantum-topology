/-
Functions with bounded poles on a two-chart curve over a ring of parameters.
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Lattice.Kernel
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Curve
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Basic

/-!
# Functions with bounded poles

For a two-chart curve `C` over `k` and an integer `m` the pairs of functions `x` on the first and
`y` on the second chart with `x = tᵐ y` on the overlap are the sections of a line bundle: they
form a finite-dimensional space, and over a ring `R` of parameters they are its tensor product
with `R`.

* `ClassicalLanglands.Picard.TwoChartCurve.finite_twistedPairs`: finite dimension.
* `ClassicalLanglands.Picard.TwoChartCurve.exists_twistCoefficients`: coordinates over every `R`.
-/

noncomputable section

open Polynomial
open scoped TensorProduct
open ClassicalLanglands.DetCohomology.Lattice (IsChart)

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] (C : TwoChartCurve k)

/-- The coordinate as a unit on the overlap. -/
def overlapUnit : C.Aˣ where
  val := C.i₀ C.t
  inv := C.i₁ C.s
  val_inv := C.mul_eq_one
  inv_val := by rw [mul_comm, C.mul_eq_one]

/-- The coordinate over `R` comes from the coordinate over `k`. -/
theorem coord_zpow (R : Type u) [CommRing R] [Algebra k R] (m : ℤ) :
    (↑(C.coord R ^ m) : R ⊗[k] C.A) = 1 ⊗ₜ ↑(C.overlapUnit ^ m) := by
  rw [show C.coord R = Units.map
    ((Algebra.TensorProduct.includeRight : C.A →ₐ[k] R ⊗[k] C.A) : C.A →* R ⊗[k] C.A)
      C.overlapUnit from Units.ext rfl, ← map_zpow]
  rfl

/-- Multiplication by the coordinate on the functions on the overlap. -/
def overlapShift : C.A ≃ₗ[k] C.A where
  toFun a := C.i₀ C.t * a
  invFun a := C.i₁ C.s * a
  map_add' := mul_add _
  map_smul' r a := mul_smul_comm r _ a
  left_inv a := by
    show C.i₁ C.s * (C.i₀ C.t * a) = a
    rw [← mul_assoc, mul_comm (C.i₁ C.s), C.mul_eq_one, one_mul]
  right_inv a := by
    show C.i₀ C.t * (C.i₁ C.s * a) = a
    rw [← mul_assoc, C.mul_eq_one, one_mul]

/-- The difference of a pair of functions after twisting. -/
def twistedDifference (m : ℤ) : C.A₀ × C.A₁ →ₗ[k] C.A :=
  C.i₀.toLinearMap ∘ₗ LinearMap.fst k C.A₀ C.A₁ -
    LinearMap.mulLeft k (↑(C.overlapUnit ^ m) : C.A) ∘ₗ C.i₁.toLinearMap ∘ₗ
      LinearMap.snd k C.A₀ C.A₁

@[simp]
theorem twistedDifference_apply (m : ℤ) (x : C.A₀) (y : C.A₁) :
    C.twistedDifference m (x, y) = C.i₀ x - ↑(C.overlapUnit ^ m) * C.i₁ y :=
  rfl

/-- A module finite over the polynomials in a transcendental element of a domain. -/
theorem exists_polynomialModule {B : Type u} [CommRing B] [IsDomain B] [Algebra k B] {x : B}
    (hfin : (aeval x : k[X] →ₐ[k] B).toRingHom.Finite) (hx : Transcendental k x) :
    ∃ (_ : Module k[X] B) (_ : IsScalarTower k k[X] B),
      Module.Finite k[X] B ∧ Module.Projective k[X] B ∧ ∀ b : B, (X : k[X]) • b = x * b := by
  let _ := (aeval (R := k) x).toRingHom.toAlgebra
  have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq fun r ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : Module.Finite k[X] B := hfin
  have : Module.IsTorsionFree k[X] B :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (transcendental_iff_injective.1 hx)
  exact ⟨_, ‹_›, ‹_›, inferInstance, fun b ↦ by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]⟩

/-- The pairs of functions that agree after twisting form a finite-dimensional space. -/
theorem finite_twistedPairs (m : ℤ) : Module.Finite k (LinearMap.ker (C.twistedDifference m)) := by
  obtain ⟨mod₀, tow₀, fin₀, proj₀, hX₀⟩ := exists_polynomialModule C.finite₀ C.transcendental₀
  obtain ⟨mod₁, tow₁, fin₁, -, hX₁⟩ := exists_polynomialModule C.finite₁ C.transcendental₁
  have h₀ : IsChart C.overlapShift C.i₀.toLinearMap := by
    refine ⟨fun b ↦ ?_, C.injective₀, fun a ↦ ?_⟩
    · rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hX₀, map_mul]
      rfl
    · obtain ⟨n, b, hb⟩ := C.exists_pow₀ a
      refine ⟨n, b, hb.trans ?_⟩
      clear hb b
      induction n generalizing a with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, zpow_add, zpow_one, LinearEquiv.mul_apply, ← ih, pow_succ, mul_assoc]
        rfl
  let ι₁ := LinearMap.mulLeft k (↑(C.overlapUnit ^ m) : C.A) ∘ₗ C.i₁.toLinearMap
  have hX : ∀ p, ι₁ ((X : k[X]) • p) = C.overlapShift.symm (ι₁ p) := fun p ↦ by
    simp only [ι₁, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply, hX₁,
      map_mul]
    exact mul_left_comm _ _ _
  obtain ⟨S, hS, hle⟩ := h₀.exists_fg_comap hX (U := ⊥) Submodule.fg_bot
  have : Module.Finite k S := Module.Finite.iff_fg.2 hS
  let e : LinearMap.ker (C.twistedDifference m) →ₗ[k] S :=
    (LinearMap.fst k C.A₀ C.A₁ ∘ₗ Submodule.subtype _).codRestrict S fun p ↦ hle <| by
      have hp : C.i₀ p.1.1 - ↑(C.overlapUnit ^ m) * C.i₁ p.1.2 = 0 := p.2
      exact Submodule.mem_sup_left ⟨p.1.2, (sub_eq_zero.1 hp).symm⟩
  refine Module.Finite.of_injective e fun p q hpq ↦ ?_
  have h1 : p.1.1 = q.1.1 := congrArg Subtype.val hpq
  have hp : C.i₀ p.1.1 - ↑(C.overlapUnit ^ m) * C.i₁ p.1.2 = 0 := p.2
  have hq : C.i₀ q.1.1 - ↑(C.overlapUnit ^ m) * C.i₁ q.1.2 = 0 := q.2
  refine Subtype.ext (Prod.ext h1 (C.injective₁ ((C.overlapUnit ^ m).isUnit.mul_right_injective ?_)))
  show ↑(C.overlapUnit ^ m) * C.i₁ p.1.2 = ↑(C.overlapUnit ^ m) * C.i₁ q.1.2
  rw [← sub_eq_zero.1 hp, ← sub_eq_zero.1 hq, h1]

/-- **Coordinates of twisted pairs.** Finitely many pairs of functions with `x = tᵐ y` give, over
every ring of parameters, unique coordinates to all such pairs. -/
theorem exists_twistCoefficients (m : ℤ) :
    ∃ (d : ℕ) (x : Fin d → C.A₀) (y : Fin d → C.A₁), ∀ (R : Type u) [CommRing R] [Algebra k R],
      (∀ l, C.res₀ R (1 ⊗ₜ x l) = ↑(C.coord R ^ m) * C.res₁ R (1 ⊗ₜ y l)) ∧
      ∀ X Y, C.res₀ R X = ↑(C.coord R ^ m) * C.res₁ R Y →
        ∃! r : Fin d → R, ∑ l, r l ⊗ₜ[k] x l = X ∧ ∑ l, r l ⊗ₜ[k] y l = Y := by
  have := C.finite_twistedPairs m
  let K := LinearMap.ker (C.twistedDifference m)
  let b := Module.finBasis k K
  refine ⟨_, fun l ↦ (b l).1.1, fun l ↦ (b l).1.2, fun R _ _ ↦ ⟨fun l ↦ ?_, fun X Y hXY ↦ ?_⟩⟩
  · have h : C.i₀ (b l).1.1 - ↑(C.overlapUnit ^ m) * C.i₁ (b l).1.2 = 0 := (b l).2
    simp [C.coord_zpow R m, sub_eq_zero.1 h]
  · let e := TensorProduct.prodRight k k R C.A₀ C.A₁
    have hd : ∀ z, (C.twistedDifference m).lTensor R z =
        C.res₀ R (e z).1 - ↑(C.coord R ^ m) * C.res₁ R (e z).2 := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul r p =>
        obtain ⟨x, y⟩ := p
        simp [e, C.coord_zpow R m, TensorProduct.tmul_sub]
      | add u v hu hv => simp only [map_add, Prod.fst_add, Prod.snd_add, hu, hv]; ring
    obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact R
      (LinearMap.exact_subtype_ker_map (C.twistedDifference m)) (e.symm (X, Y))).1 (by
        rw [hd, LinearEquiv.apply_symm_apply]; exact sub_eq_zero.2 hXY)
    let bR : Module.Basis (Fin _) R (R ⊗[k] K) := Algebra.TensorProduct.basis R b
    have hsum : ∀ r : Fin _ → R, e (K.subtype.lTensor R (∑ l, r l • bR l)) =
        (∑ l, r l ⊗ₜ[k] (b l).1.1, ∑ l, r l ⊗ₜ[k] (b l).1.2) := fun r ↦ by
      simp [e, bR, TensorProduct.smul_tmul', Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    have hinj : Function.Injective (K.subtype.lTensor R) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    refine ⟨bR.repr w, ?_, fun r hr ↦ ?_⟩
    · have h := hsum (bR.repr w)
      rw [bR.sum_repr, hw, LinearEquiv.apply_symm_apply] at h
      exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
    · have h := hsum r
      rw [hr.1, hr.2, ← e.apply_symm_apply (X, Y), ← hw] at h
      rw [← hinj (e.injective h)]
      exact funext fun l ↦ by simp [Finsupp.single_apply]

end ClassicalLanglands.Picard.TwoChartCurve
