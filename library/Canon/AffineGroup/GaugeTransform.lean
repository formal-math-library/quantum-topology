/-
Lie algebra valued functions on an affine group and their gauge transformations.
-/
import Canon.CharacterStack.Points
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Gauge transformations for an affine group

Let `G = Spec H` be an affine group scheme over a commutative ring `k` and `S` a commutative
`k`-algebra.  An element of the Lie algebra of `G` with coefficients in `S` is a linear map
`φ : H → S` with `φ (a * b) = ε a • φ b + φ a • ε b`.  Inside the algebra of linear maps
`H → S` under convolution, a point `g` of `G` with values in `S` acts by conjugation, and a
derivation `D` of `S` gives the element `(D g) g⁻¹`, the pullback along `g` of the right-invariant
Maurer–Cartan form evaluated at `D`.

## Main definitions

* `AffineGroup.lieForms k H S`: the Lie algebra of `Spec H` with coefficients in `S`.
* `AffineGroup.Points.toLinear g`: a point as an element of the convolution algebra.
* `AffineGroup.gauge D g φ`: the element `g φ g⁻¹ - (D g) g⁻¹`.
-/

open WithConv
open scoped TensorProduct

noncomputable section

namespace AffineGroup

universe u v w

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {S : Type w} [CommRing S] [Algebra k S]

variable (k H S) in
/-- The Lie algebra of `Spec H` with coefficients in `S`: the `k`-linear maps `φ : H → S` that
satisfy the Leibniz rule at the unit of the group. -/
def lieForms : Submodule S (H →ₗ[k] S) where
  carrier := {φ | ∀ a b, φ (a * b) = algebraMap k S (Coalgebra.counit a) * φ b +
    φ a * algebraMap k S (Coalgebra.counit b)}
  add_mem' := by
    intro φ ψ hφ hψ a b
    simp only [LinearMap.add_apply, hφ a b, hψ a b]
    ring
  zero_mem' := by intro a b; simp
  smul_mem' := by
    intro c φ hφ a b
    simp only [LinearMap.smul_apply, hφ a b, smul_eq_mul]
    ring

theorem lieForms_apply_smul (φ : lieForms k H S) (c : k) (x : H) :
    φ.1 (c • x) = algebraMap k S c * φ.1 x := by
  rw [map_smul, Algebra.smul_def]

/-- A point of the group as an element of the convolution algebra of linear maps. -/
def Points.toLinear : Points k H S →* WithConv (H →ₗ[k] S) where
  toFun g := toConv g.hom.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem Points.toLinear_apply (g : Points k H S) (x : H) : g.toLinear x = g.hom x :=
  rfl

/-- `A` obeys the Leibniz rule at the point `x`. -/
def IsLeibnizAt (x : Points k H S) (A : WithConv (H →ₗ[k] S)) : Prop :=
  ∀ a b, A (a * b) = x.hom a * A b + A a * x.hom b

theorem isLeibnizAt_one_iff {A : WithConv (H →ₗ[k] S)} :
    IsLeibnizAt 1 A ↔ A.ofConv ∈ lieForms k H S :=
  Iff.rfl

theorem IsLeibnizAt.sub {x : Points k H S} {A B : WithConv (H →ₗ[k] S)} (hA : IsLeibnizAt x A)
    (hB : IsLeibnizAt x B) : IsLeibnizAt x (A - B) := fun a b => by
  change A.ofConv (a * b) - B.ofConv (a * b) =
    x.hom a * (A.ofConv b - B.ofConv b) + (A.ofConv a - B.ofConv a) * x.hom b
  rw [hA a b, hB a b]
  ring

theorem isLeibnizAt_derivation (D : Derivation k S S) (g : Points k H S) :
    IsLeibnizAt g (toConv ((D : S →ₗ[k] S) ∘ₗ g.hom.toLinearMap)) := fun a b => by
  change D (g.hom (a * b)) = g.hom a * D (g.hom b) + D (g.hom a) * g.hom b
  rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem IsLeibnizAt.mul_point {x : Points k H S} {A : WithConv (H →ₗ[k] S)}
    (hA : IsLeibnizAt x A) (y : Points k H S) : IsLeibnizAt (x * y) (A * y.toLinear) := by
  have key : ∀ u v : H ⊗[k] H,
      LinearMap.mul' k S (TensorProduct.map A.ofConv y.toLinear.ofConv (u * v)) =
        LinearMap.mul' k S (TensorProduct.map x.toLinear.ofConv y.toLinear.ofConv u) *
            LinearMap.mul' k S (TensorProduct.map A.ofConv y.toLinear.ofConv v) +
          LinearMap.mul' k S (TensorProduct.map A.ofConv y.toLinear.ofConv u) *
            LinearMap.mul' k S (TensorProduct.map x.toLinear.ofConv y.toLinear.ofConv v) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; ring
    | tmul a a' =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; ring
      | tmul b b' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply]
        rw [hA a b]
        change (x.hom a * A b + A a * x.hom b) * y.hom (a' * b') =
          x.hom a * y.hom a' * (A b * y.hom b') + A a * y.hom a' * (x.hom b * y.hom b')
        rw [map_mul]
        ring
  intro a b
  rw [← Points.toLinear_apply (x * y) a, ← Points.toLinear_apply (x * y) b,
    map_mul Points.toLinear x y]
  simp only [LinearMap.convMul_apply, Bialgebra.comul_mul]
  exact key _ _

theorem IsLeibnizAt.point_mul {x : Points k H S} {A : WithConv (H →ₗ[k] S)}
    (hA : IsLeibnizAt x A) (y : Points k H S) : IsLeibnizAt (y * x) (y.toLinear * A) := by
  have key : ∀ u v : H ⊗[k] H,
      LinearMap.mul' k S (TensorProduct.map y.toLinear.ofConv A.ofConv (u * v)) =
        LinearMap.mul' k S (TensorProduct.map y.toLinear.ofConv x.toLinear.ofConv u) *
            LinearMap.mul' k S (TensorProduct.map y.toLinear.ofConv A.ofConv v) +
          LinearMap.mul' k S (TensorProduct.map y.toLinear.ofConv A.ofConv u) *
            LinearMap.mul' k S (TensorProduct.map y.toLinear.ofConv x.toLinear.ofConv v) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; ring
    | tmul a a' =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; ring
      | tmul b b' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply]
        rw [hA a' b']
        change y.hom (a * b) * (x.hom a' * A b' + A a' * x.hom b') =
          y.hom a * x.hom a' * (y.hom b * A b') + y.hom a * A a' * (y.hom b * x.hom b')
        rw [map_mul]
        ring
  intro a b
  rw [← Points.toLinear_apply (y * x) a, ← Points.toLinear_apply (y * x) b,
    map_mul Points.toLinear y x]
  simp only [LinearMap.convMul_apply, Bialgebra.comul_mul]
  exact key _ _

/-- The element `(D g) g⁻¹` of the convolution algebra: the pullback along `g` of the
right-invariant Maurer–Cartan form, evaluated at the derivation `D`. -/
def logDerivative (D : Derivation k S S) (g : Points k H S) : WithConv (H →ₗ[k] S) :=
  toConv ((D : S →ₗ[k] S) ∘ₗ g.hom.toLinearMap) * g⁻¹.toLinear

theorem gauge_mem (D : Derivation k S S) (g : Points k H S) (φ : lieForms k H S) :
    (g.toLinear * toConv φ.1 * g⁻¹.toLinear - logDerivative D g).ofConv ∈ lieForms k H S := by
  have hφ : IsLeibnizAt 1 (toConv φ.1 : WithConv (H →ₗ[k] S)) := φ.2
  have h₁ := (hφ.point_mul g).mul_point g⁻¹
  have h₂ := (isLeibnizAt_derivation D g).mul_point g⁻¹
  rw [mul_one, mul_inv_cancel] at h₁
  rw [mul_inv_cancel] at h₂
  exact isLeibnizAt_one_iff.1 (h₁.sub h₂)

/-- The gauge transform `g φ g⁻¹ - (D g) g⁻¹` of `φ` by `g`, for the derivation `D` of the
coefficients. -/
def gauge (D : Derivation k S S) (g : Points k H S) (φ : lieForms k H S) : lieForms k H S :=
  ⟨(g.toLinear * toConv φ.1 * g⁻¹.toLinear - logDerivative D g).ofConv, gauge_mem D g φ⟩

theorem toConv_gauge (D : Derivation k S S) (g : Points k H S) (φ : lieForms k H S) :
    toConv (gauge D g φ).1 = g.toLinear * toConv φ.1 * g⁻¹.toLinear - logDerivative D g :=
  rfl

theorem derivation_comp_mul (D : Derivation k S S) (A B : WithConv (H →ₗ[k] S)) :
    toConv ((D : S →ₗ[k] S) ∘ₗ (A * B).ofConv) =
      toConv ((D : S →ₗ[k] S) ∘ₗ A.ofConv) * B + A * toConv ((D : S →ₗ[k] S) ∘ₗ B.ofConv) := by
  ext x
  change D ((A * B) x) = ((toConv ((D : S →ₗ[k] S) ∘ₗ A.ofConv)) * B) x +
    (A * toConv ((D : S →ₗ[k] S) ∘ₗ B.ofConv)) x
  simp only [LinearMap.convMul_apply]
  generalize Coalgebra.comul (R := k) x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.coe_comp,
      Function.comp_apply, Derivation.coeFn_coe]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  | add u v hu hv =>
    simp only [map_add, hu, hv]
    abel

theorem logDerivative_mul (D : Derivation k S S) (g h : Points k H S) :
    logDerivative D (g * h) =
      logDerivative D g + g.toLinear * logDerivative D h * g⁻¹.toLinear := by
  have e : toConv ((D : S →ₗ[k] S) ∘ₗ (g * h).hom.toLinearMap) =
      toConv ((D : S →ₗ[k] S) ∘ₗ g.hom.toLinearMap) * h.toLinear +
        g.toLinear * toConv ((D : S →ₗ[k] S) ∘ₗ h.hom.toLinearMap) := by
    have e' := derivation_comp_mul D g.toLinear h.toLinear
    rw [← map_mul] at e'
    exact e'
  have c : h.toLinear * h⁻¹.toLinear = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [logDerivative, logDerivative, logDerivative, e, mul_inv_rev, map_mul, add_mul]
  simp only [mul_assoc]
  rw [← mul_assoc h.toLinear h⁻¹.toLinear, c, one_mul]

theorem gauge_mul (D : Derivation k S S) (g h : Points k H S) (φ : lieForms k H S) :
    gauge D (g * h) φ = gauge D g (gauge D h φ) := by
  apply Subtype.ext
  apply toConv_injective
  rw [toConv_gauge, toConv_gauge, toConv_gauge, mul_inv_rev, map_mul, map_mul, logDerivative_mul]
  noncomm_ring

theorem gauge_one (D : Derivation k S S) (φ : lieForms k H S) : gauge D 1 φ = φ := by
  have h : logDerivative D (1 : Points k H S) = 0 := by
    have := logDerivative_mul D (1 : Points k H S) 1
    simpa using this
  apply Subtype.ext
  apply toConv_injective
  rw [toConv_gauge, h]
  simp

end AffineGroup
