/-
Formal coordinate systems on the affine line.
-/
import Canon.Lemmas.ComplementaryLemmas.FormalCoordinate.Ring
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Formal coordinate systems on the affine line

A formal coordinate system of the line at the point `b` is a series `x(t) = b + a₀ t + a₁ t² + ⋯`
with `a₀` a unit.  These series are the points of `Spec k[b, a₀^{±1}, a₁, …]`, the space of formal
coordinate systems.  Over any commutative ring `k`:

* a vector field on this space is the same as a series `f` with coefficients in its functions:
  it moves `x(t)` by `f(t) x'(t)` (`vectorField`);
* so the Lie algebra of derivations of `k⟦t⟧` acts on the space (`lineAction`), and its action
  trivialises the tangent bundle: the derivations, with functions as coefficients (and infinite
  sums), are all the vector fields.
-/

noncomputable section

universe u

open PowerSeries TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

namespace ComplementaryLemmas.FormalCoordinate

variable (k : Type u) [CommRing k]

/-- The functions on the formal coordinate systems `x(t) = b + a₀ t + a₁ t² + ⋯`, `a₀` a unit, of
the affine line. -/
abbrev LineRing : Type u :=
  Polynomial k ⊗[k] ChangeRing k

/-- The universal formal coordinate system `b + a₀ t + a₁ t² + ⋯`. -/
def frame : PowerSeries (LineRing k) :=
  C (Polynomial.X ⊗ₜ 1) + (series k).map (includeRight : _ →ₐ[k] LineRing k).toRingHom

/-- The constant coefficient of the universal coordinate system is the coordinate of the line. -/
theorem coeff_zero_frame : coeff 0 (frame k) = Polynomial.X ⊗ₜ 1 := by
  simp [frame, series]

/-- The other coefficients of the universal coordinate system. -/
theorem coeff_succ_frame (n : ℕ) : coeff (n + 1) (frame k) = 1 ⊗ₜ coordinate k n := by
  rw [frame, map_add, coeff_map, series, coeff_succ_X_mul, coeff_mk, coeff_C, if_neg n.succ_ne_zero,
    zero_add]
  rfl

/-- The derivative of the universal coordinate system is a unit. -/
theorem isUnit_derivative_frame : IsUnit (d⁄dX (LineRing k) (frame k)) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_derivative,
    coeff_succ_frame]
  simpa using (isUnit_coordinate_zero k).map (includeRight : ChangeRing k →ₐ[k] LineRing k)

variable {k} {R : Type u} [CommRing R] [Algebra k R]

/-- Two maps out of the functions that agree at the universal coordinate system are equal. -/
theorem lineHom_ext {f g : LineRing k →ₐ[k] R}
    (h : ∀ n, f (coeff n (frame k)) = g (coeff n (frame k))) : f = g := by
  refine Algebra.TensorProduct.ext (Polynomial.algHom_ext ?_) (algHom_ext fun n ↦ ?_)
  · have h0 := h 0
    rwa [coeff_zero_frame] at h0
  · have h1 := h (n + 1)
    rwa [coeff_succ_frame] at h1

/-- The map of a formal coordinate system over `R`. -/
def lineLift (x : PowerSeries R) (hx : IsUnit (coeff 1 x)) : LineRing k →ₐ[k] R :=
  Algebra.TensorProduct.lift (Polynomial.aeval (coeff 0 x)) (lift (fun n ↦ coeff (n + 1) x) hx)
    fun _ _ ↦ Commute.all _ _

/-- The map sends the universal coordinate system to the given one. -/
theorem lineLift_coeff_frame (x : PowerSeries R) (hx : IsUnit (coeff 1 x)) (n : ℕ) :
    lineLift (k := k) x hx (coeff n (frame k)) = coeff n x := by
  cases n with
  | zero => simp [lineLift, coeff_zero_frame]
  | succ n => simp [lineLift, coeff_succ_frame]

/-- The algebra map `a ↦ a + ε D a` of a derivation. -/
def dualHom {A : Type u} [CommRing A] [Algebra k A] (D : Derivation k A A) :
    A →ₐ[k] TrivSqZeroExt A A :=
  AlgHom.ofLinearMap
    { toFun a := TrivSqZeroExt.inl a + TrivSqZeroExt.inr (D a)
      map_add' a b := by ext <;> simp
      map_smul' c a := by ext <;> simp }
    (by ext <;> simp) (fun a b ↦ by ext <;> simp [mul_comm])

/-- Two derivations that agree at the universal coordinate system are equal. -/
theorem derivation_ext {D E : Derivation k (LineRing k) (LineRing k)}
    (h : ∀ n, D (coeff n (frame k)) = E (coeff n (frame k))) : D = E := by
  have key : dualHom D = dualHom E := by
    refine lineHom_ext (R := TrivSqZeroExt (LineRing k) (LineRing k)) fun n ↦ ?_
    ext <;> simp [dualHom, h]
  refine Derivation.ext fun a ↦ ?_
  simpa [dualHom] using congrArg (fun f ↦ (f a).snd) key

/-- A derivation may have any values at the universal coordinate system. -/
theorem exists_derivation (y : PowerSeries (LineRing k)) :
    ∃ D : Derivation k (LineRing k) (LineRing k), ∀ n, D (coeff n (frame k)) = coeff n y := by
  let x : PowerSeries (TrivSqZeroExt (LineRing k) (LineRing k)) :=
    mk fun n ↦ TrivSqZeroExt.inl (coeff n (frame k)) + TrivSqZeroExt.inr (coeff n y)
  have hx : IsUnit (coeff 1 x) := by
    rw [coeff_mk, TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simpa [coeff_succ_frame k 0] using
      (isUnit_coordinate_zero k).map (includeRight : ChangeRing k →ₐ[k] LineRing k)
  let φ : LineRing k →ₐ[k] TrivSqZeroExt (LineRing k) (LineRing k) := lineLift x hx
  have hφ : (TrivSqZeroExt.fstHom k (LineRing k) (LineRing k)).comp φ = AlgHom.id k _ :=
    lineHom_ext fun n ↦ by simp [φ, lineLift_coeff_frame, x]
  have hfst : ∀ a, (φ a).fst = a := fun a ↦ DFunLike.congr_fun hφ a
  refine ⟨Derivation.mk' ((TrivSqZeroExt.sndHom (LineRing k) (LineRing k)).restrictScalars k ∘ₗ
    φ.toLinearMap) fun a b ↦ ?_, fun n ↦ ?_⟩
  · simp [hfst, mul_comm]
  · simp [φ, lineLift_coeff_frame, x]

section Coefficients

variable {A : Type*} [CommRing A] [Algebra k A]

/-- A derivation applied to the coefficients of the power series. -/
def onCoefficients (D : Derivation k A A) : Derivation k A⟦X⟧ A⟦X⟧ :=
  Derivation.mk'
    { toFun f := mk fun n ↦ D (coeff n f)
      map_add' f g := by ext n; simp
      map_smul' c f := by ext n; simp }
    fun f g ↦ by
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, map_add, smul_eq_mul, coeff_mul,
        map_sum, Derivation.leibniz, Finset.sum_add_distrib]
      rw [← Finset.Nat.sum_antidiagonal_swap (f := fun i ↦ coeff i.2 g * D (coeff i.1 f))]
      rfl

/-- The coefficients of the derivative. -/
@[simp]
theorem coeff_onCoefficients (D : Derivation k A A) (f : A⟦X⟧) (n : ℕ) :
    coeff n (onCoefficients D f) = D (coeff n f) := by
  simp [onCoefficients]

/-- A derivation of the coefficients commutes with `d/dX`. -/
theorem onCoefficients_derivative (D : Derivation k A A) (f : A⟦X⟧) :
    onCoefficients D (d⁄dX A f) = d⁄dX A (onCoefficients D f) := by
  ext n
  simp [coeff_derivative, mul_comm]

/-- A derivation of the coefficients kills the series with constant coefficients. -/
theorem onCoefficients_map (D : Derivation k A A) (f : k⟦X⟧) :
    onCoefficients D (f.map (algebraMap k A)) = 0 := by
  ext n
  simp

/-- Multiplication by an invertible series. -/
def mulSeries (u : A⟦X⟧ˣ) : A⟦X⟧ ≃ₗ[A] A⟦X⟧ :=
  u.mulRightLinearEquiv A

/-- Every derivation of the power series is a multiple of `d/dX`. -/
theorem derivation_powerSeries_apply (D : Derivation A A⟦X⟧ A⟦X⟧) (f : A⟦X⟧) :
    D f = d⁄dX A f * D X := by
  have hp : ∀ p : Polynomial A, D p = d⁄dX A p * D X := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.coe_add, map_add, map_add, hp, hq, add_mul]
    | monomial n a =>
      have h : ((Polynomial.monomial n a : Polynomial A) : A⟦X⟧) = a • X ^ n := by
        rw [Polynomial.coe_monomial, monomial_eq_mk]
        ext m
        simp [coeff_X_pow]
      rw [h, D.map_smul, (d⁄dX A).map_smul, D.leibniz_pow, (d⁄dX A).leibniz_pow, derivative_X]
      simp [mul_assoc]
  ext n
  obtain ⟨g, hg⟩ : (X : A⟦X⟧) ^ (n + 2) ∣ f - trunc (n + 2) f := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, coeff_trunc, if_pos hm, sub_self]
  have hf : f = (trunc (n + 2) f : A⟦X⟧) + X ^ (n + 2) * g := by rw [← hg]; ring
  have hz : ∀ E : Derivation A A⟦X⟧ A⟦X⟧, ∃ h, E f = E (trunc (n + 2) f) + X ^ (n + 1) * h :=
    fun E ↦ ⟨X * E g + ((n + 2 : ℕ) : A⟦X⟧) * g * E X, by
      conv_lhs => rw [hf]
      rw [map_add, E.leibniz, E.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      rw [show n + 2 - 1 = n + 1 from rfl]
      ring⟩
  obtain ⟨h, hh⟩ := hz D
  obtain ⟨h', hh'⟩ := hz (d⁄dX A)
  rw [hh, hh', hp, add_mul, map_add, map_add, mul_assoc (X ^ (n + 1)),
    coeff_X_pow_mul', coeff_X_pow_mul', if_neg (by omega), if_neg (by omega)]

end Coefficients

variable (k) in
/-- The value of a derivation at the universal coordinate system. -/
def frameValue : Derivation k (LineRing k) (LineRing k) ≃ₗ[LineRing k] (LineRing k)⟦X⟧ :=
  LinearEquiv.ofBijective
    { toFun D := onCoefficients D (frame k)
      map_add' D E := by ext n; simp
      map_smul' c D := by ext n; simp }
    ⟨fun D E h ↦ derivation_ext fun n ↦ by simpa using congrArg (coeff n) h, fun y ↦
      (exists_derivation y).imp fun D hD ↦ by ext n; simpa using hD n⟩

/-- The value of a derivation at the universal coordinate system, coefficient by coefficient. -/
theorem frameValue_apply (D : Derivation k (LineRing k) (LineRing k)) :
    frameValue k D = onCoefficients D (frame k) :=
  rfl

variable (k) in
/-- **The vector fields on the space of formal coordinate systems are the series**: `f` gives the
vector field that moves `x(t)` by `f(t) x'(t)`. -/
def vectorField : (LineRing k)⟦X⟧ ≃ₗ[LineRing k] Derivation k (LineRing k) (LineRing k) :=
  (mulSeries (isUnit_derivative_frame k).unit).trans (frameValue k).symm

/-- The vector field of `f` moves `x(t)` by `f(t) x'(t)`. -/
theorem onCoefficients_vectorField_frame (f : (LineRing k)⟦X⟧) :
    onCoefficients (vectorField k f) (frame k) = f * d⁄dX (LineRing k) (frame k) :=
  (frameValue k).apply_symm_apply _

/-- The bracket of the vector fields of two series with constant coefficients. -/
theorem lie_vectorField_map (f g : k⟦X⟧) :
    ⁅vectorField k (f.map (algebraMap k _)), vectorField k (g.map (algebraMap k _))⁆ =
      vectorField k ((g * d⁄dX k f - f * d⁄dX k g).map (algebraMap k _)) := by
  have hd : ∀ h : k⟦X⟧, d⁄dX (LineRing k) (h.map (algebraMap k _)) =
      (d⁄dX k h).map (algebraMap k _) := fun h ↦ by
    ext n
    rw [coeff_derivative, coeff_map, coeff_map, coeff_derivative, map_mul, map_add, map_natCast,
      map_one]
  have key : ∀ f g : k⟦X⟧, onCoefficients (vectorField k (f.map (algebraMap k _)))
      (onCoefficients (vectorField k (g.map (algebraMap k _))) (frame k)) =
        g.map (algebraMap k _) * ((d⁄dX k f).map (algebraMap k _) * d⁄dX (LineRing k) (frame k) +
          f.map (algebraMap k _) * d⁄dX _ (d⁄dX (LineRing k) (frame k))) := fun f g ↦ by
    rw [onCoefficients_vectorField_frame, Derivation.leibniz, onCoefficients_map, smul_zero,
      add_zero, onCoefficients_derivative, onCoefficients_vectorField_frame, Derivation.leibniz, hd]
    simp only [smul_eq_mul]
    ring
  refine (frameValue k).injective (PowerSeries.ext fun n ↦ ?_)
  rw [frameValue_apply, frameValue_apply, coeff_onCoefficients, Derivation.commutator_apply,
    ← coeff_onCoefficients (vectorField k (g.map _)), ← coeff_onCoefficients,
    ← coeff_onCoefficients (vectorField k (f.map _)), ← coeff_onCoefficients, key, key, ← map_sub,
    onCoefficients_vectorField_frame]
  congr 1
  simp only [map_sub, map_mul]
  ring

variable (k) in
/-- **The Lie algebra of derivations of `k⟦t⟧` acts on the space of formal coordinate systems**: it
moves `x(t)` by `-v(x(t))`. -/
def lineAction : Derivation k k⟦X⟧ k⟦X⟧ →ₗ⁅k⁆ Derivation k (LineRing k) (LineRing k) where
  toFun v := vectorField k ((-(v X)).map (algebraMap k _))
  map_add' v w := by
    rw [Derivation.add_apply, neg_add, map_add, map_add]
  map_smul' c v := by
    have h : (-((c • v) X)).map (algebraMap k (LineRing k)) =
        algebraMap k (LineRing k) c • (-(v X)).map (algebraMap k (LineRing k)) := by
      ext n
      simp
    rw [h, map_smul, algebraMap_smul, RingHom.id_apply]
  map_lie' {v w} := by
    rw [lie_vectorField_map, Derivation.commutator_apply, derivation_powerSeries_apply v (w X),
      derivation_powerSeries_apply w (v X), map_neg (d⁄dX k), map_neg (d⁄dX k)]
    congr 2
    ring

/-- The derivation `v` moves `x(t)` by `-v(t) x'(t)`. -/
theorem onCoefficients_lineAction_frame (v : Derivation k k⟦X⟧ k⟦X⟧) :
    onCoefficients (lineAction k v) (frame k) =
      (-(v X)).map (algebraMap k _) * d⁄dX (LineRing k) (frame k) :=
  onCoefficients_vectorField_frame _

end ComplementaryLemmas.FormalCoordinate
