/-
The exponential of a tangent vector at the unit of an affine group, with a nilpotent parameter.
-/
import Canon.Lemmas.RingTheory.Nilpotent.Log
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# Formal one-parameter subgroups

For an affine monoid scheme `Spec H` over `k`, a tangent vector `D` at the unit with values in a
`ℚ`-algebra `A` and a nilpotent `e : A`, the convolution exponential of `e • D` is an `A`-point
`exp (e D)`. It is additive in `e`, natural in `A` and in the monoid, and is carried by conjugation
to the exponential of the conjugate vector. These are the transition functions of the crystal on
the multiplicative group of the connection `d + ξ dt/t`.

## Main definitions

* `Bialgebra.formalExp`: the point `exp (e D)`.

## Main results

* `Bialgebra.formalExp_add`, `Bialgebra.comp_formalExp`, `Bialgebra.formalExp_comp`,
  `Bialgebra.conj_formalExp`, `Bialgebra.formalExp_of_sq_eq_zero`.
-/

noncomputable section

open Coalgebra TensorProduct WithConv IsNilpotent

namespace Bialgebra

variable {k H A : Type*} [CommRing k] [CommRing H] [Bialgebra k H] [CommRing A] [Algebra k A]

/-- Evaluation at one is a ring map on linear forms with the convolution product. -/
def evalOne : WithConv (H →ₗ[k] A) →+* A where
  toFun F := F.ofConv 1
  map_one' := by simp
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' F G := by simp [LinearMap.convMul_apply, Algebra.TensorProduct.one_def]

/-- The product of two linear forms as a form on the tensor square. -/
def tensorForm (F G : WithConv (H →ₗ[k] A)) : WithConv (H ⊗[k] H →ₗ[k] A) :=
  toConv (LinearMap.mul' k A ∘ₗ _root_.TensorProduct.map F.ofConv G.ofConv)

/-- The value of the product of two linear forms. -/
theorem tensorForm_tmul (F G : WithConv (H →ₗ[k] A)) (a b : H) :
    (tensorForm F G).ofConv (a ⊗ₜ[k] b) = F.ofConv a * G.ofConv b := by
  simp [tensorForm]

/-- The product of forms respects convolution. -/
theorem tensorForm_mul (F G F' G' : WithConv (H →ₗ[k] A)) :
    tensorForm F G * tensorForm F' G' = tensorForm (F * F') (G * G') := by
  refine WithConv.ofConv_injective ?_
  rw [tensorForm, tensorForm, tensorForm, ← Algebra.TensorProduct.lmul'_toLinearMap]
  have h := LinearMap.algHom_comp_convMul_distrib (Algebra.TensorProduct.lmul' k (S := A))
    (toConv (_root_.TensorProduct.map F.ofConv G.ofConv)) (toConv (_root_.TensorProduct.map F'.ofConv G'.ofConv))
  rw [_root_.TensorProduct.map_convMul_map] at h
  exact h.symm

/-- The product of two units is the unit. -/
theorem tensorForm_one_one : tensorForm (1 : WithConv (H →ₗ[k] A)) 1 = 1 := by
  refine WithConv.ofConv_injective (TensorProduct.ext' fun a b => ?_)
  rw [tensorForm_tmul]
  simp [mul_comm]

/-- A form, as a form in the first variable. -/
def formLeft : WithConv (H →ₗ[k] A) →+* WithConv (H ⊗[k] H →ₗ[k] A) where
  toFun F := tensorForm F 1
  map_one' := tensorForm_one_one
  map_zero' := WithConv.ofConv_injective (TensorProduct.ext' fun a b => by simp [tensorForm_tmul])
  map_add' F G := WithConv.ofConv_injective
    (TensorProduct.ext' fun a b => by simp [tensorForm_tmul, add_mul])
  map_mul' F G := by rw [tensorForm_mul, one_mul]

/-- A form, as a form in the second variable. -/
def formRight : WithConv (H →ₗ[k] A) →+* WithConv (H ⊗[k] H →ₗ[k] A) where
  toFun F := tensorForm 1 F
  map_one' := tensorForm_one_one
  map_zero' := WithConv.ofConv_injective (TensorProduct.ext' fun a b => by simp [tensorForm_tmul])
  map_add' F G := WithConv.ofConv_injective
    (TensorProduct.ext' fun a b => by simp [tensorForm_tmul, mul_add])
  map_mul' F G := by rw [tensorForm_mul, one_mul]

variable (k H) in
/-- The multiplication of a bialgebra as a map of coalgebras. -/
def mulComap : H ⊗[k] H →ₗc[k] H :=
  (BialgHom.ofAlgHom (Algebra.TensorProduct.lmul' k (S := H))
    (Algebra.TensorProduct.ext' fun a b => by simp [mul_comm])
    (Algebra.TensorProduct.ext' fun a b => by
      obtain ⟨ra, rb⟩ := (ℛ k a, ℛ k b)
      simp [← ra.eq, ← rb.eq, Finset.sum_mul_sum, TensorProduct.tmul_sum, TensorProduct.sum_tmul,
        Finset.sum_comm (s := rb.index)])).toCoalgHom

/-- Restriction of forms along multiplication. -/
def formComapMul : WithConv (H →ₗ[k] A) →+* WithConv (H ⊗[k] H →ₗ[k] A) where
  toFun F := toConv (F.ofConv ∘ₗ (mulComap k H).toLinearMap)
  map_one' := WithConv.ofConv_injective (TensorProduct.ext' fun a b => by simp [mulComap, mul_comm])
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' F G := WithConv.ofConv_injective (LinearMap.convMul_comp_coalgHom_distrib F G _)

/-- The value of a form restricted along multiplication. -/
theorem formComapMul_tmul (F : WithConv (H →ₗ[k] A)) (a b : H) :
    (formComapMul F).ofConv (a ⊗ₜ[k] b) = F.ofConv (a * b) := by
  show F.ofConv (Algebra.TensorProduct.lmul' k (S := H) (a ⊗ₜ[k] b)) = _
  simp

/-- A tangent vector at the unit kills one. -/
theorem tangent_apply_one {D : WithConv (H →ₗ[k] A)}
    (hD : ∀ a b : H, D.ofConv (a * b) = algebraMap k A (counit a) * D.ofConv b +
      D.ofConv a * algebraMap k A (counit b)) : D.ofConv 1 = 0 := by
  simpa using hD 1 1

/-- A multiple of a tangent vector by a nilpotent scalar is nilpotent for convolution. -/
theorem isNilpotent_smul_form (D : WithConv (H →ₗ[k] A)) {e : A} (he : IsNilpotent e) :
    IsNilpotent (e • D) := by
  obtain ⟨n, hn⟩ := he
  exact ⟨n, by rw [smul_pow, hn, zero_smul]⟩

variable [Algebra ℚ A]

/-- The exponential of a multiple of a tangent vector by a nilpotent scalar is multiplicative. -/
theorem exp_smul_tangent_mul {D : WithConv (H →ₗ[k] A)}
    (hD : ∀ a b : H, D.ofConv (a * b) = algebraMap k A (counit a) * D.ofConv b +
      D.ofConv a * algebraMap k A (counit b)) {e : A} (he : IsNilpotent e) (a b : H) :
    (exp (e • D)).ofConv (a * b) = (exp (e • D)).ofConv a * (exp (e • D)).ofConv b := by
  have hn := isNilpotent_smul_form D he
  have hsum : formComapMul (e • D) = formLeft (e • D) + formRight (e • D) :=
    WithConv.ofConv_injective (TensorProduct.ext' fun a b => by
      simp only [formComapMul_tmul, WithConv.ofConv_add, LinearMap.add_apply]
      simp only [formLeft, formRight, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        tensorForm_tmul, LinearMap.convOne_apply, WithConv.ofConv_smul, LinearMap.smul_apply, hD,
        smul_eq_mul]
      ring)
  have hc : Commute (formLeft (e • D)) (formRight (e • D)) := by
    simp [formLeft, formRight, Commute, SemiconjBy, tensorForm_mul]
  have h : formComapMul (exp (e • D)) = tensorForm (exp (e • D)) (exp (e • D)) := by
    rw [map_exp hn formComapMul, hsum, exp_add_of_commute hc (hn.map formLeft) (hn.map formRight),
      ← map_exp hn formLeft, ← map_exp hn formRight]
    simp [formLeft, formRight, tensorForm_mul]
  simpa [formComapMul_tmul, tensorForm_tmul] using
    congrArg (fun F : WithConv (H ⊗[k] H →ₗ[k] A) => F.ofConv (a ⊗ₜ[k] b)) h

/-- The point `exp (e D)` for a tangent vector `D` at the unit and a nilpotent `e`. -/
def formalExp (D : WithConv (H →ₗ[k] A))
    (hD : ∀ a b : H, D.ofConv (a * b) = algebraMap k A (counit a) * D.ofConv b +
      D.ofConv a * algebraMap k A (counit b)) (e : A) (he : IsNilpotent e) :
    WithConv (H →ₐ[k] A) :=
  toConv (AlgHom.ofLinearMap (exp (e • D)).ofConv
    (by
      show evalOne (exp (e • D)) = 1
      rw [map_exp (isNilpotent_smul_form D he) evalOne,
        show evalOne (e • D) = 0 from show e • D.ofConv 1 = 0 by simp [tangent_apply_one hD], exp_zero])
    (exp_smul_tangent_mul hD he))

variable {D : WithConv (H →ₗ[k] A)}
  (hD : ∀ a b : H, D.ofConv (a * b) = algebraMap k A (counit a) * D.ofConv b +
    D.ofConv a * algebraMap k A (counit b))

/-- The linear form of the exponential. -/
theorem toLinearMap_formalExp {e : A} (he : IsNilpotent e) :
    toConv (formalExp D hD e he).ofConv.toLinearMap = exp (e • D) := rfl

/-- The exponential at zero is the unit. -/
theorem formalExp_zero (h : IsNilpotent (0 : A)) : formalExp D hD 0 h = 1 := by
  refine WithConv.ofConv_injective (AlgHom.toLinearMap_injective (toConv_injective ?_))
  rw [toLinearMap_formalExp, zero_smul, exp_zero, AlgHom.toLinearMap_convOne]

/-- The exponential turns sums of parameters into products of points. -/
theorem formalExp_add {e e' : A} (he : IsNilpotent e) (he' : IsNilpotent e')
    (hs : IsNilpotent (e + e')) :
    formalExp D hD (e + e') hs = formalExp D hD e he * formalExp D hD e' he' := by
  refine WithConv.ofConv_injective (AlgHom.toLinearMap_injective (toConv_injective ?_))
  rw [AlgHom.toLinearMap_convMul, toLinearMap_formalExp, toLinearMap_formalExp,
    toLinearMap_formalExp, add_smul, exp_add_of_commute
      ((Commute.refl D).smul_left e |>.smul_right e') (isNilpotent_smul_form D he)
      (isNilpotent_smul_form D he')]

/-- To first order the exponential is the counit plus the vector. -/
theorem formalExp_of_sq_eq_zero {e : A} (he : e ^ 2 = 0) (a : H) :
    (formalExp D hD e ⟨2, he⟩).ofConv a = algebraMap k A (counit a) + e * D.ofConv a := by
  have h2 : (e • D) ^ 2 = 0 := by rw [smul_pow, he, zero_smul]
  show (exp (e • D)).ofConv a = _
  simp [exp_eq_sum h2, Finset.sum_range_succ]

/-- The exponential is natural in the algebra. -/
theorem comp_formalExp {B : Type*} [CommRing B] [Algebra k B] [Algebra ℚ B] (f : A →ₐ[k] B)
    {e : A} (he : IsNilpotent e)
    {D' : WithConv (H →ₗ[k] B)} (h : ∀ a : H, D'.ofConv a = f (D.ofConv a))
    (hD' : ∀ a b : H, D'.ofConv (a * b) = algebraMap k B (counit a) * D'.ofConv b +
      D'.ofConv a * algebraMap k B (counit b)) :
    f.comp (formalExp D hD e he).ofConv =
      (formalExp D' hD' (f e) (he.map f)).ofConv := by
  let F : WithConv (H →ₗ[k] A) →+* WithConv (H →ₗ[k] B) :=
    { toFun := fun G => toConv (f.toLinearMap ∘ₗ G.ofConv)
      map_one' := WithConv.ofConv_injective (LinearMap.ext fun a => by simp)
      map_zero' := WithConv.ofConv_injective (LinearMap.ext fun a => by simp)
      map_add' := fun G G' => WithConv.ofConv_injective (LinearMap.ext fun a => by simp)
      map_mul' := fun G G' =>
        WithConv.ofConv_injective (LinearMap.algHom_comp_convMul_distrib f G G') }
  refine AlgHom.toLinearMap_injective (toConv_injective ?_)
  rw [toLinearMap_formalExp]
  show F (exp (e • D)) = _
  rw [map_exp (isNilpotent_smul_form D he) F]
  congr 1
  exact WithConv.ofConv_injective (LinearMap.ext fun a => by simp [F, h])

/-- The exponential is natural in the monoid. -/
theorem formalExp_comp {H' : Type*} [CommRing H'] [Bialgebra k H'] (φ : H' →ₐc[k] H)
    {e : A} (he : IsNilpotent e)
    {D' : WithConv (H' →ₗ[k] A)} (h : ∀ a : H', D'.ofConv a = D.ofConv (φ a))
    (hD' : ∀ a b : H', D'.ofConv (a * b) = algebraMap k A (counit a) * D'.ofConv b +
      D'.ofConv a * algebraMap k A (counit b)) :
    (formalExp D hD e he).ofConv.comp (φ : H' →ₐ[k] H) =
      (formalExp D' hD' e he).ofConv := by
  let F : WithConv (H →ₗ[k] A) →+* WithConv (H' →ₗ[k] A) :=
    { toFun := fun G => toConv (G.ofConv ∘ₗ φ.toCoalgHom.toLinearMap)
      map_one' := WithConv.ofConv_injective (LinearMap.ext fun a => by simp)
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun G G' =>
        WithConv.ofConv_injective (LinearMap.convMul_comp_coalgHom_distrib G G' _) }
  refine AlgHom.toLinearMap_injective (toConv_injective ?_)
  rw [toLinearMap_formalExp]
  show F (exp (e • D)) = _
  rw [map_exp (isNilpotent_smul_form D he) F]
  congr 1
  exact WithConv.ofConv_injective (LinearMap.ext fun a => (congrArg (e * ·) (h a)).symm)

/-- Conjugation by an invertible point carries exponentials to exponentials. -/
theorem conj_formalExp {g g' : WithConv (H →ₐ[k] A)} (hg : g * g' = 1) (hg' : g' * g = 1)
    {e : A} (he : IsNilpotent e) {D' : WithConv (H →ₗ[k] A)}
    (hD' : ∀ a b : H, D'.ofConv (a * b) = algebraMap k A (counit a) * D'.ofConv b +
      D'.ofConv a * algebraMap k A (counit b))
    (h : D' = toConv g.ofConv.toLinearMap * D * toConv g'.ofConv.toLinearMap) :
    g * formalExp D hD e he * g' = formalExp D' hD' e he := by
  let u : (WithConv (H →ₗ[k] A))ˣ :=
    ⟨toConv g.ofConv.toLinearMap, toConv g'.ofConv.toLinearMap,
      by rw [← AlgHom.toLinearMap_convMul, hg, AlgHom.toLinearMap_convOne],
      by rw [← AlgHom.toLinearMap_convMul, hg', AlgHom.toLinearMap_convOne]⟩
  refine WithConv.ofConv_injective (AlgHom.toLinearMap_injective (toConv_injective ?_))
  rw [AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convMul, toLinearMap_formalExp,
    toLinearMap_formalExp]
  let C : WithConv (H →ₗ[k] A) →+* WithConv (H →ₗ[k] A) :=
    { toFun := fun X => u.val * X * u.inv
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun X Y => by simp [mul_add, add_mul]
      map_mul' := fun X Y => by simp [mul_assoc] }
  show C (exp (e • D)) = _
  rw [map_exp (isNilpotent_smul_form D he) C, h]
  simp [C, u]

/-- The cocycle rule of the crystal of `d + D dt/t` on the multiplicative group: the exponentials
at the logarithms of the ratios of nearby points multiply. -/
theorem formalExp_logUnipotent_mul {u v : A} (hu : IsNilpotent (u - 1))
    (hv : IsNilpotent (v - 1)) :
    formalExp D hD (logUnipotent (u * v)) (isNilpotent_logUnipotent _) =
      formalExp D hD (logUnipotent u) (isNilpotent_logUnipotent _) *
        formalExp D hD (logUnipotent v) (isNilpotent_logUnipotent _) := by
  rw [← formalExp_add hD (isNilpotent_logUnipotent u) (isNilpotent_logUnipotent v)
    (logUnipotent_mul hu hv ▸ isNilpotent_logUnipotent _)]
  congr 1
  exact logUnipotent_mul hu hv

end Bialgebra
