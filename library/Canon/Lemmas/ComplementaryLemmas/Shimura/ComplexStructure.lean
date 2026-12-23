import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Complex structures on vector spaces after extension of scalars

Let `T` be an algebra over a field `F` that contains `ℝ`. An endomorphism `J` of an `F`-vector
space `V` with `J² = -1` lets `ℂˣ` act on `T ⊗ V` by `z ↦ Re z + Im z J`. If `J` preserves a
bilinear form `ψ`, then `z` multiplies `ψ` by `|z|²`. An example is the multiplication by `k` on
the algebra `B = ℍ[ℚ,1,1]` of two by two matrices, with the form `Re (x̄ y)`; another one is the
multiplication by `(k, -k)` on `B²`, where the signs are mixed.
-/

noncomputable section

open TensorProduct Quaternion

namespace ComplementaryLemmas.ComplexStructure

variable {F T V : Type} [Field F] [CommRing T] [Algebra F T] [AddCommGroup V] [Module F V]
  (i : ℝ →+* T) (J : V →ₗ[F] V)

/-- The endomorphism `Re z + Im z J` of `T ⊗ V`. -/
def mulC (z : ℂ) : T ⊗[F] V →ₗ[T] T ⊗[F] V := i z.re • LinearMap.id + i z.im • J.baseChange T

theorem mulC_apply (z : ℂ) (x : T ⊗[F] V) :
    mulC i J z x = i z.re • x + i z.im • J.baseChange T x := rfl

theorem mulC_one (x : T ⊗[F] V) : mulC i J 1 x = x := by simp [mulC_apply]

theorem mulC_I (x : T ⊗[F] V) : mulC i J Complex.I x = J.baseChange T x := by simp [mulC_apply]

/-- `Re z + Im z J` commutes with the maps that commute with `J`. -/
theorem mulC_comm {f : V →ₗ[F] V} (hf : ∀ v, f (J v) = J (f v)) (z : ℂ) (x : T ⊗[F] V) :
    mulC i J z (f.baseChange T x) = f.baseChange T (mulC i J z x) := by
  have h : f.baseChange T (J.baseChange T x) = J.baseChange T (f.baseChange T x) := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp, show f ∘ₗ J = J ∘ₗ f from LinearMap.ext hf]
  rw [mulC_apply, mulC_apply, map_add, map_smul, map_smul, h]

/-- The coordinates of `(Re z + Im z J) x`. -/
theorem coord_mulC {p : T →+* ℝ} (hp : ∀ r, p (i r) = r) (φ : T ⊗[F] V →ₗ[T] T) (z : ℂ)
    (x : T ⊗[F] V) :
    p (φ (mulC i J z x)) = z.re * p (φ x) + z.im * p (φ (J.baseChange T x)) := by
  simp [mulC_apply, hp]

variable {J}

theorem baseChange_baseChange (hJ : ∀ v, J (J v) = -v) (x : T ⊗[F] V) :
    J.baseChange T (J.baseChange T x) = -x := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, show J ∘ₗ J = -LinearMap.id from
    LinearMap.ext hJ, LinearMap.baseChange_neg, LinearMap.baseChange_id]
  rfl

theorem mulC_mulC (hJ : ∀ v, J (J v) = -v) (z w : ℂ) (x : T ⊗[F] V) :
    mulC i J z (mulC i J w x) = mulC i J (z * w) x := by
  simp only [mulC_apply, map_add, map_smul, baseChange_baseChange hJ, Complex.mul_re,
    Complex.mul_im, map_sub, map_mul]
  module

/-- The action of `ℂˣ` on `T ⊗ V`, with the multiplier `|z|²`. -/
def hom (hJ : ∀ v, J (J v) = -v) : ℂˣ →* LinearMap.GeneralLinearGroup T (T ⊗[F] V) × Tˣ where
  toFun z := (⟨mulC i J z, mulC i J (z⁻¹ : ℂˣ), LinearMap.ext fun x => by
      rw [Module.End.mul_apply, mulC_mulC i hJ, Units.mul_inv, mulC_one, Module.End.one_apply],
    LinearMap.ext fun x => by
      rw [Module.End.mul_apply, mulC_mulC i hJ, Units.inv_mul, mulC_one, Module.End.one_apply]⟩,
    Units.map i.toMonoidHom (Units.mk0 (Complex.normSq z) (Complex.normSq_pos.2 z.ne_zero).ne'))
  map_one' := Prod.ext (Units.ext (LinearMap.ext fun x => mulC_one i J x)) (Units.ext (by simp))
  map_mul' z w := Prod.ext (Units.ext (LinearMap.ext fun x => (mulC_mulC i hJ z w x).symm))
    (Units.ext (by simp))

/-- If `J` preserves `ψ`, then `z` multiplies `ψ` by `|z|²`. -/
theorem baseChange_mulC (hJ : ∀ v, J (J v) = -v) {ψ : LinearMap.BilinForm F V}
    (hψ : ∀ v w, ψ (J v) (J w) = ψ v w) (z : ℂ) (x y : T ⊗[F] V) :
    ψ.baseChange T (mulC i J z x) (mulC i J z y) =
      i (Complex.normSq z) * ψ.baseChange T x y := by
  have h1 : ∀ x y : T ⊗[F] V, ψ.baseChange T (J.baseChange T x) (J.baseChange T y) =
      ψ.baseChange T x y := fun x y => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul t v =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, hy, hy']
      | tmul s w => simp only [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, hψ]
  have h2 : ψ.baseChange T x (J.baseChange T y) = -ψ.baseChange T (J.baseChange T x) y := by
    rw [← h1 x, baseChange_baseChange hJ, map_neg]
  simp only [mulC_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1, h2,
    smul_eq_mul, Complex.normSq_apply, map_mul]
  ring

/-- A form `ψ(x, c y)` with the orthonormal basis `e` is positive after extension of scalars. -/
theorem baseChange_pos {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι F V)
    {ψ : LinearMap.BilinForm F V} {c : V →ₗ[F] V}
    (he : ∀ j k, ψ (e j) (c (e k)) = if j = k then 1 else 0) (p : T →+* ℝ) {x : T ⊗[F] V}
    (hx : ∃ φ : T ⊗[F] V →ₗ[T] T, p (φ x) ≠ 0) :
    0 < p (ψ.baseChange T x (c.baseChange T x)) := by
  obtain ⟨φ, hφ⟩ := hx
  let b := Algebra.TensorProduct.basis T e
  have hsum : ψ.baseChange T x (c.baseChange T x) = ∑ j, b.repr x j * b.repr x j := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, b,
      Algebra.TensorProduct.basis_apply, LinearMap.baseChange_tmul,
      LinearMap.BilinForm.baseChange_tmul, he]
    simp
  rw [hsum, map_sum]
  simp only [map_mul]
  refine (Finset.sum_nonneg fun j _ => mul_self_nonneg _).lt_of_ne fun h0 => hφ ?_
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (p (b.repr x j))).1 h0.symm
  rw [← b.sum_repr x, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [map_smul, smul_eq_mul, map_mul, mul_self_eq_zero.1 (h j hj), zero_mul]

/-- The form `Re (x̄ y)` of the quaternion algebra `ℍ[ℚ,1,1]`. -/
def reForm : LinearMap.BilinForm ℚ ℍ[ℚ,1,1] :=
  LinearMap.mk₂ ℚ (fun x y => (star x * y).re) (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp)

theorem reForm_apply (x y : ℍ[ℚ,1,1]) : reForm x y = (star x * y).re := rfl

/-- The element `k` of `ℍ[ℚ,1,1]`. -/
def kk : ℍ[ℚ,1,1] := ⟨0, 0, 0, 1⟩

theorem mul_kk_mul_kk (x : ℍ[ℚ,1,1]) : x * kk * kk = -x := by
  rw [mul_assoc, show kk * kk = -1 by ext <;> simp [kk], mul_neg, mul_one]

theorem reForm_mul_kk (x y : ℍ[ℚ,1,1]) : reForm (x * kk) (y * kk) = reForm x y := by
  simp [reForm_apply, kk]
  ring

/-- `1, i, j, k` are orthonormal for the form `Re (x̄ k̄ y k)`. -/
theorem reForm_basis (j k : Fin 4) :
    reForm (QuaternionAlgebra.basisOneIJK (1 : ℚ) 0 1 j)
      (-kk * (QuaternionAlgebra.basisOneIJK (1 : ℚ) 0 1 k * kk)) = if j = k then 1 else 0 := by
  have h (x y : ℍ[ℚ,1,1]) : reForm x (-kk * (y * kk)) =
      ∑ l, (QuaternionAlgebra.basisOneIJK (1 : ℚ) 0 1).repr x l *
        (QuaternionAlgebra.basisOneIJK (1 : ℚ) 0 1).repr y l := by
    simp [QuaternionAlgebra.coe_basisOneIJK_repr, Fin.sum_univ_four, reForm_apply, kk]
  rw [h]
  simp [Finsupp.single_apply]

/-- The orthogonal sum of two copies of the form `Re (x̄ y)`. -/
def reForm₂ : LinearMap.BilinForm ℚ (ℍ[ℚ,1,1] × ℍ[ℚ,1,1]) :=
  reForm.compl₁₂ (LinearMap.fst ℚ _ _) (LinearMap.fst ℚ _ _) +
    reForm.compl₁₂ (LinearMap.snd ℚ _ _) (LinearMap.snd ℚ _ _)

theorem reForm₂_apply (x y : ℍ[ℚ,1,1] × ℍ[ℚ,1,1]) :
    reForm₂ x y = reForm x.1 y.1 + reForm x.2 y.2 := rfl

/-- The right multiplication by `(k, -k)`. -/
def mixed : ℍ[ℚ,1,1] × ℍ[ℚ,1,1] →ₗ[ℚ] ℍ[ℚ,1,1] × ℍ[ℚ,1,1] := LinearMap.mulRight ℚ (kk, -kk)

theorem mixed_apply (x : ℍ[ℚ,1,1] × ℍ[ℚ,1,1]) : mixed x = (x.1 * kk, -(x.2 * kk)) :=
  Prod.ext rfl (mul_neg _ _)

theorem mixed_mixed (x : ℍ[ℚ,1,1] × ℍ[ℚ,1,1]) : mixed (mixed x) = -x := by
  simp [mixed_apply, mul_kk_mul_kk, Prod.ext_iff]

theorem reForm₂_mixed (x y : ℍ[ℚ,1,1] × ℍ[ℚ,1,1]) :
    reForm₂ (mixed x) (mixed y) = reForm₂ x y := by
  simp [mixed_apply, reForm₂_apply, reForm_mul_kk]

end ComplementaryLemmas.ComplexStructure
