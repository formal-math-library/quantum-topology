import Canon.ClassicalLanglands.LieRinehartDeRham
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Leibniz rule of the de Rham differential

For a module with a flat connection over a Lie–Rinehart ring, `d(da ∧ θ) = -da ∧ dθ`. So the
differential sends `da₁ ∧ … ∧ daⱼ ⊗ m` to `∑ᵢ dyᵢ ∧ da₁ ∧ … ∧ daⱼ ⊗ mᵢ`, where `∇m = ∑ᵢ dyᵢ ⊗ mᵢ`.

## Main results

* `ClassicalLanglands.DeRhamForm.diff_wedgeD`: the Leibniz rule.
* `ClassicalLanglands.DeRhamForm.diff_wedgeProd`: the differential of a product.
-/

universe u v w

open AlternatingMap

namespace ClassicalLanglands.DeRhamForm

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {N : Type w} [AddCommGroup N] [Module A N]

/-- The value of `da ∧ θ`. -/
theorem wedgeD_apply (a : A) : ∀ (p : ℕ) (θ : L [⋀^Fin p]→ₗ[A] N) (v : Fin (p + 1) → L),
    wedgeD a p θ v = ∑ b : Fin (p + 1), (-1 : ℤ) ^ (b : ℕ) • ⁅v b, a⁆ • θ (v ∘ b.succAbove)
  | 0, θ, v => by
    have h := DFunLike.congr_fun (curryLeft_wedgeD_zero a (v 0) θ) (Fin.tail v)
    have hv : Matrix.vecCons (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
    rw [AlternatingMap.curryLeft_apply_apply, hv] at h
    rw [h, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, AlternatingMap.smul_apply,
      Subsingleton.elim (v ∘ Fin.succAbove (0 : Fin 1)) (Fin.tail v)]
  | p + 1, θ, v => by
    have h := DFunLike.congr_fun (curryLeft_wedgeD a p (v 0) θ) (Fin.tail v)
    have hv : Matrix.vecCons (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
    rw [AlternatingMap.curryLeft_apply_apply, hv, AlternatingMap.sub_apply,
      wedgeD_apply a p] at h
    conv_rhs => rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]
    rw [h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ _ (by rw [AlternatingMap.smul_apply, Fin.succAbove_zero]; rfl)
      (Finset.sum_congr rfl fun b _ => ?_)
    have hb : (Matrix.vecCons (v 0) (Fin.tail v ∘ b.succAbove) : Fin (p + 1) → L) =
        v ∘ b.succ.succAbove := by
      funext l
      refine Fin.cases ?_ (fun l => ?_) l <;> simp [Fin.tail, Matrix.vecCons]
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, AlternatingMap.curryLeft_apply_apply, hb]
    rfl

/-- The forms `da` and `db` anticommute. -/
theorem wedgeD_wedgeD (a b : A) : ∀ (p : ℕ) (θ : L [⋀^Fin p]→ₗ[A] N),
    wedgeD a (p + 1) (wedgeD b p θ) = -wedgeD b (p + 1) (wedgeD a p θ)
  | 0, θ => ext_curryLeft fun x => by
    simp only [curryLeft_wedgeD, curryLeft_wedgeD_zero, curryLeft_neg, LinearMap.neg_apply,
      map_smul]
    abel
  | p + 1, θ => ext_curryLeft fun x => by
    simp only [curryLeft_wedgeD, curryLeft_neg, LinearMap.neg_apply, map_smul, map_sub,
      wedgeD_wedgeD a b p]
    abel

/-- The form `da₁ ∧ … ∧ daⱼ ⊗ m`. -/
noncomputable def wedgeProd : ∀ {j : ℕ} (_ : Fin j → A) (_ : N), L [⋀^Fin j]→ₗ[A] N
  | 0, _, m => ofElem m
  | j + 1, a, m => wedgeD (a 0) j (wedgeProd (Fin.tail a) m)

/-- The form `da₁ ∧ … ∧ daⱼ ⊗ m` has the value `det (v_b a_l) m` on `(v₁, …, vⱼ)`. -/
theorem wedgeProd_apply : ∀ {j : ℕ} (a : Fin j → A) (m : N) (v : Fin j → L),
    wedgeProd a m v = (Matrix.of fun b l => ⁅v b, a l⁆).det • m
  | 0, a, m, v => by
    rw [Matrix.det_fin_zero, one_smul]
    rfl
  | j + 1, a, m, v => by
    rw [Matrix.det_succ_column_zero, Finset.sum_smul]
    refine (wedgeD_apply (a 0) j _ v).trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [wedgeProd_apply (Fin.tail a) m, mul_assoc, mul_smul, mul_smul, ← Int.cast_smul_eq_zsmul A]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
    rfl

variable [LieRingModule L N] [IsFlatConnection A L N]

/-- The differential of a multiple of a form. -/
theorem diff_smul (p : ℕ) (a : A) (θ : L [⋀^Fin p]→ₗ[A] N) :
    diff p (a • θ) = wedgeD a p θ + a • diff p θ :=
  (diffData p).2.1 a θ

/-- The Lie derivative of `da ∧ θ`. -/
theorem lieDeriv_wedgeD (a : A) (x : L) : ∀ (p : ℕ) (θ : L [⋀^Fin p]→ₗ[A] N),
    lieDeriv (p + 1) x (wedgeD a p θ) = wedgeD ⁅x, a⁆ p θ + wedgeD a p (lieDeriv p x θ)
  | 0, θ => ext_curryLeft fun y => by
    simp only [curryLeft_lieDeriv, curryLeft_wedgeD_zero, curryLeft_add, LinearMap.add_apply,
      lieDeriv_smul, lie_lie, sub_smul]
    abel
  | p + 1, θ => ext_curryLeft fun y => by
    simp only [curryLeft_lieDeriv, curryLeft_wedgeD, curryLeft_add, LinearMap.add_apply,
      lieDeriv_smul, lie_lie, sub_smul, map_sub, lieDeriv_wedgeD a x p]
    abel

/-- **The Leibniz rule** `d(da ∧ θ) = -da ∧ dθ`. -/
theorem diff_wedgeD (a : A) : ∀ (p : ℕ) (θ : L [⋀^Fin p]→ₗ[A] N),
    diff (p + 1) (wedgeD a p θ) = -wedgeD a (p + 1) (diff p θ)
  | 0, θ => ext_curryLeft fun x => by
    simp only [curryLeft_diff, lieDeriv_wedgeD, curryLeft_wedgeD_zero, diff_smul, curryLeft_neg,
      curryLeft_wedgeD, curryLeft_diff_zero, LinearMap.neg_apply]
    abel
  | p + 1, θ => ext_curryLeft fun x => by
    simp only [curryLeft_diff, lieDeriv_wedgeD, curryLeft_wedgeD, diff_smul, curryLeft_neg,
      LinearMap.neg_apply, map_sub, diff_wedgeD a p]
    abel

/-- **The differential of `da₁ ∧ … ∧ daⱼ ⊗ m`** is `∑ᵢ dyᵢ ∧ da₁ ∧ … ∧ daⱼ ⊗ mᵢ`, where
`∇m = ∑ᵢ dyᵢ ⊗ mᵢ`. -/
theorem diff_wedgeProd {ι : Type*} [Fintype ι] {m : N} {y : ι → A} {n : ι → N}
    (h : ∀ x : L, ⁅x, m⁆ = ∑ i, ⁅x, y i⁆ • n i) : ∀ {j : ℕ} (a : Fin j → A),
    diff j (wedgeProd (L := L) a m) =
      ∑ i, wedgeProd (Fin.cons (y i) a : Fin (j + 1) → A) (n i)
  | 0, a => ext_curryLeft fun x => ext_zero <| by
    let ev : (L [⋀^Fin 1]→ₗ[A] N) →+ N := AddMonoidHom.mk' (fun θ => θ ![x]) fun _ _ => rfl
    rw [curryLeft_diff_zero, lieDeriv_zero_apply]
    refine (h x).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (map_sum ev _ _).symm)
    exact (DFunLike.congr_fun (curryLeft_wedgeD_zero (y i) x (ofElem (n i))) ![]).symm
  | j + 1, a => by
    have e := diff_wedgeProd h (Fin.tail a)
    rw [wedgeProd, diff_wedgeD, e, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wedgeProd, Fin.cons_zero, Fin.tail_cons]
    exact (wedgeD_wedgeD _ _ _ _).symm

end ClassicalLanglands.DeRhamForm
