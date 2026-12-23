/-
The invariant form on the third exterior power and the form of the closed surface.
-/
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.Closed
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.TensorWedge
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-!
# The form of the closed surface on the third exterior power

The form `genusForm` on the triple tensors of the automorphisms is the pullback of the invariant
form on the third exterior power whose value on products of vectors is a determinant.  The tensors
are first replaced by their parts that survive on the closed surface.

## Main definitions

* `FurtherTheorems.CassonCore.primitive`: the surviving part of a triple tensor.
* `FurtherTheorems.CassonCore.detForm`: the form on the third exterior power.

## Main results

* `primitive_act`, `alternate_primitive_eq_zero`: the surviving part is equivariant, and nothing
  survives of the inner automorphisms.
* `detForm_map`: the invariance of the form.
* `detForm_primitive`: the pullback of the form.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace FurtherTheorems.CassonCore

open Surface.Johnson (wordStabilizer)
open FiniteTypeFoundations.MoritaCore
open FiniteTypeFoundations (toRationalExterior)

variable {g : ℕ}

/-- The part of a triple tensor that survives on the closed surface: `2 g - 2` times the tensor less
the product of its contraction with the dual of the form. -/
def primitive (T : Tens g) : Tens g :=
  (2 * (g : ℤ) - 2) • T - outer (contractFirst (alternate T))

/-- The product with the dual of the form is equivariant. -/
theorem act_outer (α : wordStabilizer g) (γ : Vec g) :
    act (classMatrix (α : Aut g)) (outer γ) = outer (classMatrix (α : Aut g) *ᵥ γ) := by
  have h : classMatrix (α : Aut g) * omegaMatrix g * (classMatrix (α : Aut g))ᵀ =
      omegaMatrix g := by
    rw [omegaMatrix, Matrix.mul_neg, Matrix.neg_mul,
      SymplecticGroup.mem_iff.1 (classMatrix_mem_symplecticGroup α)]
  funext r
  simp only [act, outer, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_smul, Matrix.smul_mul, h,
    smul_smul, ← Finset.sum_smul]
  rfl

/-- The surviving part is equivariant. -/
theorem primitive_act (α : wordStabilizer g) (T : Tens g) :
    primitive (act (classMatrix (α : Aut g)) T) = act (classMatrix (α : Aut g)) (primitive T) := by
  rw [primitive, primitive, alternate_act, contractFirst_act (omega_mulVec α), ← act_outer, map_sub,
    map_smul]

/-- The surviving part is additive. -/
theorem primitive_add (T T' : Tens g) : primitive (T + T') = primitive T + primitive T' := by
  have h : ∀ u v : Vec g, outer (u + v) = outer u + outer v := fun u v => by
    funext r; exact add_smul ..
  have h' : contractFirst (alternate T + alternate T') =
    contractFirst (alternate T) + contractFirst (alternate T') := map_add contraction _ _
  rw [primitive, primitive, primitive, map_add, h', h, smul_add]
  abel

/-- The cyclic sum of the surviving part. -/
theorem alternate_primitive (T : Tens g) : alternate (primitive T) =
    (2 * (g : ℤ) - 2) • alternate T - alternate (outer (contractFirst (alternate T))) := by
  rw [primitive, map_sub, map_smul]

/-- Nothing survives of the tensors of the inner automorphisms. -/
theorem alternate_primitive_eq_zero {T : Tens g} {γ : Vec g}
    (hT : alternate T = alternate (outer γ)) : alternate (primitive T) = 0 := by
  have h : outer ((2 * (g : ℤ) - 2) • γ) = (2 * (g : ℤ) - 2) • outer γ := by
    funext r p q
    exact mul_assoc ..
  rw [alternate_primitive, hT, contractFirst_alternate_outer, h, map_smul, sub_self]

/-- **The form `ω³` on the surviving parts is the form of the closed surface.** -/
theorem tripleForm_primitive (T T' : Tens g) :
    tripleForm (alternate (primitive T)) (alternate (primitive T')) =
      (2 * (g : ℤ) - 2) * genusForm T T' := by
  have h1 := tripleForm_alternate_outer (contractFirst (alternate T)) T'
  have h2 := tripleForm_alternate_outer (contractFirst (alternate T')) T
  have h3 := tripleForm_alternate_outer (contractFirst (alternate T))
    (outer (contractFirst (alternate T')))
  rw [contractFirst_alternate_outer, map_smul, smul_eq_mul] at h3
  rw [tripleForm_swap, omega_swap (contractFirst (alternate T))] at h2
  rw [alternate_primitive, alternate_primitive, genusForm_apply]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  linear_combination -(2 * (g : ℤ) - 2) * h1 + (2 * (g : ℤ) - 2) * h2 + h3

section DetForm

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The form on the third exterior power whose value on products of vectors is the determinant of
the values of `Q`. -/
def detForm (Q : LinearMap.BilinForm R V) : LinearMap.BilinForm R (⋀[R]^3 V) :=
  (exteriorPower.pairingDual R V 3).comp (exteriorPower.map 3 Q)

/-- The form on products of vectors. -/
theorem detForm_ιMulti (Q : LinearMap.BilinForm R V) (u v : Fin 3 → V) :
    detForm Q (exteriorPower.ιMulti R 3 u) (exteriorPower.ιMulti R 3 v) =
      (Matrix.of fun i j => Q (u j) (v i)).det := by
  rw [detForm, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.pairingDual_ιMulti_ιMulti]
  rfl

/-- Bilinear forms on the exterior power are equal when they agree on products of vectors. -/
theorem detForm_ext {M : Type*} [AddCommGroup M] [Module R M]
    {B B' : ⋀[R]^3 V →ₗ[R] ⋀[R]^3 V →ₗ[R] M}
    (h : ∀ u v : Fin 3 → V, B (exteriorPower.ιMulti R 3 u) (exteriorPower.ιMulti R 3 v) =
      B' (exteriorPower.ιMulti R 3 u) (exteriorPower.ιMulti R 3 v)) : B = B' :=
  exteriorPower.linearMap_ext (AlternatingMap.ext fun u =>
    exteriorPower.linearMap_ext (AlternatingMap.ext fun v => h u v))

/-- The form is invariant under the maps that preserve `Q`. -/
theorem detForm_map {Q : LinearMap.BilinForm R V} {f : V →ₗ[R] V}
    (hf : ∀ u v, Q (f u) (f v) = Q u v) (x y : ⋀[R]^3 V) :
    detForm Q (exteriorPower.map 3 f x) (exteriorPower.map 3 f y) = detForm Q x y := by
  suffices h : (detForm Q).compl₁₂ (exteriorPower.map 3 f) (exteriorPower.map 3 f) = detForm Q from
    LinearMap.congr_fun₂ h x y
  refine detForm_ext fun u v => ?_
  rw [LinearMap.compl₁₂_apply, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
    detForm_ιMulti, detForm_ιMulti]
  simp [hf]

end DetForm

variable {A : Type*} [AddCommGroup A] [Module ℤ A]

/-- The form over the rational numbers extends the integral one. -/
theorem detForm_toRationalExterior (Q : LinearMap.BilinForm ℤ A) (x y : ⋀[ℤ]^3 A) :
    detForm (Q.baseChange ℚ) (toRationalExterior 3 A x) (toRationalExterior 3 A y) =
      (detForm Q x y : ℚ) := by
  suffices h : ((detForm (Q.baseChange ℚ)).restrictScalars₁₂ ℤ ℤ).compl₁₂ (toRationalExterior 3 A)
      (toRationalExterior 3 A) = (detForm Q).compr₂ (Int.castAddHom ℚ).toIntLinearMap from
    LinearMap.congr_fun₂ h x y
  refine detForm_ext fun u v => ?_
  change detForm (Q.baseChange ℚ) (toRationalExterior 3 A (exteriorPower.ιMulti ℤ 3 u))
      (toRationalExterior 3 A (exteriorPower.ιMulti ℤ 3 v)) =
    ((detForm Q (exteriorPower.ιMulti ℤ 3 u) (exteriorPower.ιMulti ℤ 3 v) : ℤ) : ℚ)
  rw [toRationalExterior_ιMulti, toRationalExterior_ιMulti, detForm_ιMulti, detForm_ιMulti,
    Int.cast_det]
  congr 1
  ext i j
  simp

/-- The cyclic sum has three times the product. -/
theorem tensorWedge_alternate (b : Fin g ⊕ Fin g → A) (T : Tens g) :
    tensorWedge b (alternate T) = (3 : ℤ) • tensorWedge b T := by
  have hcyc : ∀ x y z : A,
      exteriorPower.ιMulti ℤ 3 ![x, y, z] = exteriorPower.ιMulti ℤ 3 ![y, z, x] := fun x y z => by
    have h := (exteriorPower.ιMulti ℤ 3 (M := A)).map_perm ![x, y, z] (finRotate 3)
    rw [sign_finRotate] at h
    refine Eq.trans ?_ (h.symm.trans (congrArg _ (funext fun i => by fin_cases i <;> rfl)))
    simp
  have h1 : tensorWedge b (fun r p q => T p q r) = tensorWedge b T := by
    simp only [tensorWedge]
    rw [← Finset.sum_comm_cycle]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => by rw [hcyc]
  have h2 : tensorWedge b (fun r p q => T q r p) = tensorWedge b T := by
    simp only [tensorWedge]
    rw [Finset.sum_comm_cycle]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => by rw [← hcyc]
  have h : alternate T = T + (show Tens g from fun r p q => T p q r) +
    (show Tens g from fun r p q => T q r p) := rfl
  rw [h, tensorWedge_add, tensorWedge_add, h1, h2]
  module

/-- The form on the products of two tensors. -/
theorem detForm_tensorWedge (b : Fin g ⊕ Fin g → A) {Q : LinearMap.BilinForm ℤ A} {c : ℤ}
    (hQ : ∀ r s, Q (b r) (b s) = c * omegaMatrix g r s) (T : Tens g) {T' : Tens g}
    (hT' : ∀ r p q, T' r q p = -T' r p q) :
    detForm Q (tensorWedge b T) (tensorWedge b T') =
      2 * c ^ 3 * tripleForm T (alternate T') := by
  have hsum : ∀ r p q, ∑ s, ∑ t, ∑ u, T' s t u *
      detForm Q (exteriorPower.ιMulti ℤ 3 ![b r, b p, b q])
        (exteriorPower.ιMulti ℤ 3 ![b s, b t, b u]) =
      2 * c ^ 3 * act (omegaMatrix g) (alternate T') r p q := by
    intro r p q
    have e1 : ∀ F : Fin g ⊕ Fin g → Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℤ,
      ∑ s, ∑ t, ∑ u, F s t u = ∑ s, ∑ t, ∑ u, F s u t := fun F =>
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    have e2 : ∀ F : Fin g ⊕ Fin g → Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℤ,
      ∑ s, ∑ t, ∑ u, F s t u = ∑ s, ∑ t, ∑ u, F t s u := fun F => Finset.sum_comm
    set W : Fin g ⊕ Fin g → Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℤ := fun s t u =>
      omegaMatrix g r s * omegaMatrix g p t * omegaMatrix g q u with hW
    have hneg : ∀ F G : Fin g ⊕ Fin g → Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℤ,
      (∀ s t u, F s t u = -G s t u) → ∑ s, ∑ t, ∑ u, F s t u = -∑ s, ∑ t, ∑ u, G s t u :=
        fun F G h => by simp only [h, Finset.sum_neg_distrib]
    have h2 := (e1 fun s t u => T' s t u * W s u t).trans
      (hneg _ (fun s t u => T' s t u * W s t u) fun s t u => by rw [hT', neg_mul])
    have h3 := (e2 fun s t u => T' s t u * W t s u).trans
      (hneg _ (fun s t u => T' t u s * W s t u) fun s t u => by rw [hT', neg_mul])
    have h4 := (e1 fun s t u => T' s t u * W u s t).trans (e2 _)
    have h5 := (e2 fun s t u => T' s t u * W t u s).trans (e1 _)
    have h6 := (((e1 fun s t u => T' s t u * W u t s).trans (e2 _)).trans (e1 _)).trans
      (hneg _ (fun s t u => T' u s t * W s t u) fun s t u => by rw [hT', neg_mul])
    have hL : ∑ s, ∑ t, ∑ u, T' s t u * (Matrix.of fun i j => Q (![b r, b p, b q] j)
        (![b s, b t, b u] i)).det = c ^ 3 * (∑ s, ∑ t, ∑ u, (T' s t u * W s t u -
      T' s t u * W s u t - T' s t u * W t s u + T' s t u * W u s t + T' s t u * W t u s -
      T' s t u * W u t s)) := by
      simp only [Finset.mul_sum, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val, hQ, hW]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun u _ => by ring
    have hR : act (omegaMatrix g) (alternate T') r p q = ∑ s, ∑ t, ∑ u, (T' s t u * W s t u +
        T' t u s * W s t u + T' u s t * W s t u) := by
      simp only [act_apply, alternate_apply, hW]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun u _ => by ring
    simp only [detForm_ιMulti, hL, hR]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, h2, h3, h4, h5, h6]
    ring
  have hT : tripleForm T (alternate T') =
      ∑ r, ∑ p, ∑ q, T r p q * act (omegaMatrix g) (alternate T') r p q := by
    simp only [tripleForm, LinearMap.compl₂_apply, tensDot, LinearMap.mk₂_apply, Matrix.trace,
      Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
  have hT' : ∀ r p q, detForm Q (exteriorPower.ιMulti ℤ 3 ![b r, b p, b q]) (tensorWedge b T') =
      2 * c ^ 3 * act (omegaMatrix g) (alternate T') r p q := fun r p q => by
    rw [← hsum, tensorWedge]
    simp only [map_sum, map_zsmul, smul_eq_mul]
  rw [hT, tensorWedge]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, hT', mul_left_comm (2 * c ^ 3)]

/-- **The pullback of the form is the form of the closed surface.** -/
theorem detForm_primitive (b : Fin g ⊕ Fin g → A) {Q : LinearMap.BilinForm ℤ A} {c : ℤ}
    (hQ : ∀ r s, Q (b r) (b s) = c * omegaMatrix g r s) (T : Tens g) {T' : Tens g}
    (hT' : ∀ r p q, T' r q p = -T' r p q) :
    3 * detForm Q (tensorWedge b (primitive T)) (tensorWedge b (primitive T')) =
      2 * c ^ 3 * ((2 * (g : ℤ) - 2) * genusForm T T') := by
  have h : ∀ r p q, primitive T' r q p = -primitive T' r p q := fun r p q => by
    have hω : omegaMatrix g q p = -omegaMatrix g p q :=
      congrFun (congrFun omegaMatrix_transpose p) q
    change (2 * (g : ℤ) - 2) * T' r q p - _ * omegaMatrix g q p =
      -((2 * (g : ℤ) - 2) * T' r p q - _ * omegaMatrix g p q)
    rw [hT', hω]
    ring
  have h3 : 3 * tripleForm (primitive T) (alternate (primitive T')) =
      tripleForm (alternate (primitive T)) (alternate (primitive T')) := by
    rw [tripleForm, LinearMap.compl₂_apply, LinearMap.compl₂_apply, tensDot_alternate,
      alternate_act, alternate_alternate, map_smul, map_smul, smul_eq_mul]
  rw [detForm_tensorWedge b hQ _ h, ← tripleForm_primitive, ← h3]
  ring

end FurtherTheorems.CassonCore
