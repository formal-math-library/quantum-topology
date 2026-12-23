/-
Coordinates on `S ⊗ sl₂`.
-/
import Canon.Lemmas.Lie.Sl2Roots
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Coordinates on `S ⊗ sl₂`
-/

noncomputable section

open LieAlgebra TensorProduct
open LieAlgebra.Sl2Chevalley LieAlgebra.SpecialLinear

namespace ComplementaryLemmas.AdjointOper

attribute [local instance 100] LieRing.ofAssociativeRing

section Coordinates

variable (k : Type*) [Field k] {S : Type*} [CommRing S] [Algebra k S]

/-- The element `x f + y h + z e` of `S ⊗ sl₂`. -/
def comb (x y z : S) : S ⊗[k] sl (Fin 2) k := x ⊗ₜ f k + y ⊗ₜ h k + z ⊗ₜ e k

/-- An entry of a matrix in `S ⊗ sl₂`. -/
def entry (i j : Fin 2) : S ⊗[k] sl (Fin 2) k →ₗ[S] S :=
  LinearMap.liftBaseChange S (Algebra.linearMap k S ∘ₗ Matrix.entryLinearMap k k i j ∘ₗ
    (sl (Fin 2) k).toSubmodule.subtype)

/-- The entry of a pure tensor. -/
theorem entry_tmul (i j : Fin 2) (s : S) (x : sl (Fin 2) k) :
    entry k i j (s ⊗ₜ[k] x) = s * algebraMap k S (x.val i j) := rfl

/-- The entries of `x f + y h + z e`. -/
theorem entry_comb (x y z : S) : entry k 1 0 (comb k x y z) = x ∧
    entry k 0 0 (comb k x y z) = y ∧ entry k 0 1 (comb k x y z) = z := by
  obtain ⟨e1, e2, e3⟩ := e_val k
  obtain ⟨f1, f2, f3⟩ := f_val k
  obtain ⟨h1, h2, h3⟩ := h_val k
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [comb, map_add, entry_tmul, e1, e2, e3, f1, f2, f3, h1, h2, h3, map_zero, map_one,
      mul_zero, mul_one, add_zero, zero_add]

/-- The sum of two elements. -/
theorem comb_add (x y z x' y' z' : S) :
    comb k (x + x') (y + y') (z + z') = comb k x y z + comb k x' y' z' := by
  simp only [comb, add_tmul]
  abel

/-- The difference of two elements. -/
theorem comb_sub (x y z x' y' z' : S) :
    comb k x y z - comb k x' y' z' = comb k (x - x') (y - y') (z - z') := by
  rw [sub_eq_iff_eq_add, ← comb_add, sub_add_cancel, sub_add_cancel, sub_add_cancel]

/-- Every element of `S ⊗ sl₂` is of the form `x f + y h + z e`. -/
theorem comb_entry (v : S ⊗[k] sl (Fin 2) k) :
    comb k (entry k 1 0 v) (entry k 0 0 v) (entry k 0 1 v) = v := by
  induction v with
  | zero => simp only [comb, map_zero, zero_tmul, add_zero]
  | add v w hv hw => rw [map_add, map_add, map_add, comb_add, hv, hw]
  | tmul s x =>
    rw [entry_tmul, entry_tmul, entry_tmul, comb]
    conv_rhs => rw [decomp k x]
    simp only [tmul_add, tmul_smul, smul_tmul', Algebra.smul_def, mul_comm]
    abel

/-- The coefficients of `x f + y h + z e` are unique. -/
theorem comb_eq_iff (x y z x' y' z' : S) :
    comb k x y z = comb k x' y' z' ↔ x = x' ∧ y = y' ∧ z = z' := by
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => by rw [h1, h2, h3]⟩
  obtain ⟨h1, h2, h3⟩ := entry_comb k x y z
  obtain ⟨h4, h5, h6⟩ := entry_comb k x' y' z'
  rw [h] at h1 h2 h3
  exact ⟨h1.symm.trans h4, h2.symm.trans h5, h3.symm.trans h6⟩

/-- The bracket of two elements. -/
theorem lie_comb (x y z x' y' z' : S) : ⁅comb k x y z, comb k x' y' z'⁆ =
    comb k (2 * (x * y' - y * x')) (z * x' - x * z') (2 * (y * z' - z * y')) := by
  have h1 : ⁅f k, e k⁆ = - h k := by rw [← lie_skew, lie_e_f]
  have h2 : ⁅e k, h k⁆ = - ((2 : k) • e k) := by rw [← lie_skew, lie_h_e]
  have h3 : ⁅f k, h k⁆ = (2 : k) • f k := by rw [← lie_skew, lie_h_f, neg_neg]
  have h4 (s : S) (m : sl (Fin 2) k) : s ⊗ₜ[k] ((2 : k) • m) = (2 * s) ⊗ₜ m := by
    rw [tmul_smul, smul_tmul', Algebra.smul_def, map_ofNat]
  simp only [comb, lie_add, add_lie, ExtendScalars.bracket_tmul, lie_self, lie_e_f, lie_h_e,
    lie_h_f, h1, h2, h3, h4, tmul_zero, tmul_neg, mul_sub, sub_tmul]
  abel

/-- The multiple of an element. -/
theorem comb_smul (s x y z : S) : comb k (s * x) (s * y) (s * z) = s • comb k x y z := by
  simp only [comb, smul_add, smul_tmul', smul_eq_mul]

/-- Linear maps on `S ⊗ sl₂` that agree on `f`, `h` and `e` are equal. -/
theorem ext_comb {M : Type*} [AddCommGroup M] [Module S M] {T T' : S ⊗[k] sl (Fin 2) k →ₗ[S] M}
    (hf : T (comb k 1 0 0) = T' (comb k 1 0 0)) (hh : T (comb k 0 1 0) = T' (comb k 0 1 0))
    (he : T (comb k 0 0 1) = T' (comb k 0 0 1)) : T = T' := by
  refine LinearMap.ext fun v => ?_
  have h : v = entry k 1 0 v • comb k 1 0 0 + entry k 0 0 v • comb k 0 1 0 +
      entry k 0 1 v • comb k 0 0 1 := by
    conv_lhs => rw [← comb_entry k v]
    simp only [← comb_smul, ← comb_add, mul_zero, mul_one, add_zero, zero_add]
  rw [h]
  simp only [map_add, map_smul, hf, hh, he]

/-- Conjugation by the matrix with rows `a, b` and `0, 1`. -/
def adjEnd (a : Sˣ) (b : S) : Module.End S (S ⊗[k] sl (Fin 2) k) where
  toFun v := comb k (↑a⁻¹ * entry k 1 0 v) (entry k 0 0 v + b * ↑a⁻¹ * entry k 1 0 v)
    (a * entry k 0 1 v - 2 * b * entry k 0 0 v - b ^ 2 * ↑a⁻¹ * entry k 1 0 v)
  map_add' v w := by
    rw [map_add, map_add, map_add, ← comb_add]
    congr 1 <;> ring
  map_smul' s v := by
    rw [map_smul, map_smul, map_smul, RingHom.id_apply, ← comb_smul]
    simp only [smul_eq_mul]
    congr 1 <;> ring

/-- The conjugate of `x f + y h + z e`. -/
theorem adjEnd_comb (a : Sˣ) (b x y z : S) : adjEnd k a b (comb k x y z) =
    comb k (↑a⁻¹ * x) (y + b * ↑a⁻¹ * x) (a * z - 2 * b * y - b ^ 2 * ↑a⁻¹ * x) := by
  obtain ⟨h1, h2, h3⟩ := entry_comb k x y z
  change comb k _ _ _ = _
  rw [h1, h2, h3]

/-- The product of two conjugations. -/
theorem adjEnd_mul (a a' : Sˣ) (b b' : S) :
    adjEnd k a b * adjEnd k a' b' = adjEnd k (a * a') (a * b' + b) := by
  have h := a.mul_inv
  refine LinearMap.ext fun v => ?_
  rw [← comb_entry k v, Module.End.mul_apply, adjEnd_comb, adjEnd_comb, adjEnd_comb, comb_eq_iff,
    mul_inv, Units.val_mul, Units.val_mul]
  refine ⟨by ring, ?_, ?_⟩ <;> grind

/-- Conjugation by the identity. -/
theorem adjEnd_one : adjEnd k (1 : Sˣ) 0 = 1 := by
  refine LinearMap.ext fun v => ?_
  rw [← comb_entry k v, adjEnd_comb, Module.End.one_apply, comb_eq_iff, inv_one, Units.val_one]
  refine ⟨by ring, by ring, by ring⟩

/-- Conjugation by the matrix with rows `a, b` and `0, 1`, as an automorphism. -/
def adj (a : Sˣ) (b : S) : LinearMap.GeneralLinearGroup S (S ⊗[k] sl (Fin 2) k) where
  val := adjEnd k a b
  inv := adjEnd k a⁻¹ (-(↑a⁻¹ * b))
  val_inv := by rw [adjEnd_mul, mul_inv_cancel, mul_neg, Units.mul_inv_cancel_left,
    neg_add_cancel, adjEnd_one]
  inv_val := by rw [adjEnd_mul, inv_mul_cancel, add_neg_cancel, adjEnd_one]

end Coordinates

end ComplementaryLemmas.AdjointOper
