import Canon.FiniteTypeFoundations.MoritaCore
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.Invariant
import Canon.Lemmas.LinearAlgebra.ExteriorContraction

/-!
# The triple tensors in the third exterior power

A family of vectors indexed by the generators sends a triple tensor to the third exterior power,
compatibly with linear maps.  The map to the rational exterior power is natural and commutes with
the contraction by a bilinear form.

## Main definitions

* `FiniteTypeFoundations.MoritaCore.tensorWedge`: the map.

## Main results

* `tensorWedge_act`: compatibility with linear maps;
* `toRationalExterior_map`, `tripleContraction_toRationalExterior`: the rational map;
* `tripleContraction_map_of_preserves`: the contraction under maps which preserve the form.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

section Rational

variable {A : Type*} [AddCommGroup A] [Module ℤ A]

/-- The rational map on a product of three vectors. -/
theorem toRationalExterior_ιMulti (v : Fin 3 → A) :
    toRationalExterior 3 A (exteriorPower.ιMulti ℤ 3 v) =
      exteriorPower.ιMulti ℚ 3 fun i => (1 : ℚ) ⊗ₜ[ℤ] v i :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- The rational map on an integral multiple. -/
theorem toRationalExterior_zsmul (n : ℤ) (t : ⋀[ℤ]^3 A) :
    toRationalExterior 3 A (n • t) = (n : ℚ) • toRationalExterior 3 A t :=
  (map_zsmul (toRationalExterior 3 A).toAddMonoidHom n t).trans
    (Int.cast_smul_eq_zsmul ℚ n _).symm

/-- The rational map is natural. -/
theorem toRationalExterior_map (f : A →ₗ[ℤ] A) (t : ⋀[ℤ]^3 A) :
    toRationalExterior 3 A (exteriorPower.map 3 f t) =
      exteriorPower.map 3 (f.baseChange ℚ) (toRationalExterior 3 A t) := by
  refine LinearMap.congr_fun (f := toRationalExterior 3 A ∘ₗ exteriorPower.map 3 f)
    (g := (exteriorPower.map 3 (f.baseChange ℚ)).restrictScalars ℤ ∘ₗ toRationalExterior 3 A)
    (exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)) t
  change toRationalExterior 3 A (exteriorPower.map 3 f (exteriorPower.ιMulti ℤ 3 v)) =
    exteriorPower.map 3 (f.baseChange ℚ) (toRationalExterior 3 A (exteriorPower.ιMulti ℤ 3 v))
  rw [exteriorPower.map_apply_ιMulti, toRationalExterior_ιMulti, toRationalExterior_ιMulti,
    exteriorPower.map_apply_ιMulti]
  rfl

/-- The contraction commutes with the rational map. -/
theorem tripleContraction_toRationalExterior (Q : LinearMap.BilinForm ℤ A) (t : ⋀[ℤ]^3 A) :
    exteriorPower.tripleContraction (Q.baseChange ℚ) (toRationalExterior 3 A t) =
      (1 : ℚ) ⊗ₜ[ℤ] exteriorPower.tripleContraction Q t := by
  refine LinearMap.congr_fun
    (f := (exteriorPower.tripleContraction (Q.baseChange ℚ)).restrictScalars ℤ ∘ₗ
      toRationalExterior 3 A)
    (g := TensorProduct.mk ℤ ℚ A 1 ∘ₗ exteriorPower.tripleContraction Q)
    (exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)) t
  change exteriorPower.tripleContraction (Q.baseChange ℚ)
      (toRationalExterior 3 A (exteriorPower.ιMulti ℤ 3 v)) =
    (1 : ℚ) ⊗ₜ[ℤ] exteriorPower.tripleContraction Q (exteriorPower.ιMulti ℤ 3 v)
  simp only [toRationalExterior_ιMulti, exteriorPower.tripleContraction,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, exteriorPower.tripleContractionMap]
  simp [TensorProduct.tmul_add]
  simp only [← Int.cast_sub, Int.cast_smul_eq_zsmul]
  have h : ∀ (a : ℤ) m, a • ((1 : ℚ) ⊗ₜ[ℤ] m) = TensorProduct.mk ℤ ℚ A 1 (a • m) := fun a m =>
    (map_zsmul (TensorProduct.mk ℤ ℚ A 1).toAddMonoidHom a m).symm
  simp only [h, TensorProduct.mk_apply, ← int_smul_eq_zsmul ‹Module ℤ A›]
  rfl

/-- The contraction under a map which preserves the form. -/
theorem tripleContraction_map_of_preserves {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {B : LinearMap.BilinForm R V} {f : V →ₗ[R] V} (hf : ∀ u v, B (f u) (f v) = B u v)
    (t : ⋀[R]^3 V) :
    exteriorPower.tripleContraction B (exteriorPower.map 3 f t) =
      f (exteriorPower.tripleContraction B t) := by
  suffices h : (exteriorPower.tripleContraction B).comp (exteriorPower.map 3 f) =
      f.comp (exteriorPower.tripleContraction B) from LinearMap.congr_fun h t
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
  simp [exteriorPower.tripleContraction, exteriorPower.tripleContractionMap, hf]

end Rational

variable {g : ℕ} {A : Type*} [AddCommGroup A] [Module ℤ A]

/-- A triple tensor as a combination of triple products of given vectors. -/
def tensorWedge (b : Fin g ⊕ Fin g → A) (T : Tens g) : ⋀[ℤ]^3 A :=
  ∑ r, ∑ p, ∑ q, T r p q • exteriorPower.ιMulti ℤ 3 ![b r, b p, b q]

/-- The map is additive. -/
theorem tensorWedge_add (b : Fin g ⊕ Fin g → A) (T T' : Tens g) :
    tensorWedge b (T + T') = tensorWedge b T + tensorWedge b T' := by
  simp only [tensorWedge, Pi.add_apply, Matrix.add_apply, add_zsmul, Finset.sum_add_distrib]

/-- The map in the exterior algebra. -/
theorem coe_tensorWedge (b : Fin g ⊕ Fin g → A) (T : Tens g) :
    (tensorWedge b T : ExteriorAlgebra ℤ A) = ∑ r, ExteriorAlgebra.ι ℤ (b r) *
      ∑ p, ∑ q, T r p q • (ExteriorAlgebra.ι ℤ (b p) * ExteriorAlgebra.ι ℤ (b q)) := by
  simp only [tensorWedge, AddSubmonoidClass.coe_finsetSum, AddSubgroupClass.coe_zsmul,
    exteriorPower.ιMulti_apply_coe, Finset.mul_sum, mul_smul_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => by simp [ExteriorAlgebra.ιMulti_apply]

/-- A linear map on the values of the map. -/
theorem map_tensorWedge (b : Fin g ⊕ Fin g → A) (f : A →ₗ[ℤ] A) (T : Tens g) :
    exteriorPower.map 3 f (tensorWedge b T) = tensorWedge (fun r => f (b r)) T := by
  simp only [tensorWedge, map_sum, map_zsmul, exteriorPower.map_apply_ιMulti]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => congrArg _ (congrArg _ (funext fun i => by fin_cases i <;> rfl))

/-- **The map is compatible with linear maps.** -/
theorem tensorWedge_act (b : Fin g ⊕ Fin g → A) (f : A →ₗ[ℤ] A)
    {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hf : ∀ s, f (b s) = ∑ r, M r s • b r)
    (T : Tens g) : tensorWedge b (act M T) = exteriorPower.map 3 f (tensorWedge b T) := by
  refine Subtype.ext ?_
  rw [map_tensorWedge, coe_tensorWedge, coe_tensorWedge]
  set e := fun r => ExteriorAlgebra.ι ℤ (b r)
  have hι : ∀ s, ExteriorAlgebra.ι ℤ (f (b s)) = ∑ r, M r s • e r :=
    fun s => by rw [hf, map_sum]; simp only [map_zsmul, e]
  have hpair : ∀ U V : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      ∑ p, ∑ q, (U * V) p q • (e p * e q) = ∑ a, (∑ p, U p a • e p) * ∑ q, V a q • e q := by
    intro U V
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.sum_mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm (γ := Fin g ⊕ Fin g) (s := Finset.univ) (t := Finset.univ)
      (f := fun a p => ∑ q, (U p a * V a q) • (e p * e q))]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have hinner : ∀ S : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      ∑ p, ∑ q, (M * S * Mᵀ) p q • (e p * e q) = ∑ p, ∑ q, S p q •
        (ExteriorAlgebra.ι ℤ (f (b p)) * ExteriorAlgebra.ι ℤ (f (b q))) := by
    intro S
    rw [hpair, Finset.sum_comm (f := fun p q => S p q •
      (ExteriorAlgebra.ι ℤ (f (b p)) * ExteriorAlgebra.ι ℤ (f (b q))))]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.transpose_apply, ← hι, ← smul_mul_assoc, ← Finset.sum_mul]
    congr 1
    simp only [hι, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => by rw [mul_comm]
  refine Eq.trans (b := ∑ r, ∑ s, M r s • (e r * ∑ p, ∑ q, (M * T s * Mᵀ) p q • (e p * e q)))
    (Finset.sum_congr rfl fun r _ => ?_) ?_
  · simp only [act, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_smul, mul_smul, Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
    refine Eq.symm ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hinner, hι, Finset.sum_mul, smul_mul_assoc]

end FiniteTypeFoundations.MoritaCore
