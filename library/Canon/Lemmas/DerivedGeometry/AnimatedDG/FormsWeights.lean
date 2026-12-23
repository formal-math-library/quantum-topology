import Canon.DerivedGeometry.DG.PolynomialForms
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SphereFilling
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Barycentric coordinates as weights on polynomial forms

Multiplication by the barycentric coordinates gives vertex weights on the simplicial abelian
group of polynomial forms with coefficients in a module, and on each of its graded parts. So
forms with coefficients given compatibly on all faces of a simplex extend to the simplex, and
forms given on a horn extend as well.

* `DerivedGeometry.PolynomialForm.formsTensor`: forms with coefficients in a module.
* `DerivedGeometry.PolynomialForm.formsTensorWeights`: the weights on them.
-/

universe u v

open CategoryTheory Simplicial Opposite TensorProduct

namespace DerivedGeometry.PolynomialForm

variable {k : Type u} [CommRing k] {m : ℕ}

/-- Multiplication of forms by a barycentric coordinate. -/
noncomputable def coordinateMul (j : Fin (m + 1)) :
    PolynomialForm k m →ₗ[k] PolynomialForm k m :=
  LinearMap.mulLeft k (algebraMap _ _ (vertexCoordinate (k := k) j))

theorem coordinateMul_apply (j : Fin (m + 1)) (x : PolynomialForm k m) :
    coordinateMul j x =
      algebraMap (MvPolynomial (Fin m) k) _ (vertexCoordinate j) * x :=
  rfl

/-- The coordinates add up to one. -/
theorem sum_coordinateMul : ∑ j, coordinateMul (k := k) j = (LinearMap.id : _ →ₗ[k]
    PolynomialForm k m) := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.sum_apply]
  simp only [coordinateMul_apply]
  rw [← Finset.sum_mul, ← map_sum, sum_vertexCoordinate, map_one, one_mul, LinearMap.id_apply]

/-- A coordinate vanishes on the opposite face. -/
theorem coordinateMap_succAbove_self (j : Fin (m + 2)) :
    coordinateMap (k := k) j.succAbove (vertexCoordinate j) = 0 := by
  rw [coordinateMap_vertexCoordinate]
  refine Finset.sum_eq_zero fun l hl => absurd (Finset.mem_filter.1 hl).2 (Fin.succAbove_ne j l)

/-- On a face the coordinates are those of the face. -/
theorem coordinateMap_succAbove (j : Fin (m + 2)) (l : Fin (m + 1)) :
    coordinateMap (k := k) j.succAbove (vertexCoordinate (j.succAbove l)) = vertexCoordinate l := by
  rw [coordinateMap_vertexCoordinate, Finset.sum_eq_single l]
  · intro i hi hne
    exact absurd (Fin.succAbove_right_injective (Finset.mem_filter.1 hi).2) hne
  · intro h
    exact absurd (by simp) h

/-- Multiplication by a coordinate does not change the degree of a form. -/
theorem coordinateMul_mem_deg (j : Fin (m + 1)) {a : ℤ} {x : PolynomialForm k m}
    (hx : x ∈ deg k m a) : coordinateMul j x ∈ deg k m a := by
  rcases le_or_gt a 0 with h | h
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, a = -(i : ℤ) := ⟨(-a).toNat, by omega⟩
    rw [deg_neg] at hx ⊢
    rw [coordinateMul_apply, ← Algebra.smul_def]
    exact Submodule.smul_mem (⋀[MvPolynomial (Fin m) k]^i (Fin m → MvPolynomial (Fin m) k))
      (vertexCoordinate j) hx
  · rw [deg_of_pos h, Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]

variable (k) (S : Type u) [AddCommGroup S] [Module k S]

/-- The simplicial abelian group of forms with coefficients in `S`. -/
noncomputable def formsTensor : SimplicialObject AddCommGrpCat.{u} where
  obj a := AddCommGrpCat.of (S ⊗[k] PolynomialForm k a.unop.len)
  map f := AddCommGrpCat.ofHom
    (LinearMap.lTensor S (pullback (k := k) f.unop.toOrderHom).toLinearMap).toAddMonoidHom
  map_id a := by
    ext x
    change LinearMap.lTensor S (pullback (k := k) (id : Fin (a.unop.len + 1) → _)).toLinearMap x = x
    rw [pullback_id]
    exact LinearMap.congr_fun (LinearMap.lTensor_id S _) x
  map_comp f g := by
    ext x
    change LinearMap.lTensor S
      (pullback (k := k) (⇑f.unop.toOrderHom ∘ ⇑g.unop.toOrderHom)).toLinearMap x = _
    rw [pullback_comp, AlgHom.comp_toLinearMap, LinearMap.lTensor_comp]
    rfl

/-- The faces of forms with coefficients are given by pullback. -/
theorem formsTensor_δ (n : ℕ) (j : Fin (n + 2)) (x : (formsTensor k S) _⦋n + 1⦌) :
    (formsTensor k S).δ j x =
      LinearMap.lTensor S (pullback (k := k) j.succAbove).toLinearMap x :=
  rfl

/-- Multiplication by the barycentric coordinates, as weights on forms with coefficients. -/
noncomputable def formsTensorWeights : VertexWeights (formsTensor k S) where
  weight n j := (LinearMap.lTensor S (coordinateMul (k := k) j)).toAddMonoidHom
  sum_weight n := fun (x : S ⊗[k] PolynomialForm k n) => by
    have h : ∑ j, LinearMap.lTensor S (coordinateMul (k := k) (m := n) j) = LinearMap.id := by
      rw [← LinearMap.lTensor_id (R := k) S, ← sum_coordinateMul]
      exact (map_sum (LinearMap.lTensorHom S) _ _).symm
    exact (LinearMap.sum_apply _ _ x).symm.trans (LinearMap.congr_fun h x)
  δ_weight_self n j x := by
    have h : (pullback (k := k) j.succAbove).toLinearMap ∘ₗ coordinateMul j = 0 := by
      refine LinearMap.ext fun y => ?_
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, coordinateMul_apply, map_mul,
        pullback_algebraMap, coordinateMap_succAbove_self, map_zero, zero_mul,
        LinearMap.zero_apply]
    rw [formsTensor_δ]
    refine (LinearMap.lTensor_comp_apply S _ _ x).symm.trans ?_
    rw [h, LinearMap.lTensor_zero]
    rfl
  δ_weight n j l x := by
    have h : (pullback (k := k) j.succAbove).toLinearMap ∘ₗ coordinateMul (j.succAbove l) =
        coordinateMul l ∘ₗ (pullback (k := k) j.succAbove).toLinearMap := by
      refine LinearMap.ext fun y => ?_
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, coordinateMul_apply, map_mul,
        pullback_algebraMap, coordinateMap_succAbove]
    rw [formsTensor_δ, formsTensor_δ]
    refine (LinearMap.lTensor_comp_apply S _ _ x).symm.trans ?_
    rw [h]
    exact LinearMap.lTensor_comp_apply S _ _ x

/-- Forms with coefficients given compatibly on all faces extend to the simplex. -/
theorem exists_pullback_eq {n : ℕ} {x : Fin (n + 2) → (formsTensor k S) _⦋n⦌}
    (hx : IsSphere x) :
    ∃ y : (formsTensor k S) _⦋n + 1⦌, ∀ j, (formsTensor k S).δ j y = x j :=
  (formsTensorWeights k S).exists_faces_eq hx

end DerivedGeometry.PolynomialForm
