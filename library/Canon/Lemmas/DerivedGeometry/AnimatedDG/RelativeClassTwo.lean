/-
The classes of the interval and the triangle relative to their boundaries.
-/
import Canon.Lemmas.DerivedGeometry.AnimatedDG.RelativeForms

/-!
# The relative classes of the interval and the triangle

The class of `Δ¹` relative to its boundary is `dt₁` and that of `Δ²` is `2 dt₁ dt₂`.

* `DerivedGeometry.PolynomialForm.relativeClass_one`
* `DerivedGeometry.PolynomialForm.relativeClass_two`
-/

universe u

open CategoryTheory Simplicial Opposite TensorProduct DirectSum

noncomputable section

namespace DerivedGeometry.PolynomialForm

variable (k : Type u) [CommRing k]

/-- The form of a degeneracy weighted by the later vertices, for a coefficient `1`. -/
theorem lid_after_σ {n : ℕ} (i : Fin (n + 1)) (w : PolynomialForm k n) :
    TensorProduct.lid k (PolynomialForm k (n + 1))
        ((formsTensorWeights k k).after (A := formsTensor k k) i.val
          ((formsTensor k k).σ i ((1 : k) ⊗ₜ[k] w))) =
      ∑ l : Fin (n + 2), if i.val < l.val then
        coordinateMul l (pullback (SimplexCategory.σ i).toOrderHom w) else 0 := by
  refine (map_sum (TensorProduct.lid k (PolynomialForm k (n + 1)))
    (fun l : Fin (n + 2) => (if i.val < l.val then
      LinearMap.lTensor k (coordinateMul l)
        ((1 : k) ⊗ₜ[k] pullback (SimplexCategory.σ i).toOrderHom w) else 0 :
          k ⊗[k] PolynomialForm k (n + 1))) _).trans ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

/-- The extension across the face `0`, before projecting to a degree. -/
theorem lid_cap {n : ℕ} (w : PolynomialForm k n) :
    TensorProduct.lid k (PolynomialForm k (n + 1))
        ((formsTensorWeights k k).cap (A := formsTensor k k) ((1 : k) ⊗ₜ[k] w)) =
      ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) • ∑ l : Fin (n + 2), if i.val < l.val then
        coordinateMul l (pullback (SimplexCategory.σ i).toOrderHom w) else 0 := by
  refine (map_sum (TensorProduct.lid k (PolynomialForm k (n + 1)))
    (fun i : Fin (n + 1) => (((-1 : ℤ) ^ i.val) •
      (formsTensorWeights k k).after (A := formsTensor k k)
        i.val ((formsTensor k k).σ i ((1 : k) ⊗ₜ[k] w)) :
          k ⊗[k] PolynomialForm k (n + 1))) _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (map_zsmul (TensorProduct.lid k (PolynomialForm k (n + 1))).toLinearMap _ _).trans
    (congrArg (_ • ·) (lid_after_σ k i w))

theorem lid_cap_zero :
    TensorProduct.lid k (PolynomialForm k 1)
        ((formsTensorWeights k k).cap (A := formsTensor k k)
          ((1 : k) ⊗ₜ[k] (1 : PolynomialForm k 0))) =
      algebraMap _ (PolynomialForm k 1) (vertexCoordinate (k := k) (1 : Fin 2)) := by
  refine (lid_cap k (1 : PolynomialForm k 0)).trans ?_
  simp [Fin.sum_univ_two, coordinateMul_apply]

/-- The form that is `1` on the face `0` of the interval and vanishes on the other. -/
theorem relativeLift_zero :
    relativeLift k 0 =
      algebraMap _ (PolynomialForm k 1) (vertexCoordinate (k := k) (1 : Fin 2)) := by
  refine (congrArg (fun z => (decompose ((polynomialForms k).obj (op ⦋1⦌)).obj.deg z
      (-((0 : ℕ) : ℤ))).1) (lid_cap_zero k)).trans
    (decompose_of_mem_same ((polynomialForms k).obj (op ⦋1⦌)).obj.deg ?_)
  exact mem_deg_iff.2 (Or.inr ⟨0, by simp, SetLike.algebraMap_mem_graded
    (fun i : ℕ => ⋀[MvPolynomial (Fin 1) k]^i (Fin 1 → MvPolynomial (Fin 1) k)) _⟩)

/-- The class of the interval. -/
theorem relativeClass_one : relativeClass k 1 = dt (0 : Fin 1) := by
  rw [← d_relativeLift, relativeLift_zero, dt_eq_d]
  rfl

theorem coordinateMap_σ_zero :
    coordinateMap (k := k) (SimplexCategory.σ (0 : Fin 2)).toOrderHom (MvPolynomial.X 0) =
      MvPolynomial.X (1 : Fin 2) := by
  rw [← vertexCoordinate_succ, coordinateMap_vertexCoordinate, Finset.sum_filter,
    Fin.sum_univ_three]
  simp [SimplexCategory.σ, Fin.predAbove, ← vertexCoordinate_succ]

theorem coordinateMap_σ_one :
    coordinateMap (k := k) (SimplexCategory.σ (1 : Fin 2)).toOrderHom (MvPolynomial.X 0) =
      MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 := by
  rw [← vertexCoordinate_succ, coordinateMap_vertexCoordinate, Finset.sum_filter,
    Fin.sum_univ_three]
  simp [SimplexCategory.σ, Fin.predAbove, ← vertexCoordinate_succ]

theorem lid_cap_dt :
    TensorProduct.lid k (PolynomialForm k 2)
        ((formsTensorWeights k k).cap (A := formsTensor k k)
          ((1 : k) ⊗ₜ[k] (dt (0 : Fin 1) : PolynomialForm k 1))) =
      algebraMap (MvPolynomial (Fin 2) k) (PolynomialForm k 2) (MvPolynomial.X 0) * dt 1 -
        algebraMap (MvPolynomial (Fin 2) k) (PolynomialForm k 2) (MvPolynomial.X 1) * dt 0 := by
  refine (lid_cap k (dt (0 : Fin 1) : PolynomialForm k 1)).trans ?_
  show (∑ i : Fin 2, ((-1 : ℤ) ^ i.val) • ∑ l : Fin 3, if i.val < l.val then
    coordinateMul l (pullback (SimplexCategory.σ i).toOrderHom (dt (0 : Fin 1))) else 0 :
      PolynomialForm k 2) = _
  simp only [Fin.sum_univ_two, Fin.sum_univ_three]
  rw [pullback_dt, pullback_dt, coordinateMap_σ_zero, coordinateMap_σ_one]
  simp only [map_add, ← dt_eq_d]
  simp [coordinateMul_apply, ← vertexCoordinate_succ]
  noncomm_ring

/-- The form that is the class on the face `0` of the triangle and vanishes on the others. -/
theorem relativeLift_one :
    relativeLift k 1 =
      algebraMap (MvPolynomial (Fin 2) k) (PolynomialForm k 2) (MvPolynomial.X 0) * dt 1 -
        algebraMap (MvPolynomial (Fin 2) k) (PolynomialForm k 2) (MvPolynomial.X 1) * dt 0 := by
  rw [relativeLift, relativeClass_one]
  refine (congrArg (fun z => (decompose ((polynomialForms k).obj (op ⦋2⦌)).obj.deg z
      (-((1 : ℕ) : ℤ))).1) (lid_cap_dt k)).trans
    (decompose_of_mem_same ((polynomialForms k).obj (op ⦋2⦌)).obj.deg ?_)
  have hterm : ∀ i j : Fin 2, algebraMap (MvPolynomial (Fin 2) k) (PolynomialForm k 2)
      (MvPolynomial.X i) * dt j ∈ deg k 2 (-((1 : ℕ) : ℤ)) := fun i j => by
    refine mem_deg_iff.2 (Or.inr ⟨1, rfl, ?_⟩)
    rw [← Algebra.smul_def]
    refine Submodule.smul_mem (⋀[MvPolynomial (Fin 2) k]^1 (Fin 2 → MvPolynomial (Fin 2) k))
      (MvPolynomial.X i) ?_
    show dt j ∈ LinearMap.range (ExteriorAlgebra.ι (MvPolynomial (Fin 2) k)
      (M := Fin 2 → MvPolynomial (Fin 2) k)) ^ 1
    rw [pow_one]
    exact LinearMap.mem_range_self _ _
  exact sub_mem (hterm 0 1) (hterm 1 0)

/-- The class of the triangle. -/
theorem relativeClass_two :
    relativeClass k 2 = (2 : k) • (dt (0 : Fin 2) * dt (1 : Fin 2)) := by
  rw [← d_relativeLift, relativeLift_one, map_sub, d_mul, d_mul, d_dt, d_dt, mul_zero, mul_zero,
    add_zero, add_zero, ← dt_eq_d, ← dt_eq_d, two_smul, sub_eq_add_neg]
  congr 1
  rw [neg_eq_iff_add_eq_zero]
  exact ExteriorAlgebra.ι_add_mul_swap _ _

end DerivedGeometry.PolynomialForm

end
