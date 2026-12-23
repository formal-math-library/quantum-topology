/-
Matrices of points and of point derivations in a faithful representation with a weight basis.
-/
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.TorusAction
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WeightRep
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BigCell
import Canon.ClassicalLanglands.AdjointRepresentation

/-!
# The matrices of a weight basis

In a faithful representation with a basis of weight vectors a point is known by its matrix and a
point derivation by the matrix of its values.  Points of the torus have diagonal matrices, and a
vector of weight `α` only has entries from a weight `χ` to the weight `χ + α`.

## Main results

* `HopfAlgebra.WeightRep.ext_mat`: a point is known by its matrix.
* `HopfAlgebra.WeightRep.ext_formMat`: a point derivation is known by its matrix.
* `HopfAlgebra.WeightRep.formMat_eq_zero_or`: the entries of a weight vector.
-/

noncomputable section

open Coalgebra WithConv
open Multiplicative (ofAdd)

universe u

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type*}
  [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n)
  {R : Type*} [CommRing R] [Algebra k R]

/-- The matrix of values of a linear form. -/
def formMat : WithConv (H →ₗ[k] k) →ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun φ := Matrix.of fun i j => φ.ofConv (V.c i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The entries of the matrix of a linear form. -/
theorem formMat_apply (φ : WithConv (H →ₗ[k] k)) (i j : Fin n) :
    V.formMat φ i j = φ.ofConv (V.c i j) :=
  rfl

/-- The matrix of a linear form is multiplicative. -/
theorem formMat_mul (φ ψ : WithConv (H →ₗ[k] k)) :
    V.formMat (φ * ψ) = V.formMat φ * V.formMat ψ := by
  ext i j
  simp [formMat_apply, LinearMap.convMul_apply, V.isComatrix.1, Matrix.mul_apply]

/-- The matrix of the counit is one. -/
theorem formMat_one : V.formMat 1 = 1 := by
  ext i j
  rw [formMat_apply, LinearMap.convOne_apply, V.isComatrix.2, Matrix.one_apply]
  split_ifs <;> simp

/-- The matrix of powers. -/
theorem formMat_pow (φ : WithConv (H →ₗ[k] k)) (m : ℕ) :
    V.formMat (φ ^ m) = V.formMat φ ^ m := by
  induction m with
  | zero => exact V.formMat_one
  | succ m ih => rw [pow_succ, pow_succ, formMat_mul, ih]

/-- The matrix of a point over `k` is that of its linear form. -/
theorem mat_eq_formMat (g : Points k H k) : V.mat g = V.formMat g.toConvForm :=
  rfl

/-- **A point is known by its matrix.** -/
theorem ext_mat {g h : Points k H R} (e : V.mat g = V.mat h) : g = h := by
  refine Points.toAlgHom_injective (AlgHom.ext_of_adjoin_eq_top V.adjoin_eq_top ?_)
  have hinv : V.mat g⁻¹ = V.mat h⁻¹ :=
    left_inv_eq_right_inv (V.mat_inv_mul g) (by rw [e, V.mat_mul_inv])
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · exact congrFun (congrFun e i) j
  · exact (V.mat_inv_apply g i j).symm.trans
      ((congrFun (congrFun hinv i) j).trans (V.mat_inv_apply h i j))

/-- A point derivation takes opposite values at an entry and at its antipode. -/
theorem toForm_antipode_c (ξ : PointDerivation k H) (i j : Fin n) :
    PointDerivation.toForm k H ξ (antipode k (V.c i j)) =
      -PointDerivation.toForm k H ξ (V.c i j) := by
  have h := congrArg (PointDerivation.toForm k H ξ) (V.isComatrix.sum_mul_antipode i j)
  rw [map_sum] at h
  simp only [PointDerivation.toForm_mul, V.isComatrix.2, HopfAlgebra.counit_antipode,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  have h0 : PointDerivation.toForm k H ξ (if i = j then 1 else 0) = 0 := by
    split_ifs
    · exact PointDerivation.toForm_one ξ
    · exact map_zero _
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **A point derivation is known by its matrix.** -/
theorem ext_formMat {ξ η : PointDerivation k H}
    (e : V.formMat (toConv (PointDerivation.toForm k H ξ)) =
      V.formMat (toConv (PointDerivation.toForm k H η))) : ξ = η := by
  refine PointDerivation.ext fun a => ?_
  induction (V.adjoin_eq_top ▸ Algebra.mem_top : a ∈ Algebra.adjoin k
      ((Set.range fun p : Fin n × Fin n => V.c p.1 p.2) ∪
        Set.range fun p : Fin n × Fin n => antipode k (V.c p.1 p.2))) using
      Algebra.adjoin_induction with
  | mem x hx =>
    have h : ∀ i j, PointDerivation.toForm k H ξ (V.c i j) =
        PointDerivation.toForm k H η (V.c i j) := fun i j => congrFun (congrFun e i) j
    rcases hx with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
    · exact h i j
    · rw [toForm_antipode_c, toForm_antipode_c, h]
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, PointDerivation.toForm_one,
      PointDerivation.toForm_one]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [PointDerivation.toForm_mul, PointDerivation.toForm_mul, hx, hy]

/-- The matrix of a point of the torus is diagonal. -/
theorem mat_torusPoint (t : Multiplicative X →* R) :
    V.mat (torusPoint (T : H →ₐ[k] AddMonoidAlgebra k X) t) =
      Matrix.diagonal fun i => t (ofAdd (V.χ i)) := by
  ext i j
  rw [mat_apply, ← Points.toAlgHom, torusPoint, Points.toAlgHom_ofAlgHom, AlgHom.comp_apply,
    BialgHom.coe_toAlgHom, V.torus_c]
  split_ifs with h
  · subst h; simp
  · simp [h]

/-- The matrix of a vector of the torus is diagonal. -/
theorem formMat_torusLie (l : X →+ k) :
    V.formMat (toConv (PointDerivation.toForm k H (torusLie T l))) =
      Matrix.diagonal fun i => l (V.χ i) := by
  ext i j
  rw [formMat_apply, ofConv_toConv, toForm_torusLie, V.torus_c]
  split_ifs with h
  · subst h; simp [characterForm_single]
  · simp [h]

/-- The matrix of a bracket is the commutator. -/
theorem formMat_lie (ξ η : PointDerivation k H) :
    V.formMat (toConv (PointDerivation.toForm k H ⁅ξ, η⁆)) =
      V.formMat (toConv (PointDerivation.toForm k H ξ)) *
          V.formMat (toConv (PointDerivation.toForm k H η)) -
        V.formMat (toConv (PointDerivation.toForm k H η)) *
          V.formMat (toConv (PointDerivation.toForm k H ξ)) := by
  rw [← formMat_mul, ← formMat_mul, ← map_sub]
  exact congrArg V.formMat (WithConv.ofConv_injective (LinearMap.ext fun a => by
    simp [PointDerivation.toForm_lie]))

/-- **A vector of weight `α` only has entries from a weight `χ` to the weight `χ + α`.** -/
theorem formMat_eq_zero_or [CharZero k] [Module.Free ℤ X] {α : X} {ξ : PointDerivation k H}
    (hξ : ∀ l : X →+ k, ⁅torusLie T l, ξ⁆ = l α • ξ) (i j : Fin n) :
    V.formMat (toConv (PointDerivation.toForm k H ξ)) i j = 0 ∨ V.χ i = V.χ j + α := by
  by_contra! h
  obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) h.2
  have e : V.formMat (toConv (PointDerivation.toForm k H ⁅torusLie T l, ξ⁆)) i j =
      l α * V.formMat (toConv (PointDerivation.toForm k H ξ)) i j := by
    rw [hξ, map_smul, toConv_smul, map_smul, Matrix.smul_apply, smul_eq_mul]
  rw [formMat_lie, formMat_torusLie, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    at e
  have : (l (V.χ i) - l (V.χ j + α)) *
      V.formMat (toConv (PointDerivation.toForm k H ξ)) i j = 0 := by
    rw [map_add]; linear_combination e
  exact h.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hl))

end HopfAlgebra.WeightRep
