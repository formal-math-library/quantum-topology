import Canon.Lemmas.DerivedGeometry.LinearColimit.PairForms
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.KernelCyclesTensor

/-!
# Closed two-forms without faces and with value zero on the triangle

Let a functional on the forms of degree `-2` on the triangle be one at the pair of the last two
vertices and kill the alternating sums of faces of closed forms on the tetrahedron. A closed
two-form on a simplex that vanishes on all faces, and on which the functional vanishes if the
simplex is the triangle, is the face `0` of a closed one that vanishes on the other faces: the
class of the forms without faces sits in dimension two and is detected by the functional.

* `DerivedGeometry.PolynomialForm.exists_faceZero_closed`
-/

universe u

open CategoryTheory Simplicial Opposite TensorProduct DirectSum

noncomputable section

namespace DerivedGeometry.PolynomialForm

variable {k : Type u} [Field k]

/-- The part of degree `m` of a form. -/
def formPart (n : ℕ) (m : ℤ) : PolynomialForm k n →ₗ[k] PolynomialForm k n :=
  CommDGAlgCat.homogeneousPart ((polynomialForms k).obj (op ⦋n⦌)) m

/-- The part has its degree. -/
theorem formPart_mem (n : ℕ) (m : ℤ) (x : PolynomialForm k n) :
    formPart n m x ∈ deg k n m :=
  Submodule.coe_mem _

/-- The part of a homogeneous form. -/
theorem formPart_of_mem {n : ℕ} {i : ℤ} {x : PolynomialForm k n} (hx : x ∈ deg k n i) (m : ℤ) :
    formPart n m x = if i = m then x else 0 :=
  CommDGAlgCat.homogeneousPart_of_mem (X := (polynomialForms k).obj (op ⦋n⦌)) hx m

/-- Pullbacks respect the parts. -/
theorem pullback_formPart {n n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) (x : PolynomialForm k n) (m : ℤ) :
    pullback θ.toOrderHom (formPart n m x) = formPart n' m (pullback θ.toOrderHom x) :=
  CommDGAlgCat.map_decompose ((polynomialForms k).map θ.op) x m

/-- The differential moves the parts down. -/
theorem d_formPart (n : ℕ) (m : ℤ) (x : PolynomialForm k n) :
    d (formPart n m x) = formPart n (m - 1) (d x) :=
  CommDGAlgCat.d_decompose (A := (polynomialForms k).obj (op ⦋n⦌)) x m

variable [Algebra ℚ k]

/-- **A closed two-form without faces and of value zero is the face of one with no other face.** -/
theorem exists_faceZero_closed {l : PolynomialForm k 2 →ₗ[k] k}
    (hl : l (pairForm k (1 : Fin 3) 2) = 1)
    (hl' : ∀ w ∈ deg k 3 (-2), d w = 0 →
      l (pullback (Fin.succAbove (0 : Fin 4)) w) - l (pullback (Fin.succAbove (1 : Fin 4)) w) +
        l (pullback (Fin.succAbove (2 : Fin 4)) w) -
        l (pullback (Fin.succAbove (3 : Fin 4)) w) = 0)
    {n : ℕ} {w : PolynomialForm k n} (hw : w ∈ deg k n (-2)) (hdw : d w = 0)
    (hf : HasNoFaces (A := formsTensor k k) ((1 : k) ⊗ₜ[k] w))
    (hlw : ∀ θ : ⦋2⦌ ⟶ ⦋n⦌, l (pullback θ.toOrderHom w) = 0) :
    ∃ W ∈ deg k (n + 1) (-2), d W = 0 ∧
      pullback (Fin.succAbove (0 : Fin (n + 2))) W = w ∧
      ∀ j : Fin (n + 2), j ≠ 0 → pullback j.succAbove W = 0 := by
  let L (m : ℕ) := TensorProduct.lid k (PolynomialForm k m)
  have hD : ∀ (m : ℕ) (y : k ⊗[k] PolynomialForm k m),
      L m (tensorD LinearMap.id (0 : k →ₗ[k] k) y) = d (L m y) := fun m y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | tmul c v => simp [L, tensorD]
  have hP : ∀ (θ : Fin (n + 1) → Fin (n + 2)) (y : k ⊗[k] PolynomialForm k (n + 1)),
      L n (LinearMap.lTensor k (pullback θ).toLinearMap y) = pullback θ (L (n + 1) y) :=
    fun θ y => by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | tmul c v => simp [L]
  obtain ⟨a, y, -, hy, e⟩ := exists_class_add_boundary (p := LinearMap.id) (dS := (0 : k →ₗ[k] k))
    (fun _ => rfl) (fun _ => by simp) (fun _ => rfl) hf (by simp [tensorD, hdw])
  obtain ⟨v, hv₀, hv⟩ := exists_faceZero_preimage k hy
  let W : PolynomialForm k (n + 1) := formPart (n + 1) (-2) (d (L (n + 1) v))
  have hW : W ∈ deg k (n + 1) (-2) := formPart_mem _ _ _
  have hdW : d W = 0 := by
    rw [d_formPart, d_d, map_zero]
  have e' : w = a • relativeClass k n + d (L n y) := by
    have h := congrArg (L n) e
    rw [map_add, hD, TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul] at h
    exact h
  have hface : ∀ j : Fin (n + 2), pullback j.succAbove W =
      if j = 0 then formPart n (-2) (d (L n y)) else 0 := fun j => by
    refine (pullback_formPart (SimplexCategory.δ j) _ _).trans ?_
    show formPart n (-2) (pullback j.succAbove (d (L (n + 1) v))) = _
    rw [pullback_d, ← hP]
    split_ifs with h
    · subst h
      rw [hv₀]
    · rw [hv j h, map_zero, map_zero, map_zero]
  have hparts : w = formPart n (-2) (a • relativeClass k n) + formPart n (-2) (d (L n y)) := by
    rw [← map_add, ← e', formPart_of_mem hw, if_pos rfl]
  have hclass : formPart n (-2) (a • relativeClass k n) = 0 := by
    rw [formPart_of_mem (Submodule.smul_mem _ a (relativeClass_mem k n))]
    split_ifs with hn
    · obtain rfl : n = 2 := by omega
      suffices ha : a = 0 by rw [ha, zero_smul]
      have h₁ := hl' W hW hdW
      rw [hface, hface, hface, hface, if_pos rfl, if_neg (by decide), if_neg (by decide),
        if_neg (by decide), map_zero, sub_zero, add_zero, sub_zero] at h₁
      rw [formPart_of_mem (Submodule.smul_mem _ a (relativeClass_mem k 2)), if_pos hn] at hparts
      have h₃ := hlw (𝟙 _)
      have h₄ : pullback (SimplexCategory.Hom.toOrderHom (𝟙 (⦋2⦌ : SimplexCategory))) w = w := by
        show pullback id w = w
        rw [pullback_id]
        rfl
      rw [h₄, hparts, map_add, h₁, add_zero, map_smul, ← pairForm_one_two, map_smul, hl] at h₃
      have h2 : (2 : k) ≠ 0 := by
        simpa using (map_ne_zero (algebraMap ℚ k)).2 (two_ne_zero (α := ℚ))
      exact (mul_eq_zero.1 (by simpa [mul_comm] using h₃)).resolve_right h2
    · rfl
  refine ⟨W, hW, hdW, ?_, fun j hj => (hface j).trans (if_neg hj)⟩
  rw [hface, if_pos rfl]
  exact ((hparts.trans (congrArg (· + _) hclass)).trans (zero_add _)).symm

end DerivedGeometry.PolynomialForm

end
