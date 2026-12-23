import Canon.Lemmas.ComplementaryLemmas.CameralPresentation.MatrixPoints
import Canon.Lemmas.ComplementaryLemmas.HiggsForms.Coordinate

/-!
# Matrices of forms

On a scheme with a coordinate `x` the `1`-forms with values in the Lie algebra of `GL₂` are the
matrices `m dx`, given by the near points `1 + m dx` of `GL₂`.

## Main definitions

* `ComplementaryLemmas.CameralPresentation.matrixForm`: the form `m dx`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj MatrixGroups

namespace ComplementaryLemmas.CameralPresentation

open HiggsForms

variable {k : Type u} [CommRing k] {S : Scheme.{u}} {p : Spec (.of k) ⟶ S}
  {x : Γ(Spec (.of k), ⊤)} {T T' : Over (Spec (.of k))}

variable (p x) in
/-- The matrix `1 + m dx` on the near points over `T`. -/
def nearMatrix (m : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) :
    Matrix (Fin 2) (Fin 2) Γ((T ⊗ nearPoints p).left, ⊤) :=
  1 + pullFunctions (snd T (nearPoints p)) (dx p x) • m.map (pullFunctions (fst T (nearPoints p)))

theorem nearMatrix_apply (m : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) (i j : Fin 2) :
    nearMatrix p x m i j =
      nearFunction p x ((1 : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) i j) (m i j) := by
  have h : (1 : Matrix (Fin 2) (Fin 2) Γ((T ⊗ nearPoints p).left, ⊤)) i j =
      pullFunctions (fst T (nearPoints p)) ((1 : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) i j) := by
    rw [Matrix.one_apply, Matrix.one_apply, apply_ite (pullFunctions _), map_one, map_zero]
  rw [nearMatrix, Matrix.add_apply, h, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

variable (hx : IsCoordinate p x)
include hx

theorem nearMatrix_mul (m n : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) :
    nearMatrix p x m * nearMatrix p x n = nearMatrix p x (m + n) := by
  have h : pullFunctions (snd T (nearPoints p)) (dx p x) *
    pullFunctions (snd T (nearPoints p)) (dx p x) = 0 := hx.snd_dx_mul_self
  rw [nearMatrix, nearMatrix, nearMatrix, mul_add, mul_one, add_mul, one_mul, smul_mul_smul_comm, h,
    zero_smul, add_zero, Matrix.map_add _ (map_add _), smul_add, add_assoc]

omit hx in
theorem nearMatrix_zero : nearMatrix p x (0 : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) = 1 := by
  rw [nearMatrix, Matrix.map_zero _ (map_zero _), smul_zero, add_zero]

/-- The form `m dx` on `T` with values in the Lie algebra of `GL₂`. -/
def matrixForm (m : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) : T ⊗ nearPoints p ⟶ generalLinear k :=
  ofGL ⟨nearMatrix p x m, nearMatrix p x (-m),
    by rw [nearMatrix_mul hx, add_neg_cancel, nearMatrix_zero],
    by rw [nearMatrix_mul hx, neg_add_cancel, nearMatrix_zero]⟩

theorem toGL_matrixForm (m : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) :
    (toGL (matrixForm hx m)).1 = nearMatrix p x m := by
  rw [matrixForm, toGL_ofGL]

theorem toGL_lift_matrixForm (g : T' ⟶ T) (e : T' ⟶ nearPoints p)
    (m : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) : (toGL (lift g e ≫ matrixForm hx m)).1 =
      1 + pullFunctions e (dx p x) • m.map (pullFunctions g) := by
  have h1 (a : Γ(T.left, ⊤)) : pullFunctions (lift g e) (pullFunctions (fst _ _) a) =
      pullFunctions g a := appTop_lift_fst g e a
  have h2 : pullFunctions (lift g e) (pullFunctions (snd T (nearPoints p)) (dx p x)) =
      pullFunctions e (dx p x) := by
    rw [← RingHom.comp_apply, ← pullFunctions_comp, lift_snd]
  rw [toGL_comp]
  ext i j
  change pullFunctions (lift g e) ((toGL (matrixForm hx m)).1 i j) = _
  rw [toGL_matrixForm, nearMatrix]
  simp [Matrix.one_apply, apply_ite, h1, h2]

theorem matrixForm_mem (m : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) :
    matrixForm hx m ∈ lieForms p (generalLinear k) T := by
  intro e he
  apply toGL_injective
  apply Units.ext
  have h : pullFunctions e (dx p x) = 0 := appTop_dx_eq_zero e he
  rw [toGL_lift_matrixForm, h, zero_smul, add_zero, toGL_one]
  rfl

variable (T) in
theorem bijective_matrixForm : Function.Bijective fun m =>
    (⟨matrixForm hx m, matrixForm_mem hx m⟩ : lieForms p (generalLinear k) T) := by
  refine ⟨fun m n h => ?_, fun ⟨y, hy⟩ => ?_⟩
  · ext i j
    have h1 := congrArg (fun y => (toGL y.1).1 i j) h
    simp only [toGL_matrixForm, nearMatrix_apply] at h1
    exact congrArg Prod.snd ((hx.bijective_nearFunction T).1 (a₁ := (_, m i j)) (a₂ := (_, n i j)) h1)
  · choose f hf using fun i j => (hx.bijective_nearFunction T).2 ((toGL y).1 i j)
    obtain ⟨e, he⟩ := exists_diagonalPoint p T
    have h1 (i j) : (f i j).1 = (1 : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) i j := by
      have h := congrArg (fun y => (toGL y).1 i j) (hy e he)
      simp only [toGL_comp, toGL_one] at h
      refine Eq.trans ?_ h
      change _ = (lift (𝟙 T) e).left.appTop ((toGL y).1 i j)
      rw [← hf, appTop_lift_nearFunction, appTop_dx_eq_zero e he, mul_zero, add_zero]
      rfl
    refine ⟨.of fun i j => (f i j).2, Subtype.ext (toGL_injective (Units.ext ?_))⟩
    ext i j
    refine (congrFun (congrFun (toGL_matrixForm hx _) i) j).trans ?_
    rw [nearMatrix_apply, ← h1, ← hf]
    rfl

theorem matrixForm_add (m n : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) :
    matrixForm hx (m + n) = matrixForm hx m * matrixForm hx n := by
  apply toGL_injective
  apply Units.ext
  rw [toGL_matrixForm, toGL_mul, Units.val_mul, toGL_matrixForm, toGL_matrixForm,
    nearMatrix_mul hx]

theorem whiskerRight_matrixForm (h : T' ⟶ T) (m : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) :
    h ▷ nearPoints p ≫ matrixForm hx m = matrixForm hx (m.map (pullFunctions h)) := by
  apply toGL_injective
  apply Units.ext
  have e : h ▷ nearPoints p = lift (fst T' (nearPoints p) ≫ h) (snd _ _) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [e, toGL_lift_matrixForm, toGL_matrixForm, nearMatrix, Matrix.map_map, pullFunctions_comp]
  rfl

theorem lift_scaling_matrixForm {l : Γ(T.left, ⊤)} {s : T ⊗ nearPoints p ⟶ nearPoints p}
    (hs : IsScaling p l s) (m : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) :
    lift (fst T (nearPoints p)) s ≫ matrixForm hx m = matrixForm hx (l • m) := by
  apply toGL_injective
  apply Units.ext
  have h : pullFunctions s (dx p x) = pullFunctions (fst T (nearPoints p)) l *
    pullFunctions (snd T (nearPoints p)) (dx p x) := appTop_dx_of_isScaling hs
  rw [toGL_lift_matrixForm, toGL_matrixForm, nearMatrix, h]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
  ring

theorem mul_matrixForm_mul_inv (g : T ⟶ generalLinear k)
    (m : Matrix (Fin 2) (Fin 2) Γ(T.left, ⊤)) :
    (fst T (nearPoints p) ≫ g) * matrixForm hx m * (fst T (nearPoints p) ≫ g)⁻¹ =
      matrixForm hx ((toGL g).1 * m * ((toGL g)⁻¹).1) := by
  apply toGL_injective
  apply Units.ext
  have h1 : (toGL (fst T (nearPoints p) ≫ g)).1 * ((toGL (fst T (nearPoints p) ≫ g))⁻¹).1 = 1 :=
    Units.mul_inv _
  have h2 : (toGL (fst T (nearPoints p) ≫ g)).1 =
      (toGL g).1.map (pullFunctions (fst T (nearPoints p))) := by
    rw [toGL_comp]
    rfl
  have h3 : ((toGL (fst T (nearPoints p) ≫ g))⁻¹).1 =
      ((toGL g)⁻¹).1.map (pullFunctions (fst T (nearPoints p))) := by
    rw [toGL_comp, ← map_inv]
    rfl
  rw [toGL_mul, toGL_mul, toGL_inv, Units.val_mul, Units.val_mul, toGL_matrixForm, toGL_matrixForm,
    nearMatrix, mul_add, mul_one, add_mul, h1, h2, h3, nearMatrix, mul_smul_comm, smul_mul_assoc,
    Matrix.map_mul, Matrix.map_mul]

end ComplementaryLemmas.CameralPresentation
