import Canon.Lemmas.DerivedGeometry.AnimatedDG.DegreeSign
import Canon.Lemmas.DerivedGeometry.AnimatedDG.FormsTensorContraction
import Canon.Lemmas.DerivedGeometry.AnimatedDG.FormsWeights

/-!
# Forms with coefficients in a complex relative to the boundary of the simplex

The forms on `Δⁿ` with coefficients in a complex that vanish on the boundary have the homology of
the complex shifted by `n`. A class of degree `-n` generating it is defined by recursion: the class
of `Δⁿ` extends by weighted degeneracies to a form on `Δⁿ⁺¹` that vanishes on the faces other than
the face `0`, and the differential of that form is the class of `Δⁿ⁺¹`.

* `DerivedGeometry.PolynomialForm.relativeClass`, `DerivedGeometry.PolynomialForm.relativeLift`.
* `DerivedGeometry.PolynomialForm.exists_class_add_boundary`: every cycle is a multiple of the
  class plus a boundary, relative to the boundary of the simplex.
* `DerivedGeometry.PolynomialForm.exists_primitive_of_class`: only exact multiples bound.
-/

universe u

open CategoryTheory Simplicial Opposite TensorProduct DirectSum

noncomputable section

namespace DerivedGeometry.PolynomialForm

section classes

variable (k : Type u) [CommRing k]

/-- An element vanishing on the boundary is the face `0` of one vanishing on the other faces. -/
theorem exists_faceZero_preimage {S : Type u} [AddCommGroup S] [Module k S] {n : ℕ}
    {z : S ⊗[k] PolynomialForm k n} (hz : HasNoFaces (A := formsTensor k S) z) :
    ∃ v : S ⊗[k] PolynomialForm k (n + 1),
      LinearMap.lTensor S (pullback (k := k) (Fin.succAbove 0)).toLinearMap v = z ∧
        ∀ j : Fin (n + 2), j ≠ 0 →
          LinearMap.lTensor S (pullback (k := k) j.succAbove).toLinearMap v = 0 :=
  ⟨(formsTensorWeights k S).cap (A := formsTensor k S) z,
    ((formsTensorWeights k S).δ_cap (A := formsTensor k S) hz.δ_σ 0).trans (if_pos rfl),
    fun j hj => ((formsTensorWeights k S).δ_cap (A := formsTensor k S) hz.δ_σ j).trans (if_neg hj)⟩

/-- A form of degree `-n` on `Δⁿ⁺¹` made from one on `Δⁿ` by weighted degeneracies. -/
def faceZeroExtension {n : ℕ} (w : PolynomialForm k n) : PolynomialForm k (n + 1) :=
  let y : k ⊗[k] PolynomialForm k (n + 1) :=
    (formsTensorWeights k k).cap (A := formsTensor k k) ((1 : k) ⊗ₜ[k] w)
  let P : CommDGAlgCat.{u} k := (polynomialForms k).obj (op ⦋n + 1⦌)
  (decompose P.obj.deg (TensorProduct.lid k (PolynomialForm k (n + 1)) y) (-(n : ℤ))).1

theorem pullback_faceZeroExtension {n : ℕ} {w : PolynomialForm k n}
    (hw : w ∈ deg k n (-(n : ℤ))) (hf : HasNoFaces (A := formsTensor k k) ((1 : k) ⊗ₜ[k] w))
    (j : Fin (n + 2)) :
    pullback j.succAbove (faceZeroExtension k w) = if j = 0 then w else 0 := by
  let y : k ⊗[k] PolynomialForm k (n + 1) :=
    (formsTensorWeights k k).cap (A := formsTensor k k) ((1 : k) ⊗ₜ[k] w)
  have he : pullback j.succAbove (TensorProduct.lid k _ y) = if j = 0 then w else 0 := by
    have h : LinearMap.lTensor k (pullback j.succAbove).toLinearMap y =
        (if j = 0 then (1 : k) ⊗ₜ[k] w else 0 : k ⊗[k] PolynomialForm k n) :=
      (formsTensorWeights k k).δ_cap (A := formsTensor k k) hf.δ_σ j
    have h' := congrArg (TensorProduct.lid k (PolynomialForm k n)) h
    refine Eq.trans ?_ (h'.trans (by split_ifs <;> simp))
    generalize y = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c v => simp
    | add a b ha hb => simp [ha, hb]
  let P := fun l : ℕ => (polynomialForms k).obj (op ⦋l⦌)
  refine (CommDGAlgCat.map_decompose ((polynomialForms k).map (SimplexCategory.δ j).op)
    (TensorProduct.lid k (PolynomialForm k (n + 1)) y) _).trans ?_
  refine (congrArg (fun z => (decompose (P n).obj.deg z (-(n : ℤ))).1) he).trans ?_
  by_cases hj : j = 0
  · rw [if_pos hj]
    exact decompose_of_mem_same _ hw
  · rw [if_neg hj]
    show (decompose (P n).obj.deg (0 : (P n).obj.carrier) (-(n : ℤ))).1 = 0
    rw [decompose_zero]
    rfl

/-- The class of `Δⁿ` relative to its boundary. -/
def relativeClass (n : ℕ) : PolynomialForm k n :=
  Nat.rec (motive := fun n => PolynomialForm k n) 1 (fun _ w => d (faceZeroExtension k w)) n

/-- A form on `Δⁿ⁺¹` that is the class on the face `0` and vanishes on the others. -/
def relativeLift (n : ℕ) : PolynomialForm k (n + 1) :=
  faceZeroExtension k (relativeClass k n)

@[simp]
theorem relativeClass_zero : relativeClass k 0 = 1 :=
  rfl

@[simp]
theorem d_relativeLift (n : ℕ) : d (relativeLift k n) = relativeClass k (n + 1) :=
  rfl

theorem relativeLift_mem (n : ℕ) : relativeLift k n ∈ deg k (n + 1) (-(n : ℤ)) :=
  SetLike.coe_mem _

theorem relativeClass_mem (n : ℕ) : relativeClass k n ∈ deg k n (-(n : ℤ)) := by
  induction n with
  | zero =>
    let P : CommDGAlgCat.{u} k := (polynomialForms k).obj (op ⦋0⦌)
    show (1 : P.obj.carrier) ∈ P.obj.deg 0
    exact SetLike.one_mem_graded P.obj.deg
  | succ n _ =>
    rw [Nat.cast_succ, neg_add, ← sub_eq_add_neg, ← d_relativeLift]
    exact ((polynomialForms k).obj (op ⦋n + 1⦌)).obj.d_mem (relativeLift_mem k n)

theorem d_relativeClass (n : ℕ) : d (relativeClass k n) = 0 := by
  cases n with
  | zero =>
    rw [relativeClass_zero, ← map_one (algebraMap (MvPolynomial (Fin 0) k) (PolynomialForm k 0)),
      d_algebraMap, gradient_one, map_zero]
  | succ n => exact d_d _

theorem hasNoFaces_relativeClass (n : ℕ) :
    HasNoFaces (A := formsTensor k k) ((1 : k) ⊗ₜ[k] relativeClass k n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    intro (j : Fin (n + 2))
    show LinearMap.lTensor k (pullback j.succAbove).toLinearMap (_ ⊗ₜ[k] _) = 0
    rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, ← d_relativeLift, pullback_d,
      relativeLift, pullback_faceZeroExtension k (relativeClass_mem k n) ih]
    split_ifs <;> simp [d_relativeClass]

theorem pullback_zero_relativeLift (n : ℕ) :
    pullback (Fin.succAbove 0) (relativeLift k n) = relativeClass k n :=
  (pullback_faceZeroExtension k (relativeClass_mem k n) (hasNoFaces_relativeClass k n) 0).trans
    (if_pos rfl)

theorem pullback_relativeLift_of_ne {n : ℕ} {j : Fin (n + 2)} (hj : j ≠ 0) :
    pullback j.succAbove (relativeLift k n) = 0 :=
  (pullback_faceZeroExtension k (relativeClass_mem k n) (hasNoFaces_relativeClass k n) j).trans
    (if_neg hj)

/-- The class vanishes on the boundary. -/
theorem pullback_relativeClass (n : ℕ) (j : Fin (n + 2)) :
    pullback j.succAbove (relativeClass k (n + 1)) = 0 := by
  rw [← d_relativeLift, pullback_d]
  by_cases h : j = 0
  · rw [h, pullback_zero_relativeLift, d_relativeClass]
  · rw [pullback_relativeLift_of_ne k h, map_zero]

/-- A multiple of the class vanishes on the boundary. -/
theorem hasNoFaces_tmul_relativeClass {S : Type u} [AddCommGroup S] [Module k S] (a : S)
    (n : ℕ) : HasNoFaces (A := formsTensor k S) (a ⊗ₜ[k] relativeClass k n) := by
  cases n with
  | zero => trivial
  | succ n =>
    intro (j : Fin (n + 2))
    show LinearMap.lTensor S (pullback j.succAbove).toLinearMap (a ⊗ₜ[k] _) = 0
    rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, pullback_relativeClass,
      TensorProduct.tmul_zero]

end classes

variable {k : Type u} [CommRing k] {S : Type u} [AddCommGroup S] [Module k S]
  {p dS : S →ₗ[k] S}

/-- The face `0` of a form that vanishes on the other faces vanishes on the boundary. -/
theorem hasNoFaces_face_zero {n : ℕ} {y : S ⊗[k] PolynomialForm k (n + 1)}
    (hy : ∀ j : Fin (n + 2), j ≠ 0 →
      LinearMap.lTensor S (pullback (k := k) j.succAbove).toLinearMap y = 0) :
    HasNoFaces (A := formsTensor k S)
      (LinearMap.lTensor S (pullback (k := k) (Fin.succAbove 0)).toLinearMap y) := by
  cases n with
  | zero => trivial
  | succ m =>
    intro l
    refine (isSphere_faces (A := formsTensor k S) y 0 l (Fin.zero_le l)).symm.trans ?_
    show LinearMap.lTensor S _
      (LinearMap.lTensor S (pullback (k := k) l.succ.succAbove).toLinearMap y) = 0
    rw [hy _ (Fin.succ_ne_zero l), map_zero]

variable [Algebra ℚ k]

/-- Relative to the boundary every cycle is a multiple of the class plus a boundary. -/
theorem exists_class_add_boundary (hp : ∀ a, p (p a) = a) (hpd : ∀ a, p (dS a) = -dS (p a))
    (hd : ∀ a, dS (dS a) = 0) {n : ℕ} {x : S ⊗[k] PolynomialForm k n}
    (hx : HasNoFaces (A := formsTensor k S) x) (hdx : tensorD p dS x = 0) :
    ∃ (a : S) (y : S ⊗[k] PolynomialForm k n), dS a = 0 ∧ HasNoFaces (A := formsTensor k S) y ∧
      x = a ⊗ₜ[k] relativeClass k n + tensorD p dS y := by
  induction n with
  | zero =>
    obtain ⟨a, y, ha, e⟩ := exists_cycle_add_boundary hp hpd hd hdx
    exact ⟨a, y, ha, trivial, by rw [relativeClass_zero]; exact e⟩
  | succ n ih =>
    let face (j : Fin (n + 2)) := LinearMap.lTensor S (pullback (k := k) j.succAbove).toLinearMap
    obtain ⟨y, hy, rfl⟩ := exists_horn_kernel_primitive hp hpd hd 0 (fun j _ => hx j) hdx
    obtain ⟨a, w, ha, hw, e⟩ := ih (x := face 0 y) (hasNoFaces_face_zero hy)
      (by rw [← lTensor_pullback_tensorD]; exact hx 0)
    obtain ⟨v, hv₀, hv⟩ := exists_faceZero_preimage k hw
    refine ⟨p a, y - a ⊗ₜ[k] relativeLift k n - tensorD p dS v, ?_, fun (j : Fin (n + 2)) => ?_, ?_⟩
    · rw [← neg_eq_zero, ← hpd, ha, map_zero]
    · show face j _ = 0
      rw [map_sub, map_sub, lTensor_pullback_tensorD]
      simp only [face, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
      by_cases h : j = 0
      · subst h
        rw [pullback_zero_relativeLift, hv₀]
        exact sub_eq_zero.2 (sub_eq_iff_eq_add'.2 e)
      · rw [pullback_relativeLift_of_ne k h, hv j h, hy j h]
        simp
    · rw [map_sub, map_sub, tensorD_tensorD hp hpd hd, tensorD_tmul, ha, TensorProduct.zero_tmul,
        zero_add, d_relativeLift]
      abel

/-- Relative to the boundary only exact multiples of the class are boundaries. -/
theorem exists_primitive_of_class (hp : ∀ a, p (p a) = a) (hpd : ∀ a, p (dS a) = -dS (p a))
    (hd : ∀ a, dS (dS a) = 0) {n : ℕ} {a : S} (ha : dS a = 0) {y : S ⊗[k] PolynomialForm k n}
    (hy : HasNoFaces (A := formsTensor k S) y)
    (e : a ⊗ₜ[k] relativeClass k n = tensorD p dS y) : ∃ b : S, a = dS b := by
  induction n generalizing a with
  | zero => exact exists_primitive_of_tmul_one (p := p) (by rwa [relativeClass_zero] at e)
  | succ n ih =>
    have hpa : dS (p a) = 0 := by rw [← neg_eq_zero, ← hpd, ha, map_zero]
    obtain ⟨u, hu, eu⟩ := exists_horn_kernel_primitive hp hpd hd 0
      (x := p a ⊗ₜ[k] relativeLift k n - y)
      (fun j hj => by
        rw [map_sub, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
          pullback_relativeLift_of_ne k hj, TensorProduct.tmul_zero, zero_sub, neg_eq_zero]
        exact hy j)
      (by rw [map_sub, ← e, tensorD_tmul, hpa, hp, d_relativeLift, TensorProduct.zero_tmul,
        zero_add, sub_self])
    obtain ⟨b, hb⟩ := ih hpa (hasNoFaces_face_zero hu) (by
      rw [← lTensor_pullback_tensorD, ← eu, map_sub, LinearMap.lTensor_tmul,
        AlgHom.toLinearMap_apply, pullback_zero_relativeLift,
        show LinearMap.lTensor S (pullback (k := k) (Fin.succAbove 0)).toLinearMap y = 0 from hy 0,
        sub_zero])
    exact ⟨-p b, by rw [← hp a, hb, hpd, map_neg]⟩

end DerivedGeometry.PolynomialForm
