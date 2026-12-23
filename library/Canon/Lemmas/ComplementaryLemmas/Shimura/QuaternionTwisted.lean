import Canon.Lemmas.ComplementaryLemmas.Shimura.QuaternionSplit
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The quaternions as a twisted centralizer

Let `L` be the extension of a ring by a primitive third root of unity `ω`, with its automorphism
`σ`. The matrices `x` over `L` with `δ σ(x) = x δ` for `δ = (0, -2; 1, 0)` are the Hamilton
quaternions.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGroup TensorProduct
open scoped Quaternion

namespace ComplementaryLemmas.QuaternionGroup

section Basis

variable {B : Type*} [CommRing B] {w t : B}

/-- Quaternions among the matrices over a ring with a root `w` of `w² + w + 1` and `3 t = 1`. -/
def cubicBasis (hw : w ^ 2 + w + 1 = 0) (ht : 3 * t = 1) :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) B) (-1 : B) 0 (-1) where
  i := t • !![2 * w + 1, -4 - 2 * w; 1 - w, -1 - 2 * w]
  j := t • !![2 * w + 1, 2 - 2 * w; -2 - w, -1 - 2 * w]
  k := t • !![2 * w + 1, 4 * w + 2; 2 * w + 1, -1 - 2 * w]
  i_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination 6 * t ^ 2 * hw - (3 * t + 1) * ht
    · ring
    · ring
    · linear_combination 6 * t ^ 2 * hw - (3 * t + 1) * ht
  j_mul_j := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination 6 * t ^ 2 * hw - (3 * t + 1) * ht
    · ring
    · ring
    · linear_combination 6 * t ^ 2 * hw - (3 * t + 1) * ht
  i_mul_j := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination 6 * t ^ 2 * hw + t * (2 * w + 1) * ht
    · linear_combination t * (4 * w + 2) * ht
    · linear_combination t * (2 * w + 1) * ht
    · linear_combination 6 * t ^ 2 * hw - t * (2 * w + 1) * ht
  j_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination 6 * t ^ 2 * hw - t * (2 * w + 1) * ht
    · linear_combination -t * (4 * w + 2) * ht
    · linear_combination -t * (2 * w + 1) * ht
    · linear_combination 6 * t ^ 2 * hw + t * (2 * w + 1) * ht

/-- The matrix of a quaternion for a root of `w² + w + 1`. -/
theorem liftHom_cubicBasis (hw : w ^ 2 + w + 1 = 0) (ht : 3 * t = 1) (x : ℍ[B]) :
    (cubicBasis hw ht).liftHom x =
      !![x.re + t * (2 * w + 1) * (x.imI + x.imJ + x.imK),
          -2 * t * ((2 + w) * x.imI + (w - 1) * x.imJ - (2 * w + 1) * x.imK);
        t * ((1 - w) * x.imI - (2 + w) * x.imJ + (2 * w + 1) * x.imK),
          x.re - t * (2 * w + 1) * (x.imI + x.imJ + x.imK)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift, cubicBasis,
      Matrix.algebraMap_matrix_apply] <;> ring

end Basis

/-- The matrices `M` with `δ s(M) = M δ`, for `δ = (0, -2; 1, 0)` and an involution `s`. -/
theorem twisted_iff {B : Type*} [CommRing B] {s : B →+* B} (hs : ∀ z, s (s z) = z)
    (M : Matrix (Fin 2) (Fin 2) B) : !![0, -2; 1, 0] * M.map s = M * !![0, -2; 1, 0] ↔
      M 0 1 = -2 * s (M 1 0) ∧ M 1 1 = s (M 0 0) := by
  constructor
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
    exact ⟨by rw [← h0]; ring, h1.symm⟩
  · rintro ⟨h0, h1⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1, hs]
    · exact mul_comm _ _
    · rw [map_ofNat, mul_comm]

section Tensor

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {a b : k}

/-- The elements of `L ⊗ A` for a quadratic extension `L`. -/
theorem exists_eq_add (z : QuadraticAlgebra k a b ⊗[k] A) :
    ∃ x y : A, z = 1 ⊗ₜ x + QuadraticAlgebra.omega ⊗ₜ y := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul l c =>
    refine ⟨l.re • c, l.im • c, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | add z z' hz hz' =>
    obtain ⟨x, y, rfl⟩ := hz
    obtain ⟨x', y', rfl⟩ := hz'
    exact ⟨x + x', y + y', by simp only [TensorProduct.tmul_add]; abel⟩

/-- The coordinates of an element of `L ⊗ A` are determined by it. -/
theorem eq_and_eq_of_add_eq {x y x' y' : A}
    (h : (1 ⊗ₜ x + QuadraticAlgebra.omega ⊗ₜ y : QuadraticAlgebra k a b ⊗[k] A) =
      1 ⊗ₜ x' + QuadraticAlgebra.omega ⊗ₜ y') : x = x' ∧ y = y' := by
  have hr := congrArg (TensorProduct.lid k A ∘ (QuadraticAlgebra.reₗ a b).rTensor A) h
  have hi := congrArg (TensorProduct.lid k A ∘ (QuadraticAlgebra.imₗ a b).rTensor A) h
  simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at hr hi
  exact ⟨hr, hi⟩

end Tensor

section Twisted

variable (k : Type u) [CommRing k]

/-- The extension of `k` by a third root of unity. -/
abbrev Cubic : Type u := QuadraticAlgebra k (-1) (-1)

/-- The automorphism `ω ↦ -1 - ω`. -/
def conjugation : Cubic k ≃ₐ[k] Cubic k where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' := star_mul'
  map_add' := star_add
  commutes' r := by ext <;> simp

variable {k}

/-- The matrix `(0, -2; 1, 0)`. -/
def uniformizer {c : k} (hc : 2 * c = 1) (B : Type*) [CommRing B] [Algebra k B] :
    GL (Fin 2) B where
  val := !![0, -2; 1, 0]
  inv := !![0, 1; -algebraMap k B c, 0]
  val_inv := by
    have h : 2 * algebraMap k B c = 1 := by
      rw [← map_ofNat (algebraMap k B) 2, ← map_mul, hc, map_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h]
  inv_val := by
    have h : 2 * algebraMap k B c = 1 := by
      rw [← map_ofNat (algebraMap k B) 2, ← map_mul, hc, map_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm, h]

variable {c : k} (hc : 2 * c = 1) (A : CommAlgCat.{u} k)

/-- The involution of the coefficients. -/
def tensorConj : Cubic k ⊗[k] A →+* Cubic k ⊗[k] A :=
  (Algebra.TensorProduct.map (conjugation k).toAlgHom (AlgHom.id k A)).toRingHom

theorem tensorConj_tensorConj (z : Cubic k ⊗[k] A) : tensorConj A (tensorConj A z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul l a =>
    change star (star l) ⊗ₜ a = _
    rw [star_star]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']

theorem mem_twistedCentralizerSubgroup_iff (x : GL (Fin 2) (Cubic k ⊗[k] A)) :
    x ∈ twistedCentralizerSubgroup (Cubic k) (generalLinearFin 2) (conjugation k)
      (uniformizer hc (Cubic k)) A ↔ x.1 0 1 = -2 * tensorConj A (x.1 1 0) ∧
        x.1 1 1 = tensorConj A (x.1 0 0) := by
  let d : GL (Fin 2) (Cubic k ⊗[k] A) := Matrix.GeneralLinearGroup.map
    (Algebra.TensorProduct.includeLeft : Cubic k →ₐ[k] Cubic k ⊗[k] A).toRingHom
      (uniformizer hc (Cubic k))
  let y : GL (Fin 2) (Cubic k ⊗[k] A) := Matrix.GeneralLinearGroup.map (tensorConj A) x
  have hd : d.1 = !![0, -2; 1, 0] := by
    ext i j
    let f := (Algebra.TensorProduct.includeLeft : Cubic k →ₐ[k] Cubic k ⊗[k] A).toRingHom
    fin_cases i <;> fin_cases j
    · exact map_zero f
    · exact (map_neg f 2).trans (congrArg _ (map_ofNat f 2))
    · exact map_one f
    · exact map_zero f
  change x⁻¹ * d * y = d ↔ _
  rw [← twisted_iff (tensorConj_tensorConj A), mul_assoc, inv_mul_eq_iff_eq_mul, Units.ext_iff,
    Units.val_mul, Units.val_mul, hd]
  rfl

/-- The third root of unity in `L ⊗ A`. -/
def root : Cubic k ⊗[k] A := QuadraticAlgebra.omega ⊗ₜ 1

/-- The coefficients in `L ⊗ A`. -/
def incl : A →ₐ[k] Cubic k ⊗[k] A := Algebra.TensorProduct.includeRight

theorem omega_sq : (QuadraticAlgebra.omega : Cubic k) ^ 2 + QuadraticAlgebra.omega + 1 = 0 := by
  rw [sq]
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem root_sq : root A ^ 2 + root A + 1 = 0 := by
  rw [root, Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.one_def, ← add_tmul,
    ← add_tmul, omega_sq, zero_tmul]

theorem root_mul_incl (a : A) : root A * incl A a = QuadraticAlgebra.omega ⊗ₜ a := by
  rw [root, incl, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]

theorem tensorConj_root : tensorConj A (root A) = -1 - root A := by
  have h : star (QuadraticAlgebra.omega : Cubic k) = -1 - QuadraticAlgebra.omega := by
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  change star QuadraticAlgebra.omega ⊗ₜ 1 = _
  rw [h, sub_tmul, neg_tmul, root, Algebra.TensorProduct.one_def]

theorem tensorConj_incl (a : A) : tensorConj A (incl A a) = incl A a := by
  change star 1 ⊗ₜ a = _
  rw [star_one]
  rfl

variable {t : k} (ht : 3 * t = 1)

/-- The quaternions over `A` as matrices over `L ⊗ A`. -/
def twistedHom : ℍ[A] →+* Matrix (Fin 2) (Fin 2) (Cubic k ⊗[k] A) :=
  (cubicBasis (root_sq A) (t := incl A (algebraMap k A t)) (by
    rw [← map_ofNat (incl A) 3, ← map_mul, ← map_ofNat (algebraMap k A) 3, ← map_mul, ht, map_one,
      map_one])).liftHom.toRingHom.comp (map (incl A).toRingHom)

theorem twistedHom_apply (x : ℍ[A]) : twistedHom A ht x =
    !![incl A x.re + incl A (algebraMap k A t) * (2 * root A + 1) *
          (incl A x.imI + incl A x.imJ + incl A x.imK),
        -2 * incl A (algebraMap k A t) * ((2 + root A) * incl A x.imI +
          (root A - 1) * incl A x.imJ - (2 * root A + 1) * incl A x.imK);
      incl A (algebraMap k A t) * ((1 - root A) * incl A x.imI -
          (2 + root A) * incl A x.imJ + (2 * root A + 1) * incl A x.imK),
        incl A x.re - incl A (algebraMap k A t) * (2 * root A + 1) *
          (incl A x.imI + incl A x.imJ + incl A x.imK)] :=
  liftHom_cubicBasis _ _ _

/-- The matrices of the quaternions lie in the twisted centralizer. -/
theorem tensorConj_twistedHom (x : ℍ[A]) :
    twistedHom A ht x 0 1 = -2 * tensorConj A (twistedHom A ht x 1 0) ∧
      twistedHom A ht x 1 1 = tensorConj A (twistedHom A ht x 0 0) := by
  rw [twistedHom_apply]
  constructor <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
      map_mul, map_add, map_sub, map_one, map_ofNat, tensorConj_root, tensorConj_incl,
      Matrix.cons_val_fin_one] <;>
    ring

/-- The first column of the matrix of a quaternion. -/
theorem twistedHom_apply_zero (x : ℍ[A]) :
    twistedHom A ht x 0 0 = incl A (x.re + algebraMap k A t * (x.imI + x.imJ + x.imK)) +
        root A * incl A (2 * algebraMap k A t * (x.imI + x.imJ + x.imK)) ∧
      twistedHom A ht x 1 0 = incl A (algebraMap k A t * (x.imI - 2 * x.imJ + x.imK)) +
          root A * incl A (algebraMap k A t * (2 * x.imK - x.imI - x.imJ)) := by
  rw [twistedHom_apply]
  constructor <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
      map_mul, map_add, map_sub, map_ofNat, Matrix.cons_val_fin_one] <;>
    ring

/-- The coordinates of an element of `L ⊗ A`. -/
theorem incl_add_root_mul_incl {x y x' y' : A}
    (h : incl A x + root A * incl A y = incl A x' + root A * incl A y') : x = x' ∧ y = y' := by
  rw [root_mul_incl, root_mul_incl] at h
  exact eq_and_eq_of_add_eq h

include hc in
/-- A quaternion is determined by its matrix. -/
theorem injective_twistedHom : Function.Injective (twistedHom A ht) := by
  have hc' : 2 * algebraMap k A c = 1 := by
    rw [← map_ofNat (algebraMap k A) 2, ← map_mul, hc, map_one]
  have ht' : 3 * algebraMap k A t = 1 := by
    rw [← map_ofNat (algebraMap k A) 3, ← map_mul, ht, map_one]
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨h2, h3⟩ := incl_add_root_mul_incl A (x := 0) (y := 0) (by
    rw [← (twistedHom_apply_zero A ht x).1, hx, map_zero, mul_zero, add_zero, Matrix.zero_apply])
  obtain ⟨h4, h5⟩ := incl_add_root_mul_incl A (x := 0) (y := 0) (by
    rw [← (twistedHom_apply_zero A ht x).2, hx, map_zero, mul_zero, add_zero, Matrix.zero_apply])
  have hs : x.imI + x.imJ + x.imK = 0 := by
    linear_combination -3 * algebraMap k A c * h3 -
      (x.imI + x.imJ + x.imK) * (3 * algebraMap k A t * hc' + ht')
  have hJ : x.imJ = 0 := by linear_combination algebraMap k A t * hs + h4 - x.imJ * ht'
  have hK : x.imK = 0 := by linear_combination algebraMap k A t * hs - h5 - x.imK * ht'
  refine Quaternion.ext _ _ ?_ ?_ hJ hK
  · change x.re = 0
    linear_combination -h2 - algebraMap k A t * hs
  · change x.imI = 0
    linear_combination hs - hJ - hK

include hc in
/-- Every matrix in the twisted centralizer is the matrix of a quaternion. -/
theorem exists_twistedHom_eq {M : Matrix (Fin 2) (Fin 2) (Cubic k ⊗[k] A)}
    (h : M 0 1 = -2 * tensorConj A (M 1 0) ∧ M 1 1 = tensorConj A (M 0 0)) :
    ∃ x, twistedHom A ht x = M := by
  have hc' : 2 * algebraMap k A c = 1 := by
    rw [← map_ofNat (algebraMap k A) 2, ← map_mul, hc, map_one]
  have ht' : 3 * algebraMap k A t = 1 := by
    rw [← map_ofNat (algebraMap k A) 3, ← map_mul, ht, map_one]
  obtain ⟨u, v, hu⟩ := exists_eq_add (M 0 0)
  obtain ⟨r, s, hr⟩ := exists_eq_add (M 1 0)
  rw [← root_mul_incl] at hu hr
  have h1 : u - algebraMap k A c * v + algebraMap k A t * (algebraMap k A c * v + r - s +
      (algebraMap k A c * v - r) + (algebraMap k A c * v + s)) = u := by
    linear_combination algebraMap k A c * v * ht'
  have h2 : 2 * algebraMap k A t * (algebraMap k A c * v + r - s + (algebraMap k A c * v - r) +
      (algebraMap k A c * v + s)) = v := by
    linear_combination 3 * algebraMap k A t * v * hc' + v * ht'
  have h3 : algebraMap k A t * (algebraMap k A c * v + r - s - 2 * (algebraMap k A c * v - r) +
      (algebraMap k A c * v + s)) = r := by
    linear_combination r * ht'
  have h4 : algebraMap k A t * (2 * (algebraMap k A c * v + s) - (algebraMap k A c * v + r - s) -
      (algebraMap k A c * v - r)) = s := by
    linear_combination s * ht'
  let x : ℍ[A] := ⟨u - algebraMap k A c * v, algebraMap k A c * v + r - s,
    algebraMap k A c * v - r, algebraMap k A c * v + s⟩
  have h5 : twistedHom A ht x 0 0 = M 0 0 := (twistedHom_apply_zero A ht x).1.trans
    ((congrArg₂ (fun a b => incl A a + root A * incl A b) h1 h2).trans hu.symm)
  have h6 : twistedHom A ht x 1 0 = M 1 0 := (twistedHom_apply_zero A ht x).2.trans
    ((congrArg₂ (fun a b => incl A a + root A * incl A b) h3 h4).trans hr.symm)
  obtain ⟨h7, h8⟩ := tensorConj_twistedHom A ht x
  rw [h6, ← h.1] at h7
  rw [h5, ← h.2] at h8
  refine ⟨x, Matrix.ext fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · exact h5
  · exact h7
  · exact h6
  · exact h8

/-- The units of the quaternions as elements of the twisted centralizer. -/
def twistedMap : ℍ[A]ˣ →* twistedCentralizerSubgroup (Cubic k) (generalLinearFin 2)
    (conjugation k) (uniformizer hc (Cubic k)) A :=
  MonoidHom.codRestrict (Units.map (twistedHom A ht).toMonoidHom) _ fun x =>
    (mem_twistedCentralizerSubgroup_iff hc A _).2 (tensorConj_twistedHom A ht x.1)

theorem bijective_twistedMap : Function.Bijective (twistedMap hc A ht) := by
  have hinj := injective_twistedHom hc A ht
  refine ⟨fun x y h => Units.ext (hinj (congrArg (fun z => z.1.1) h)), fun y => ?_⟩
  obtain ⟨x, hx⟩ := exists_twistedHom_eq hc A ht
    ((mem_twistedCentralizerSubgroup_iff hc A y.1).1 y.2)
  obtain ⟨x', hx'⟩ := exists_twistedHom_eq hc A ht
    ((mem_twistedCentralizerSubgroup_iff hc A y⁻¹.1).1 y⁻¹.2)
  refine ⟨⟨x, x', hinj ?_, hinj ?_⟩, Subtype.ext (Units.ext hx)⟩
  · rw [map_mul, hx, hx', map_one]
    exact congrArg Units.val (mul_inv_cancel y.1)
  · rw [map_mul, hx, hx', map_one]
    exact congrArg Units.val (inv_mul_cancel y.1)

/-- The matrix of the image of a quaternion. -/
theorem twistedHom_map {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : ℍ[A]) :
    twistedHom B ht (map f.hom.toRingHom x) = (twistedHom A ht x).map
      (Algebra.TensorProduct.map (AlgHom.id k (Cubic k)) f.hom) := by
  have hr : Algebra.TensorProduct.map (AlgHom.id k (Cubic k)) f.hom (root A) = root B :=
    congrArg (QuadraticAlgebra.omega ⊗ₜ ·) (map_one f.hom)
  have hi (a : A) : Algebra.TensorProduct.map (AlgHom.id k (Cubic k)) f.hom (incl A a) =
      incl B (f.hom a) := rfl
  rw [twistedHom_apply, twistedHom_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hr, hi, map_ofNat]

/-- The matrix of a quaternion after an embedding of `L`. -/
theorem map_twistedHom {B : Type*} [CommRing B] (f : Cubic k ⊗[k] A →+* B) {w s : B}
    (hw : w ^ 2 + w + 1 = 0) (hs : 3 * s = 1) (hf : f (root A) = w)
    (hf' : f (incl A (algebraMap k A t)) = s) (x : ℍ[A]) :
    (twistedHom A ht x).map f =
      (cubicBasis hw hs).liftHom (map (f.comp (incl A).toRingHom) x) := by
  have h : f (algebraMap k (Cubic k) t ⊗ₜ[k] 1) = s := by
    rw [← hf', AlgHom.commutes]
    rfl
  rw [twistedHom_apply, liftHom_cubicBasis]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hf, h, map_ofNat]

/-- **The units of the quaternions are the twisted centralizer** of `(0, -2; 1, 0)`. -/
def twistedIso : units k ≅ twistedCentralizer (Cubic k) (generalLinearFin 2) (conjugation k)
    (uniformizer hc (Cubic k)) :=
  NatIso.ofComponents (fun A => (MulEquiv.ofBijective _ (bijective_twistedMap hc A ht)).toGrpIso)
    fun {A B} f => GrpCat.hom_ext (MonoidHom.ext fun x => Subtype.ext (Units.ext (by
      exact twistedHom_map ht f (show ℍ[A]ˣ from x).1)))

end Twisted

end ComplementaryLemmas.QuaternionGroup
