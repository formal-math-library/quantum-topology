/-
The Hopf algebra of functions on `GL₃`.
-/
import Canon.RingTheory.HopfAlgebra.Points
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic

/-!
# The Hopf algebra `k[GL₃]`

The algebra of functions on the general linear group `GL₃` over a commutative ring `k` is
`k[x_{ij}, det⁻¹]`, the polynomial ring in the nine matrix coefficients with the determinant
inverted. It is a Hopf algebra: the comultiplication is `x_{ij} ↦ ∑_l x_{il} ⊗ x_{lj}` (matrix
multiplication), the counit is `x_{ij} ↦ δ_{ij}` (the unit matrix) and the antipode sends the
generic matrix to its inverse, the adjugate divided by the determinant. A point of `GL₃` with
values in a `k`-algebra `R` (`HopfAlgebra.Points k (GL3 k) R`) is given by its nine entries, and
points are multiplied as matrices are.
-/

noncomputable section

open HopfAlgebra TensorProduct

namespace HopfAlgebra.GLThree

variable (k : Type) [CommRing k]

/-- The determinant of the generic `3 × 3` matrix, expanded along its first row. -/
def det : MvPolynomial (Fin 3 × Fin 3) k :=
  MvPolynomial.X (0, 0) *
      (MvPolynomial.X (1, 1) * MvPolynomial.X (2, 2) -
        MvPolynomial.X (1, 2) * MvPolynomial.X (2, 1)) -
    MvPolynomial.X (0, 1) *
      (MvPolynomial.X (1, 0) * MvPolynomial.X (2, 2) -
        MvPolynomial.X (1, 2) * MvPolynomial.X (2, 0)) +
    MvPolynomial.X (0, 2) *
      (MvPolynomial.X (1, 0) * MvPolynomial.X (2, 1) -
        MvPolynomial.X (1, 1) * MvPolynomial.X (2, 0))

/-- `k[GL₃] = k[x_{ij}, det⁻¹]`. A `def`, so that `Module k` comes from the algebra only (the
module instance of the localization is not reducibly equal to `Algebra.toModule`). -/
def GL3 := Localization.Away (det k)

/-- `k[GL₃]` is a commutative ring, as a localization of the polynomial ring. -/
instance : CommRing (GL3 k) := inferInstanceAs (CommRing (Localization.Away (det k)))
/-- `k[GL₃]` is an algebra over the polynomial ring in the nine matrix coefficients. -/
instance : Algebra (MvPolynomial (Fin 3 × Fin 3) k) (GL3 k) :=
  inferInstanceAs (Algebra _ (Localization.Away (det k)))
/-- `k[GL₃]` is the localization of the polynomial ring away from the determinant. -/
instance : IsLocalization.Away (det k) (GL3 k) :=
  inferInstanceAs (IsLocalization.Away (det k) (Localization.Away (det k)))
/-- `k[GL₃]` is a `k`-algebra, through the polynomial ring. -/
instance : Algebra k (GL3 k) :=
  ((algebraMap (MvPolynomial (Fin 3 × Fin 3) k) (GL3 k)).comp (algebraMap k _)).toAlgebra
/-- The `k`-algebra structure of `k[GL₃]` is compatible with that of the polynomial ring. -/
instance : IsScalarTower k (MvPolynomial (Fin 3 × Fin 3) k) (GL3 k) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable {k}

/-- The matrix coefficient `x_{ij}`. -/
def x (i j : Fin 3) : GL3 k :=
  algebraMap (MvPolynomial (Fin 3 × Fin 3) k) (GL3 k) (MvPolynomial.X (i, j))

/-- `det⁻¹`. -/
def dinv : GL3 k := IsLocalization.Away.invSelf (det k)

/-- The determinant of a `3 × 3` family of elements of a commutative ring, expanded along its
first row. -/
def det3 {A : Type*} [CommRing A] (v : Fin 3 → Fin 3 → A) : A :=
  v 0 0 * (v 1 1 * v 2 2 - v 1 2 * v 2 1) - v 0 1 * (v 1 0 * v 2 2 - v 1 2 * v 2 0) +
    v 0 2 * (v 1 0 * v 2 1 - v 1 1 * v 2 0)

/-- `det3 v` is the determinant of the matrix with entries `v i j`. -/
lemma det3_eq_det {A : Type*} [CommRing A] (v : Fin 3 → Fin 3 → A) :
    det3 v = (Matrix.of v).det := by
  rw [Matrix.det_fin_three]
  simp only [det3, Matrix.of_apply]
  ring

/-- `det3` is multiplicative: the determinant of a product of two `3 × 3` families is the product of
their determinants. -/
lemma det3_mul {A : Type*} [CommRing A] (v w : Fin 3 → Fin 3 → A) :
    det3 (fun i j => ∑ l, v i l * w l j) = det3 v * det3 w := by
  simp only [det3, Fin.sum_univ_three]
  ring

/-- The determinant of the unit `3 × 3` family is `1`. -/
lemma det3_one {A : Type*} [CommRing A] :
    det3 (fun i j : Fin 3 => if i = j then (1 : A) else 0) = 1 := by
  simp [det3]

/-- The image in `k[GL₃]` of the generic determinant is the determinant of the coordinate functions
`x i j`. -/
lemma algebraMap_det : algebraMap _ (GL3 k) (det k) = det3 (x (k := k)) := by
  simp only [det, det3, map_sub, map_add, map_mul, x]

/-- In `k[GL₃]`, the determinant of the coordinate functions times `dinv` is `1`. -/
lemma det_mul_dinv : det3 (x (k := k)) * (dinv : GL3 k) = 1 := by
  rw [← algebraMap_det]; exact IsLocalization.Away.mul_invSelf (det k)

/-- Two `k`-algebra maps out of `k[GL₃]` that agree on the functions `x i j` are equal. -/
lemma algHom_ext {A : Type*} [CommRing A] [Algebra k A] {f g : GL3 k →ₐ[k] A}
    (h : ∀ i j, f (x i j) = g (x i j)) : f = g := by
  have : f.comp (IsScalarTower.toAlgHom k _ (GL3 k)) =
      g.comp (IsScalarTower.toAlgHom k _ (GL3 k)) :=
    MvPolynomial.algHom_ext fun (ij : Fin 3 × Fin 3) => h ij.1 ij.2
  exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (Submonoid.powers (det k))
    (congrArg AlgHom.toRingHom this))

/-- The `k`-algebra map `k[GL₃] → A` sending `x_{ij} ↦ v i j`, for `det v` a unit. -/
def liftGL3 {A : Type*} [CommRing A] [Algebra k A] (v : Fin 3 → Fin 3 → A)
    (hv : IsUnit (det3 v)) : GL3 k →ₐ[k] A :=
  IsLocalization.Away.liftAlgHom (det k) (f := MvPolynomial.aeval fun ij => v ij.1 ij.2)
    (by simpa only [det, det3, map_sub, map_add, map_mul, MvPolynomial.aeval_X] using hv)

/-- The map `liftGL3 v hv` sends the coordinate function `x i j` to `v i j`. -/
@[simp] lemma liftGL3_x {A : Type*} [CommRing A] [Algebra k A] (v : Fin 3 → Fin 3 → A)
    (hv : IsUnit (det3 v)) (i j : Fin 3) :
    liftGL3 v hv (x i j : GL3 k) = v i j := by
  simp [liftGL3, x]

/-- A `k`-algebra map out of `k[GL₃]` sends the determinant of the coordinate functions to the
determinant of their images. -/
lemma map_det3 {A : Type*} [CommRing A] [Algebra k A] (f : GL3 k →ₐ[k] A) :
    f (det3 (x (k := k))) = det3 fun i j => f (x i j) := by
  simp only [det3, map_sub, map_add, map_mul]

variable (k) in
/-- `a ↦ a ⊗ 1`. -/
abbrev iL : GL3 k →ₐ[k] GL3 k ⊗[k] GL3 k := Algebra.TensorProduct.includeLeft
variable (k) in
/-- `b ↦ 1 ⊗ b`. -/
abbrev iR : GL3 k →ₐ[k] GL3 k ⊗[k] GL3 k := Algebra.TensorProduct.includeRight

/-- A pure tensor `a ⊗ₜ b` of `k[GL₃] ⊗ k[GL₃]` is the product of the images of `a` under `iL k` and
of `b` under `iR k`. -/
lemma tmul_eq (a b : GL3 k) : a ⊗ₜ[k] b = iL k a * iR k b := by
  simp

/-- The determinant of the family `∑ l, x i l ⊗ₜ x l j` is a unit of `k[GL₃] ⊗ k[GL₃]`. -/
lemma isUnit_comul :
    IsUnit (det3 fun i j => ∑ l, x i l ⊗ₜ[k] x l j : GL3 k ⊗[k] GL3 k) := by
  refine IsUnit.of_mul_eq_one (iL k dinv * iR k dinv) ?_
  have hL := congrArg (iL k) (det_mul_dinv (k := k))
  have hR := congrArg (iR k) (det_mul_dinv (k := k))
  rw [map_mul, map_one, map_det3] at hL hR
  simp only [tmul_eq]
  rw [det3_mul]
  linear_combination (det3 (fun i j => iR k (x i j)) * iR k dinv) * hL + hR

/-- The comultiplication `x_{ij} ↦ ∑_l x_{il} ⊗ x_{lj}`. -/
def comulGL3 : GL3 k →ₐ[k] GL3 k ⊗[k] GL3 k :=
  liftGL3 (fun i j => ∑ l, x i l ⊗ₜ x l j) isUnit_comul

/-- The counit `x_{ij} ↦ δ_{ij}`. -/
def counitGL3 : GL3 k →ₐ[k] k :=
  liftGL3 (fun i j => if i = j then 1 else 0) (by rw [det3_one]; exact isUnit_one)

/-- `k[GL₃]` is a bialgebra, with comultiplication `comulGL3` and counit `counitGL3`. -/
instance : Bialgebra k (GL3 k) := Bialgebra.ofAlgHom comulGL3 counitGL3
  (algHom_ext fun i j => by
    simp [comulGL3, Fin.sum_univ_three, tmul_add, add_tmul]
    abel)
  (algHom_ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [comulGL3, counitGL3, Fin.sum_univ_three])
  (algHom_ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [comulGL3, counitGL3, Fin.sum_univ_three])

/-- The comultiplication of the bialgebra `k[GL₃]` is `comulGL3`. -/
lemma comulAlgHom_eq : Bialgebra.comulAlgHom k (GL3 k) = comulGL3 := AlgHom.ext fun _ => rfl

/-- The counit of the bialgebra `k[GL₃]` is `counitGL3`. -/
lemma counitAlgHom_eq : Bialgebra.counitAlgHom k (GL3 k) = counitGL3 := AlgHom.ext fun _ => rfl

/-- The comultiplication of `k[GL₃]` sends `x i j` to `∑ l, x i l ⊗ₜ x l j`. -/
lemma comul_x (i j : Fin 3) :
    Bialgebra.comulAlgHom k (GL3 k) (x i j) = ∑ l, x i l ⊗ₜ x l j := by
  rw [comulAlgHom_eq, comulGL3, liftGL3_x]

/-- The counit of `k[GL₃]` sends `x i j` to `1` if `i = j` and to `0` otherwise. -/
lemma counit_x (i j : Fin 3) :
    Bialgebra.counitAlgHom k (GL3 k) (x i j) = if i = j then 1 else 0 := by
  rw [counitAlgHom_eq, counitGL3, liftGL3_x]

/-- The adjugate of a `3 × 3` family of elements of a commutative ring. -/
def adj3 {A : Type*} [CommRing A] (v : Fin 3 → Fin 3 → A) : Fin 3 → Fin 3 → A :=
  ![![v 1 1 * v 2 2 - v 1 2 * v 2 1, v 0 2 * v 2 1 - v 0 1 * v 2 2, v 0 1 * v 1 2 - v 0 2 * v 1 1],
    ![v 1 2 * v 2 0 - v 1 0 * v 2 2, v 0 0 * v 2 2 - v 0 2 * v 2 0, v 0 2 * v 1 0 - v 0 0 * v 1 2],
    ![v 1 0 * v 2 1 - v 1 1 * v 2 0, v 0 1 * v 2 0 - v 0 0 * v 2 1, v 0 0 * v 1 1 - v 0 1 * v 1 0]]

/-- The adjugate of `v` with all entries multiplied by `d` has determinant `det3 v ^ 2 * d ^ 3`. -/
lemma det3_adj3_smul {A : Type*} [CommRing A] (v : Fin 3 → Fin 3 → A) (d : A) :
    det3 (fun i j => adj3 v i j * d) = det3 v ^ 2 * d ^ 3 := by
  simp only [det3, adj3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  simp
  ring

/-- A `3 × 3` family times its adjugate is its determinant on the diagonal and `0` elsewhere. -/
lemma mul_adj3 {A : Type*} [CommRing A] (v : Fin 3 → Fin 3 → A) (i j : Fin 3) :
    ∑ l, v i l * adj3 v l j = if i = j then det3 v else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, adj3, det3] <;> ring

/-- The adjugate of a `3 × 3` family times the family is its determinant on the diagonal and `0`
elsewhere. -/
lemma adj3_mul {A : Type*} [CommRing A] (v : Fin 3 → Fin 3 → A) (i j : Fin 3) :
    ∑ l, adj3 v i l * v l j = if i = j then det3 v else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, adj3, det3] <;> ring

/-- The antipode: the adjugate times `det⁻¹`. -/
def antipodeGL3 : GL3 k →ₐ[k] GL3 k :=
  liftGL3 (fun i j => adj3 (x (k := k)) i j * dinv)
    (IsUnit.of_mul_eq_one (det3 (x (k := k))) (by
      rw [det3_adj3_smul]
      linear_combination ((det3 (x (k := k)) * dinv) ^ 2 + det3 (x (k := k)) * dinv + 1) *
        det_mul_dinv (k := k)))

/-- The map `antipodeGL3` sends `x i j` to the `(i, j)` entry of the adjugate of the coordinate
functions, times `dinv`. -/
lemma antipodeGL3_x (i j : Fin 3) : antipodeGL3 (x i j : GL3 k) = adj3 (x (k := k)) i j * dinv := by
  rw [antipodeGL3, liftGL3_x]

/-- `k[GL₃]` is a Hopf algebra, with antipode `antipodeGL3`. -/
instance : HopfAlgebra k (GL3 k) := HopfAlgebra.ofAlgHom antipodeGL3
  (algHom_ext fun i j => by
    rw [AlgHom.comp_apply, comul_x, AlgHom.comp_apply, counit_x, map_sum]
    have h : ∀ l, Algebra.TensorProduct.lift antipodeGL3 (AlgHom.id k (GL3 k))
        (fun a b => Commute.all _ _) (x i l ⊗ₜ[k] x l j) =
        adj3 (x (k := k)) i l * x l j * dinv := fun l => by
      rw [Algebra.TensorProduct.lift_tmul, antipodeGL3_x, AlgHom.id_apply]
      ring
    rw [Finset.sum_congr rfl fun l _ => h l, ← Finset.sum_mul, adj3_mul]
    split_ifs
    · rw [det_mul_dinv, map_one]
    · rw [zero_mul, map_zero])
  (algHom_ext fun i j => by
    rw [AlgHom.comp_apply, comul_x, AlgHom.comp_apply, counit_x, map_sum]
    have h : ∀ l, Algebra.TensorProduct.lift (AlgHom.id k (GL3 k)) antipodeGL3
        (fun a b => Commute.all _ _) (x i l ⊗ₜ[k] x l j) =
        x i l * adj3 (x (k := k)) l j * dinv := fun l => by
      rw [Algebra.TensorProduct.lift_tmul, antipodeGL3_x, AlgHom.id_apply]
      ring
    rw [Finset.sum_congr rfl fun l _ => h l, ← Finset.sum_mul, mul_adj3]
    split_ifs
    · rw [det_mul_dinv, map_one]
    · rw [zero_mul, map_zero])

/-- Two points of `GL₃` with values in `R` that agree on the functions `x i j` are equal. -/
lemma point_ext {R : Type*} [CommRing R] [Algebra k R] {p q : Points k (GL3 k) R}
    (h : ∀ i j, p.val.ofConv (x i j) = q.val.ofConv (x i j)) : p = q :=
  Units.ext (WithConv.ofConv_injective (algHom_ext h))

/-- The entries of a product of two points of `GL₃` are those of the product of their matrices. -/
lemma mul_val {R : Type*} [CommRing R] [Algebra k R] (p q : Points k (GL3 k) R) (i j : Fin 3) :
    (p * q).val.ofConv (x i j) = ∑ l, p.val.ofConv (x i l) * q.val.ofConv (x l j) := by
  rw [Units.val_mul, AlgHom.convMul_def]
  simp only [AlgHom.comp_apply, comul_x, map_sum, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul]

/-- The entries of the unit point of `GL₃` are those of the unit matrix. -/
lemma one_val {R : Type*} [CommRing R] [Algebra k R] (i j : Fin 3) :
    (1 : Points k (GL3 k) R).val.ofConv (x i j) = if i = j then 1 else 0 := by
  rw [Units.val_one, AlgHom.convOne_def]
  change Algebra.ofId k R (Bialgebra.counitAlgHom k (GL3 k) (x i j)) = _
  rw [counit_x]
  split_ifs
  · rw [map_one]
  · rw [map_zero]

/-- The point of `GL₃` given by a `k`-algebra map `f` takes the value `f h` on a function `h`. -/
lemma ofAlgHom_val {R : Type*} [CommRing R] [Algebra k R] (f : GL3 k →ₐ[k] R) (h : GL3 k) :
    (Points.ofAlgHom k (GL3 k) f).val.ofConv h = f h := rfl

end HopfAlgebra.GLThree
