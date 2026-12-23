/-
The block inclusions of the orthogonal groups three dimensions apart.
-/
import Canon.Lemmas.Bordism.FlatFrames
import Canon.Lemmas.SymmetryType.ExtendedGroup

/-!
# Block inclusions three dimensions apart

The orthogonal group `O(n)` sits in `O(n + 3)` as the matrices `diag(A, I₃)`, and the special
orthogonal group `SO(n)` in `SO(n + 3)` in the same way.  Both inclusions are continuous
homomorphisms and topological embeddings, and `O(n)`, respectively `SO(n)`, is the set of all
elements of the larger group of the form `diag(A, I₃)`.  These are the facts which make `O(n + 3)`
and `SO(n + 3)` stages of `O(n)` and `SO(n)` three dimensions up.

## Main definitions

* `FlatFrame.blockInclusion n`: the inclusion `O(n) → O(n + 3)`, `A ↦ diag(A, I₃)`.
* `FlatFrame.specialBlockInclusion n`: the inclusion `SO(n) → SO(n + 3)`, `A ↦ diag(A, I₃)`.
-/

open Matrix Topology

namespace FlatFrame

variable (n : ℕ)

/-- The inclusion `O(n) → O(n + 3)`, `A ↦ diag(A, I₃)`, a continuous homomorphism. -/
def blockInclusion : orthogonalGroup (Fin n) ℝ →ₜ* orthogonalGroup (Fin (n + 3)) ℝ where
  toFun A := SymmetryType.signBlock n (1, A)
  map_one' := map_one (SymmetryType.signBlock n)
  map_mul' A B := by
    rw [← map_mul, Prod.mk_mul_mk, one_mul]
  continuous_toFun := (SymmetryType.continuous_signBlock n).comp
    (continuous_const.prodMk continuous_id)

/-- The matrix `diag(A, I₃)` determines `A`, continuously: `A` is its upper left block. -/
theorem submatrix_signBlock (ε : ℤˣ) (A : orthogonalGroup (Fin n) ℝ) :
    (SymmetryType.signBlock n (ε, A) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ).submatrix
      (Fin.castAdd 3) (Fin.castAdd 3) = A := by
  ext i j
  exact blockDiagThree_castAdd_castAdd _ _ i j

/-- The inclusion `O(n) → O(n + 3)` is a topological embedding. -/
theorem isInducing_blockInclusion : IsInducing (blockInclusion n) := by
  have hg : Continuous fun B : orthogonalGroup (Fin (n + 3)) ℝ ↦
      (B : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ).submatrix (Fin.castAdd 3) (Fin.castAdd 3) :=
    continuous_subtype_val.matrix_submatrix _ _
  have hcomp : (fun B : orthogonalGroup (Fin (n + 3)) ℝ ↦
      (B : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ).submatrix (Fin.castAdd 3) (Fin.castAdd 3)) ∘
      blockInclusion n = Subtype.val :=
    funext fun A ↦ submatrix_signBlock n 1 A
  exact .of_comp (blockInclusion n).continuous hg (hcomp ▸ IsInducing.subtypeVal)

/-- The determinant of `diag(A, ε·I₃)` is `ε` times the determinant of `A`. -/
theorem det_signBlock (ε : ℤˣ) (A : orthogonalGroup (Fin n) ℝ) :
    (SymmetryType.signBlock n (ε, A) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ).det =
      ((ε : ℤ) : ℝ) * (A : Matrix (Fin n) (Fin n) ℝ).det := by
  rw [SymmetryType.coe_signBlock, det_blockDiagThree, mul_comm]
  congr 1
  rcases Int.units_eq_one_or ε with h | h
  · simp [h]
  · simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    norm_num

/-- The inclusion `SO(n) → SO(n + 3)`, `A ↦ diag(A, I₃)`, a continuous homomorphism. -/
def specialBlockInclusion :
    specialOrthogonalGroup (Fin n) ℝ →ₜ* specialOrthogonalGroup (Fin (n + 3)) ℝ where
  toFun A := ⟨SymmetryType.signBlock n (1, specialOrthogonalInclusion n A),
    mem_specialOrthogonalGroup_iff.2 ⟨(SymmetryType.signBlock n _).2, by
      rw [det_signBlock, Units.val_one, Int.cast_one, one_mul]
      exact (mem_specialOrthogonalGroup_iff.1 A.2).2⟩⟩
  map_one' := Subtype.ext (by
    show ((SymmetryType.signBlock n (1, specialOrthogonalInclusion n 1) :
      orthogonalGroup (Fin (n + 3)) ℝ) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) = 1
    rw [map_one, ← Prod.one_eq_mk, map_one]
    rfl)
  map_mul' A B := Subtype.ext (by
    show ((SymmetryType.signBlock n (1, specialOrthogonalInclusion n (A * B)) :
      orthogonalGroup (Fin (n + 3)) ℝ) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) =
        (SymmetryType.signBlock n (1, specialOrthogonalInclusion n A) :
          Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) *
        (SymmetryType.signBlock n (1, specialOrthogonalInclusion n B) :
          Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ)
    rw [← Submonoid.coe_mul, ← map_mul, Prod.mk_mul_mk, one_mul, map_mul])
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
    ((SymmetryType.continuous_signBlock n).comp
      (continuous_const.prodMk (specialOrthogonalInclusion n).continuous))) _

/-- The inclusion of `SO(n + 3)` in `O(n + 3)` restricts on `SO(n)` to the inclusion of `SO(n)`
in `O(n)` followed by `A ↦ diag(A, I₃)`. -/
theorem specialOrthogonalInclusion_specialBlockInclusion (A : specialOrthogonalGroup (Fin n) ℝ) :
    specialOrthogonalInclusion (n + 3) (specialBlockInclusion n A) =
      SymmetryType.signBlock n (1, specialOrthogonalInclusion n A) :=
  rfl

/-- The inclusion `SO(n) → SO(n + 3)` is a topological embedding. -/
theorem isInducing_specialBlockInclusion : IsInducing (specialBlockInclusion n) := by
  have hg : Continuous fun B : specialOrthogonalGroup (Fin (n + 3)) ℝ ↦
      (B : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ).submatrix (Fin.castAdd 3) (Fin.castAdd 3) :=
    continuous_subtype_val.matrix_submatrix _ _
  have hcomp : (fun B : specialOrthogonalGroup (Fin (n + 3)) ℝ ↦
      (B : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ).submatrix (Fin.castAdd 3) (Fin.castAdd 3)) ∘
      specialBlockInclusion n = Subtype.val :=
    funext fun A ↦ submatrix_signBlock n 1 (specialOrthogonalInclusion n A)
  exact .of_comp (specialBlockInclusion n).continuous hg (hcomp ▸ IsInducing.subtypeVal)

/-- The group `SO(n)` is the set of all elements of `SO(n + 3)` of the form `diag(A, I₃)`. -/
theorem existsUnique_specialBlockInclusion_eq (g : specialOrthogonalGroup (Fin (n + 3)) ℝ)
    (A : orthogonalGroup (Fin n) ℝ)
    (hg : specialOrthogonalInclusion (n + 3) g = SymmetryType.signBlock n (1, A)) :
    ∃! h, specialBlockInclusion n h = g ∧ specialOrthogonalInclusion n h = A := by
  have hdet : (A : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    have h1 := (mem_specialOrthogonalGroup_iff.1 g.2).2
    rw [← coe_specialOrthogonalInclusion, hg, det_signBlock, Units.val_one, Int.cast_one,
      one_mul] at h1
    exact h1
  refine ⟨⟨A, mem_specialOrthogonalGroup_iff.2 ⟨A.2, hdet⟩⟩, ⟨?_, rfl⟩, fun h hh ↦ ?_⟩
  · exact Subtype.ext (congrArg Subtype.val hg).symm
  · exact Subtype.ext (congrArg (fun B : orthogonalGroup (Fin n) ℝ ↦
      (B : Matrix (Fin n) (Fin n) ℝ)) hh.2)

end FlatFrame
