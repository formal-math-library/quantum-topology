/-
The plane on which the dihedral group of order eight acts by the symmetries of a square.
-/
import Canon.Lemmas.CategoryTheory.RepSeries.Plane
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The plane of the dihedral group of order eight

The dihedral group `DihedralGroup 4` of order eight acts on the plane `k²` over a field `k`:
the rotation `r 1` acts by the quarter turn `(x, y) ↦ (-y, x)` and the reflection `sr 0` by
`(x, y) ↦ (x, -y)`.  When `2 ≠ 0` in `k` this representation, `dihedralPlane k`, is simple,
because the reflection and the quarter turn have no common eigenvector
(`simple_dihedralPlane`), and the reflection does not act on it by a scalar, so it does not
act as the identity on `dihedralPlane k ⊗ (dihedralPlane k)ᘁ`
(`dihedralPlane_tensor_rightDual_ρ_ne_id`).  The central rotation `r 2` acts on the plane
by the half turn (`not_trivialOn_center_dihedralPlane`).

The group is nilpotent of class two: the second term of its upper central series is the whole
group (`upperCentralSeries_two_dihedralGroup_four`).

This file supplies a tensor category over an algebraically
closed field whose upper central series has two proper steps, for the tests of that series.
-/

open CategoryTheory MonoidalCategory Limits

open scoped commutatorElement

namespace CategoryTheory.RepSeries

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

/-- The symmetries of a square as integer matrices: the rotation `r i` is the `i`-th power of
the quarter turn, and `sr i` is that power followed by the reflection in the first axis. -/
def dihedralMatrix : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun
    | .r i => !![0, -1; 1, 0] ^ i.val
    | .sr i => !![1, 0; 0, -1] * !![0, -1; 1, 0] ^ i.val
  map_one' := by decide
  map_mul' := by decide

/-- The reflection `sr 0` is the reflection in the first axis. -/
theorem dihedralMatrix_sr_zero : dihedralMatrix (DihedralGroup.sr 0) = !![1, 0; 0, -1] := by
  decide

/-- The rotation `r 1` is the quarter turn. -/
theorem dihedralMatrix_r_one : dihedralMatrix (DihedralGroup.r 1) = !![0, -1; 1, 0] := by
  decide

/-- The rotation `r 2` is the half turn. -/
theorem dihedralMatrix_r_two : dihedralMatrix (DihedralGroup.r 2) = !![-1, 0; 0, -1] := by
  decide

/-- The rotation `r 2` of the dihedral group of order eight is central. -/
theorem r_two_mem_center : DihedralGroup.r 2 ∈ Subgroup.center (DihedralGroup 4) := by
  have h : ∀ g : DihedralGroup 4, g * DihedralGroup.r 2 = DihedralGroup.r 2 * g := by decide
  exact Subgroup.mem_center_iff.2 h

/-- Every commutator of the dihedral group of order eight is central: the second term of the
upper central series of the group is the whole group. -/
theorem upperCentralSeries_two_dihedralGroup_four :
    Subgroup.upperCentralSeries (DihedralGroup 4) 2 = ⊤ := by
  have h : ∀ g y z : DihedralGroup 4, z * ⁅g, y⁆ = ⁅g, y⁆ * z := by decide
  exact eq_top_iff.2 fun g _ => Subgroup.mem_upperCentralSeries_succ_iff.2 fun y => by
    rw [Subgroup.upperCentralSeries_one, Subgroup.mem_center_iff]
    exact h g y

variable (k : Type) [Field k]

/-- The representation of the dihedral group of order eight on the plane `k²` by the symmetries
of a square. -/
def dihedralRho : DihedralGroup 4 →* ((Fin 2 → k) →ₗ[k] (Fin 2 → k)) :=
  (MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := k) (n := Fin 2))).comp
    (((Int.castRingHom k).mapMatrix (m := Fin 2)).toMonoidHom.comp dihedralMatrix)

/-- A group element acts on the plane by its integer matrix. -/
theorem dihedralRho_apply (g : DihedralGroup 4) (v : Fin 2 → k) :
    dihedralRho k g v = ((dihedralMatrix g).map (Int.cast : ℤ → k)).mulVec v := rfl

/-- The reflection `sr 0` acts on the plane by `(x, y) ↦ (x, -y)`. -/
theorem dihedralRho_sr_zero (v : Fin 2 → k) :
    dihedralRho k (DihedralGroup.sr 0) v = ![v 0, -v 1] := by
  rw [dihedralRho_apply, dihedralMatrix_sr_zero]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The rotation `r 1` acts on the plane by the quarter turn `(x, y) ↦ (-y, x)`. -/
theorem dihedralRho_r_one (v : Fin 2 → k) :
    dihedralRho k (DihedralGroup.r 1) v = ![-v 1, v 0] := by
  rw [dihedralRho_apply, dihedralMatrix_r_one]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The plane `k²` as a finite-dimensional representation of the dihedral group of order
eight. -/
noncomputable def dihedralPlane : FDRep k (DihedralGroup 4) := FDRep.of (dihedralRho k)

/-- The plane of the dihedral group has dimension two. -/
theorem finrank_dihedralPlane : Module.finrank k (dihedralPlane k).V.obj = 2 := by
  change Module.finrank k (Fin 2 → k) = 2
  simp

/-- A group element acts on the object `dihedralPlane k` by the representation
`dihedralRho k`. -/
theorem dihedralPlane_ρ (g : DihedralGroup 4) (v : Fin 2 → k) :
    (Action.ρ (dihedralPlane k) g).hom.hom v = dihedralRho k g v := rfl

variable {k}

/-- When `2 ≠ 0` in `k`, no non-zero vector of the plane is an eigenvector of both the
reflection and the quarter turn. -/
theorem eq_zero_of_dihedralRho_eq_smul (h2 : (2 : k) ≠ 0) {v : Fin 2 → k} {s t : k}
    (hs : dihedralRho k (DihedralGroup.sr 0) v = s • v)
    (ht : dihedralRho k (DihedralGroup.r 1) v = t • v) : v = 0 := by
  rw [dihedralRho_sr_zero] at hs
  rw [dihedralRho_r_one] at ht
  have hs0 : v 0 = s * v 0 := by simpa using congrFun hs 0
  have hs1 : -v 1 = s * v 1 := by simpa using congrFun hs 1
  have ht0 : -v 1 = t * v 0 := by simpa using congrFun ht 0
  have ht1 : v 0 = t * v 1 := by simpa using congrFun ht 1
  have hv0 : v 0 = 0 := by
    by_contra h0
    have hs' : s = 1 := by
      have : (s - 1) * v 0 = 0 := by linear_combination -hs0
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h0)
    have h1 : (2 : k) * v 1 = 0 := by
      rw [hs'] at hs1
      linear_combination -hs1
    have hv1 : v 1 = 0 := (mul_eq_zero.1 h1).resolve_left h2
    exact h0 (by rw [ht1, hv1, mul_zero])
  have hv1 : v 1 = 0 := by
    rw [hv0, mul_zero] at ht0
    exact neg_eq_zero.1 ht0
  funext i
  fin_cases i
  · exact hv0
  · exact hv1

/-- When `2 ≠ 0` in `k`, the plane of the dihedral group of order eight is a simple
representation. -/
theorem simple_dihedralPlane (h2 : (2 : k) ≠ 0) : Simple (dihedralPlane k) :=
  simple_of_finrank_eq_two (dihedralPlane k) (finrank_dihedralPlane k) fun v hv => by
    obtain ⟨s, hs⟩ := hv (DihedralGroup.sr 0)
    obtain ⟨t, ht⟩ := hv (DihedralGroup.r 1)
    exact eq_zero_of_dihedralRho_eq_smul h2 hs ht

/-- When `2 ≠ 0` in `k`, the reflection `sr 0` does not act as the identity on `X ⊗ Xᘁ` for
the plane `X` of the dihedral group of order eight: it does not act on `X` by a scalar. -/
theorem dihedralPlane_tensor_rightDual_ρ_ne_id (h2 : (2 : k) ≠ 0) :
    Action.ρ (dihedralPlane k ⊗ (dihedralPlane k)ᘁ) (DihedralGroup.sr 0) ≠
      𝟙 (dihedralPlane k ⊗ (dihedralPlane k)ᘁ).V := fun h => by
  obtain ⟨c, hc⟩ := exists_smul_ρ_eq_of_tensor_rightDual_ρ_eq_id (dihedralPlane k) _ h
  have h0 := hc ![1, 0]
  have h1 := hc ![0, 1]
  rw [dihedralPlane_ρ, dihedralRho_sr_zero] at h0 h1
  have h0' : c * (![(1 : k), 0] 0) = 1 := congrFun h0 0
  have h1' : c * -(![(0 : k), 1] 1) = 1 := congrFun h1 1
  rw [Matrix.cons_val_zero] at h0'
  rw [Matrix.cons_val_one, Matrix.cons_val_zero] at h1'
  exact h2 (by linear_combination -h0' - h1')

/-- When `2 ≠ 0` in `k`, the centre of the dihedral group of order eight does not act trivially
on the plane: the central rotation `r 2` acts by the half turn. -/
theorem not_trivialOn_center_dihedralPlane (h2 : (2 : k) ≠ 0) :
    ¬ trivialOn (Subgroup.center (DihedralGroup 4)) (dihedralPlane k) := fun h => by
  have h1 : dihedralRho k (DihedralGroup.r 2) ![1, 0] = ![1, 0] :=
    congrArg (fun t : (dihedralPlane k).V ⟶ (dihedralPlane k).V => t.hom.hom ![(1 : k), 0])
      (h _ r_two_mem_center)
  rw [dihedralRho_apply, dihedralMatrix_r_two] at h1
  have h0 := congrFun h1 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  exact h2 (by linear_combination -h0)

end CategoryTheory.RepSeries
