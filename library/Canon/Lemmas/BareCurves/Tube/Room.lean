/-
Lemmas only: open parts of ℂ³ in six-space.
-/
import Canon.Lemmas.BareCurves.RoomOrientation
import Canon.Lemmas.BareCurves.Tube.Structures

/-!
# Open parts of `ℂ³` in six-space

## Main definition

* `BareCurves.coordinateRoom`: the coordinates of `ℂ³` as those of six-space.

## Main results

* `BareCurves.isOpenEmbedding_coordinateRoom`, `BareCurves.contMDiff_coordinateRoom`: open parts of
  `ℂ³` are open parts of six-space.
* `BareCurves.preserves_coordinateRoom`: with the same orientation.
-/

open Manifold Set SkeinCount TopologicalSpace Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- The real and imaginary parts of the coordinates of `ℂ³`, as a point of six-space. -/
def coordinateRoom : (Fin 3 → ℂ) ≃L[ℝ] Room :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (!₂[(z 0).re, (z 0).im], !₂[(z 1).re, (z 1).im, (z 2).re, (z 2).im])
      invFun := fun r => ![⟨r.1 0, r.1 1⟩, ⟨r.2 0, r.2 1⟩, ⟨r.2 2, r.2 3⟩]
      map_add' := fun z w => by ext i <;> fin_cases i <;> simp
      map_smul' := fun a z => by ext i <;> fin_cases i <;> simp
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun r => by ext i <;> fin_cases i <;> rfl }

variable {U : Opens (Fin 3 → ℂ)}

/-- Open parts of `ℂ³` are open parts of six-space. -/
theorem isOpenEmbedding_coordinateRoom : IsOpenEmbedding fun z : U => coordinateRoom z :=
  coordinateRoom.toHomeomorph.isOpenEmbedding.comp U.isOpenEmbedding'

/-- The coordinates are smooth. -/
theorem contMDiff_coordinateRoom :
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Room) ∞ fun z : U => coordinateRoom z :=
  coordinateRoom.contDiff.contMDiff.comp contMDiff_subtype_val

private theorem im_conj_mul_stretch_pos {l : ℝ} (hl : 0 < l) {w : ℂ} (hw : w ≠ 0) :
    0 < (conj w * stretch l w).im := by
  rw [im_conj_mul_stretch]
  by_cases h : w.re = 0
  · have h1 : w.im ≠ 0 := fun h' => hw (Complex.ext h h')
    positivity
  · positivity

/-- The product structures give the standard orientation of six-space. -/
theorem preserves_coordinateRoom {l : ℝ} (hl : 0 < l) {ρ : ℝ → ℝ} (hρ : ∀ x, 0 < ρ x)
    (hU : ∀ z ∈ U, z 0 ≠ 0)
    (h : IsAlmostComplexStructure (productStructure l ρ : EndoField (Fin 3 → ℂ) U)) :
    (almostComplexOrientation h).Preserves roomOrientation fun z : U => coordinateRoom z := by
  intro z
  have hz := hU z z.2
  let β : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun v w => (conj (v 0) * w 0).im + ((conj (v 1) * w 1).im + (conj (v 2) * w 2).im))
    (fun v v' w => by simp [add_mul]; ring) (fun a v w => by simp; ring)
    (fun v w w' => by simp [mul_add]; ring) (fun a v w => by simp; ring)
  have hβ {v w : Fin 3 → ℂ} (hv : v ≠ 0) (h : ∀ j, v j ≠ 0 → 0 < (conj (v j) * w j).im) :
      0 < β v w := by
    have h1 (j) : 0 ≤ (conj (v j) * w j).im := by
      rcases eq_or_ne (v j) 0 with h0 | h0
      · simp [h0]
      · exact (h j h0).le
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    have h2 := (h j hj).trans_le (Finset.single_le_sum (fun j _ => h1 j) (Finset.mem_univ j))
    rw [Fin.sum_univ_three, add_assoc] at h2
    exact h2
  refine preservesAt_roomOrientation h rfl (L := coordinateRoom.toLinearEquiv) (β := β)
    (fun v => ?_) (fun v hv => hβ hv fun j hj => ?_) fun v hv => hβ hv fun j hj => ?_
  · have h1 := mfderiv_comp z
      (coordinateRoom.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
      ((contMDiff_subtype_val (U := U) (n := ∞)).mdifferentiableAt (by simp))
    rw [mfderiv_opens_subtype_val, mfderiv_eq_fderiv, coordinateRoom.fderiv] at h1
    exact (DFunLike.congr_fun h1 v).symm
  · refine lt_of_lt_of_eq ?_ (congrArg (fun w => (conj (v j) * w).im)
      (congrFun (productStructure_apply l ρ z v) j)).symm
    fin_cases j
    · have h1 (a s : ℂ) (ha : a ≠ 0) :
          conj (v 0) * (a * s) = (‖a‖ ^ 2 : ℝ) * (conj (a⁻¹ * v 0) * s) := by
        have h2 : conj a ≠ 0 := (map_ne_zero _).2 ha
        rw [map_mul, Complex.ofReal_pow, ← Complex.conj_mul', map_inv₀]
        field_simp
      refine lt_of_lt_of_eq ?_ (congrArg Complex.im (h1 _ _ hz)).symm
      rw [Complex.im_ofReal_mul]
      exact mul_pos (pow_pos (norm_pos_iff.2 hz) 2)
        (im_conj_mul_stretch_pos hl (mul_ne_zero (inv_ne_zero hz) hj))
    · exact im_conj_mul_stretch_pos (hρ _) hj
    · exact im_conj_mul_stretch_pos (hρ _) hj
  · have h1 : coordinateRoom.toLinearEquiv.symm (roomTurn (coordinateRoom.toLinearEquiv v)) =
        fun j => Complex.I * v j := by
      refine coordinateRoom.toLinearEquiv.injective ?_
      rw [LinearEquiv.apply_symm_apply]
      ext i <;> fin_cases i <;> simp [coordinateRoom, roomTurn]
    rw [h1, mul_left_comm, Complex.conj_mul', Complex.I_mul_im]
    exact_mod_cast pow_pos (norm_pos_iff.2 hj) 2

end BareCurves
