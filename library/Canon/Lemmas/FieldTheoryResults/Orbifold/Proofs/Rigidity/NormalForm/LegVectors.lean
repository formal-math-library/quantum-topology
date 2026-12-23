/-
Vectors in the coordinates along a leg of the model.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Piece

/-!
# Vectors along a leg

The coordinates along a leg are affine, so vectors have coordinates too.  A framing there is,
up to the side of the face, a horizontal part and a share of the front; it is independent of a
velocity when the horizontal parts turn apart, or when it has no front and the leg descends.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.legVector j`: the linear part of `legPoint j`.
* `FieldTheoryResults.Orbifold.Rigidity.frameVector j G ζ`: a framing with the share `ζ` of the front.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.linearIndependent_frameVector`: the criterion of independence.
-/

open Set Filter RibbonGraphB DefectTQFT DefectTQFT.DualModel
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- The linear part of the coordinates along a leg. -/
def legVector (j : Fin 4) : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ((side j * v.1 + faceSide j * (4 * v.2.2 + v.1 + v.2.1)) / 2,
        (side j * v.1 - faceSide j * (4 * v.2.2 + v.1 + v.2.1)) / 2,
        outward (isUpper j) * v.2.1)
      map_add' := fun v w => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
      map_smul' := fun c v => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
      invFun := fun v => (side j * (v.1 + v.2.1), outward (isUpper j) * v.2.2,
        (faceSide j * (v.1 - v.2.1) - side j * (v.1 + v.2.1) - outward (isUpper j) * v.2.2) / 4)
      left_inv := fun v => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> fin_cases j <;>
          simp [side, faceSide, isUpper, outward] <;> ring
      right_inv := fun v => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> fin_cases j <;>
          simp [side, faceSide, isUpper, outward] <;> ring }

/-- The linear part in coordinates. -/
theorem legVector_apply (j : Fin 4) (v : ℝ × ℝ × ℝ) : legVector j v =
    ((side j * v.1 + faceSide j * (4 * v.2.2 + v.1 + v.2.1)) / 2,
      (side j * v.1 - faceSide j * (4 * v.2.2 + v.1 + v.2.1)) / 2,
      outward (isUpper j) * v.2.1) :=
  rfl

/-- The coordinates along a leg are affine. -/
theorem legPoint_eq_legVector (j : Fin 4) (w : ℝ × ℝ × ℝ) :
    legPoint j w = legPoint j 0 + legVector j w := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [legPoint, legVector_apply] <;> ring

/-- The derivative of the coordinates along a leg. -/
theorem hasFDerivAt_legPoint (j : Fin 4) (w : ℝ × ℝ × ℝ) :
    HasFDerivAt (legPoint j) (legVector j : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) w := by
  rw [funext (legPoint_eq_legVector j)]
  exact ((legVector j).hasFDerivAt).const_add _

/-- The inverse coordinates are affine with the inverse linear part. -/
theorem hasFDerivAt_legCoord (j : Fin 4) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (legCoord j) ((legVector j).symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) p := by
  have h : ∀ x, legCoord j x = (legVector j).symm (x - legPoint j 0) := fun x => by
    conv_rhs => rw [← legPoint_legCoord j x, legPoint_eq_legVector, add_sub_cancel_left,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [funext h]
  exact (legVector j).symm.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const _)

/-- The velocity of a curve given along a leg. -/
theorem deriv_legPoint_comp (j : Fin 4) {w : ℝ → ℝ × ℝ × ℝ} {u : ℝ}
    (hw : DifferentiableAt ℝ w u) :
    deriv (fun v => legPoint j (w v)) u = legVector j (deriv w u) :=
  ((hasFDerivAt_legPoint j (w u)).comp_hasDerivAt u hw.hasDerivAt).deriv

/-- The velocity of a curve in coordinates along a leg. -/
theorem deriv_legCoord_comp (j : Fin 4) {γ : ℝ → ℝ × ℝ × ℝ} {u : ℝ}
    (hγ : DifferentiableAt ℝ γ u) :
    deriv (fun v => legCoord j (γ v)) u = (legVector j).symm (deriv γ u) :=
  ((hasFDerivAt_legCoord j (γ u)).comp_hasDerivAt u hγ.hasDerivAt).deriv

/-- The horizontal direction of the framing at the face. -/
def faceDir (j : Fin 4) : ℝ × ℝ :=
  if side j = 1 then (1, 0) else (0, 1)

/-- The horizontal direction of the middle sheet. -/
def sheetDir (j : Fin 4) : ℝ × ℝ :=
  if side j = 1 then (1, -2) else (2, -1)

/-- The side of the middle sheet on which a leg leaves with the front up. -/
def frontSide (j : Fin 4) (d : ℝ × ℝ) : ℝ :=
  if side j = 1 then 2 * d.1 + d.2 else d.1 + 2 * d.2

/-- The turn from one horizontal vector to another. -/
def turnFrom (d g : ℝ × ℝ) : ℝ :=
  d.1 * g.2 - d.2 * g.1

/-- A framing along a leg: the horizontal part `G` and the share `ζ` of the front. -/
def frameVector (j : Fin 4) (G : ℝ × ℝ) (ζ : ℝ) : ℝ × ℝ × ℝ :=
  legVector j (faceSide j • (((1 - ζ) * G.1, (1 - ζ) * G.2, ζ * (Real.sqrt 2 / 4)) : ℝ × ℝ × ℝ))

/-- The side of the face is a sign. -/
theorem faceSide_ne_zero (j : Fin 4) : faceSide j ≠ 0 := by
  fin_cases j <;> norm_num [faceSide]

/-- With the whole share of the front a framing is the front. -/
theorem frameVector_one (j : Fin 4) (G : ℝ × ℝ) : frameVector j G 1 = front 0 := by
  have h : angle 0 = -(Real.pi / 4) := angle_eq_middle (by norm_num)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> fin_cases j <;>
    simp [frameVector, legVector_apply, front, h, side, faceSide, isUpper, outward] <;> ring

/-- Without front and along the face a framing is that at the face. -/
theorem frameVector_faceDir (j : Fin 4) :
    frameVector j (faceDir j) 0 = legVector j (faceFraming j) := by
  rw [frameVector]
  congr 1
  fin_cases j <;> norm_num [faceDir, side, faceSide, faceFraming]

/-- The framing of the model at the face. -/
theorem legVector_faceFraming (j : Fin 4) :
    legVector j (faceFraming j) = (2 : ℝ)⁻¹ • (vertex (firstVertex j) - vertex (lastVertex j)) := by
  rw [← fderiv_legPoint_faceFraming j 0, legPoint_eq_legVector j (0 + _)]
  simp

/-- A velocity and a framing are independent when their horizontal parts turn apart, or the
framing has no front and the velocity descends. -/
theorem linearIndependent_frameVector (j : Fin 4) {v : ℝ × ℝ × ℝ} {G : ℝ × ℝ} {ζ : ℝ}
    (h : (∃ D : ℝ × ℝ, ∃ a : ℝ, a ≠ 0 ∧ (v.1, v.2.1) = a • D ∧ turnFrom D G ≠ 0) ∨
      v.2.2 ≠ 0 ∧ ζ = 0 ∧ G ≠ 0) :
    LinearIndependent ℝ ![legVector j v, frameVector j G ζ] := by
  have hv : v ≠ 0 := by
    rcases h with ⟨D, a, ha, hD, ht⟩ | ⟨h, -⟩
    · rintro rfl
      have hD0 : D = 0 := (smul_eq_zero.1 hD.symm).resolve_left ha
      simp [turnFrom, hD0] at ht
    · exact fun e => h (by simp [e])
  rw [LinearIndependent.pair_iff' fun e => hv ((legVector j).map_eq_zero_iff.1 e)]
  intro r hr
  rw [frameVector, ← map_smul] at hr
  have hr := (legVector j).injective hr
  obtain ⟨e1, e2, e3⟩ : r * v.1 = faceSide j * ((1 - ζ) * G.1) ∧
      r * v.2.1 = faceSide j * ((1 - ζ) * G.2) ∧
      r * v.2.2 = faceSide j * (ζ * (Real.sqrt 2 / 4)) := by
    simpa [Prod.ext_iff] using hr
  have hs := faceSide_ne_zero j
  rcases h with ⟨D, a, ha, hD, ht⟩ | ⟨h, rfl, hG⟩
  · obtain ⟨d1, d2⟩ : v.1 = a * D.1 ∧ v.2.1 = a * D.2 := by simpa [Prod.ext_iff] using hD
    have hz : faceSide j * (1 - ζ) * turnFrom D G = 0 := by
      rw [turnFrom]
      rw [d1] at e1
      rw [d2] at e2
      linear_combination (-D.1) * e2 + D.2 * e1
    rcases mul_eq_zero.1 hz with h0 | h0
    · obtain hζ : ζ = 1 := by
        rcases mul_eq_zero.1 h0 with h0 | h0
        · exact absurd h0 hs
        · linarith
      subst hζ
      have hr0 : r = 0 := by
        by_contra hne
        rw [d1, sub_self, zero_mul, mul_zero] at e1
        rw [d2, sub_self, zero_mul, mul_zero] at e2
        have a1 := mul_eq_zero.1 e1
        have a2 := mul_eq_zero.1 e2
        simp [hne, ha] at a1 a2
        simp [turnFrom, a1, a2] at ht
      rw [hr0, zero_mul] at e3
      simp [hs] at e3
    · exact ht h0
  · have hr0 : r = 0 := by simpa [h] using e3
    rw [hr0, zero_mul, sub_zero, one_mul] at e1 e2
    exact hG (Prod.ext (by simpa [hs] using e1.symm) (by simpa [hs] using e2.symm))

end FieldTheoryResults.Orbifold.Rigidity

end
