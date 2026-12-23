/-
Frames given by a Reeb vector and a holomorphic disc.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TubeFrame

/-!
# The frame of a holomorphic disc

Let `R` be a vector in the kernel of an area form and let `D` be the derivative of a disc.  There is
one structure on the product with the line for which the disc is holomorphic and `∂s` is taken to
`R`.  We describe it by an orthonormal frame whose last two vectors are near two given vectors.  For
the discs of another frame this is that frame, and for planes it is `R` with the coordinate vectors.

## Main definitions

* `EmbeddedContact.Flat.newFrame l R D u w`: the frame.
* `EmbeddedContact.Flat.newField l R D u w`: the components of `R` in this frame.

## Main results

* `EmbeddedContact.Flat.IsGeneral.frameMul_newFrame`: the disc is holomorphic.
* `EmbeddedContact.Flat.newFrame_eq`: the frame of the discs of another frame.
* `EmbeddedContact.Flat.newFrame_inr`: the frame of planes.
-/

open Complex Matrix

noncomputable section

namespace EmbeddedContact.Flat

variable {l : ℝ × ℂ →L[ℝ] ℝ} {R u w : ℝ × ℂ} {D : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

/-- The Reeb vector `R` with the planes of holomorphic discs of the derivative `D`. -/
def discFrame (l : ℝ × ℂ →L[ℝ] ℝ) (R : ℝ × ℂ) (D : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) : Fin 3 → ℝ × ℂ :=
  let a := (D (0, 1)).2 + (D (0, I)).1 • R
  let b := (D (0, I)).2 - (D (0, 1)).1 • R
  ![R, (√(tubeArea l a b))⁻¹ • a, (√(tubeArea l a b))⁻¹ • b]

/-- The rotation from the frame `f` to the frame with the last vectors `u` and `w`, made
orthonormal. -/
def frameTurn (f : Fin 3 → ℝ × ℂ) (u w : ℝ × ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  orthonormalised ((frameSum f).inverse u) ((frameSum f).inverse w)

/-- The area of the disc. -/
def discArea (l : ℝ × ℂ →L[ℝ] ℝ) (R : ℝ × ℂ) (D : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) : ℝ :=
  tubeArea l ((D (0, 1)).2 + (D (0, I)).1 • R) ((D (0, I)).2 - (D (0, 1)).1 • R)

theorem tubeArea_discFrame (h : 0 < discArea l R D) :
    tubeArea l (discFrame l R D 1) (discFrame l R D 2) = 1 := by
  change tubeArea l ((√(discArea l R D))⁻¹ • _) ((√(discArea l R D))⁻¹ • _) = 1
  rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt h.le]
  exact inv_mul_cancel₀ h.ne'

/-- The discs are holomorphic. -/
theorem frameMul_discFrame (h : 0 < discArea l R D)
    (hf : (frameSum (discFrame l R D)).IsInvertible) (w : ℂ) :
    frameMul (discFrame l R D) (Pi.single 0 1) (D (0, w)) = D (0, I * w) := by
  set s := √(discArea l R D) with hs
  have hs0 : s ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have h1 : D (0, 1) = ((D (0, 1)).1, frameSum (discFrame l R D) ![-(D (0, I)).1, s, 0]) := by
    refine Prod.ext rfl ?_
    rw [frameSum_apply, Fin.sum_univ_three]
    change _ = -(D (0, I)).1 • R + s • s⁻¹ • ((D (0, 1)).2 + (D (0, I)).1 • R) + (0 : ℝ) • _
    rw [smul_inv_smul₀ hs0]
    module
  have h2 : D (0, I) = ((D (0, I)).1, frameSum (discFrame l R D) ![(D (0, 1)).1, 0, s]) := by
    refine Prod.ext rfl ?_
    rw [frameSum_apply, Fin.sum_univ_three]
    change _ = (D (0, 1)).1 • R + (0 : ℝ) • _ + s • s⁻¹ • ((D (0, I)).2 - (D (0, 1)).1 • R)
    rw [smul_inv_smul₀ hs0]
    module
  have h3 : frameMul (discFrame l R D) (Pi.single 0 1) (D (0, 1)) = D (0, I) := by
    rw [h1, frameMul_apply hf]
    conv_rhs => rw [h2]
    refine Prod.ext (by simp) (congrArg (frameSum (discFrame l R D)) ?_)
    rw [cross_apply]
    ext i
    fin_cases i <;> simp
  have h4 : frameMul (discFrame l R D) (Pi.single 0 1) (D (0, I)) = -D (0, 1) := by
    rw [h2, frameMul_apply hf]
    conv_rhs => rw [h1]
    refine Prod.ext (by simp) ((congrArg (frameSum (discFrame l R D)) ?_).trans
      (map_neg (frameSum (discFrame l R D)) _))
    rw [cross_apply]
    ext i
    fin_cases i <;> simp
  have h5 (w : ℂ) : D (0, w) = w.re • D (0, 1) + w.im • D (0, I) := by
    simpa using apply_eq_sum D (0, w)
  rw [h5, h5 (I * w), map_add, map_smul, map_smul, h3, h4]
  simp
  module

/-- The planes of holomorphic discs. -/
theorem frameMul_discFrame_one {e : Fin 3 → ℝ × ℂ} {v : Fin 3 → ℝ}
    (he : (frameSum e).IsInvertible) (hv : v ⬝ᵥ v = 1) (hR : R = frameSum e v)
    (hD : frameMul e v (D (0, 1)) = D (0, I)) :
    frameMul e v (0, discFrame l R D 1) = (0, discFrame l R D 2) := by
  have h1 : frameMul e v (1, 0) = (0, R) := by
    have h1 := frameMul_apply he v 1 0
    rw [map_zero, map_zero, add_zero, one_smul, dotProduct_zero, neg_zero] at h1
    rw [h1, hR]
  have h2 : frameMul e v (0, R) = (-1, 0) := by
    rw [hR, frameMul_apply he, hv, zero_smul, zero_add, cross_self, map_zero]
  have h3 : ((0 : ℝ), (D (0, 1)).2 + (D (0, I)).1 • R) =
      D (0, 1) - (D (0, 1)).1 • ((1 : ℝ), (0 : ℝ × ℂ)) + (D (0, I)).1 • (0, R) := by
    ext <;> simp
  have h4 : frameMul e v (0, (D (0, 1)).2 + (D (0, I)).1 • R) =
      (0, (D (0, I)).2 - (D (0, 1)).1 • R) := by
    rw [h3, map_add, map_sub, map_smul, map_smul, hD, h1, h2]
    ext <;> simp
  have h5 (s : ℝ) (u : ℝ × ℂ) : ((0 : ℝ), s • u) = s • (0, u) := by simp
  change frameMul e v (0, (√(discArea l R D))⁻¹ • _) = (0, (√(discArea l R D))⁻¹ • _)
  rw [h5, map_smul, h4, ← h5]

/-- The frame of holomorphic discs, turned such that its last two vectors are near `u` and `w`. -/
def newFrame (l : ℝ × ℂ →L[ℝ] ℝ) (R : ℝ × ℂ) (D : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (u w : ℝ × ℂ)
    (k : Fin 3) : ℝ × ℂ :=
  frameSum (discFrame l R D) (frameTurn (discFrame l R D) u w k)

/-- The components of the Reeb vector in this frame. -/
def newField (l : ℝ × ℂ →L[ℝ] ℝ) (R : ℝ × ℂ) (D : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (u w : ℝ × ℂ) :
    Fin 3 → ℝ :=
  frameTurn (discFrame l R D) u w *ᵥ Pi.single 0 1

/-- The vectors are in general position. -/
structure IsGeneral (l : ℝ × ℂ →L[ℝ] ℝ) (R : ℝ × ℂ) (D : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (u w : ℝ × ℂ) :
    Prop where
  reeb : tubeArea l R = 0
  area_pos : 0 < discArea l R D
  isInvertible : (frameSum (discFrame l R D)).IsInvertible
  mul_transpose : frameTurn (discFrame l R D) u w * (frameTurn (discFrame l R D) u w)ᵀ = 1
  det_eq_one : (frameTurn (discFrame l R D) u w).det = 1

namespace IsGeneral

variable (h : IsGeneral l R D u w)
include h

theorem isInvertible_newFrame : (frameSum (newFrame l R D u w)).IsInvertible :=
  isInvertible_frameSum_turned h.isInvertible h.mul_transpose

theorem tubeArea_newFrame (a b : Fin 3 → ℝ) :
    tubeArea l (frameSum (newFrame l R D u w) a) (frameSum (newFrame l R D u w) b) =
      newField l R D u w ⬝ᵥ (a ⨯₃ b) :=
  area_turned h.mul_transpose h.det_eq_one
    (area_frameSum (tubeArea_self l) h.reeb (tubeArea_discFrame h.area_pos)) a b

theorem newField_dotProduct_self : newField l R D u w ⬝ᵥ newField l R D u w = 1 := by
  rw [newField, SeibergWitten.dotProduct_mulVec_mulVec (mul_eq_one_comm.1 h.mul_transpose)]
  simp

theorem frameSum_newField : frameSum (newFrame l R D u w) (newField l R D u w) = R := by
  refine (frameSum_turned _ _ _).trans ?_
  rw [newField, mulVec_mulVec, mul_eq_one_comm.1 h.mul_transpose, one_mulVec, frameSum_apply]
  simp [discFrame]

theorem frameMul_newFrame (x : ℂ) :
    frameMul (newFrame l R D u w) (newField l R D u w) (D (0, x)) = D (0, I * x) := by
  rw [← frameMul_discFrame h.area_pos h.isInvertible]
  exact congrArg (· (D (0, x))) (frameMul_turned h.isInvertible h.mul_transpose h.det_eq_one _)

end IsGeneral

/-- Where the structure does not change, neither does the frame. -/
theorem newFrame_eq {e : Fin 3 → ℝ × ℂ} {v : Fin 3 → ℝ} (he : (frameSum e).IsInvertible)
    (hv : v ⬝ᵥ v = 1) (hη : ∀ a b, tubeArea l (frameSum e a) (frameSum e b) = v ⬝ᵥ (a ⨯₃ b))
    (hR : R = frameSum e v) (hD : frameMul e v (D (0, 1)) = D (0, I)) (h : 0 < discArea l R D) :
    newFrame l R D (e 1) (e 2) = e ∧ newField l R D (e 1) (e 2) = v := by
  obtain ⟨h1, A, hA, hd, h2, h3⟩ := exists_rotation_frame (f := discFrame l R D) he hv hη hR
    (frameMul_discFrame_one he hv hR hD) (tubeArea_discFrame h)
  have h4 (k : Fin 3) : (frameSum (discFrame l R D)).inverse (e k) = A k :=
    h1.inverse_apply_eq.2 (h2 k)
  have h5 : frameTurn (discFrame l R D) (e 1) (e 2) = A := by
    rw [frameTurn, h4, h4, orthonormalised_eq hA hd]
  refine ⟨funext fun k => ?_, ?_⟩
  · rw [newFrame, h5, ← h2]
  · rw [newField, h5, ← h3]

/-- The frame where the discs are planes. -/
theorem newFrame_inr (h0 : R.1 ≠ 0) :
    newFrame l R (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)) (0, 1) (0, I) = ![R, (0, 1), (0, I)] ∧
      newField l R (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)) (0, 1) (0, I) = ![1, 0, 0] := by
  have h1 : discFrame l R (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)) = ![R, (0, 1), (0, I)] := by
    simp [discFrame, tubeArea_apply]
  have h2 := isInvertible_frameSum_vec h0
  have h3 : (frameSum ![R, (0, 1), (0, I)]).inverse (0, 1) = (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 :=
    h2.inverse_apply_eq.2 (by rw [frameSum_vec]; simp)
  have h4 : (frameSum ![R, (0, 1), (0, I)]).inverse (0, I) = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 :=
    h2.inverse_apply_eq.2 (by rw [frameSum_vec]; simp)
  have h5 : frameTurn (discFrame l R (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ))) (0, 1) (0, I) = 1 := by
    rw [h1, frameTurn, h3, h4, orthonormalised_eq (by simp) det_one]
  constructor
  · funext k
    rw [newFrame, h5, h1, frameSum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [one_apply_ne' hj]
    · simp
  · rw [newField, h5, one_mulVec]
    ext i
    fin_cases i <;> rfl

end EmbeddedContact.Flat
