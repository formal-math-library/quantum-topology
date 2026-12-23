import Canon.Lemmas.Casson.Sign.Orientation
import Canon.Bridge.Proofs.Casson.Heegaard.Sign.SlotBlock
import Canon.Other.Proofs.Lemmas.Manifold.Casson.LocalSign
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SmoothTuple.Differential

/-!
# Left and right translated velocities

The other part of the library translates velocities of curves of tuples to the identity on the left, this one
on the right.  The change is conjugation by the tuple slot by slot, a matrix of determinant one.
It takes differentials of word maps to values of crossed homomorphisms, orbit directions to the
opposite ones and intersection frames to frames.

## Main results

* `Casson.HeegaardSign.translate_velocity`, `Casson.HeegaardSign.translate_orbitMatrix`
* `Casson.HeegaardSign.translate_differentialMatrix_wordMap`,
  `Casson.HeegaardSign.relatorDifferential_eq_relatorMatrix_mul`
* `Casson.HeegaardSign.intersectionFrame_eq_frame`
-/

noncomputable section

open Matrix SU2Rep Topology
open Canon.CassonHeegaard (SUTwoTuple HasTangent HasTangents velocity orbitMatrix
  differentialMatrix wordMap relatorDifferential intersectionFrame entries suTwoUnit oneParameter)

namespace Casson.HeegaardSign

variable {ι κ : Type*}

/-- The translation of a vector. -/
theorem translate_mulVec [DecidableEq ι] [Fintype ι] (x : SUTwoTuple ι) (v : ι × Fin 3 → ℝ)
    (i : ι) (t : Fin 3) :
    (slotBlock x *ᵥ v) (i, t) =
      su2CoordLin t ((x i).1 * su2Mat (v (i, 0)) (v (i, 1)) (v (i, 2)) * (x i)⁻¹.1) := by
  rw [← adMatrix_mulVec (x i) (fun m => v (i, m))]
  simp [mulVec, dotProduct, slotBlock, Fintype.sum_prod_type]

/-- The translated velocity of a curve is the right translated one. -/
theorem translate_velocity [DecidableEq ι] [Fintype ι] {c : ℝ → SUTwoTuple ι}
    {D : ι → Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ i, HasTangent (fun t => c t i) (D i)) (i : ι)
    (t : Fin 3) :
    (slotBlock (c 0) *ᵥ velocity c) (i, t) = su2CoordLin t (D i * star (c 0 i).1) := by
  rw [translate_mulVec]
  have h := (hD i).ofCoords_toCoords
  rw [ofCoords_eq] at h
  simp only [Canon.CassonHeegaard.velocity_eq hD]
  rw [h, SU2Rep.coe_inv, ← Matrix.mul_assoc (c 0 i).1,
    Canon.CharacterVariety.self_mul_star_suTwo, Matrix.one_mul]

/-- The right translated tangent of a curve in `SU(2)` is in `su(2)`. -/
theorem tangent_mul_star_mem {c : ℝ → specialUnitaryGroup (Fin 2) ℂ}
    {D : Matrix (Fin 2) (Fin 2) ℂ} (h : HasTangent c D) : D * star (c 0).1 ∈ su2 := by
  have e := h.ofCoords_toCoords
  rw [ofCoords_eq] at e
  have h1 : D * star (c 0).1 = (c 0).1 * (star (c 0).1 * D) * (c 0)⁻¹.1 := by
    rw [SU2Rep.coe_inv, ← Matrix.mul_assoc, Canon.CharacterVariety.self_mul_star_suTwo,
      Matrix.one_mul]
  rw [h1, ← e]
  exact conj_mem_su2 _ (su2Mat_mem _ _ _)

/-- The translated orbit directions are the opposite orbit directions. -/
theorem translate_orbitMatrix {g : ℕ} (x : SUTwoTuple (Fin g × Fin 2)) :
    slotBlock x * orbitMatrix x = -orbitDirections x := by
  ext ⟨i, t⟩ l
  have e : (slotBlock x * orbitMatrix x) (i, t) l =
      (slotBlock x *ᵥ fun r => orbitMatrix x r l) (i, t) := rfl
  rw [e, translate_mulVec]
  simp only [Canon.CassonHeegaard.orbitMatrix_apply]
  set u := suTwoUnit l with hu
  have hu' : u = su2Mat ((Pi.single l 1 : Fin 3 → ℝ) 0) ((Pi.single l 1 : Fin 3 → ℝ) 1)
      ((Pi.single l 1 : Fin 3 → ℝ) 2) := by
    rw [hu, Canon.CassonHeegaard.suTwoUnit_eq_ofCoords, ofCoords_eq]
  have hmem : star (x i).1 * u * (x i).1 - u ∈ su2 := by
    rw [hu']
    refine su2.sub_mem ?_ (su2Mat_mem _ _ _)
    have h := conj_mem_su2 (x i)⁻¹ (su2Mat_mem ((Pi.single l 1 : Fin 3 → ℝ) 0)
      ((Pi.single l 1 : Fin 3 → ℝ) 1) ((Pi.single l 1 : Fin 3 → ℝ) 2))
    rwa [inv_inv, SU2Rep.coe_inv] at h
  simp only [toCoords_eq]
  rw [su2Mat_su2CoordLin hmem, Matrix.neg_apply, orbitDirections, LinearMap.toMatrix'_apply]
  simp only [orbit, orbitDiff_apply, FreeGroup.lift_apply_of, ← hu']
  rw [← map_neg]
  congr 1
  rw [neg_sub, Matrix.mul_sub, Matrix.sub_mul, SU2Rep.coe_inv, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Canon.CharacterVariety.self_mul_star_suTwo, Matrix.one_mul,
    Matrix.mul_assoc u, Canon.CharacterVariety.self_mul_star_suTwo, Matrix.mul_one]

section Word

/-- Along a curve of tuples the value of a word moves by the crossed homomorphism of the right
translated velocity. -/
theorem hasTangent_lift (w : FreeGroup κ) {c : ℝ → SUTwoTuple κ}
    {D : κ → Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ k, HasTangent (fun t => c t k) (D k)) :
    ∃ E, HasTangent (fun t => FreeGroup.lift (c t) w) E ∧
      E * star (FreeGroup.lift (c 0) w).1 =
        freeCocycle (FreeGroup.lift (c 0)) (fun k => D k * star (c 0 k).1) w := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, by simpa using Canon.CassonHeegaard.hasTangent_const 1,
      by simp [freeCocycle_one]⟩
  | of k => exact ⟨D k, by simpa using hD k, by simp [freeCocycle_of]⟩
  | inv_of k _ =>
    refine ⟨star (D k), by simpa only [map_inv, FreeGroup.lift_apply_of] using (hD k).inv, ?_⟩
    have hskew := (mem_su2_iff.1 (tangent_mul_star_mem (hD k))).1
    rw [← Matrix.star_eq_conjTranspose, star_mul, star_star] at hskew
    rw [freeCocycle_inv_of]
    simp only [map_inv, FreeGroup.lift_apply_of, SU2Rep.coe_inv, star_star]
    calc star (D k) * (c 0 k).1
        = star (c 0 k).1 * ((c 0 k).1 * star (D k)) * (c 0 k).1 := by
          rw [← Matrix.mul_assoc, Canon.CharacterVariety.star_mul_self_suTwo, Matrix.one_mul]
      _ = _ := by rw [hskew, Matrix.mul_neg, Matrix.neg_mul]
  | mul a b ha hb =>
    obtain ⟨A, hA, hA'⟩ := ha
    obtain ⟨B, hB, hB'⟩ := hb
    refine ⟨_, by simpa only [map_mul] using hA.mul hB, ?_⟩
    rw [freeCocycle_mul, ← hA', ← hB']
    simp only [map_mul, Submonoid.coe_mul, star_mul, SU2Rep.coe_inv, Matrix.add_mul,
      ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc A, Canon.CharacterVariety.self_mul_star_suTwo, Matrix.mul_one]

variable [Fintype κ] [DecidableEq κ]

omit [Fintype κ] in
/-- A curve through a tuple with a coordinate velocity, along which differential matrices are
taken. -/
theorem exists_coordinateCurve (u : SUTwoTuple κ) (k : κ) (l : Fin 3) :
    ∃ c : ℝ → SUTwoTuple κ, ∃ D : κ → Matrix (Fin 2) (Fin 2) ℂ,
      c 0 = u ∧ velocity c = Pi.single (k, l) 1 ∧ (∀ j, HasTangent (fun s => c s j) (D j)) ∧
      ∀ (f : SUTwoTuple κ → SUTwoTuple ι) (r : ι × Fin 3),
        velocity (fun s => f (c s)) r = differentialMatrix f u r (k, l) := by
  choose D hD using Canon.CassonHeegaard.hasTangents_update u k l
  exact ⟨_, D, by simp [Canon.CassonHeegaard.oneParameter_zero],
    Canon.CassonHeegaard.velocity_update u k l, hD, fun _ _ => rfl⟩

/-- The matrix of values on the words of crossed homomorphisms at a tuple. -/
def wordTangent (w : ι → FreeGroup κ) (u : SUTwoTuple κ) : Matrix (ι × Fin 3) (κ × Fin 3) ℝ :=
  LinearMap.toMatrix' (LinearMap.pi fun p : ι × Fin 3 =>
    su2CoordLin p.2 ∘ₗ freeCocycleLin (FreeGroup.lift u) (w p.1) ∘ₗ su2Family κ)

/-- The value of the matrix on a vector. -/
theorem wordTangent_mulVec (w : ι → FreeGroup κ) (u : SUTwoTuple κ) (ξ : κ × Fin 3 → ℝ)
    (i : ι) (t : Fin 3) :
    (wordTangent w u *ᵥ ξ) (i, t) =
      su2CoordLin t (freeCocycle (FreeGroup.lift u) (su2Family κ ξ) (w i)) := by
  rw [wordTangent, LinearMap.toMatrix'_mulVec]
  rfl

/-- The translated differential of a word map. -/
theorem translate_differentialMatrix_wordMap [Fintype ι] [DecidableEq ι] (w : ι → FreeGroup κ)
    (u : SUTwoTuple κ) :
    slotBlock (wordMap w u) * differentialMatrix (wordMap w) u =
      wordTangent w u * slotBlock u := by
  ext ⟨i, t⟩ ⟨k, l⟩
  obtain ⟨c, D, hc0, hv, hD, hcol⟩ := exists_coordinateCurve (ι := ι) u k l
  choose E hE hE' using fun j => hasTangent_lift (w j) (c := c) hD
  have h1 : (slotBlock u *ᵥ Pi.single (k, l) 1) =
      fun p => su2CoordLin p.2 (D p.1 * star (c 0 p.1).1) := by
    funext p
    obtain ⟨j, m⟩ := p
    rw [← hv, ← hc0]
    exact translate_velocity hD j m
  have h2 : su2Family κ (slotBlock u *ᵥ Pi.single (k, l) 1) =
      fun j => D j * star (c 0 j).1 := by
    funext j
    rw [su2Family_apply, h1]
    dsimp only
    have hm : D j * star (c 0 j).1 ∈ su2 := tangent_mul_star_mem (c := fun s => c s j) (hD j)
    exact su2Mat_su2CoordLin hm
  have h3 := wordTangent_mulVec w u (slotBlock u *ᵥ Pi.single (k, l) 1) i t
  rw [h2, mulVec_mulVec, mulVec_single_one, col_apply] at h3
  have h4 : velocity (fun s => wordMap w (c s)) =
      fun r => differentialMatrix (wordMap w) u r (k, l) := funext (hcol _)
  have h5 := translate_velocity (c := fun s => wordMap w (c s)) (D := E) hE i t
  rw [h4, hc0] at h5
  refine h5.trans ?_
  rw [h3, hc0]
  congr 1
  have := hE' i
  rw [hc0] at this
  exact this

end Word

/-- The relator of this library is the standard word of the other one. -/
theorem relator_eq_orientableWord (g : ℕ) :
    relator g = Canon.SurfaceWord.orientableWord g := by
  rw [relator_eq_prod]
  rfl

/-- On the relation the differential of the relator is the matrix of relator values, after
translation. -/
theorem relatorDifferential_eq_relatorMatrix_mul {g : ℕ} {x : SUTwoTuple (Fin g × Fin 2)}
    (hx : FreeGroup.lift x (relator g) = 1) :
    relatorDifferential x = relatorMatrix x * slotBlock x := by
  have h := translate_differentialMatrix_wordMap
    (fun _ : Unit => Canon.SurfaceWord.orientableWord g) x
  have h1 : slotBlock (wordMap (fun _ : Unit => Canon.SurfaceWord.orientableWord g) x) = 1 := by
    ext p q
    simp only [slotBlock, Matrix.of_apply, wordMap, ← relator_eq_orientableWord, hx,
      adMatrix_one, Matrix.one_apply, Prod.ext_iff, if_true]
    simp
  rw [h1, Matrix.one_mul] at h
  ext t q
  rw [Canon.CassonHeegaard.relatorDifferential_eq, h, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [wordTangent, relatorMatrix, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply,
    relatorLin_apply, ← relator_eq_orientableWord]
  rfl

variable {g n : ℕ}

/-- The tangent columns of an intersection frame: those of `D A` without the last block, then
those of `E B` without the last block. -/
def frameTangents (hn : n + 6 = 6 * g) (D E : Matrix (Slot g) (Fin g × Fin 3) ℝ)
    (A B : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ) : Matrix (Slot g) (Fin n) ℝ :=
  Matrix.of fun r j =>
    if h : (j : ℕ) < 3 * g - 3 then
      (D * A) r (⟨j / 3, by omega⟩, ⟨j % 3, by omega⟩)
    else (E * B) r (⟨(j - (3 * g - 3)) / 3, by omega⟩, ⟨(j - (3 * g - 3)) % 3, by omega⟩)

/-- An intersection frame is a frame of tangents, orbit and normals. -/
theorem intersectionFrame_eq_frame (hn : n + 6 = 6 * g) (D E : Matrix (Slot g) (Fin g × Fin 3) ℝ)
    (A B : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ) (J N : Matrix (Slot g) (Fin 3) ℝ) :
    intersectionFrame D E A B J N = frame hn (frameTangents hn D E A B) J N := by
  ext r p
  obtain ⟨v, rfl⟩ := (frameColumns hn).surjective p
  rw [frame, submatrix_apply, id, Equiv.symm_apply_apply, intersectionFrame, Matrix.of_apply]
  obtain ⟨⟨⟨i, c⟩, l⟩, hp⟩ : ∃ q, q = frameColumns hn v := ⟨_, rfl⟩
  rw [← hp]
  have hl := l.2
  have hci := c.2
  have hi := i.2
  rcases v with j | j | j
  · have h := position_frameColumns_inl hn j
    rw [← hp] at h
    simp only [position] at h ⊢
    simp only [fromCols_apply_inl, frameTangents, Matrix.of_apply]
    have hj := j.2
    by_cases h1 : 2 * (i : ℕ) + c + 1 < g
    · rw [dif_pos h1, dif_pos (by omega)]
      refine congrArg _ (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only <;> omega
    · rw [dif_neg h1, dif_pos (by omega), dif_neg (by omega)]
      refine congrArg _ (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only <;> omega
  · have h := position_frameColumns_inr_inl hn j
    rw [← hp] at h
    simp only [position] at h ⊢
    have hj := j.2
    rw [dif_neg (by omega), dif_neg (by omega), if_pos (show _ = _ by omega), fromCols_apply_inr,
      fromCols_apply_inl]
    congr 1
    exact Fin.ext (show _ = _ by omega)
  · have h := position_frameColumns_inr_inr hn j
    rw [← hp] at h
    simp only [position] at h ⊢
    have hj := j.2
    rw [dif_neg (by omega), dif_neg (by omega), if_neg (show ¬_ by omega), fromCols_apply_inr,
      fromCols_apply_inr]
    congr 1
    exact Fin.ext (show _ = _ by omega)

/-- A matrix on the left multiplies every part of a frame. -/
theorem mul_frame (hn : n + 6 = 6 * g) (P : Matrix (Slot g) (Slot g) ℝ)
    (T : Matrix (Slot g) (Fin n) ℝ) (J N : Matrix (Slot g) (Fin 3) ℝ) :
    P * frame hn T J N = frame hn (P * T) (P * J) (P * N) := by
  simp only [frame]
  rw [← mul_fromCols, ← mul_fromCols]
  rfl

/-- Translation does not change the determinant of an intersection frame. -/
theorem det_intersectionFrame_eq (hn : n + 6 = 6 * g) (x : SUTwoTuple (Fin g × Fin 2))
    (D E : Matrix (Slot g) (Fin g × Fin 3) ℝ) (A B : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ)
    (N : Matrix (Slot g) (Fin 3) ℝ) :
    (intersectionFrame D E A B (orbitMatrix x) N).det =
      (frame hn (slotBlock x * frameTangents hn D E A B) (-orbitDirections x)
        (slotBlock x * N)).det := by
  rw [← translate_orbitMatrix, ← mul_frame, det_mul, det_slotBlock, one_mul,
    intersectionFrame_eq_frame hn]

end Casson.HeegaardSign

end
