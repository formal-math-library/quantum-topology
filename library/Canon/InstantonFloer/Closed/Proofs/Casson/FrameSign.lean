/-
The sign of the finite complex at a meeting and at the trivial tuple.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.Sign
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Change.WordAutomorphism

/-!
# The sign of the finite complex of a Heegaard pair

The deformation complex of two word maps at a meeting is rolled up to the square matrix
`Canon.CassonHeegaard.pairSystem D E Rᵀ Ju Jv`: the differentials `D` and `-E` on the slots of the
surface, bordered by the transposed differential of the relation and by the transposed orbit.  Its
determinant has the sign opposite to the local sign of the meeting, so minus its transpose has the
local sign itself.  At the trivial tuple the relation and the orbit vanish and the block `(D, -E)`
has the determinant of the homology matrix, cubed, up to `(-1) ^ g`.

## Main results

* `FarTopology.InstantonClosed.Casson.sign_det_pairSystem`: the sign at a meeting.
* `FarTopology.InstantonClosed.Casson.sign_det_neg_transpose_pairSystem`: the same for minus the
  transpose.
* `FarTopology.InstantonClosed.Casson.det_trivialBlock`: the determinant at the trivial tuple.
-/

noncomputable section

open Matrix Canon Canon.CassonHeegaard
open scoped Kronecker

namespace FarTopology.InstantonClosed.Casson

variable {g : ℕ}

/-- Exchanging the last block with the new coordinates is odd: three transpositions. -/
theorem sign_lastSwap (z : Fin g × Fin 2) : Equiv.Perm.sign (lastSwap z) = -1 := by
  classical
  have h : lastSwap z = Equiv.swap (Sum.inl (z, 0)) (Sum.inr 0) *
      (Equiv.swap (Sum.inl (z, 1)) (Sum.inr 1) * Equiv.swap (Sum.inl (z, 2)) (Sum.inr 2)) := by
    ext (⟨j, l⟩ | l)
    · by_cases hj : j = z
      · subst hj
        fin_cases l <;> simp [lastSwap_inl, Equiv.swap_apply_def]
      · simp [lastSwap_inl, hj, Equiv.swap_apply_def]
    · fin_cases l <;> simp [lastSwap_inr, Equiv.swap_apply_def]
  rw [h, map_mul, map_mul, Equiv.Perm.sign_swap (by simp), Equiv.Perm.sign_swap (by simp),
    Equiv.Perm.sign_swap (by simp)]
  decide

variable {D E : Matrix ((Fin g × Fin 2) × Fin 3) (Fin g × Fin 3) ℝ}
  {Ju Jv : Matrix (Fin g × Fin 3) (Fin 3) ℝ} {J : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ}
  {R : Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ} {s : ℤ}

/-- The rolled up complex at transverse frames has the sign opposite to theirs. -/
theorem sign_det_pairSystem (hD : D * Ju = J) (hE : E * Jv = J) (hRD : R * D = 0)
    (hRE : R * E = 0) (H : IsFrameSign D E Ju Jv J R s) :
    (SignType.sign (pairSystem D E Rᵀ Ju Jv).det : ℤ) = -s := by
  classical
  obtain ⟨A, B, N, dA, dB, dN, hA, hB, hd⟩ := H
  simp only at hd
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exfalso
    rw [show R * N = 0 by ext; simp [Matrix.mul_apply], det_zero] at dN
    exact lt_irrefl _ dN
  have hd0 : (intersectionFrame D E A B J N).det ≠ 0 := by
    rcases hd with ⟨h, -⟩ | ⟨h, -⟩
    exacts [h.ne', h.ne]
  have hRJ : R * J = 0 := by rw [← hD, ← Matrix.mul_assoc, hRD, Matrix.zero_mul]
  have hR : 0 < (R * Rᵀ).det := by
    have hu : IsUnit ((R * N)ᵀ).det := by
      rw [det_transpose]; exact isUnit_iff_ne_zero.2 dN.ne'
    have hinj : Function.Injective Rᵀ.mulVec := by
      intro x y hxy
      refine Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hu) ?_
      simp only [transpose_mul, ← Matrix.mulVec_mulVec, hxy]
    have h := (Matrix.PosDef.conjTranspose_mul_self Rᵀ hinj).det_pos
    simpa [conjTranspose_eq_transpose_of_trivial] using h
  obtain ⟨t, ht, hF⟩ := det_intersectionFrame_pos hg hA hA hB hB hD hE hRD hRE hRJ dA dA dB dB dN
    hR hd0
  set z := slot (2 * g - 1) (by omega : 2 * g - 1 < 2 * g)
  have hz : ∀ l, position (z, l) + 1 = 2 * g := fun l => by rw [position_slot]; omega
  set v := (fromRows Ju Jv).submatrix (pairSlot (g := g)) id with hv
  have hinj : Function.Injective v.mulVec := fun x y hxy => injective_mulVec_orbit hg hd0 <| by
    rw [← hD, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    funext p
    simpa [hv, Matrix.mulVec, dotProduct] using congrFun hxy (pairSlot.symm (Sum.inl p))
  have hgram : 0 < (vᵀ * v).det := by
    have h := (Matrix.PosDef.conjTranspose_mul_self v hinj).det_pos
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hk := det_pairSystem (N := Rᵀ) hz hD hE hA hB
  rw [← hv, hF, sign_lastSwap] at hk
  push_cast at hk
  have hAB : (0 : ℝ) < A.det * B.det := mul_pos dA dB
  have hc : 0 < (vᵀ * v).det * t / (A.det * B.det) := by positivity
  have hdet : (pairSystem D E Rᵀ Ju Jv).det =
      -((intersectionFrame D E A B J N).det * ((vᵀ * v).det * t / (A.det * B.det))) := by
    rw [← mul_div_assoc, ← neg_div, eq_div_iff hAB.ne']
    linear_combination hk
  rw [hdet, Left.sign_neg, sign_mul, sign_pos hc, mul_one]
  rcases hd with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp [h]

/-- Minus the transpose of the rolled up complex has the sign of the frames. -/
theorem sign_det_neg_transpose_pairSystem (hD : D * Ju = J) (hE : E * Jv = J) (hRD : R * D = 0)
    (hRE : R * E = 0) (H : IsFrameSign D E Ju Jv J R s) :
    (SignType.sign (-(pairSystem D E Rᵀ Ju Jv)ᵀ).det : ℤ) = s := by
  rw [det_neg, det_transpose]
  have hodd : (-1 : ℝ) ^ Fintype.card ((Fin g × Fin 2) × Fin 3 ⊕ Fin 3) = -1 :=
    Odd.neg_one_pow ⟨3 * g + 1, by simp; ring⟩
  rw [hodd, neg_one_mul, Left.sign_neg, SignType.coe_neg,
    sign_det_pairSystem hD hE hRD hRE H, neg_neg]

/-- The block of the differentials at the trivial tuple is the homology matrix, transposed and
tensored with the three directions, with the sign changed on the second handlebody. -/
theorem det_trivialBlock (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)) :
    ((fromCols (differentialMatrix (restriction wU) 1)
        (-differentialMatrix (restriction wV) 1)).submatrix id pairSlot).det =
      (-1) ^ g * ((homologyMatrix wU wV).det : ℝ) ^ 3 := by
  classical
  let σ : (Fin g × Fin 2) × Fin 3 → ℝ := fun r =>
    Sum.elim (fun _ => 1) (fun _ => -1) (pairSlot r)
  have key : (fromCols (differentialMatrix (restriction wU) 1)
      (-differentialMatrix (restriction wV) 1)).submatrix id pairSlot =
      ((((homologyMatrix wU wV).map (Int.cast : ℤ → ℝ))ᵀ) ⊗ₖ
        (1 : Matrix (Fin 3) (Fin 3) ℝ)) * Matrix.diagonal σ := by
    have hw : ∀ w : Fin g × Fin 2 → FreeGroup (Fin g), restriction w = wordMap w := fun w => rfl
    ext c r
    obtain ⟨x, l⟩ := r
    obtain ⟨q, rfl⟩ := (sumSlot (g := g)).surjective x
    rw [Matrix.mul_diagonal, hw, hw, differentialMatrix_wordMap_one, differentialMatrix_wordMap_one]
    rcases q with k | k
    · have hs : sumSlot (Sum.inl k) = slot k (by omega) := sumSlot_inl k
      have hp : 2 * ((sumSlot (Sum.inl k)).1 : ℕ) + (sumSlot (Sum.inl k)).2 = k := by
        have := position_slot (k : ℕ) (show (k : ℕ) < 2 * g by omega) l
        rw [hs]; exact this
      simp [σ, pairSlot, homologyMatrix, hp, exponentMatrix_apply_eq_exponentSum]
    · have hs : sumSlot (Sum.inr k) = slot (g + k) (by omega) := sumSlot_inr k
      have hp : 2 * ((sumSlot (Sum.inr k)).1 : ℕ) + (sumSlot (Sum.inr k)).2 = g + k := by
        have := position_slot (g + k : ℕ) (show (g + k : ℕ) < 2 * g by omega) l
        rw [hs]; exact this
      simp [σ, pairSlot, homologyMatrix, hp, exponentMatrix_apply_eq_exponentSum]
  have hσ : ∏ r, σ r = (-1) ^ g := by
    rw [Fintype.prod_equiv pairSlot σ (Sum.elim (fun _ => 1) fun _ => -1) fun r => rfl,
      Fintype.prod_sum_type]
    simp [Odd.neg_one_pow (show Odd 3 by decide), pow_mul']
  rw [key, det_mul, det_kronecker, det_diagonal, hσ, det_one, one_pow, mul_one, det_transpose,
    Fintype.card_fin, mul_comm]
  congr 2
  exact ((Int.castRingHom ℝ).map_det _).symm

end FarTopology.InstantonClosed.Casson

end
