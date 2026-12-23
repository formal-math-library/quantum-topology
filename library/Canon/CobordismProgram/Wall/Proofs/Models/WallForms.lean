import Canon.CobordismGeneral.Generation.Proofs.Cap.ConvexMember
import Canon.CobordismGeneral.Generation.Proofs.Models.Framing
import Canon.CobordismProgram.Wall.Proofs.Models.WallPositions

/-!
# The rows and forms of framings in the hyperplane of the wall

The timed rows of framings in the hyperplane do not see the last coordinate and their forms are
those of the hyperplane plus its square.  Over boxes which are bounded uniformly in the
parameters, with the profile bounded below there, that coordinate is bounded.  So such models
suit the positions of the wall.

## Main results

* `CobordismProgram.Collar.modelBilin_eq_add_sq`: the form splits off the square.
* `CobordismProgram.Collar.isWallModel_timedRows`: models of framings in the hyperplane.
-/

open Set Matrix Canon Canon.Bordism CobordismLow
open CobordismGeneral.Generation (Coord Rows Forms FramingSpace profileTimes timedRows modelForm
  frameProjection framingRows framingRows_apply frameProjection_eq_zero_of_rows
  frameProjection_eq_sum timedRow timedRow_apply timedRow_apply_row modelBilin modelBilin_apply
  modelBilin_zero_nonneg)
open scoped Matrix

noncomputable section

namespace CobordismProgram.Collar

variable {d kk : ℕ}

/-- Products with vectors of the hyperplane see the wall only. -/
theorem dotProduct_wallCoords {b : Coord (d + 1)} (hb : b (Fin.last d) = 0) (u : Coord (d + 1)) :
    b ⬝ᵥ wallCoords u = b ⬝ᵥ u :=
  Finset.sum_congr rfl fun r _ ↦ by
    rcases eq_or_ne r (Fin.last d) with rfl | hr
    · simp [hb]
    · simp [wallCoords, hr]

/-- The square of a vector is that of its part on the wall plus that of the last coordinate. -/
theorem dotProduct_self_wallCoords (u : Coord (d + 1)) :
    u ⬝ᵥ u = wallCoords u ⬝ᵥ wallCoords u + u (Fin.last d) ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_castSucc, wallCoords_last, mul_zero, add_zero]
  simp [wallCoords, sq]

variable {B : Fin kk → Coord (d + 1)} (hB : ∀ i, B i (Fin.last d) = 0)
include hB

/-- The projection on vectors of the hyperplane sees the wall only. -/
theorem frameProjection_wallCoords (u : Coord (d + 1)) :
    frameProjection B (wallCoords u) = frameProjection B u := by
  rw [← sub_eq_zero, ← map_sub]
  exact frameProjection_eq_zero_of_rows (funext fun i ↦ by
    simp [framingRows_apply, dotProduct_sub, dotProduct_wallCoords (hB i)])

/-- The timed rows see the wall only. -/
theorem timedRow_wallCoords (u : Coord (d + 1)) :
    timedRow B (wallCoords u) = timedRow B u := funext fun j ↦ by
  simp only [timedRow_apply]
  split_ifs
  · exact dotProduct_wallCoords (hB _) u
  · rfl

/-- **The form splits off the square of the last coordinate.** -/
theorem modelBilin_eq_add_sq (c : ℕ) (u : Coord (d + 1)) :
    modelBilin c B u u =
      modelBilin c B (wallCoords u) (wallCoords u) + u (Fin.last d) ^ 2 := by
  have hP : frameProjection B u (Fin.last d) = 0 := by
    simp [frameProjection_eq_sum, Finset.sum_apply, hB]
  rw [modelBilin_apply, modelBilin_apply, sub_dotProduct, sub_dotProduct,
    frameProjection_wallCoords hB, dotProduct_wallCoords hP, dotProduct_self_wallCoords u]
  simp only [dotProduct_wallCoords (hB _)]
  ring

omit hB
variable {P : Type} [TopologicalSpace P] {k : Fin (d + 1) → ℕ} {D : MovingGrid P k}
  {μ : Coord d × P → ℝ} {B : C(P, FramingSpace kk (d + 1))}

/-- **Models of framings in the hyperplane suit the positions of the wall** when the negative
vectors are timed, the box is bounded and the profile is bounded below on it. -/
theorem isWallModel_timedRows (hB : ∀ p i, (B p).1 i (Fin.last d) = 0) {c : ℕ}
    (hc : ∀ i : Fin kk, (i : ℕ) < c → kk ≤ d + i)
    (hbox : ∃ R, ∀ r p, |D.lo r 0 p| ≤ R ∧ |D.hi r (Fin.last _) p| ≤ R)
    (hμ : ∃ R, ∀ x p, (∀ i : Fin d,
      x i ∈ Ioo (D.lo i.castSucc 0 p) (D.hi i.castSucc (Fin.last _) p)) → -R ≤ μ (x, p)) :
    IsWallModel D (timedRows B) μ (modelForm B c) where
  rows_eq p u := timedRow_wallCoords (hB p) u
  form_eq p u := modelBilin_eq_add_sq (hB p) c u
  bounded := by
    obtain ⟨R, hR⟩ := hbox
    obtain ⟨R', hR'⟩ := hμ
    refine ⟨(R + R' + (kk : ℝ) * R ^ 2) + 1, fun ⟨u, p⟩ hq ↦ ?_⟩
    have hlo : ∀ r, -R ≤ D.lo r 0 p := fun r ↦ (abs_le.1 (hR r p).1).1
    have hhi : ∀ r, D.hi r (Fin.last _) p ≤ R := fun r ↦ (abs_le.1 (hR r p).2).2
    have hrow : ∀ i : Fin d, timedRow (B p).1 u i ∈
        Ioo (D.lo i.castSucc 0 p) (D.hi i.castSucc (Fin.last _) p) := fun i ↦ by
      simpa using hq i.castSucc
    have hlast : μ (timedRow (B p).1 u, p) + modelBilin c (B p).1 u u ≤ R :=
      le_trans (by simpa using (hq (Fin.last d)).2.le) (hhi _)
    have hsq : ∀ i : Fin kk, (if (i : ℕ) < c then ((B p).1 i ⬝ᵥ u) * ((B p).1 i ⬝ᵥ u) else 0) ≤
        R ^ 2 := fun i ↦ by
      split_ifs with hi
      · have := hc i hi
        have h := hrow ⟨d + i - kk, by omega⟩
        rw [timedRow_apply_row (B p).1 u (i := i) (by simp only; omega)] at h
        nlinarith [hlo (Fin.castSucc ⟨d + i - kk, by omega⟩),
          hhi (Fin.castSucc ⟨d + i - kk, by omega⟩), h.1, h.2]
      · exact sq_nonneg R
    have hsum : (∑ i : Fin kk, if (i : ℕ) < c then ((B p).1 i ⬝ᵥ u) * ((B p).1 i ⬝ᵥ u) else 0) ≤
        (kk : ℝ) * R ^ 2 :=
      (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hsq i).trans_eq (by simp)
    have h0 : u (Fin.last d) ^ 2 ≤ modelBilin 0 (B p).1 u u := by
      rw [modelBilin_eq_add_sq (hB p) 0 u]
      exact le_add_of_nonneg_left (modelBilin_zero_nonneg (B p) _)
    simp only [modelBilin_apply, Nat.not_lt_zero, if_false, Finset.sum_const_zero, sub_zero] at h0
    rw [modelBilin_apply] at hlast
    have hμ' := hR' _ p hrow
    nlinarith [abs_nonneg (u (Fin.last d)), sq_abs (u (Fin.last d)),
      sq_nonneg (|u (Fin.last d)| - 1)]

end CobordismProgram.Collar
