import Canon.CobordismGeneral.Sites.Proofs.Patches.Moved

/-!
# Moving marks from the even slots to the first ones

Marks written in the even coordinates move linearly to the first coordinates, and at every stage
of the motion the coordinates determine the mark.  The motion serves the zoom at a Morse centre
and the packing of the positions of the models at a birth.

## Main definitions

* `CobordismGeneral.Generation.zoomPosition`: the moving positions.

## Main results

* `CobordismGeneral.Generation.injective_zoomPosition`: they determine the mark.
* `CobordismGeneral.Generation.inclLinear_zoomPosition_zero`: the start is the standard position.
-/

open Function Canon.Bordism CobordismLow
open CobordismLow.Patches (padCoords markPoint)
open CobordismGeneral.Sites (evenCoords evenCoords_apply markPosition)

noncomputable section

namespace CobordismGeneral.Generation

/-- The positions moving from the even coordinates to the first ones. -/
def zoomPosition (n : ℕ) (t : ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (2 * (n + 1)) → ℝ) :=
  (1 - t) • evenCoords n _ + t • padCoords (n + 1) _

/-- At each stage the positions determine the vector. -/
theorem injective_zoomPosition (n : ℕ) (t : ℝ) : Injective (zoomPosition n t) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht
  · refine funext fun r ↦ ?_
    have := congrFun hz ⟨2 * r, by omega⟩
    simpa [zoomPosition, evenCoords_apply] using this
  suffices h : ∀ i, ∀ r : Fin (n + 1), (r : ℕ) = i → z r = 0 from funext fun r ↦ h r r rfl
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro r hr
    have hd := congrFun hz ⟨r, by omega⟩
    simp only [zoomPosition, evenCoords, _root_.add_apply, _root_.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_pi', Pi.zero_apply] at hd
    rw [Patches.padCoords_apply_of_lt z (⟨r, by omega⟩ : Fin (2 * (n + 1))) r.2] at hd
    split_ifs at hd with he
    · rcases Nat.eq_zero_or_pos (r : ℕ) with h0 | h0
      · have e : (⟨(r : ℕ) / 2, he.2⟩ : Fin (n + 1)) = r :=
          Fin.ext (by simp only; omega)
        simp only [e, ContinuousLinearMap.proj_apply] at hd
        linear_combination hd
      · have hz₂ : z ⟨(r : ℕ) / 2, he.2⟩ = 0 :=
          ih ((r : ℕ) / 2) (by omega) ⟨(r : ℕ) / 2, he.2⟩ rfl
        simpa [hz₂, ht] using hd
    · simpa [ht] using hd

/-- The standard position in the even coordinates. -/
theorem inclLinear_zoomPosition_zero {n : ℕ} (z t : Coord (n + 1)) :
    inclLinear (n + 1) (2 * (n + 1 + 1)) (zoomPosition (n + 1) 0 (markPoint 0 z), t) =
      (markPosition 0 z, t) := by
  refine Prod.ext (funext fun r ↦ ?_) rfl
  rw [Sites.inclLinear_fst]
  by_cases he : r % 2 = 0 ∧ r / 2 ≤ n + 1
  · rw [dif_pos (show r < 2 * (n + 1 + 1) by omega)]
    simp [markPosition, zoomPosition, evenCoords, he]
  · split_ifs <;> simp [markPosition, zoomPosition, evenCoords, he]

end CobordismGeneral.Generation
