import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.CobordismGeneral.Sites.Proofs.Patches.Moved

/-!
# Positions of a blown-up star

On the way from a member to its blow-up across the axis its positions move linearly to the odd
coordinates, less those of the axis, while the times below the two last, less those of the axis,
are written into the even ones.  Given these times the positions determine the blown difference at
every stage, and without them at the last, so no condition on the member is needed.

## Main definitions

* `CobordismGeneral.Generation.lowerPart`: the times below the two last.
* `CobordismGeneral.Generation.blowPosition`: the positions.

## Main results

* `CobordismGeneral.Generation.blowPosition_zero`: the start.
* `CobordismGeneral.Generation.blowPosition_injective`, `blowPosition_one_injective`.
-/

open Set Function CobordismLow
open CobordismLow.DimensionOne (shiftCoords keepCoords oddCoords shiftCoords_injective)
open CobordismLow.Patches (padCoords padCoords_apply_of_lt padCoords_apply_of_le)
open CobordismGeneral.Sites (evenCoords evenCoords_apply inclLinear_fst)
open scoped ContDiff

noncomputable section

namespace CobordismGeneral.Generation

variable {j : ℕ}

/-- The times in the directions below the two last. -/
def lowerPart (j : ℕ) : Coord (j + 2) →L[ℝ] Coord (j + 2) :=
  ContinuousLinearMap.pi fun r ↦
    if (r : ℕ) < j then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ) r
    else 0

/-- The lower times, one by one. -/
theorem lowerPart_apply (t : Coord (j + 2)) (r : Fin (j + 2)) :
    lowerPart j t r = if (r : ℕ) < j then t r else 0 := by
  simp only [lowerPart, ContinuousLinearMap.coe_pi']
  split_ifs <;> simp

/-- The number of coordinates of the positions of a blow-up. -/
abbrev blowCoords (j N : ℕ) : ℕ := 2 * N + 3 + 2 * (j + 2)

variable {N : ℕ}

/-- The positions at the stage `l` of a blown difference `D` over the point `a` of the axis. -/
def blowPosition (l : ℝ) (D : (Fin N → ℝ) × Coord (j + 2)) (a : Fin N → ℝ) :
    Fin (blowCoords j N) → ℝ :=
  padCoords (2 * N + 3) _ (shiftCoords N l (D.1 + (1 - l) • a)) +
    l • evenCoords (j + 1) _ (lowerPart j D.2)

variable {D D' : (Fin N → ℝ) × Coord (j + 2)} {a : Fin N → ℝ} {l : ℝ}

/-- The positions are smooth in all their arguments. -/
theorem contDiff_blowPosition : ContDiff ℝ ∞
    fun z : ℝ × ((Fin N → ℝ) × Coord (j + 2)) × (Fin N → ℝ) ↦
      blowPosition z.1 z.2.1 z.2.2 := by
  unfold blowPosition shiftCoords
  fun_prop

/-- A padded vector loses nothing. -/
theorem padCoords_blow_injective :
    Injective (padCoords (2 * N + 3) (blowCoords j N)) := fun x y e ↦ funext fun i ↦ by
  have := congrFun e ⟨i, i.2.trans_le (Nat.le_add_right _ _)⟩
  simpa [padCoords_apply_of_lt, i.2] using this

/-- **Given the lower times the positions determine the difference.** -/
theorem blowPosition_injective (h : blowPosition l D a = blowPosition l D' a)
    (ht : lowerPart j D.2 = lowerPart j D'.2) : D.1 = D'.1 := by
  simp only [blowPosition, ht, add_left_inj] at h
  exact add_right_cancel (shiftCoords_injective N l (padCoords_blow_injective h))

/-- **At the last stage the positions alone determine it.** -/
theorem blowPosition_one_injective (h : blowPosition 1 D a = blowPosition 1 D' a) :
    D.1 = D'.1 ∧ lowerPart j D.2 = lowerPart j D'.2 := by
  have key : lowerPart j D.2 = lowerPart j D'.2 := funext fun r ↦ by
    have hr : 2 * (r : ℕ) < blowCoords j N := by
      change 2 * (r : ℕ) < 2 * N + 3 + 2 * (j + 2)
      omega
    have e := congrFun h ⟨2 * r, hr⟩
    have h0 : ∀ x : Fin N → ℝ,
        padCoords (2 * N + 3) (blowCoords j N) (shiftCoords N 1 x) ⟨2 * r, hr⟩ = 0 := fun x ↦ by
      by_cases h' : 2 * (r : ℕ) < 2 * N + 3
      · rw [padCoords_apply_of_lt _ _ (show ((⟨2 * r, hr⟩ : Fin _) : ℕ) < _ from h')]
        simp [shiftCoords, oddCoords]
      · exact padCoords_apply_of_le _ _ (show 2 * N + 3 ≤ _ from not_lt.1 h')
    simp only [blowPosition, one_smul, Pi.add_apply, h0, zero_add, evenCoords_apply] at e
    exact e
  exact ⟨blowPosition_injective h key, key⟩

/-- The changes of the positions with the difference. -/
theorem hasFDerivAt_blowPosition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → (Fin N → ℝ) × Coord (j + 2)} {g : E → Fin N → ℝ}
    {f' : E →L[ℝ] (Fin N → ℝ) × Coord (j + 2)} {g' : E →L[ℝ] (Fin N → ℝ)} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    ∃ L : E →L[ℝ] (Fin (blowCoords j N) → ℝ),
      HasFDerivAt (fun e ↦ blowPosition l (f e) (g e)) L x ∧
        ∀ v, L v = blowPosition l (f' v) (g' v) := by
  let Φ : ((Fin N → ℝ) × Coord (j + 2)) × (Fin N → ℝ) →L[ℝ] (Fin (blowCoords j N) → ℝ) :=
    (padCoords (2 * N + 3) _).comp (((1 - l) • keepCoords N + l • oddCoords N).comp
      ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Coord (j + 2))).comp
          (ContinuousLinearMap.fst ℝ _ _) +
        (1 - l) • ContinuousLinearMap.snd ℝ ((Fin N → ℝ) × Coord (j + 2)) (Fin N → ℝ))) +
      l • (evenCoords (j + 1) _).comp ((lowerPart j).comp
        ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Coord (j + 2))).comp
          (ContinuousLinearMap.fst ℝ _ _)))
  have hΦ : ∀ z, Φ z = blowPosition l z.1 z.2 := fun z ↦ rfl
  exact ⟨Φ.comp (f'.prod g'), (Φ.hasFDerivAt.comp x (hf.prodMk hg)).congr_of_eventuallyEq
    (.of_forall fun e ↦ (hΦ (f e, g e)).symm), fun v ↦ hΦ (f' v, g' v)⟩

/-- At the start the positions are those of the difference and the axis. -/
theorem blowPosition_zero :
    blowPosition 0 D a = padCoords (2 * N + 3) _ (keepCoords N (D.1 + a)) := by
  simp [blowPosition, shiftCoords]

end CobordismGeneral.Generation
