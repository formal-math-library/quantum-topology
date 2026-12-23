/-
The turn of the circle of a slot as a map of the circle.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeSymmetry.Holes
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowTori.Joints
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.FaceTurns

/-!
# The turn of the circle of a slot

A map of the boundary of a cone that keeps a slot turns the circle of the fibre at an end of an arc
there.  The turn of a band by isotopies at all fingers is made of these, the time of an isotopy
being zero at the other end and one at the face.

## Main definitions

* `Canon.CraneYetter.circleTurn`: the turn of the circle.

## Main results

* `Canon.CraneYetter.continuous_circleTurn`: the turn is continuous along an isotopy.
* `Canon.CraneYetter.eq_circleTurn_of_blockTurn`: the turn of a band.
* `Canon.CraneYetter.heightTime_uprightParam`: the time at a face.
-/

noncomputable section

open Set Function Metric
open scoped Real

namespace Canon.CraneYetter

/-- The turn that a map of the boundary of the cone gives the circle of the fibre at an end. -/
def circleTurn (f : ℂ × ℝ → ℂ × ℝ) (m : Fin 4) (up : Bool) (w : Circle) : Circle :=
  Circle.exp (Complex.arg (slotTurn f m up (w : ℂ)))

variable {f f' : ℂ × ℝ → ℂ × ℝ} {m : Fin 4}

/-- For a map that keeps the slot it is the turn of the disc. -/
theorem coe_circleTurn (h : KeepsSlot f m) (up : Bool) (w : Circle) :
    (circleTurn f m up w : ℂ) = slotTurn f m up (w : ℂ) := by
  let z : Circle := ⟨slotTurn f m up (w : ℂ), mem_sphere_zero_iff_norm.2
    ((h.apply_slotTurn up (Circle.norm_coe w).le).2.2 (Circle.norm_coe w))⟩
  exact congrArg Subtype.val (Circle.exp_arg z)

/-- Standing still turns nothing. -/
theorem circleTurn_id (m : Fin 4) (up : Bool) (w : Circle) : circleTurn id m up w = w := by
  rw [circleTurn, slotTurn_id m up (Circle.norm_coe w).le, Circle.exp_arg]

/-- An inverse turns back. -/
theorem circleTurn_circleTurn (h : KeepsSlot f m) (h' : KeepsSlot f' m)
    (hinv : LeftInvOn f' f (coneBoundaryModel false)) (up : Bool) (w : Circle) :
    circleTurn f' m up (circleTurn f m up w) = w := by
  refine Subtype.ext ?_
  rw [coe_circleTurn h', coe_circleTurn h, slotTurn_slotTurn h h' hinv up (Circle.norm_coe w).le]

/-- The map carries the point of a slot to the turned point. -/
theorem KeepsSlot.apply_circleTurn (h : KeepsSlot f m) (up : Bool) (w : Circle) :
    f (slotPoint m (slotFlip up (w : ℂ)), -1) =
      (slotPoint m (slotFlip up (circleTurn f m up w : ℂ)), -1) := by
  rw [coe_circleTurn h]
  exact (h.apply_slotTurn up (Circle.norm_coe w).le).1

/-- At the start of an isotopy nothing is turned. -/
theorem circleTurn_zero {H : ℝ → ℂ × ℝ → ℂ × ℝ} (h0 : ∀ x ∈ coneBoundaryModel false, H 0 x = x)
    (m : Fin 4) (up : Bool) (w : Circle) : circleTurn (H 0) m up w = w := by
  rw [circleTurn, slotTurn_zero h0 m up (Circle.norm_coe w).le, Circle.exp_arg]

/-- The turn is continuous along an isotopy. -/
theorem continuous_circleTurn {H : ℝ → ℂ × ℝ → ℂ × ℝ}
    (hc : ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false))
    (hk : ∀ τ, KeepsSlot (H τ) m) (up : Bool) :
    Continuous fun p : ℝ × Circle => circleTurn (H p.1) m up p.2 := by
  have hflip : Continuous (slotFlip up) := by
    cases up
    exacts [continuous_id, Complex.continuous_conj.neg]
  have hg : Continuous fun p : ℝ × Circle => slotPoint m (slotFlip up (p.2 : ℂ)) :=
    (continuous_fst.comp (continuous_slotPoint m)).comp
      (hflip.comp (continuous_subtype_val.comp continuous_snd))
  have key : Continuous fun p : ℝ × Circle => slotTurn (H p.1) m up (p.2 : ℂ) :=
    hflip.comp (((continuous_fst.comp (hc.comp_continuous
      (continuous_fst.prodMk (hg.prodMk continuous_const)) fun p =>
        ⟨mem_univ _, (slotPoint_mem m (by rw [norm_slotFlip, Circle.norm_coe])).2⟩)).sub
      continuous_const).const_smul (3 / 40 / tubeRadius : ℝ))
  exact continuous_induced_rng.2 (key.congr fun p => (coe_circleTurn (hk p.1) up p.2).symm)

variable {B : BlockArcs} {J : Set (Fin 10)} {H H' : Fin 5 → ℝ → ℂ × ℝ → ℂ × ℝ} {j : Fin 10}

/-- The turn of a band is made of the turns at its two ends. -/
theorem eq_circleTurn_of_blockTurn (hH : ∀ k, IsFaceIsotopy B J k (H k) (H' k)) (hj : j ∈ J)
    {s : ℝ} {w w' : Circle} (h : (w' : ℂ) = blockTurn B H j s (w : ℂ)) :
    w' = circleTurn (H (B.endAt j true).1 (heightTime (43 / 2 + s))) (B.endAt j true).2 true
      (circleTurn (H (B.endAt j false).1 (heightTime (45 / 2 - s))) (B.endAt j false).2 false w) :=
  Subtype.ext (by
    rw [h, coe_circleTurn ((hH _).keeps j hj true rfl _).1,
      coe_circleTurn ((hH _).keeps j hj false rfl _).1]
    rfl)

/-- Before three quarters of an arc the far end is not turned. -/
theorem heightTime_near {s : ℝ} (h : s ≤ 3 / 4) : heightTime (43 / 2 + s) = 0 :=
  heightTime_eq_zero (by linarith)

/-- After a quarter of an arc the near end is not turned. -/
theorem heightTime_far {s : ℝ} (h : 1 / 4 ≤ s) : heightTime (45 / 2 - s) = 0 :=
  heightTime_eq_zero (by linarith)

/-- Beyond the bottom of the cones the isotopies are over. -/
theorem heightTime_uprightParam (up : Bool) :
    heightTime (cond up (43 / 2 + uprightParam up faceHeight)
      (45 / 2 - uprightParam up faceHeight)) = 1 := by
  cases up <;> norm_num [heightTime, collarTime, unitClamp, uprightParam, faceHeight]

end Canon.CraneYetter

end
