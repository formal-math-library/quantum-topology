/-
The circles with fingers in slots around the axis, and their track.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.SlotLoops
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.RowTrack
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.SlotLoop
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.Fingers

/-!
# Circles with fingers in slots

Each slot carries three curves given in the coordinates of the model of a Y-graph, among circles
that step aside meanwhile. Slow enough clocks make them a link.

## Main definitions

* `GraphLink.slotCurves`: the curves of a slot; `GraphLink.circleCurve`: the closed curves.

## Main results

* `GraphLink.circleCurve_of_mem`, `GraphLink.circleCurve_of_ne`: the curves in a slot.
-/

noncomputable section

open Set Function
open scoped ContDiff Real

namespace Manifold3.GraphLink

open Canon.UnknotTube (V)
open Canon.StrandSystem (base plateau spread sweep IsTripleMotion Track)
open Canon.YGraphModel (boxPoint fingers IsFinger)
open Canon.ClaspModel (clamp)

variable {N d : ℕ}

/-- The parameter of the line `j` at a time of its slot. -/
def lineParam (j : Fin 3) (S : ℝ) : ℝ := ![1, -1, 1] j * (5 * (S - slotTime j))

/-- The time in the coordinates of a slot at a time of the unit of time. -/
def localTime (fw : Bool) (c s : ℝ) : ℝ := 1 / 2 + dirSign fw * ((s - 1 / 2) / c)

/-- Squeeze, spread and slow the coordinates of a slot. -/
def squeezeCoords (t : Fin 3 → Fin N) (fw : Bool) (c : ℝ) (r : V) : V :=
  !₂[spread t (rankMap (r 0)), clamp 2 (5 / 2) (r 1),
    1 / 2 + dirSign fw * (c * (r 2 - 1 / 2))]

open Classical in
/-- The curves of a slot: the three at `t` by `D`, given in the coordinates of the slot by the
time, the others stepping aside to the height `3`. -/
def slotCurves (t : Fin 3 → Fin N) (fw : Bool) (c : ℝ) (D : Fin 3 → ℝ → V) (p : Fin N) (s : ℝ) :
    V :=
  if h : ∃ q, t q = p then squeezeCoords t fw c (D (lineOfRank h.choose) (localTime fw c s))
  else boxPoint ((p : ℝ) + 1, 3 * plateau 0 s) s

/-- The closed curves of the curves `C`, given over the lines of each slot. -/
def circleCurve [NeZero d] (t : Fin d → Fin 3 → Fin N) (fw : Fin d → Bool) (c : ℝ)
    (C : Fin d → Fin 3 → ℝ → V) : Fin N → ℝ → V :=
  slotLoops fun v => slotCurves (t v) (fw v) c fun j S => slotMap (C v j (lineParam j S))

/-- At the position of rank `q` the slot carries the squeezed curve of the line over that
position. -/
theorem slotCurves_apply {t : Fin 3 → Fin N} (ht : Injective t) (fw : Bool) (c : ℝ)
    (D : Fin 3 → ℝ → V) (q : Fin 3) (s : ℝ) :
    slotCurves t fw c D (t q) s = squeezeCoords t fw c (D (lineOfRank q) (localTime fw c s)) := by
  have h : ∃ q', t q' = t q := ⟨q, rfl⟩
  rw [slotCurves, dif_pos h, ht h.choose_spec]

/-- A strand without a line in the slot steps aside to the height `3`. -/
theorem slotCurves_of_ne {t : Fin 3 → Fin N} {p : Fin N} (hp : ∀ q, t q ≠ p) (fw : Bool) (c : ℝ)
    (D : Fin 3 → ℝ → V) (s : ℝ) :
    slotCurves t fw c D p s = boxPoint ((p : ℝ) + 1, 3 * plateau 0 s) s :=
  dif_neg fun ⟨q, h⟩ => hp q h

/-- The coordinates of a slot in space are squeezed coordinates in the unit of time. -/
theorem frameSpace_eq_unitSpace (t : Fin 3 → Fin N) (v : Fin d) (fw : Bool) (c : ℝ) (p : V) :
    frameSpace t d v fw c p = unitSpace d (v : ℕ) (squeezeCoords t fw c (slotMap p)) := by
  simp [frameSpace, unitSpace, squeezeCoords, squeezePoint, slotClock, add_assoc]

variable [NeZero d]

/-- In the slot `v` the circle at a position of the slot follows its curve. -/
theorem circleCurve_of_mem {t : Fin d → Fin 3 → Fin N} {v : Fin d} (ht : Injective (t v))
    (fw : Fin d → Bool) (c : ℝ) (C : Fin d → Fin 3 → ℝ → V) (q : Fin 3) {θ : ℝ}
    (h : (v : ℕ) ≤ (d : ℝ) * Int.fract θ) (h' : (d : ℝ) * Int.fract θ < (v : ℕ) + 1) :
    circleCurve t fw c C (t v q) θ = frameSpace (t v) d v (fw v) c
      (C v (lineOfRank q) (lineParam (lineOfRank q)
        (localTime (fw v) c (d * Int.fract θ - (v : ℕ))))) := by
  rw [circleCurve, slotLoops_eq _ _ v h h', slotCurves_apply ht, frameSpace_eq_unitSpace]

/-- In the slot `v` the other circles step aside. -/
theorem circleCurve_of_ne {t : Fin d → Fin 3 → Fin N} {v : Fin d} {p : Fin N}
    (hp : ∀ q, t v q ≠ p) (fw : Fin d → Bool) (c : ℝ) (C : Fin d → Fin 3 → ℝ → V) {θ : ℝ}
    (h : (v : ℕ) ≤ (d : ℝ) * Int.fract θ) (h' : (d : ℝ) * Int.fract θ < (v : ℕ) + 1) :
    circleCurve t fw c C p θ =
      sweep θ (turnPlane ((p : ℝ) + 1, 3 * plateau 0 (d * Int.fract θ - (v : ℕ)))) := by
  rw [circleCurve, slotLoops_eq _ _ v h h', slotCurves_of_ne hp, unitSpace]
  have hd : (d : ℝ) ≠ 0 := NeZero.ne _
  simp only [boxPoint]
  simp
  rw [mul_div_cancel_left₀ _ hd, ← Canon.StrandSystem.sweep_add_int (Int.fract θ) ⌊θ⌋,
    Int.fract_add_floor]

end Manifold3.GraphLink
