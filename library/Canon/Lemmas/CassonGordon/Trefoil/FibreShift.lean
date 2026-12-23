/-
Shifts of the flat four-torus from the identity to the translations of the group of order nine.
-/
import Canon.Lemmas.CassonGordon.Trefoil.FlatQuotients
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Mathlib.Topology.UnitInterval

/-!
# Shifts towards the translations

The translation by `cusp` of the fibre is reached from the identity along a segment of
translations, none of which moves the base.

## Main definitions

* `Knot.CassonGordon.Hex.segmentShift`: the translations along a segment.
* `Knot.CassonGordon.Hex.fibreVector`: the segment towards `cusp`.

## Main results

* `Knot.CassonGordon.Hex.segmentShift_zero`, `Knot.CassonGordon.Hex.segmentShift_one`.
* `Knot.CassonGordon.Hex.segmentShift_fibreVector_one`,
  `Knot.CassonGordon.Hex.base_segmentShift_fibreVector`.
-/

open Manifold (FlatTorus)
open Manifold.FlatTorus (proj addDiffeo)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The translations along the segment of a vector. -/
def segmentShift (v : EuclideanSpace ℝ (Fin 4)) : C(unitInterval × FlatTorus 4, FlatTorus 4) :=
  ⟨fun x => proj ((x.1 : ℝ) • v) + x.2,
    continuous_pi fun i => (((continuous_apply i).comp Manifold.FlatTorus.continuous_proj).comp
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).add
      ((continuous_apply i).comp continuous_snd)⟩

theorem segmentShift_apply (v : EuclideanSpace ℝ (Fin 4)) (t : unitInterval) (p : FlatTorus 4) :
    segmentShift v (t, p) = addDiffeo (proj ((t : ℝ) • v)) p :=
  (Manifold.FlatTorus.addDiffeo_apply _ _).symm

theorem segmentShift_zero (v : EuclideanSpace ℝ (Fin 4)) (p : FlatTorus 4) : segmentShift v (0, p) =
    p := by
  rw [segmentShift_apply, Set.Icc.coe_zero, zero_smul, Manifold.FlatTorus.proj_zero,
    Manifold.FlatTorus.addDiffeo_apply, zero_add]

theorem segmentShift_one (v : EuclideanSpace ℝ (Fin 4)) (p : FlatTorus 4) :
    segmentShift v (1, p) = addDiffeo (proj v) p := by
  rw [segmentShift_apply, Set.Icc.coe_one, one_smul]

/-- The lift of `cusp` along the fibre. -/
def fibreVector : EuclideanSpace ℝ (Fin 4) := !₂[2 / 3, 1 / 3, 0, 0]

/-- The segment ends at the translation by `cusp`. -/
theorem segmentShift_fibreVector_one (p : FlatTorus 4) :
    segmentShift fibreVector (1, p) = deck₄ (1, 0) p := by
  rw [segmentShift_one, Manifold.FlatTorus.addDiffeo_apply]
  funext i
  change (proj fibreVector i + p i : AddCircle (1 : ℝ)) = _
  fin_cases i <;>
    simp [deck₄, deck, join₄, base, fibreVector, cusp, ZMod.val_one]
  all_goals first | exact add_comm _ _ | simp [proj]

/-- The segment keeps the base. -/
theorem base_segmentShift_fibreVector (t : unitInterval) (p : FlatTorus 4) :
    base (segmentShift fibreVector (t, p)) = base p := by
  rw [segmentShift_apply, Manifold.FlatTorus.addDiffeo_apply]
  funext i
  change (proj ((t : ℝ) • fibreVector) (Fin.natAdd 2 i) + base p i : AddCircle (1 : ℝ)) = _
  fin_cases i <;> simp [base, fibreVector, proj]

end Knot.CassonGordon.Hex

end
