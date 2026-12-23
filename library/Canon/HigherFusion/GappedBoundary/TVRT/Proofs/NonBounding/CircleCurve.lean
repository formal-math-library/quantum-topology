/-
The framed unit circle as a continuous framed curve.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.CircleClasses
import Canon.Lemmas.FurtherProofs.TVRT.NonBounding.CutCircle

/-!
# The framed unit circle as a curve

Restricted to topological simplices the framed unit circle is the circle of the theory of curves,
over its two outer intervals and without its colours.

## Main results

* `FurtherProofs.TVRT.toFrames_cutCircle`: the comparison.
-/

open Set Function CategoryTheory Simplicial Opposite HigherBord HigherCat Canon Canon.Bordism
open CobordismLow.DimensionOne (Index)
open CobordismLow.Slices (circleTangent circlePart circleVertex abs_le_one_of_mem_circlePart)
open FusionFieldTheory.CircleValue (curves side)
open FusionFieldTheory.Extension (forgetColour)

noncomputable section

namespace FurtherProofs.TVRT

/-- The unit circle of the plane over the intervals `[-3, -2]`, `[-1/2, 1/2]` and `[2, 3]`, as a
framed curve. -/
abbrev cutCurve : (curves.obj (Index.mk 1 2)) _⦋0⦌ :=
  ((forgetColour PUnit).app _).app (op ⦋0⦌) (circleVertex (ContinuousMap.const _ PUnit.unit))

variable {q : Point 1 0}

/-- The points of the circle have their first coordinates on a line. -/
theorem eq_extendZero (hq : q ∈ circlePart 0) : q.1.1 = extendZero 1 fun _ => q.1.1 0 := by
  funext j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [extendZero]
  · simp [extendZero, hj.ne', hq.1 j hj]

/-- The anticlockwise tangent vector has speed one on the framed circle. -/
theorem mem_cutCircle_of_mem (hq : q ∈ circlePart 0) :
    (((q.1.1, q.1.2, stdToExt q.2), circleTangent q), stdVector 0) ∈ cutCircle.1.2 0 := by
  refine (mem_cutCircle_iff _).2 ⟨q.1.1 0, q.1.2 0, -q.1.2 0, q.1.1 0, hq.2, by ring, ?_⟩
  refine Prod.ext (Prod.ext (Prod.ext (eq_extendZero hq) (Prod.ext ?_ ?_)) (Prod.ext ?_ rfl)) ?_
  · exact funext fun i => congrArg q.1.2 (Subsingleton.elim _ _)
  · exact Subsingleton.elim _ _
  · funext j
    rcases j with _ | j <;> simp [extendZero, circleTangent]
  · refine congrArg (fun w => (⟨PUnit.unit, w⟩ : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ?_
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have := hq.2
    simp
    linear_combination -this

/-- The points of the restricted circle. -/
theorem mem_part_toFrames_cutCircle :
    q ∈ (StructuredFamily.family (((FusionFieldTheory.TwoDim.toFrames 1).app
      (Index.mk 1 1)).app (op ⦋0⦌) cutCircle)).part (0 : Fin 1) ↔ q ∈ circlePart 0 := by
  refine Iff.trans (b := (q.1.1, q.1.2, stdToExt q.2) ∈ GraphInf.support _ _ (cutCircle.1.2 0))
    Iff.rfl ⟨?_, fun hq => ⟨_, mem_cutCircle_of_mem hq, rfl⟩⟩
  rintro ⟨z, hz, hzq⟩
  obtain ⟨x, t, x', t', hxt, -, rfl⟩ := (mem_cutCircle_iff z).1 hz
  have h1 : extendZero 1 (fun _ => x) = q.1.1 := congrArg Prod.fst hzq
  have h2 : (fun _ => t) = q.1.2 := congrArg (fun w : TotalInf 1 0 => w.2.1) hzq
  refine ⟨fun j hj => ?_, ?_⟩
  · simp [← h1, extendZero, (Nat.pos_of_ne_zero (by omega : j ≠ 0)).ne']
  · simpa [← h1, ← h2, extendZero] using hxt

/-- The points of the circle over its outer intervals. -/
theorem mem_part_side_cutCurve :
    q ∈ (StructuredFamily.reindex (a := ⦋0⦌) cutCurve (Bridge.toCanonGamma.map (side 1).1).toFun
      (fun i => ((side 1).2.unop i).toOrderHom) (𝟙 ⦋0⦌)).family.part (0 : Fin 1) ↔
        q ∈ circlePart 0 := by
  have hmap : (q.1, TopologicalSimplex.map (𝟙 ⦋0⦌) q.2) = q := by
    rw [TopologicalSimplex.map_id]
    rfl
  constructor
  · rintro ⟨-, γ, -, h⟩
    rw [hmap] at h
    exact h
  · intro h
    refine ⟨fun i => ?_, (0 : Fin 1), rfl, hmap.symm ▸ h⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h1 := abs_le.1 (abs_le_one_of_mem_circlePart h).2
    refine ⟨lt_of_eq_of_lt (b := (-3 : ℝ)) ?_ (show -3 < q.1.2 0 by linarith),
      lt_of_lt_of_eq (b := (3 : ℝ)) (show q.1.2 0 < 3 by linarith) ?_⟩
    · show 5 / 2 * ((0 : ℕ) : ℝ) - 3 = -3
      norm_num
    · show (3 : ℝ) = 5 / 2 * ((2 : ℕ) : ℝ) - 2
      norm_num

/-- **The framed unit circle is the circle of the theory of curves**, over its outer intervals. -/
theorem toFrames_cutCircle :
    ((FusionFieldTheory.TwoDim.toFrames 1).app (Index.mk 1 1)).app (op ⦋0⦌) cutCircle =
      (curves.map (side 1)).app (op ⦋0⦌) cutCurve := by
  rw [CobordismLow.Opens.fieldBord_map_apply]
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext (funext fun i =>
    IntervalFamily.ext (funext fun (j : Fin 2) => funext fun s => ?_)
      (funext fun (j : Fin 2) => funext fun s => ?_)) ?_) fun q hq hq' => ?_
  · fin_cases j
    · show (-3 : ℝ) = 5 / 2 * ((0 : ℕ) : ℝ) - 3
      norm_num
    · show (2 : ℝ) = 5 / 2 * ((2 : ℕ) : ℝ) - 3
      norm_num
  · fin_cases j
    · show (-2 : ℝ) = 5 / 2 * ((0 : ℕ) : ℝ) - 2
      norm_num
    · show (3 : ℝ) = 5 / 2 * ((2 : ℕ) : ℝ) - 2
      norm_num
  · refine funext fun (β : Fin 1) => Set.ext fun q => ?_
    obtain rfl : β = 0 := Subsingleton.elim _ _
    exact mem_part_toFrames_cutCircle.trans mem_part_side_cutCurve.symm
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
    obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine Eq.trans (b := fun _ => circleTangent q) (funext fun (j : Fin 1) => ?_) rfl
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact FramedTuple.vec_eq_of_mem cutCircle ⟨(q.1, stdToExt q.2), _⟩
      (mem_cutCircle_of_mem (mem_part_toFrames_cutCircle.1 hβ))

end FurtherProofs.TVRT
