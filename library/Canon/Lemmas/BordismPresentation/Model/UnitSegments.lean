/-
The point maps of the unitors of cylinders.
-/
import Canon.Bordism.Circle
import Canon.Bordism.SquareCell
import Canon.Lemmas.Bordism.SegmentSqueeze
import Mathlib.Topology.Order.IntermediateValue

/-!
# The unitors of cylinders on points

The unit isomorphisms of a cylinder, and of the cylinder of a diffeomorphism, move the segment
coordinate only, by the four maps of `Canon.Lemmas.Bordism.SegmentSqueeze` at the standard shift
and reparametrisation.

## Main results

* `BordismPresentation.Model.leftUnitDiffeo_cylinder_glueL`, `leftUnitDiffeo_cylinder_glueR`,
  `rightUnitDiffeo_cylinder_glueL`: the point formulas.
-/

open scoped Manifold ContDiff
open Set Function Manifold
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open Unoriented.BordismB (stdShift stdReparam stdShift_of_le isCylinderReparam_stdReparam)

noncomputable section

namespace BordismPresentation.Model

variable {m : ℕ} (M : ClosedOrientedManifold m)

/-- The left unit isomorphism of a cylinder on the first copy. -/
theorem leftUnitDiffeo_cylinder_glueL (c : (cylinder M).carrier) :
    leftUnitDiffeo (cylinder M) 1 one_pos (glueL (cylinder M) (cylinder M) c) =
      (cylinderDiffeomorph M).symm (segmentFillIn 1 stdReparam (cylinderDiffeomorph M c).1,
        (cylinderDiffeomorph M c).2) :=
  leftUnitDiffeo_glueL (cylinder M) one_pos c

/-- The left unit isomorphism of a cylinder on the second copy. -/
theorem leftUnitDiffeo_cylinder_glueR (c : (cylinder M).carrier) :
    leftUnitDiffeo (cylinder M) 1 one_pos (glueR (cylinder M) (cylinder M) c) =
      (cylinderDiffeomorph M).symm (segmentSqueezeIn 1 stdShift (cylinderDiffeomorph M c).1,
        (cylinderDiffeomorph M c).2) :=
  (leftUnitDiffeo_glueR (cylinder M) one_pos c).trans
    (collarTwist_shrunkCollar_cylinderInCollar one_pos stdShift (cylinderDiffeomorph M c))

/-- The right unit isomorphism of a cylinder on the first copy. -/
theorem rightUnitDiffeo_cylinder_glueL (c : (cylinder M).carrier) :
    rightUnitDiffeo (cylinder M) 1 one_pos (glueL (cylinder M) (cylinder M) c) =
      (cylinderDiffeomorph M).symm (segmentSqueezeOut 1 stdShift (cylinderDiffeomorph M c).1,
        (cylinderDiffeomorph M c).2) :=
  (rightUnitDiffeo_glueL (cylinder M) one_pos c).trans
    (collarTwist_shrunkCollar_cylinderOutCollar one_pos stdShift (cylinderDiffeomorph M c))

variable {X Y : CobBicat m} (φ : Tight X Y)

/-! ### The four maps of the segment -/

/-- A self-map of the segment which is the first coordinate of an injective continuous map of
cylinders over the circle is continuous and injective. -/
theorem continuous_injective_segment {f : (cylinder circle).carrier → (cylinder circle).carrier}
    (hf : Continuous f) (hinj : Injective f) {k : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (h : ∀ c, f c = (cylinderDiffeomorph circle).symm
      (k (cylinderDiffeomorph circle c).1, (cylinderDiffeomorph circle c).2)) :
    Continuous k ∧ Injective k := by
  obtain ⟨z⟩ : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  have hk : ∀ u, cylinderDiffeomorph circle (f ((cylinderDiffeomorph circle).symm (u, z))) =
      (k u, z) := fun u => by rw [h]; simp
  refine ⟨?_, fun u v huv => ?_⟩
  · have hc : Continuous fun u : Icc (0 : ℝ) 1 =>
        (cylinderDiffeomorph circle (f ((cylinderDiffeomorph circle).symm (u, z)))).1 :=
      continuous_fst.comp ((cylinderDiffeomorph circle).continuous.comp (hf.comp
        ((cylinderDiffeomorph circle).symm.continuous.comp
          (continuous_id.prodMk continuous_const))))
    exact hc.congr fun u => congrArg Prod.fst (hk u)
  · have e := (hk u).trans ((congrArg (fun w => (w, z)) huv).trans (hk v).symm)
    exact congrArg Prod.fst ((cylinderDiffeomorph circle).symm.injective
      (hinj ((cylinderDiffeomorph circle).injective e)))

/-- The point `0` of the segment. -/
theorem segmentFillIn_zero :
    segmentFillIn 1 stdReparam ⟨0, left_mem_Icc.2 zero_le_one⟩ =
      ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
  refine Subtype.ext ?_
  change ((cylinderInCollar Unit (halfLineMap (SmoothReparam.shrink 1)
    (halfLineMk (stdReparam 0)), ())).1 : ℝ) = 0
  rw [cylinderInCollar_fst, isCylinderReparam_stdReparam.apply_zero]
  simp [halfLineMap, SmoothReparam.shrink_zero, collarProfile_zero]

/-- The point `1` of the segment, which is not in the collar of the end `0`. -/
theorem segmentSqueezeIn_one :
    segmentSqueezeIn 1 stdShift ⟨1, right_mem_Icc.2 zero_le_one⟩ =
      ⟨1, right_mem_Icc.2 zero_le_one⟩ :=
  congrArg Prod.fst (collarTwist_of_notMem_range
    (c := shrunkCollar (cylinderInCollar Unit) 1) (w := (⟨1, right_mem_Icc.2 zero_le_one⟩, ()))
    (fun ⟨q, hq⟩ => by
      have h := cylinderInCollar_fst_lt (X := Unit) (halfLineMap (SmoothReparam.shrink 1) q.1, q.2)
      have h1 : ((shrunkCollar (cylinderInCollar Unit) 1 q).1 : ℝ) = 1 := by rw [hq]
      change ((shrunkCollar (cylinderInCollar Unit) 1 q).1 : ℝ) < 1 / 2 at h
      rw [h1] at h
      norm_num at h) _)

/-- The standard shift carries the point `0` of the half line to the point `1`. -/
theorem halfLineMap_stdShift_zero : halfLineMap stdShift (halfLineMk 0) = halfLineMk 1 := by
  change halfLineMk (stdShift (halfLineCoord (halfLineMk 0))) = halfLineMk 1
  rw [halfLineCoord_mk_of_nonneg le_rfl, stdShift_of_le 0 zero_le_one, zero_add]

/-- The two segments at the end `0` are adjacent. -/
theorem segmentSqueezeIn_zero :
    segmentSqueezeIn 1 stdShift ⟨0, left_mem_Icc.2 zero_le_one⟩ =
      segmentFillIn 1 stdReparam ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
  have h0 : ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), ()) =
      shrunkCollar (cylinderInCollar Unit) 1 (halfLineMk 0, ()) := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change (0 : ℝ) = ((cylinderInCollar Unit (halfLineMap (SmoothReparam.shrink 1)
      (halfLineMk 0), ())).1 : ℝ)
    rw [cylinderInCollar_fst]
    simp [halfLineMap, SmoothReparam.shrink_zero, collarProfile_zero]
  change (collarTwist (shrunkCollar (cylinderInCollar Unit) 1) stdShift
      ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), ())).1 =
    (shrunkCollar (cylinderInCollar Unit) 1 (halfLineMk (stdReparam 1), ())).1
  rw [h0, collarTwist_apply (injective_shrunkCollar injective_cylinderInCollar one_pos),
    halfLineMap_stdShift_zero, isCylinderReparam_stdReparam.apply_one]

/-- The segment of the first copy at the end `0`. -/
theorem continuous_segmentFillIn_injective :
    Continuous (segmentFillIn 1 stdReparam) ∧ Injective (segmentFillIn 1 stdReparam) :=
  continuous_injective_segment
    ((leftUnitDiffeo (cylinder circle) 1 one_pos).toDiffeomorph.continuous.comp
      (isGluing_glueL_glueR (cylinder circle) (cylinder circle)).continuous_left)
    ((leftUnitDiffeo (cylinder circle) 1 one_pos).toDiffeomorph.injective.comp
      (isGluing_glueL_glueR (cylinder circle) (cylinder circle)).injective_left)
    (leftUnitDiffeo_cylinder_glueL circle)

/-- The segment of the second copy at the end `0`. -/
theorem continuous_segmentSqueezeIn_injective :
    Continuous (segmentSqueezeIn 1 stdShift) ∧ Injective (segmentSqueezeIn 1 stdShift) :=
  continuous_injective_segment
    ((leftUnitDiffeo (cylinder circle) 1 one_pos).toDiffeomorph.continuous.comp
      (isGluing_glueL_glueR (cylinder circle) (cylinder circle)).continuous_right)
    ((leftUnitDiffeo (cylinder circle) 1 one_pos).toDiffeomorph.injective.comp
      (isGluing_glueL_glueR (cylinder circle) (cylinder circle)).injective_right)
    (leftUnitDiffeo_cylinder_glueR circle)

end BordismPresentation.Model
