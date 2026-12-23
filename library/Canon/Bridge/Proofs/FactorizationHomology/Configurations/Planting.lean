/-
Framed points of the plane planted as small discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ComplexMaps
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Framings

/-!
# Planting framed points

A tuple of framed points of the plane gives an embedding of planes in a plane: small discs at the
points, turned and stretched by the framings.

## Main definitions

* `FactorizationHomology.Bridge.separation`: a distance below all distances of the points.
* `FactorizationHomology.Bridge.plantHom`: the morphism of planes of a framed tuple.
-/

universe u

open CategoryTheory Set Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {r : ℕ}

/-- A positive number below the distance of any two of the points and below one. -/
def separation (z : PlaneTuple r) : ℝ :=
  (1 + ∑ q : Fin r × Fin r, if q.1 = q.2 then 0 else (dist (z.1 q.1) (z.1 q.2))⁻¹)⁻¹

theorem sum_nonneg_inv_dist (z : PlaneTuple r) :
    0 ≤ ∑ q : Fin r × Fin r, if q.1 = q.2 then 0 else (dist (z.1 q.1) (z.1 q.2))⁻¹ :=
  Finset.sum_nonneg fun q _ => by split_ifs <;> positivity

theorem separation_pos (z : PlaneTuple r) : 0 < separation z :=
  inv_pos.2 (by linarith [sum_nonneg_inv_dist z])

theorem separation_le_dist (z : PlaneTuple r) {i j : Fin r} (h : i ≠ j) :
    separation z ≤ dist (z.1 i) (z.1 j) := by
  have hd : 0 < dist (z.1 i) (z.1 j) := dist_pos.2 (z.2.ne h)
  refine inv_le_of_inv_le₀ hd ?_
  have := Finset.single_le_sum
    (f := fun q : Fin r × Fin r => if q.1 = q.2 then 0 else (dist (z.1 q.1) (z.1 q.2))⁻¹)
    (fun q _ => by split_ifs <;> positivity) (Finset.mem_univ (i, j))
  simp only [h, if_false] at this
  linarith

theorem continuous_separation : Continuous (separation (r := r)) := by
  refine (continuous_const.add (continuous_finsetSum _ fun q _ => ?_)).inv₀ fun z =>
    (show (0 : ℝ) < 1 + _ by linarith [sum_nonneg_inv_dist z]).ne'
  split_ifs with h
  · exact continuous_const
  · exact (((continuous_apply q.1).comp continuous_subtype_val).dist
      ((continuous_apply q.2).comp continuous_subtype_val)).inv₀ fun z => dist_ne_zero.2 (z.2.ne h)

/-- Maps whose values stay within a third of the separation of their centres have disjoint
images. -/
theorem ne_of_norm_sub_le {g : Fin r → ℂ → ℂ} (c : PlaneTuple r)
    (h : ∀ i x, ‖g i x - c.1 i‖ ≤ separation c / 3) (i i' : Fin r) (hi : i < i') (x y : ℂ) :
    g i x ≠ g i' y := fun e => by
  have h1 := h i x
  have h2 := h i' y
  rw [← e, ← dist_eq_norm] at h2
  rw [← dist_eq_norm] at h1
  have := dist_triangle_left (c.1 i) (c.1 i') (g i x)
  linarith [separation_le_dist c hi.ne, separation_pos c]

/-- The radius of the planted discs before they are stretched. -/
def plantRadius (c : FramedTuple r) : ℝ :=
  separation c.1 / (3 * (1 + ∑ i, ‖c.2.1 i‖))

theorem one_le_one_add_sum (c : FramedTuple r) : 1 ≤ 1 + ∑ i, ‖c.2.1 i‖ :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem plantRadius_pos (c : FramedTuple r) : 0 < plantRadius c := by
  have := one_le_one_add_sum c
  exact div_pos (separation_pos _) (by linarith)

theorem plantRadius_mul_le (c : FramedTuple r) (i : Fin r) :
    plantRadius c * ‖c.2.1 i‖ ≤ separation c.1 / 3 := by
  have h1 := one_le_one_add_sum c
  have h2 : ‖c.2.1 i‖ ≤ 1 + ∑ i, ‖c.2.1 i‖ :=
    (Finset.single_le_sum (f := fun i => ‖c.2.1 i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (by linarith)
  calc plantRadius c * ‖c.2.1 i‖ ≤ plantRadius c * (1 + ∑ i, ‖c.2.1 i‖) :=
        mul_le_mul_of_nonneg_left h2 (plantRadius_pos c).le
    _ = separation c.1 / 3 := by rw [plantRadius]; field_simp

theorem continuous_point (i : Fin r) : Continuous fun c : FramedTuple r => c.1.1 i :=
  (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)

theorem continuous_framing (i : Fin r) : Continuous fun c : FramedTuple r => c.2.1 i :=
  (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)

theorem continuous_plantRadius : Continuous (plantRadius (r := r)) := by
  refine (continuous_separation.comp continuous_fst).div ?_ fun c => ?_
  · exact continuous_const.mul (continuous_const.add
      (continuous_finsetSum _ fun i _ => (continuous_framing i).norm))
  · linarith [one_le_one_add_sum c]

/-- The maps of the planted discs. -/
def plantMap (c : FramedTuple r) (i : Fin r) (x : ℂ) : ℂ :=
  c.1.1 i + c.2.1 i * (plantRadius c • squeeze 1 x)

theorem isPlaneEmbedding_plantMap (c : FramedTuple r) (i : Fin r) :
    IsPlaneEmbedding (plantMap c i) :=
  ((isPlaneEmbedding_mul (c.2.2 i)).comp
    ((isPlaneEmbedding_real_smul (plantRadius_pos c).ne').comp
      isPlaneEmbedding_squeeze_one)).const_add _

theorem norm_plantMap_sub_le (c : FramedTuple r) (i : Fin r) (x : ℂ) :
    ‖plantMap c i x - c.1.1 i‖ ≤ separation c.1 / 3 := by
  rw [plantMap, add_sub_cancel_left, norm_mul, norm_smul, Real.norm_of_nonneg (plantRadius_pos c).le,
    ← mul_assoc, mul_comm ‖c.2.1 i‖]
  exact (mul_le_of_le_one_right (mul_nonneg (plantRadius_pos c).le (norm_nonneg _))
    (norm_squeeze_one_lt x).le).trans (plantRadius_mul_le c i)

theorem plantMap_ne (c : FramedTuple r) : ∀ i i', i < i' → ∀ x y, plantMap c i x ≠ plantMap c i' y :=
  ne_of_norm_sub_le c.1 (norm_plantMap_sub_le c)

theorem continuous_plantMap (i : Fin r) :
    Continuous fun q : FramedTuple r × ℂ => plantMap q.1 i q.2 := by
  have h0 : Continuous (squeeze 1) := (isPlaneEmbedding_squeeze 1).contDiff.continuous
  have h : Continuous fun q : FramedTuple r × ℂ => plantRadius q.1 • squeeze 1 q.2 :=
    Continuous.smul (continuous_plantRadius.comp continuous_fst) (h0.comp continuous_snd)
  have h1 : Continuous fun q : FramedTuple r × ℂ => q.1.1.1 i :=
    (continuous_point i).comp continuous_fst
  have h2 : Continuous fun q : FramedTuple r × ℂ => q.1.2.1 i :=
    (continuous_framing i).comp continuous_fst
  simp only [plantMap]
  exact h1.add (h2.mul h)

/-- The morphism of planes that plants a framed tuple. -/
def plantHom (r : ℕ) : C(FramedTuple r, planes.{u} r ⟶ planes.{u} 1) :=
  ContinuousMap.mk
    (fun c : FramedTuple r =>
      (ofComplex (plantMap c) (isPlaneEmbedding_plantMap c) (plantMap_ne c)).toHom.{u})
    (continuous_ofComplex_toHom.{u} (T := FramedTuple r) (fun c => plantMap c)
      (fun c => isPlaneEmbedding_plantMap c) (fun c => plantMap_ne c)
      (fun i => continuous_plantMap i))

theorem plantHom_apply (c : FramedTuple r) :
    plantHom.{u} r c =
      (ofComplex (plantMap c) (isPlaneEmbedding_plantMap c) (plantMap_ne c)).toHom :=
  rfl

end FactorizationHomology.Bridge

end
