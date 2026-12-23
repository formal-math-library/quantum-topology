/-
Half way through the sliding of one edge through another: two disk-leaves of different
components meet the periodic lines in the same point.
-/
import Canon.Lemmas.Clasper.ShiftedEdges

/-!
# The crossing point half way through the sliding

The sliding maps move the edge at the height `0` upwards through its translate at the height
`3` by one period to the side.  At the time `1/2` the second disk-leaf of the moving edge and
the first disk-leaf of the other edge lie at the same height, and the line over `26/5` crosses
both in the point `(3, 26/5)`.

## Main results

* `Clasper.TreeClasper.three_mem_slideMap_image_diskLeaf_shift_zero`,
  `Clasper.TreeClasper.three_mem_slideMap_image_diskLeaf_shift_three`: the point `(3, 26/5)`
  lies in the images of the two disk-leaves at the time `1/2`.
* `Clasper.three_mem_periodicLines`: it lies on the periodic lines.
-/

open Set
open scoped Manifold ContDiff

namespace Clasper

/-- The point at the height `3` over `26/5` lies on the periodic lines. -/
theorem three_mem_periodicLines : ((3 : ℝ), (26 / 5 : ℂ)) ∈ periodicLines :=
  ⟨1, by simp⟩

namespace TreeClasper

/-- At the time `1/2` the image under the sliding map of the second disk-leaf of the edge at the
height `0` contains the point at the height `3` over `26/5`. -/
theorem three_mem_slideMap_image_diskLeaf_shift_zero :
    ((3 : ℝ), (26 / 5 : ℂ)) ∈
      slideMap (1 / 2) '' (periodicEdge.shift 0 0).diskLeaf (1 : Fin 2) := by
  have hq : (exChart (Sum.inr (Sum.inl (1 : Fin 2))) ((0 : ℝ), (0 : ℂ)) : ℝ × ℂ) =
      stdFlip false ((0 : ℝ), (0 : ℂ)) := rfl
  have hmem : stdFlip false ((0 : ℝ), (0 : ℂ)) ∈ periodicEdge.diskLeaf (1 : Fin 2) :=
    ⟨_, zero_mem_stdDisc, hq⟩
  refine ⟨shiftMap (periodVec 0 0) (stdFlip false ((0 : ℝ), (0 : ℂ))),
    mem_image_of_mem _ hmem, ?_⟩
  have h1 : (shiftMap (periodVec 0 0) (stdFlip false ((0 : ℝ), (0 : ℂ)))).1 < 3 / 2 := by
    show (stdFlip false ((0 : ℝ), (0 : ℂ))).1 + 0 < 3 / 2
    rw [stdFlip_false]
    norm_num
  show (if (shiftMap (periodVec 0 0) (stdFlip false ((0 : ℝ), (0 : ℂ)))).1 < 3 / 2 then
    shiftDiffeo (periodVec 6 0) (1 / 2) (shiftMap (periodVec 0 0)
      (stdFlip false ((0 : ℝ), (0 : ℂ)))) else _) = _
  rw [if_pos h1, shiftDiffeo_apply]
  refine Prod.ext ?_ ?_
  · show (stdFlip false ((0 : ℝ), (0 : ℂ))).1 + 0 + (1 / 2 : ℝ) * 6 = 3
    rw [stdFlip_false]
    norm_num
  · show (stdFlip false ((0 : ℝ), (0 : ℂ))).2 + (26 / 5 : ℂ) * ((0 : ℤ) : ℂ) +
      (1 / 2 : ℝ) • ((26 / 5 : ℂ) * ((0 : ℤ) : ℂ)) = 26 / 5
    rw [stdFlip_false]
    simp

/-- At the time `1/2` the image under the sliding map of the first disk-leaf of the edge at the
height `3` contains the point at the height `3` over `26/5`. -/
theorem three_mem_slideMap_image_diskLeaf_shift_three :
    ((3 : ℝ), (26 / 5 : ℂ)) ∈
      slideMap (1 / 2) '' (periodicEdge.shift 3 1).diskLeaf (0 : Fin 2) := by
  have hD : periodicEdge.diskLeaf (0 : Fin 2) = stdDisc := Set.image_id _
  have hmem : ((0 : ℝ), (0 : ℂ)) ∈ periodicEdge.diskLeaf (0 : Fin 2) := hD ▸ zero_mem_stdDisc
  have hpt : shiftMap (periodVec 3 1) ((0 : ℝ), (0 : ℂ)) = ((3 : ℝ), (26 / 5 : ℂ)) := by
    refine Prod.ext ?_ ?_
    · show (0 : ℝ) + 3 = 3
      norm_num
    · show (0 : ℂ) + (26 / 5 : ℂ) * ((1 : ℤ) : ℂ) = 26 / 5
      simp
  refine ⟨((3 : ℝ), (26 / 5 : ℂ)), hpt ▸ mem_image_of_mem _ hmem, ?_⟩
  exact if_neg (by norm_num)

end TreeClasper

end Clasper
