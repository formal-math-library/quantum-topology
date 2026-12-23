/-
A bowl with a core as a planar surface.
-/
import Canon.Lemmas.CircleCore.Geometry.Bowl.Parts
import Canon.Lemmas.CircleCore.Geometry.Surfaces

/-!
# The bowl with the core

If the core is born first, then from the circle round it up to the bounding circle the whole bowl is
a planar surface with one hole.

## Main definitions

* `AdditionalLemmas.CircleCore.Bowl.surface`
-/

open CategoryTheory Simplicial HigherBord HigherCat HigherFusion Set

noncomputable section

namespace AdditionalLemmas.CircleCore.Bowl

theorem circleHeight_lt_of_mem_region {q : ℝ × ℝ} (hq : q ∈ Discs.region {core}) :
    circleHeight q < 9 / 8 := by
  obtain ⟨_, rfl, hq⟩ := hq
  rw [discHeight_core] at hq
  exact (circleHeight_lt_of_le (by linarith)).trans (by norm_num)

/-- **The bowl with the core is a planar surface** with one hole. -/
def surface : Discs.SurfaceFamily 0 :=
  .ofHeights (D := {core}) (a := -206) (fun _ => contDiff_top) (fun _ => isCut_top)
    (fun _ => isCut_top_zero) (by norm_num)

/-- The surface as a part of the bowl. -/
theorem bordism_surface :
    surface.bordism = (isPlanar_top.select .id (pick ![1, 4])).arePlanar.cell := by
  rw [Discs.SurfaceFamily.bordism_eq (Z := surface) fun _ => circleHeight_lt_of_mem_region]
  have hI : (isPlanar_top.select .id (pick ![1, 4])).arePlanar.family.I =
      levelCuts ![-206, 0] (endCircles (D := {core}) (a := -206) (by norm_num)
        fun _ => circleHeight_lt_of_mem_region).mono 0 := funext fun
    | 0 => IntSimplex.ext (funext fun j => by fin_cases j <;> rfl) (funext fun j => by
        fin_cases j <;> rfl)
    | 1 => IntSimplex.ext (funext fun j => by fin_cases j <;> rfl) (funext fun j => by
        fin_cases j <;> rfl)
    | 2 => rfl
  refine (PlanarFamily.toTuple_eq hI fun β => Set.ext fun x => ?_).symm
  obtain rfl := Fin.fin_one_eq_zero β
  refine and_congr (Eq.congr_left ?_) (by rw [hI]; rfl)
  exact (Circles.sum_mixWeight_mul x.2.2 (top (x.1 0, x.2.1 0))).symm

end AdditionalLemmas.CircleCore.Bowl

end
