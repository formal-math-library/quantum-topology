/-
The double of the disc without insertions.
-/
import Canon.DefectTQFT.FRS.Witnesses.DiscDouble
import Canon.Lemmas.DefectTQFT.FRS.BareSphere

/-!
# The double of the disc without insertions

The round sphere without marked points is the double of the disc without insertions.

## Main definitions

* `DefectTQFT.FRS.DiscWitness.plainDouble`: this double.
-/

open CategoryTheory MonoidalCategory MonObj Set AlgebraicTopology DefectTQFT.RoundSphere
open scoped Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS.DiscWitness

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- The round sphere without marked points is the double of the disc without insertions. -/
def plainDouble (M : Mod C A) : Double (plainDisc (k := k) M) where
  height := discHeight
  isBoundaryDefining := isBoundaryDefining_discHeight
  surface := BareSphere.unmarked
  incl := discIncl
  contMDiff_incl := contMDiff_discIncl
  injective_incl := injective_discIncl
  injective_mfderiv_incl := injective_mfderiv_discIncl
  range_incl := range_discIncl
  upper_orientation := upper_orientation_disc
  lower_orientation := lower_orientation_disc
  lagrangian_eq := by
    have h : Subsingleton (singularCohomologyB ℝ S2 ℝ 1) :=
      subsingleton_singularCohomology_one_sphere ℝ ℝ (le_refl 2)
    exact SetLike.ext fun a => iff_of_true ((h.elim a 0) ▸ zero_mem _) ((h.elim a 0) ▸ zero_mem _)
  marks_bulk b := b.elim
  marks_bulk_opposite b := b.elim
  marks_bdry b := b.elim
  marks_over _ h := absurd h (Set.notMem_empty _)

end DefectTQFT.FRS.DiscWitness

end
