/-
The levels that define Υ for the trefoils.
-/
import Canon.KnotFloer.Upsilon.Proofs.LevelClass
import Canon.Lemmas.Grid.DifferentialSq
import Canon.Lemmas.Grid.LevelClassMirror
import Canon.Lemmas.Grid.TrefoilFiveLink
import Canon.Lemmas.Grid.UnitIteration
import Canon.Lemmas.Grid.UnitTrefoil
import Canon.Lemmas.GridConcordance.Symmetry.Presentation
import Canon.Lemmas.Knot.MilnorFibreType
import Canon.Lemmas.Knot.SeifertSlice
import Canon.Lemmas.Knot.SliceRotate
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.Lemmas.Knot.TrefoilTorusKnot
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror

/-!
# The levels that define Υ for the trefoils

The trefoils have four-ball genus one, so the class of the generator has weight at least `-t / 2`
and at most `t / 2` on their diagrams.  For `0 < t ≤ 1` the certificate of
`Canon/Lemmas/Grid/UnitTrefoil.lean` reaches the lower bound on `Grid.Diagram.trefoilFive`, a
diagram of the left-handed trefoil.

## Main results

* `Knot.fourBallGenus_rightTrefoil_le_one`, `Knot.fourBallGenus_leftTrefoil_le_one`.
* `Grid.Diagram.presents_rightTrefoil_reflectCols`: a diagram of the right-handed trefoil.
* `Grid.Diagram.trefoilFive_hasClassBelowLevel_mark`: the class of weight at most `-t / 2`.
* `Grid.isLeast_hasLevelClass_rightTrefoil`: the least weight `t / 2` of the right-handed trefoil.
-/

open scoped Manifold

namespace Knot

/-- The right-handed trefoil of the three-sphere has four-ball genus at most one. -/
theorem fourBallGenus_rightTrefoil_le_one : fourBallGenus rightTrefoil.toSphere ≤ 1 := by
  show sliceGenus rightTrefoil.toSphere ≤ 1
  rw [(TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)).sliceGenus_eq,
    ← (torusKnot_isotopic_swap 2 3 (by decide) (by decide)).sliceGenus_eq]
  obtain ⟨F, hF, hg⟩ := exists_isSeifertSurface_torusKnot (p := 2) (q := 3) (by norm_num)
    (by norm_num) (by decide)
  exact (sliceGenus_le_of_isSeifertSurface hF hg).trans (by norm_num)

/-- The left-handed trefoil of the three-sphere has four-ball genus at most one. -/
theorem fourBallGenus_leftTrefoil_le_one : fourBallGenus leftTrefoil.toSphere ≤ 1 := by
  have h : fourBallGenus rightTrefoil.toSphere = fourBallGenus leftTrefoil.toSphere := by
    rw [rightTrefoil, LinkPoly.MortonCromwell.toSphere_mirror]
    exact sliceGenus_rotate sphereMirrorMap
  exact h ▸ fourBallGenus_rightTrefoil_le_one

end Knot

namespace Grid.Diagram

/-- The reflection of the trefoil diagram of grid number five presents the right-handed trefoil. -/
theorem presents_rightTrefoil_reflectCols :
    (GridConcordance.reflectCols trefoilFive).Presents Knot.rightTrefoil.toSphere := by
  rw [Knot.rightTrefoil, LinkPoly.MortonCromwell.toSphere_mirror]
  exact GridConcordance.presents_reflectCols presents_leftTrefoil

/-- All columns of the trefoil diagram lie on one component. -/
theorem trefoilFive_comp_eq (i j : Fin 5) : trefoilFive.comp i = trefoilFive.comp j :=
  have : Subsingleton trefoilFive.Component :=
    Fintype.card_le_one_iff_subsingleton.1 trefoilFive_card_component.le
  Subsingleton.elim _ _

/-- **A class of weight at most `-t / 2`** of the trefoil diagram with one variable equal to
one. -/
theorem trefoilFive_hasClassBelowLevel_mark {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (μ : Fin 5) :
    Homology.HasClassBelowLevel (trefoilFive.unitDiff {μ}) (trefoilFive.weightLevel t {μ})
      (-t / 2) := by
  have h := (trefoilFive.hasClassBelowLevel_univ_iff ⟨ht.1, ht.2.trans one_le_two⟩
    (trefoilFive.differential_comp_differential_of_two_eq_zero (ZMod 2) (by decide) _)
    trefoilFive_comp_eq μ _).1 (trefoilFive_hasClassBelowLevel ht)
  rwa [min_eq_left (mul_nonneg (by norm_num) (by linarith [ht.2])), sub_zero] at h

/-- A diagram of the right-handed trefoil has the class of the generator at `t / 2`. -/
theorem rightTrefoil_hasLevelClass {t s : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) (hs : t / 2 ≤ s)
    (μ : Fin 5) : (GridConcordance.reflectCols trefoilFive).HasLevelClass μ t s := by
  have h1 : (Knot.fourBallGenus Knot.rightTrefoil.toSphere : ℝ) ≤ 1 := by
    exact_mod_cast Knot.fourBallGenus_rightTrefoil_le_one
  exact (Grid.hasLevelClass_fourBallGenus ht ht2 presents_rightTrefoil_reflectCols μ).mono
    (by nlinarith)

end Grid.Diagram

namespace Grid

/-- **The least weight of the right-handed trefoil**: for `0 < t ≤ 1` it is `t / 2` on every
diagram, so `Υ(t) = -t`. -/
theorem isLeast_hasLevelClass_rightTrefoil {n : ℕ} {G : Diagram n}
    (hG : G.Presents Knot.rightTrefoil.toSphere) (μ : Fin n) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    IsLeast {s | G.HasLevelClass μ t s} (t / 2) := by
  have ht2 : t ≤ 2 := ht1.trans one_le_two
  refine ⟨(hasLevelClass_iff_of_presents ht ht2 hG Diagram.presents_rightTrefoil_reflectCols
    μ 0 _).2 (Diagram.rightTrefoil_hasLevelClass ht ht2 le_rfl 0), fun s hs => ?_⟩
  rw [Set.mem_setOf_eq, hasLevelClass_iff_of_presents ht ht2 hG
    Diagram.presents_rightTrefoil_reflectCols μ 0, ← neg_neg s,
    Diagram.hasLevelClass_reflectCols_iff (m := 3) Diagram.trefoilFive
      Diagram.trefoilFive_comp_eq 0 0 ⟨ht.le, ht2⟩] at hs
  have hl : Diagram.trefoilFive.HasLevelClass 0 t (-t / 2) :=
    (Diagram.hasLevelClass_iff_hasClassBelowLevel (m := 3) Diagram.trefoilFive 0 t _).2
      (Diagram.trefoilFive_hasClassBelowLevel_mark ⟨ht.le, ht1⟩ 0)
  by_contra hlt
  exact hs _ (by linarith [not_le.1 hlt]) hl

end Grid
