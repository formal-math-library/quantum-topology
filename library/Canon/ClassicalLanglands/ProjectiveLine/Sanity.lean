import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.ProjectiveLine
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety
import Canon.Lemmas.FurtherTheory.ProjectiveLine.Cohomology
import Canon.Lemmas.FurtherTheory.ProjectiveLine.Points
import Canon.NumberTheory.FunctionField.LocalField.Sanity
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Tests of the projective line

Over a field it is a smooth projective connected curve, covered by the two standard charts; over
`ℂ` it is the projective space of dimension one. Its rational points are the scalars and one
point at infinity, the points of the linear-algebraic projective line; its global functions are the
constants and its genus is zero. It is not affine, and no single chart covers it.
-/

noncomputable section

universe w w' u

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

namespace AlgebraicGeometry.ProjectiveLineSanity

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Over a field the structure map is that of the model of the projective line. -/
theorem hom_eq (k : Type u) [Field k] :
    (projectiveLine k).hom = ProjectiveLineModel.projectiveLineHom k :=
  rfl

/-- Over a field the projective line is a smooth projective connected curve. -/
theorem isSmoothProjectiveCurve (k : Type u) [Field k] :
    IsSmoothProjectiveCurve (projectiveLine k).hom :=
  { toSmoothOfRelativeDimension :=
      inferInstanceAs (SmoothOfRelativeDimension 1 (ProjectiveLineModel.projectiveLineHom k))
    toIsProper := inferInstanceAs (IsProper (ProjectiveLineModel.projectiveLineHom k))
    connectedSpace := inferInstanceAs (ConnectedSpace (ProjectiveLineModel.projectiveLine k)) }

/-- Over `ℂ` it is the one-dimensional projective space. -/
theorem complex_eq : projectiveLine ℂ = complexProjectiveSpace 1 :=
  rfl

/-- The two standard charts cover it, over any ring. -/
theorem charts_cover (k : Type u) [CommRing k] :
    ⨆ i : Fin 2, Proj.basicOpen (homogeneousSubmodule (Fin 2) k) (X i) =
      (⊤ : (projectiveLine k).left.Opens) := by
  refine Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1, isHomogeneous_X k i⟩) ?_
  refine eq_top_iff.2 fun p hp0 => ?_
  clear hp0
  have hp : p ∈ Algebra.adjoin k (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) := by
    rw [adjoin_range_X]; trivial
  induction hp using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap c =>
    exact Subalgebra.algebraMap_mem _ (algebraMap k (homogeneousSubmodule (Fin 2) k 0) c)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The rational points are those of the linear-algebraic projective line: the scalars and one
point at infinity. -/
theorem nonempty_rationalPoints_equiv_projectivization (k : Type u) [Field k] :
    Nonempty ((Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ projectiveLine k) ≃
      Projectivization k (Fin 2 → k)) := by
  classical
  exact ⟨(projectiveLine.sectionsEquivOption k).symm.trans (OnePoint.equivProjectivization k)⟩

/-- Over the field of two elements it has three rational points, one more than the affine line. -/
theorem card_rationalPoints_zmod_two :
    Nat.card (Over.mk (𝟙 (Spec (CommRingCat.of (ZMod 2)))) ⟶ projectiveLine (ZMod 2)) = 3 := by
  rw [← Nat.card_congr (projectiveLine.sectionsEquivOption (ZMod 2))]
  simp

/-- The global functions over a field are the constants. -/
theorem bijective_globalFunctions (k : Type u) [Field k] :
    Function.Bijective (projectiveLine k).hom.appTop :=
  projectiveLine.bijective_appTop k

/-- The genus is zero: over any ring the first cohomology of the structure sheaf vanishes. -/
theorem subsingleton_cohomology_one (k : Type u) [CommRing k]
    [HasDerivedCategory.{w} (projectiveLine k).left.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))] :
    Subsingleton (Scheme.Modules.cohomologyModule (projectiveLine k).hom
      (SheafOfModules.unit (projectiveLine k).left.ringCatSheaf) 1) :=
  projectiveLine.subsingleton_cohomology_one_unit k

/-- It is not affine. -/
theorem not_isAffine (k : Type u) [Field k] : ¬ IsAffine (projectiveLine k).left :=
  projectiveLine.not_isAffine k

/-- One chart does not cover it: the point at infinity is missing. -/
theorem chart_ne_top (k : Type u) [Field k] (i : Fin 2) :
    Proj.basicOpen (homogeneousSubmodule (Fin 2) k) (X i) ≠
      (⊤ : (projectiveLine k).left.Opens) := by
  intro h
  obtain ⟨j, rfl⟩ : ∃ j : Fin 2, i = j + 1 := ⟨i + 1, by fin_cases i <;> rfl⟩
  refine (projectiveLine.chartPoint_mem_opensRange_succ k j 0).1 ?_ rfl
  rw [projectiveLine.opensRange_chart]
  exact h ▸ trivial

end AlgebraicGeometry.ProjectiveLineSanity

end
