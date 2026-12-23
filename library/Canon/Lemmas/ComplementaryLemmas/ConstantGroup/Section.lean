import Canon.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Ran
import Canon.AlgebraicGeometry.Stack.BunG.ConstantGroup
import Canon.Lemmas.ComplementaryLemmas.TorsorDegree
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve

/-!
# Line bundles of a family of bundles with a section

The line bundles that a principal bundle with a section gives are trivial. So on a curve they have
degree zero.

## Main results

* `ComplementaryLemmas.ConstantGroup.hasFibreDegree_line_of_section`: their degree is zero.
* `ComplementaryLemmas.ConstantGroup.exists_trivialFamily`: there is a family of bundles with a section.
* `ComplementaryLemmas.ConstantGroup.exists_functional_ne_zero`: some functional on the characters of the
  multiplicative group is not zero.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ComplementaryLemmas.TorsorDegree
open scoped MonObj

namespace ComplementaryLemmas.ConstantGroup

attribute [local instance] Over.grpObjMkPullbackSnd

section Family

variable {X S G : Scheme.{u}} {p : X ⟶ S} {f : G ⟶ S} [GrpObj (Over.mk f)]

/-- A family of bundles with a section gives a family of torsors with a section. -/
theorem exists_section_toBun (F : Bun p (Over.mk (pullback.snd f p)))
    {s : (Over.pullback p).obj F.base ⟶ F.torsor.tot} (hs : s ≫ F.torsor.proj = 𝟙 _) :
    ∃ t : Over.mk p ⊗ F.base ⟶ ((toBun p f).obj F).torsor.tot,
      t ≫ ((toBun p f).obj F).torsor.proj = 𝟙 _ := by
  refine ⟨pullback.lift (swap p F.base ≫ (Over.map p).map s) (𝟙 _) ?_, pullback.lift_snd _ _ _⟩
  have h := congrArg (Over.map p).map hs
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h
  exact (Category.assoc _ _ _).trans ((congrArg _ h).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))

variable (p f) in
/-- Over each base there is a family of bundles with a section, the trivial bundle. -/
theorem exists_trivialFamily [Flat f] [LocallyOfFinitePresentation f] (T : Over S) :
    ∃ F : Bun p (Over.mk (pullback.snd f p)), F.base = T ∧
      ∃ s : (Over.pullback p).obj F.base ⟶ F.torsor.tot, s ≫ F.torsor.proj = 𝟙 _ :=
  have : Flat (Over.mk (pullback.snd f p)).hom := inferInstanceAs (Flat (pullback.snd f p))
  have : LocallyOfFinitePresentation (Over.mk (pullback.snd f p)).hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd f p))
  ⟨⟨T, .trivial _ _⟩, rfl, lift (toUnit _ ≫ η) (𝟙 _), lift_snd _ _⟩

end Family

section Curve

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The affine group `Spec H` over `k` is flat. -/
theorem flat_spec : Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom :=
  (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat k H)))

/-- An affine group whose functions are finitely generated is of finite presentation. -/
theorem locallyOfFinitePresentation_spec [Algebra.FiniteType k H] : LocallyOfFinitePresentation
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
    (RingHom.finitePresentation_algebraMap.2 (Algebra.FinitePresentation.of_finiteType.1 ‹_›))

/-- **The degree of a family with a section is zero**: so are the degrees of its line bundles. -/
theorem hasFibreDegree_line_of_section [IsAlgClosed k] {X : Scheme.{u}}
    {q : X ⟶ Spec (CommRingCat.of k)} [IsSmoothProjectiveCurve q] [Algebra.FiniteType k H]
    {S : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (Over.mk q ⊗ S)} {t : Over.mk q ⊗ S ⟶ P.tot} (ht : t ≫ P.proj = 𝟙 _) (χ : GroupLike k H) :
    HasFibreDegree (line P χ) 0 := by
  have := flat_spec (k := k) (H := H)
  have := locallyOfFinitePresentation_spec (k := k) (H := H)
  have : IsSmoothProjectiveCurve (Over.mk q).hom := ‹_›
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover (Over.mk q).hom
  obtain ⟨i⟩ := nonempty_line_iso_unit ht χ
  exact (hasFibreDegree_unit C).of_iso i.symm

end Curve

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- Some functional on the characters of the multiplicative group is not zero. -/
theorem exists_functional_ne_zero :
    ∃ u : Additive (GroupLike k (LaurentPolynomial k)) →+ ℤ, u ≠ 0 := by
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  obtain ⟨P, hP⟩ := exists_hasLineDegree_line (projectiveLine k) 1
  obtain ⟨d, hd, -⟩ := existsUnique_degree P
  refine ⟨d, fun h => one_ne_zero (α := ℤ)
    ((Scheme.Modules.HasLineDegree.eq (isInvertible_line P _) hP (hd _)).trans ?_)⟩
  rw [h, AddMonoidHom.zero_apply]

end ComplementaryLemmas.ConstantGroup
