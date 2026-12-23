import Canon.CategoryTheory.InfinityOne.Cat

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

/-- Restricting the constant diagram along a map `g : J ⟶ I`: the composite
`C ⟶ Funct(I, C) ⟶ Funct(J, C)` of the constant diagram with precomposition by `g` is the
constant diagram on `J`.
Catalogue: ht-con-slice-category-over-category-and-coslice-category-under-cate. -/
theorem constDiagram_comp_pre {I J : SSet.{u}} (C : SSet.{u}) (g : J ⟶ I) :
    constDiagram I C ≫ (MonoidalClosed.pre g).app C = constDiagram J C := by
  unfold constDiagram
  rw [MonoidalClosed.curry_pre_app, whiskerRight_snd]

/-- Evaluating the constant arrow at either end `i` of `[1]` gives the constant diagram: the
composite `C ⟶ Funct([1] × I, C) ⟶ Funct(I, C)` of the constant diagram with `arrowEval i` is
the constant diagram on `I`.
Plumbing; not printed.
Catalogue: ht-con-slice-category-over-category-and-coslice-category-under-cate. -/
theorem constDiagram_comp_arrowEval (I C : SSet.{u}) (i : Fin 2) :
    constDiagram (Δ[1] ⊗ I) C ≫ arrowEval I C i = constDiagram I C :=
  constDiagram_comp_pre C _

/-- Restricting the diagram `F : I ⟶ C`, seen as a constant map into `Funct(I, C)`, along
`g : J ⟶ I` gives the diagram `g ≫ F`.
Not printed in the source.
Catalogue: ht-con-slice-category-over-category-and-coslice-category-under-cate. -/
theorem curry_fst_comp_pre {I J C X : SSet.{u}} (F : I ⟶ C) (g : J ⟶ I) :
    MonoidalClosed.curry (fst I X ≫ F) ≫ (MonoidalClosed.pre g).app C =
      MonoidalClosed.curry (fst J X ≫ g ≫ F) := by
  rw [MonoidalClosed.curry_pre_app, whiskerRight_fst_assoc]

/-- The `C`-leg of the over-category: for an object `(c, φ)` of `C/F`, the arrow `φ` evaluated at
the end `0` of `[1]` is the constant diagram at `c`. With `SSet.overCategory.toArrow_arrowEval_one`
this makes `φ` a transformation `const c → F`. Matching the end `0` with the `C`-leg is this
library's reading of the definition in §1.3.5.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.3.5, unnumbered.
Catalogue: ht-con-slice-category-over-category-and-coslice-category-under-cate. -/
theorem overCategory.toArrow_arrowEval_zero {I C : SSet.{u}} (F : I ⟶ C) :
    overCategory.toArrow F ≫ arrowEval I C 0 = overCategory.π F ≫ constDiagram I C := by
  have h := pullback.condition (f := lift (arrowEval I C 0) (arrowEval I C 1))
    (g := lift (constDiagram I C) (MonoidalClosed.curry (fst I C ≫ F))) =≫ fst _ _
  simp only [Category.assoc, lift_fst] at h
  exact h

/-- The `{F}`-leg of the over-category: for an object `(c, φ)` of `C/F`, the arrow `φ` evaluated
at the end `1` of `[1]` is `F`, whatever `c` is. In §1.3.5 the over-category is a fibre product
over the arrow object, and this lemma records the corresponding leg; we match the end `1` with
`{F}`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.3.5, unnumbered.
Catalogue: ht-con-slice-category-over-category-and-coslice-category-under-cate. -/
theorem overCategory.toArrow_arrowEval_one {I C : SSet.{u}} (F : I ⟶ C) :
    overCategory.toArrow F ≫ arrowEval I C 1 =
      overCategory.π F ≫ MonoidalClosed.curry (fst I C ≫ F) := by
  have h := pullback.condition (f := lift (arrowEval I C 0) (arrowEval I C 1))
    (g := lift (constDiagram I C) (MonoidalClosed.curry (fst I C ≫ F))) =≫ snd _ _
  simp only [Category.assoc, lift_snd] at h
  exact h

/-- The `{F}`-leg of the under-category: for an object `(c, φ)` of `C_{F/}`, the arrow `φ`
evaluated at the end `0` of `[1]` is `F`, whatever `c` is. With
`SSet.underCategory.toArrow_arrowEval_one` this makes `φ` a transformation `F → const c`. In
§1.3.5 the under-category is a fibre product over the arrow object, and this lemma records the
corresponding leg; we match the end `0` with `{F}`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.3.5, unnumbered.
Catalogue: ht-con-slice-category-over-category-and-coslice-category-under-cate. -/
theorem underCategory.toArrow_arrowEval_zero {I C : SSet.{u}} (F : I ⟶ C) :
    underCategory.toArrow F ≫ arrowEval I C 0 =
      underCategory.π F ≫ MonoidalClosed.curry (fst I C ≫ F) := by
  have h := pullback.condition (f := lift (arrowEval I C 0) (arrowEval I C 1))
    (g := lift (MonoidalClosed.curry (fst I C ≫ F)) (constDiagram I C)) =≫ fst _ _
  simp only [Category.assoc, lift_fst] at h
  exact h

/-- The `C`-leg of the under-category: for an object `(c, φ)` of `C_{F/}`, the arrow `φ`
evaluated at the end `1` of `[1]` is the constant diagram at `c`. In §1.3.5 the under-category is
a fibre product over the arrow object, and this lemma records the corresponding leg; we match the
end `1` with `C`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.3.5, unnumbered.
Catalogue: ht-con-slice-category-over-category-and-coslice-category-under-cate. -/
theorem underCategory.toArrow_arrowEval_one {I C : SSet.{u}} (F : I ⟶ C) :
    underCategory.toArrow F ≫ arrowEval I C 1 = underCategory.π F ≫ constDiagram I C := by
  have h := pullback.condition (f := lift (arrowEval I C 0) (arrowEval I C 1))
    (g := lift (MonoidalClosed.curry (fst I C ≫ F)) (constDiagram I C)) =≫ snd _ _
  simp only [Category.assoc, lift_snd] at h
  exact h

end SSet
