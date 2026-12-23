import Canon.Lemmas.ClassicalLanglands.WeilPairing.Section
import Canon.Lemmas.ClassicalLanglands.WeilPairing.WeilLine

/-!
# The fibres of the universal line bundle

A line bundle `E` on `X_S` and a map `x : S ⟶ X` have a fibre `x^*E`, a line bundle on `S`.  For the
universal ones these fibres form a line bundle on `Pic × X`.

## Main definitions

* `AlgebraicGeometry.DetCohomology.StackSection.ofPoints x`: the sections `S ⟶ X × S` of a family of
  points of `X`.
* `ClassicalLanglands.fibreLine X`: the line bundle with fibre `x^*E` at a point `(E, x)` of
  `Pic × X`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits Opposite DerivedGeometry

namespace AlgebraicGeometry.DetCohomology.StackSection

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {Y : Type w} [Category.{v} Y]
  {π : Y ⥤ Over (Spec (.of k))}

/-- The sections given by a family of points of `X`. -/
def ofPoints (x : π ⟶ (Functor.const Y).obj X) : StackSection X.hom π where
  obj y := pullback.lift (x.app y).left (𝟙 _) ((Over.w (x.app y)).trans (Category.id_comp _).symm)
  comp_snd _ := pullback.lift_snd _ _ _
  comp_totalMap {a b} g := by
    have h : (π.map g).left ≫ (x.app b).left = (x.app a).left :=
      congrArg CommaMorphism.left ((x.naturality g).trans (Category.comp_id _))
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_fst _ _ _).trans (h.symm.trans ?_)))
      exact (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm).trans (Category.assoc _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.id_comp _).trans ?_)
      exact ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.comp_id _))).symm

/-- The inverse image of a family of line bundles along sections is a line bundle. -/
theorem isLineBundle_fibre {f : X.left ⟶ Spec (.of k)} (s : StackSection f π) (E : BundleFamily f π)
    (hE : ∀ y, (E.obj y).IsInvertible) : (s.fibre E).IsLineBundle :=
  ⟨fun y => Scheme.Modules.isLocallyFreeOfRank_one_pullback (s.obj y)
    (StatementNotions.isLocallyFreeOfRank_one (hE y))⟩

end AlgebraicGeometry.DetCohomology.StackSection

namespace ClassicalLanglands

open AlgebraicGeometry LanglandsStatement

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The points of `X` given by the points of its prestack. -/
def schemePrestackPoint : StackLine.spectra (schemePrestack X) ⟶ (Functor.const _).obj X where
  app y := y.unop.2
  naturality _ _ g := (g.unop.2).trans (Category.comp_id _).symm

/-- The line bundles of an inverse image of the universal family are invertible. -/
theorem isInvertible_picardFamily {V : ClassicalPrestack k}
    (F : V.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) (y : V.objᵒᵖ) :
    (((picardFamily X).along _ (StackLine.comp_spectra F)).obj y).IsInvertible := by
  have key {ρ : V.objᵒᵖ ⥤ Over (Spec (CommRingCat.of k))}
      (h : F.toFunctor.op ⋙ StackLine.spectra (picardPrestack X) = ρ) :
      (((picardFamily X).along _ h).obj y).IsInvertible := by
    subst h
    exact (F.obj y.unop : Pseudofunctor.Grothendieck (picardPoints X)).fiber.of.property
  exact key _

/-- **The fibre** `x^*E` at a point `(E, x)` of `Pic × X`, as a line on it. -/
def fibreLine : StackLine ((picardPrestack X).prod (schemePrestack X)) :=
  let fst := ClassicalPrestack.fiberProductFst (picardPrestack X).toFinal (schemePrestack X).toFinal
  let snd := ClassicalPrestack.fiberProductSnd (picardPrestack X).toFinal (schemePrestack X).toFinal
  .ofBundle (DetCohomology.StackSection.isLineBundle_fibre
    (.ofPoints (eqToHom (StackLine.comp_spectra snd).symm ≫
      Functor.whiskerLeft _ (schemePrestackPoint X)))
    ((picardFamily X).along _ (StackLine.comp_spectra fst)) (isInvertible_picardFamily X fst))

end ClassicalLanglands

end
