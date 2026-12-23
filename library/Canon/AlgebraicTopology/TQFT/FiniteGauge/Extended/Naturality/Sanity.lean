import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended.Naturality
import Canon.Models.AlgebraicTopology.TQFT.FiniteGauge.CorBG

noncomputable section

namespace NaturalitySanity

open CategoryTheory CategoryTheory.FinGroupoid CorBGModel

/-- The comparison `C ×^h Z ≌ (X ×^h Z) ×^h C` on `BG` (`C = id`): back, the object
`((∗, ∗, g), ∗, g)` goes to `(∗, ∗, g⁻¹ ≫ g) = (∗, ∗, 1)` (a reading that dropped the comma
arrow `m` gives `g`; one that used `m` for `m⁻¹` gives `g²`); forth, `(∗, ∗, g)` goes to an
object whose inner comma arrow is `g` and whose outer arrow is `1`.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem rightUnitorCompEquivalence_BG :
    toG ((Groupoid.Correspondence.rightUnitorCompEquivalence
        (Groupoid.Correspondence.Hom2.id Ic)).inverse.obj
          ⟨⟨CorBGModel.star, CorBGModel.star, g⟩, CorBGModel.star, g⟩).hom = 1 ∧
      toG ((Groupoid.Correspondence.rightUnitorCompEquivalence
        (Groupoid.Correspondence.Hom2.id Ic)).functor.obj
          ⟨CorBGModel.star, CorBGModel.star, g⟩).left.hom = g ∧
      toG ((Groupoid.Correspondence.rightUnitorCompEquivalence
        (Groupoid.Correspondence.Hom2.id Ic)).functor.obj
          ⟨CorBGModel.star, CorBGModel.star, g⟩).hom = 1 := by
  decide

/-- The twisted graph `tw g 1` preceded by the graph of `𝟭` twisted by `(1, g)`, as one
2-morphism (`Hom2.precompInv`).
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.

Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
abbrev pre : Ic.Hom2 Ic :=
  Groupoid.Correspondence.Hom2.precompInv (X := Ic) (X' := Ic) (X'' := Ic)
    (CategoryTheory.Equivalence.refl (C := BG)) (twist 1 g) (tw g 1)

/-- A 2-morphism preceded by a graph carries the graph's compatibility: `tw g 1` preceded by the
graph of `𝟭` with compatibility `(1, g)` has compatibility `(1, g) ≫ (g, 1) = (g, g)` at `∗` (a
reading that kept `D.iso` alone gives `(g, 1)`, one that kept the graph's alone `(1, g)`).
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem precompInv_BG :
    toG ((pre).iso.hom.app CorBGModel.star).1 = g ∧
      toG ((pre).iso.hom.app CorBGModel.star).2 = g := by
  decide

/-- The comparison `D ≌ X ×^h_{X'} D` behind a graph on the left, on `BG` (`E = 𝟭`, `D = 𝟭`):
the counit at the object `(∗, ∗, g)` has first component `g⁻¹ = g²` (a reading that did not
invert the comma arrow gives `g`), and the forth map sends `∗` to an object with comma arrow `1`.
See more: Teleman, Five lectures on topological field theory, §3.7 and Example 3.8, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem ofFunctorCompEquivalence_BG :
    toG ((Groupoid.Correspondence.ofFunctorCompEquivalence
        (CategoryTheory.Equivalence.refl (C := BG)) (𝟭 BG)).counitIso.hom.app
          ⟨CorBGModel.star, CorBGModel.star, g⟩).left = Multiplicative.ofAdd 2 ∧
      toG ((Groupoid.Correspondence.ofFunctorCompEquivalence
        (CategoryTheory.Equivalence.refl (C := BG)) (𝟭 BG)).functor.obj CorBGModel.star).hom =
          1 := by
  decide

/-- The graph on the left, applied on `BG`: the twisted graph `tw g 1` preceded by the graph of
`𝟭` twisted by `(1, g)` is equivalent to `Hom2.precompInv`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem precompInv_equivOver_BG :
    (pre).EquivOver ((Groupoid.Correspondence.Hom2.ofFunctor (X := Ic) (X' := Ic)
      (CategoryTheory.Equivalence.refl (C := BG)).functor (twist 1 g)).vcomp (tw g 1)) :=
  Groupoid.Correspondence.Hom2.precompInv_equivOver_ofFunctor_vcomp _ _ _

/-- The naturality of the right unitor, applied on `BG` to the twisted graph `tw g 1`:
`(tw g 1 ▷ id) ∘ ρ ~ ρ ∘ tw g 1`, and on classes of finite 2-morphisms in `Cor_2(BG, BG)`,
`([tw g 1] ▷ id) ≫ ρ_I = ρ_I ≫ [tw g 1]`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem rightUnitor_naturality_BG :
    (((tw g 1).whiskerRight (Groupoid.Correspondence.id BG)).vcomp
        (Groupoid.Correspondence.rightUnitor Ic)).EquivOver
      ((Groupoid.Correspondence.rightUnitor Ic).vcomp (tw g 1)) ∧
    @CategoryStruct.comp _ (homCategory BGf BGf).toCategoryStruct _ _ _
        (Hom2Class.whiskerRight (Hom.id BGf) (Quot.mk _ (twF g 1)))
        (Quot.mk _ (Hom2.rightUnitor I) : Hom2Class (I.comp (Hom.id BGf)) I) =
      @CategoryStruct.comp _ (homCategory BGf BGf).toCategoryStruct _ _ _
        (Quot.mk _ (Hom2.rightUnitor I) : Hom2Class (I.comp (Hom.id BGf)) I)
        (Quot.mk _ (twF g 1)) :=
  ⟨Groupoid.Correspondence.Hom2.whiskerRight_id_vcomp_rightUnitor_equivOver _,
    Hom2Class.whiskerRight_id _⟩

/-- The naturality of the associator in its third argument, applied on `BG` to `tw g 1` with
`W = W' = I`: `((I ∘ I) ◁ tw g 1) ∘ α ~ α ∘ (I ◁ I ◁ tw g 1)`, and on classes.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem comp_whiskerLeft_BG :
    ((Groupoid.Correspondence.Hom2.whiskerLeft (Ic.comp Ic) (tw g 1)).vcomp
        (Groupoid.Correspondence.associator Ic Ic Ic)).EquivOver
      ((Groupoid.Correspondence.associator Ic Ic Ic).vcomp
        (Groupoid.Correspondence.Hom2.whiskerLeft Ic
          (Groupoid.Correspondence.Hom2.whiskerLeft Ic (tw g 1)))) ∧
    @CategoryStruct.comp _ (homCategory BGf BGf).toCategoryStruct _ _ _
        (Hom2Class.whiskerLeft (I.comp I) (Quot.mk _ (twF g 1)))
        (Quot.mk _ (Hom2.associator I I I) : Hom2Class ((I.comp I).comp I) _) =
      @CategoryStruct.comp _ (homCategory BGf BGf).toCategoryStruct _ _ _
        (Quot.mk _ (Hom2.associator I I I) : Hom2Class ((I.comp I).comp I) _)
        (Hom2Class.whiskerLeft I (Hom2Class.whiskerLeft I (Quot.mk _ (twF g 1)))) :=
  ⟨Groupoid.Correspondence.Hom2.comp_whiskerLeft_vcomp_associator_equivOver _ _ _,
    Hom2Class.comp_whiskerLeft _ _ _⟩

/-- The naturality of the associator in its first argument, applied on `BG` to `tw g 1` with
`W = W' = I`: `α ∘ (tw g 1 ▷ (I ∘ I)) ~ ((tw g 1 ▷ I) ▷ I) ∘ α`, and on classes.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem whiskerRight_comp_BG :
    ((Groupoid.Correspondence.associator Ic Ic Ic).vcomp
        ((tw g 1).whiskerRight (Ic.comp Ic))).EquivOver
      ((((tw g 1).whiskerRight Ic).whiskerRight Ic).vcomp
        (Groupoid.Correspondence.associator Ic Ic Ic)) ∧
    @CategoryStruct.comp _ (homCategory BGf BGf).toCategoryStruct _ _ _
        (Quot.mk _ (Hom2.associator I I I) : Hom2Class ((I.comp I).comp I) _)
        (Hom2Class.whiskerRight (I.comp I) (Quot.mk _ (twF g 1))) =
      @CategoryStruct.comp _ (homCategory BGf BGf).toCategoryStruct _ _ _
        (Hom2Class.whiskerRight I (Hom2Class.whiskerRight I (Quot.mk _ (twF g 1))))
        (Quot.mk _ (Hom2.associator I I I) : Hom2Class ((I.comp I).comp I) _) :=
  ⟨Groupoid.Correspondence.Hom2.associator_vcomp_whiskerRight_comp_equivOver _ _ _,
    Hom2Class.whiskerRight_comp _ _ _⟩

/-- The naturality of the associator in its middle argument, applied on `BG` to `tw g 1` with
`W = W' = I`: `((I ◁ tw g 1) ▷ I) ∘ α ~ α ∘ (I ◁ (tw g 1 ▷ I))`, and on classes.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem whisker_assoc_BG :
    (((Groupoid.Correspondence.Hom2.whiskerLeft Ic (tw g 1)).whiskerRight Ic).vcomp
        (Groupoid.Correspondence.associator Ic Ic Ic)).EquivOver
      ((Groupoid.Correspondence.associator Ic Ic Ic).vcomp
        (Groupoid.Correspondence.Hom2.whiskerLeft Ic ((tw g 1).whiskerRight Ic))) ∧
    @CategoryStruct.comp _ (homCategory BGf BGf).toCategoryStruct _ _ _
        (Hom2Class.whiskerRight I (Hom2Class.whiskerLeft I (Quot.mk _ (twF g 1))))
        (Quot.mk _ (Hom2.associator I I I) : Hom2Class ((I.comp I).comp I) _) =
      @CategoryStruct.comp _ (homCategory BGf BGf).toCategoryStruct _ _ _
        (Quot.mk _ (Hom2.associator I I I) : Hom2Class ((I.comp I).comp I) _)
        (Hom2Class.whiskerLeft I (Hom2Class.whiskerRight I (Quot.mk _ (twF g 1)))) :=
  ⟨Groupoid.Correspondence.Hom2.whisker_assoc_vcomp_associator_equivOver _ _ _,
    Hom2Class.whisker_assoc _ _ _⟩

/-- A 2-morphism whose first leg is the identity up to an isomorphism is a graph up to the
relation, applied on `BG` to the twisted graph `tw g 1` (first leg `𝟭`).
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem ofFunctor_equivOver_of_fst_iso_BG :
    (Groupoid.Correspondence.Hom2.ofFunctor (X := Ic) (X' := Ic)
      ((CategoryTheory.Equivalence.refl (C := BG)).functor ⋙ (tw g 1).snd)
      ((Functor.leftUnitor Ic.toProd).symm ≪≫
        Functor.isoWhiskerRight (Functor.leftUnitor (𝟭 BG)).symm Ic.toProd ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (CategoryTheory.Equivalence.refl (C := BG)).functor (tw g 1).iso ≪≫
        (Functor.associator _ _ _).symm)).EquivOver (tw g 1) :=
  Groupoid.Correspondence.Hom2.ofFunctor_equivOver_of_fst_iso (tw g 1)
    (CategoryTheory.Equivalence.refl (C := BG)) (Functor.leftUnitor (𝟭 BG))

/-- The triangle law, applied on `BG` to the square correspondence `Sq = (BG ← BG × BG → BG)`
(not the identity) twice: `α_{Sq,id,Sq} ∘ (Sq ◁ λ_Sq) ~ ρ_Sq ▷ Sq`, and on classes in
`Cor_2(BG, BG)`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem triangle_BG :
    ((Groupoid.Correspondence.associator Sq (Groupoid.Correspondence.id BG) Sq).vcomp
        (Groupoid.Correspondence.Hom2.whiskerLeft Sq
          (Groupoid.Correspondence.leftUnitor Sq))).EquivOver
      ((Groupoid.Correspondence.rightUnitor Sq).whiskerRight Sq) ∧
    @CategoryStruct.comp _ (homCategory BGf BGf).toCategoryStruct _ _ _
        (Quot.mk _ (Hom2.associator SqF (Hom.id BGf) SqF) :
          Hom2Class ((SqF.comp (Hom.id BGf)).comp SqF) (SqF.comp ((Hom.id BGf).comp SqF)))
        (Hom2Class.whiskerLeft SqF (Quot.mk _ (Hom2.leftUnitor SqF))) =
      Hom2Class.whiskerRight SqF (Quot.mk _ (Hom2.rightUnitor SqF)) :=
  ⟨Groupoid.Correspondence.Hom2.associator_vcomp_whiskerLeft_leftUnitor_equivOver _ _,
    Hom2Class.triangle _ _⟩

/-- The pentagon law, applied on `BG` to `Sq, I, Sq, Sq` (three copies of the square
correspondence and the identity), on classes in `Cor_2(BG, BG)`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem pentagon_BG :
    @CategoryStruct.comp _ (homCategory BGf BGf).toCategoryStruct _ _ _
        (Hom2Class.whiskerRight SqF (Quot.mk _ (Hom2.associator SqF I SqF)))
        (@CategoryStruct.comp _ (homCategory BGf BGf).toCategoryStruct _ _ _
          (Quot.mk _ (Hom2.associator SqF (I.comp SqF) SqF) :
            Hom2Class ((SqF.comp (I.comp SqF)).comp SqF) (SqF.comp ((I.comp SqF).comp SqF)))
          (Hom2Class.whiskerLeft SqF (Quot.mk _ (Hom2.associator I SqF SqF)))) =
      @CategoryStruct.comp _ (homCategory BGf BGf).toCategoryStruct _ _ _
        (Quot.mk _ (Hom2.associator (SqF.comp I) SqF SqF) :
          Hom2Class (((SqF.comp I).comp SqF).comp SqF) ((SqF.comp I).comp (SqF.comp SqF)))
        (Quot.mk _ (Hom2.associator SqF I (SqF.comp SqF))) :=
  Hom2Class.pentagon _ _ _ _

/-- The pentagon law up to the relation, applied on `BG` to `Sq, I, Sq, Sq`.
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem pentagon_equivOver_BG :
    (((Groupoid.Correspondence.associator Sq Ic Sq).whiskerRight Sq).vcomp
      ((Groupoid.Correspondence.associator Sq (Ic.comp Sq) Sq).vcomp
        (Groupoid.Correspondence.Hom2.whiskerLeft Sq
          (Groupoid.Correspondence.associator Ic Sq Sq)))).EquivOver
      ((Groupoid.Correspondence.associator (Sq.comp Ic) Sq Sq).vcomp
        (Groupoid.Correspondence.associator Sq Ic (Sq.comp Sq))) :=
  Groupoid.Correspondence.Hom2.pentagon_equivOver _ _ _ _

end NaturalitySanity
