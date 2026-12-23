import Canon.ClassicalLanglands.DModule.HolonomicComplexes
import Canon.ClassicalLanglands.DModule.StarPullback
import Canon.ClassicalLanglands.DModule.DirectImage
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Base-change maps of D-modules

For a cartesian square of smooth varieties with `g : W ⟶ Y` the base-change map
`g^! f_* ⟶ f'_* g'^!` on complexes with holonomic cohomology is built through the graph of `g`,
as the map of the projection `W × Y ⟶ Y` followed by that of the closed immersion
`W ⟶ W × Y`; each of the two is a mate.

## Main definitions

* `ClassicalLanglands.IsBaseChangeMap`: a natural transformation is built in this way.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- A functor of derived categories that preserves holonomic complexes, restricted to them. -/
abbrev holonomicRestrict {A B : Over (Spec (CommRingCat.of k))}
    {F : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf A)) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf B))}
    (h : ∀ M, holonomicComplexes A M → holonomicComplexes B (F.obj M)) :
    (holonomicComplexes A).FullSubcategory ⥤ (holonomicComplexes B).FullSubcategory :=
  (holonomicComplexes B).lift ((holonomicComplexes A).ι ⋙ F) fun M => h M.obj M.property

variable {Y Y' Y'' Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [QuasiCompact Y.hom]
  [Smooth Y'.hom] [QuasiCompact Y'.hom] [Smooth Y''.hom] [QuasiCompact Y''.hom] [Smooth Z.hom]
  [QuasiCompact Z.hom]

/-- A natural transformation `g^! f_* ⟶ f'_* g'^!` on complexes with holonomic cohomology is a
**base-change map** of the square `f' ≫ g = g' ≫ f` if it is built as follows. Let `P` be the
product `Y'' × Y'` with projection `p` to `Y'`, let `γ : Y'' ⟶ P` be the graph of `g`, and let
`(Q, p₁, f₁)` and `(Z, γ', f')` be the base changes of `f` along `p` and of `f₁` along `γ`, with
`γ' ≫ p₁ = g'`. For some adjunctions `f^* ⊣ f_*`, `f₁^* ⊣ f₁_*`, `γ_* ⊣ γ^!` and `γ'_* ⊣ γ'^!`
and some isomorphisms `γ^! p^! ≅ g^!`, `γ'^! p₁^! ≅ g'^!`, `f₁^* p^! ≅ p₁^! f^*` and
`γ_* f'_* ≅ f₁_* γ'_*` (inverse and direct images compose, and `p^!` is a shift of `p^*` for the
smooth projection), the transformation is the composite of `γ^!` applied to the mate
`p^! f_* ⟶ f₁_* p₁^!` of the third with the inverse of the mate `f'_* γ'^! ⟶ γ^! f₁_*` of the
fourth.  Over an algebraically closed field every base-change map is an isomorphism
(`SatakeTheory.BaseChange.isIso_of_isBaseChangeMap`).

Convention: the construction of the proof, by graph and projection, on holonomic complexes; the adjunctions and isomorphisms used are existentially quantified, and the mate along the closed immersion is required invertible, as it is for any choice over an algebraically closed field. HTT names no preferred map; the canonical one is among these maps, and over an algebraically closed field each is an isomorphism. The base k is any field of characteristic zero and the schemes are smooth and quasi-compact, where HTT has smooth quasi-projective varieties over the complex numbers.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities, Theorem 6.64 -/
def IsBaseChangeMap (g' : Z ⟶ Y) (f' : Z ⟶ Y'') (f : Y ⟶ Y') (g : Y'' ⟶ Y')
    (e : (holonomicComplexes Y).ι ⋙ directImage f ⋙ shriekPullback g ⟶
      (holonomicComplexes Y).ι ⋙ shriekPullback g' ⋙ directImage f') : Prop :=
  ∃ (P Q : Over (Spec (CommRingCat.of k))) (_ : Smooth P.hom) (_ : IsSeparated P.hom)
    (_ : QuasiCompact P.hom) (_ : Smooth Q.hom) (_ : IsSeparated Q.hom) (_ : QuasiCompact Q.hom)
    (q : P ⟶ Y'') (p : P ⟶ Y') (γ : Y'' ⟶ P) (p₁ : Q ⟶ Y) (f₁ : Q ⟶ P) (γ' : Z ⟶ Q),
    IsPullback q.left p.left Y''.hom Y'.hom ∧ γ ≫ q = 𝟙 Y'' ∧ γ ≫ p = g ∧
    IsPullback p₁.left f₁.left f.left p.left ∧ IsPullback γ'.left f'.left f₁.left γ.left ∧
    γ' ≫ p₁ = g' ∧
    ∃ (hf : ∀ M, holonomicComplexes Y M → holonomicComplexes Y' ((directImage f).obj M))
      (hf₁ : ∀ M, holonomicComplexes Q M → holonomicComplexes P ((directImage f₁).obj M))
      (hf' : ∀ M, holonomicComplexes Z M → holonomicComplexes Y'' ((directImage f').obj M))
      (hc : ∀ M, holonomicComplexes Y'' M → holonomicComplexes P ((directImage γ).obj M))
      (hc' : ∀ M, holonomicComplexes Z M → holonomicComplexes Q ((directImage γ').obj M))
      (hg : ∀ M, holonomicComplexes Y' M → holonomicComplexes Y'' ((shriekPullback g).obj M))
      (hg' : ∀ M, holonomicComplexes Y M → holonomicComplexes Z ((shriekPullback g').obj M))
      (hp : ∀ M, holonomicComplexes Y' M → holonomicComplexes P ((shriekPullback p).obj M))
      (hp₁ : ∀ M, holonomicComplexes Y M → holonomicComplexes Q ((shriekPullback p₁).obj M))
      (hr : ∀ M, holonomicComplexes P M → holonomicComplexes Y'' ((shriekPullback γ).obj M))
      (hr' : ∀ M, holonomicComplexes Q M → holonomicComplexes Z ((shriekPullback γ').obj M))
      (hs : ∀ M, holonomicComplexes Y' M → holonomicComplexes Y ((starPullback f).obj M))
      (hs₁ : ∀ M, holonomicComplexes P M → holonomicComplexes Q ((starPullback f₁).obj M))
      (adjf : holonomicRestrict hs ⊣ holonomicRestrict hf)
      (adjf₁ : holonomicRestrict hs₁ ⊣ holonomicRestrict hf₁)
      (adjγ : holonomicRestrict hc ⊣ holonomicRestrict hr)
      (adjγ' : holonomicRestrict hc' ⊣ holonomicRestrict hr')
      (a : holonomicRestrict hp ⋙ holonomicRestrict hr ≅ holonomicRestrict hg)
      (a' : holonomicRestrict hp₁ ⋙ holonomicRestrict hr' ≅ holonomicRestrict hg')
      (b : holonomicRestrict hp ⋙ holonomicRestrict hs₁ ≅
        holonomicRestrict hs ⋙ holonomicRestrict hp₁)
      (c : holonomicRestrict hf' ⋙ holonomicRestrict hc ≅
        holonomicRestrict hc' ⋙ holonomicRestrict hf₁)
      (_ : IsIso (mateEquiv adjγ' adjγ (TwoSquare.mk _ _ _ _ c.hom)).natTrans),
      e = Functor.whiskerRight
        (Functor.whiskerLeft (holonomicRestrict hf) a.inv ≫ (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (mateEquiv adjf adjf₁ (TwoSquare.mk _ _ _ _ b.hom)).natTrans
            (holonomicRestrict hr) ≫ (Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft (holonomicRestrict hp₁)
            (inv (mateEquiv adjγ' adjγ (TwoSquare.mk _ _ _ _ c.hom)).natTrans) ≫
          (Functor.associator _ _ _).inv ≫ Functor.whiskerRight a'.hom (holonomicRestrict hf'))
        (holonomicComplexes Y'').ι

end ClassicalLanglands
