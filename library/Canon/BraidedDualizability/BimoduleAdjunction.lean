/-
Adjunctions between centered bimodule categories, along 1-morphisms, inside a sub-4-category
of the Morita theory of braided tensor categories.
-/
import Canon.PrTensor.SubBrTens
import Canon.TensorCat.BimoduleAssociator

/-!
# Adjunctions of centered bimodule categories

For braided tensor categories `X` and `Y`, the central algebras between them, the centered
bimodule categories and the isomorphism classes of centered bimodule functors form a
2-category `h₂ Hom(X, Y)`, in which 1-morphisms are composed by relative Deligne–Kelly
products over the middle central algebra. An adjoint of a 2-morphism of the Morita 4-category
of braided tensor categories is an adjoint in this 2-category.

* `BraidedDualizability.IsLeftUnitBimodComposite l`, `BraidedDualizability.IsRightUnitBimodComposite r`:
  `l` and `r` present a bimodule category as its composite with a regular one through the unit
  constraints, the two actions.
* `BraidedDualizability.BimoduleAdjunction S M N`: an adjunction of 2-morphisms
  of the sub-4-category `S`, all cells of which are cells of `S`.

Composites enter through presentations (`PrTensor.CenteredBimod.Composite`), horizontal
composites of functors through `PrTensor.BimodCatB.IsInducedFunctor`, the associativity
equivalences through `TensorCat.IsAssociator`.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

section Units

variable {A B : TensCat k} {M : BimodCatB A B}

/-- The presentation `l` of the bimodule category `M` as the composite of the regular bimodule
category of `A` and `M` is the left unit constraint: there are isomorphisms `a ⊠ m ≅ a ⊙ₗ m`,
natural in both variables, that take the balancing and the left lineators of `l` to the
associator of the left action and the right lineators of `l` to the middle associator. -/
def IsLeftUnitBimodComposite (l : BimodCatB.Composite (BimodCatB.regular A) M M) : Prop :=
  ∃ e : ∀ (a : A.carrier) (m : M.carrier), (l.functor.functor.obj a).obj m ≅ a ⊙ₗ m,
    (∀ {a a' : A.carrier} {m m' : M.carrier} (f : a ⟶ a') (g : m ⟶ m'),
      (l.functor.functor.map f).app m ≫ (l.functor.functor.obj a').map g ≫ (e a' m').hom =
        (e a m).hom ≫ (f ⊙ₗₘ g)) ∧
    (∀ (a a' : A.carrier) (m : M.carrier),
      (l.functor.balancing a a' m).hom ≫ (e a (a' ⊙ₗ m)).hom =
        (e (a ⊗ a') m).hom ≫ (αₗ a a' m).hom) ∧
    (∀ (a' a : A.carrier) (m : M.carrier),
      (l.leftLinear m).δₗ a' a ≫ (a' ⊴ₗ (e a m).hom) =
        (e (a' ⊗ a) m).hom ≫ (αₗ a' a m).hom) ∧
    ∀ (a : A.carrier) (m : M.carrier) (b : B.carrier),
      δᵣ (l.functor.functor.obj a) m b ≫ ((e a m).hom ⊵ᵣ b) =
        (e a (m ⊙ᵣ b)).hom ≫ (TensorCat.BimoduleCategory.middleAssocIso a m b).inv

/-- The presentation `r` of the bimodule category `M` as the composite of `M` and the regular
bimodule category of `B` is the right unit constraint: there are isomorphisms
`m ⊠ b ≅ m ⊙ᵣ b`, natural in both variables, that take the balancing and the right lineators
of `r` to the associator of the right action and the left lineators of `r` to the middle
associator. -/
def IsRightUnitBimodComposite (r : BimodCatB.Composite M (BimodCatB.regular B) M) : Prop :=
  ∃ e : ∀ (m : M.carrier) (b : B.carrier), (r.functor.functor.obj m).obj b ≅ m ⊙ᵣ b,
    (∀ {m m' : M.carrier} {b b' : B.carrier} (f : m ⟶ m') (g : b ⟶ b'),
      (r.functor.functor.map f).app b ≫ (r.functor.functor.obj m').map g ≫ (e m' b').hom =
        (e m b).hom ≫ (f ⊙ᵣₘ g)) ∧
    (∀ (m : M.carrier) (b b' : B.carrier),
      (r.functor.balancing m b b').hom ≫ (e m (b ⊗ b')).hom =
        (e (m ⊙ᵣ b) b').hom ≫ (αᵣ m b b').inv) ∧
    (∀ (a : A.carrier) (m : M.carrier) (b : B.carrier),
      δₗ (r.functor.functor.flip.obj b) a m ≫ (a ⊴ₗ (e m b).hom) =
        (e (a ⊙ₗ m) b).hom ≫ (TensorCat.BimoduleCategory.middleAssocIso a m b).hom) ∧
    ∀ (m : M.carrier) (b b' : B.carrier),
      (r.rightLinear m).δᵣ b b' ≫ ((e m b).hom ⊵ᵣ b') =
        (e m (b ⊗ b')).hom ≫ (αᵣ m b b').hom

end Units

/-- An adjunction between the 2-morphisms `M : C → D` and `N : D → C` of the
sub-4-category `S`, with respect to composition along 1-morphisms, where `C` and `D` are
1-morphisms of `S` between the same two objects. It consists of
* composites `MN : C → C` of `M` followed by `N` and `NM : D → D` of `N` followed by `M`,
  centered bimodule categories presented as relative Deligne–Kelly products over `D` and
  over `C`;
* a unit, a centered bimodule functor from the regular centered bimodule of `C` to `MN`, and
  a counit, one from `NM` to the regular centered bimodule of `D`;

such that the two zigzags are isomorphic to identity functors:
* `M ≃ C ⊠ M → MN ⊠ M ≃ M ⊠ NM → M ⊠ D ≃ M`, the unit on the first factor, then the
  associativity equivalence, then the counit on the second factor, is isomorphic to `𝟙 M`;
* `N ≃ N ⊠ C → N ⊠ MN ≃ NM ⊠ N → D ⊠ N ≃ N`, the unit on the second factor, then the inverse
  of the associativity equivalence, then the counit on the first factor, is isomorphic to
  `𝟙 N`.

All these 2- and 3-morphisms, with the associativity equivalences and their inverses, are
cells of `S`; the isomorphisms are bimodule transformations, which are 4-morphisms of `S`,
and no coherence is asked of them. Then `M` and `N` are adjoints, `M` in the place of `L` and
`N` in the place of `R` of Definition 2.12.

Convention: composites are written in the order of the arrows; unit and counit are the coevaluation `C → M ⊠_D N` and the evaluation `N ⊠_C M → D` of Remark 2.17, which for bimodules calls `N` a left adjoint of `M`; in Definition 2.12 the same data make `M` the `L` and `N` the `R`, and it is in that sense that `M` is called the left adjoint and `N` the right one here.

See more: brochier-jordan-snyder-dualizability p.24
See more: brochier-jordan-snyder-dualizability p.59
See more: brochier-jordan-snyder-dualizability p.23 -/
structure BimoduleAdjunction (S : SubBrTens k) {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D)
    (N : S.Two D C) where
  /-- The composite of `M` followed by `N`, from `C` to `C`. -/
  MN : S.Two C C
  /-- `MN` is presented as the composite of `M` and `N`. -/
  compMN : CenteredBimod.Composite M.1 N.1 MN.1
  /-- The composite of `N` followed by `M`, from `D` to `D`. -/
  NM : S.Two D D
  /-- `NM` is presented as the composite of `N` and `M`. -/
  compNM : CenteredBimod.Composite N.1 M.1 NM.1
  /-- The unit, from the identity 2-morphism of `C` to `MN`. -/
  unit : S.Three ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩ MN
  /-- The counit, from `NM` to the identity 2-morphism of `D`. -/
  counit : S.Three NM ⟨CenteredBimod.regular D.1, S.two_regular D.2⟩
  /-- The zigzag on `M` is isomorphic to the identity. -/
  left_zigzag : ∃ (l : BimodCatB.Composite (BimodCatB.regular C.1.toTensCat) M.1.toBimodCatB
        M.1.toBimodCatB)
      (r : BimodCatB.Composite M.1.toBimodCatB (BimodCatB.regular D.1.toTensCat) M.1.toBimodCatB)
      (P Q : S.Two C D) (cP : CenteredBimod.Composite MN.1 M.1 P.1)
      (cQ : CenteredBimod.Composite M.1 NM.1 Q.1) (h₁ : S.Three M P)
      (a : Bicategory.Equivalence P.1 Q.1) (h₂ : S.Three Q M),
    IsLeftUnitBimodComposite l ∧ IsRightUnitBimodComposite r ∧
      BimodCatB.IsInducedFunctor l cP.toComposite unit.1.toHom (𝟙 M.1.toBimodCatB) h₁.1.toHom ∧
      TensorCat.IsAssociator compMN.toComposite.functor cP.toComposite.functor
          compNM.toComposite.functor cQ.toComposite.functor a.hom.toHom.toBimoduleFunctor ∧
        S.three a.hom ∧ S.three a.inv ∧
          BimodCatB.IsInducedFunctor cQ.toComposite r (𝟙 M.1.toBimodCatB) counit.1.toHom h₂.1.toHom ∧
            Nonempty (h₁.1 ≫ a.hom ≫ h₂.1 ≅ 𝟙 M.1)
  /-- The zigzag on `N` is isomorphic to the identity. -/
  right_zigzag : ∃ (r : BimodCatB.Composite N.1.toBimodCatB (BimodCatB.regular C.1.toTensCat)
        N.1.toBimodCatB)
      (l : BimodCatB.Composite (BimodCatB.regular D.1.toTensCat) N.1.toBimodCatB N.1.toBimodCatB)
      (P Q : S.Two D C) (cP : CenteredBimod.Composite N.1 MN.1 P.1)
      (cQ : CenteredBimod.Composite NM.1 N.1 Q.1) (h₁ : S.Three N P)
      (a : Bicategory.Equivalence Q.1 P.1) (h₂ : S.Three Q N),
    IsRightUnitBimodComposite r ∧ IsLeftUnitBimodComposite l ∧
      BimodCatB.IsInducedFunctor r cP.toComposite (𝟙 N.1.toBimodCatB) unit.1.toHom h₁.1.toHom ∧
      TensorCat.IsAssociator compNM.toComposite.functor cQ.toComposite.functor
          compMN.toComposite.functor cP.toComposite.functor a.hom.toHom.toBimoduleFunctor ∧
        S.three a.hom ∧ S.three a.inv ∧
          BimodCatB.IsInducedFunctor cQ.toComposite l counit.1.toHom (𝟙 N.1.toBimodCatB)
              h₂.1.toHom ∧
            Nonempty (h₁.1 ≫ a.inv ≫ h₂.1 ≅ 𝟙 N.1)

end BraidedDualizability
