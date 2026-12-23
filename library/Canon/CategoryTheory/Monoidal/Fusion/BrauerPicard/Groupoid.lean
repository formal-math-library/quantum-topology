import Canon.CategoryTheory.Monoidal.Fusion.BrauerPicard

universe w v₁ u₁ v₂ u₂ v₃ u v

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction BimoduleAction
  Functor.LaxLeftLinear Functor.LaxRightLinear Limits Filter Topology Pointwise

open scoped InnerProductSpace ComplexOrder

namespace CategoryTheory

variable (k : Type w) [Field k]

variable {k}

set_option linter.checkUnivs false in
/-- An invertible semisimple `(C, D)`-bimodule category: a 1-morphism `C → D` of `BrPic`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.4, unnumbered.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §1, unnumbered (p. 3).
Catalogue: qt-def-brauer-picard-groupoid. -/
structure InvertibleBimoduleCat (C D : FusionCat.{w, v₁, u₁} k) where
  /-- The underlying category. -/
  carrier : Type u₂
  [str : Category.{v₂} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  [left : MonoidalLeftAction C.carrier carrier]
  [right : MonoidalRightAction D.carrier carrier]
  [bimodule : BimoduleAction C.carrier D.carrier carrier]
  [isSemisimple : IsSemisimpleBimoduleCategory k C.carrier D.carrier carrier]
  /-- `M` is invertible: `M ⊠_D N ≃ C` and `N ⊠_C M ≃ D` for some `N`. -/
  isInvertible : IsInvertibleBimodule k C.carrier D.carrier carrier

attribute [instance] InvertibleBimoduleCat.str InvertibleBimoduleCat.preadditive
  InvertibleBimoduleCat.linear InvertibleBimoduleCat.left InvertibleBimoduleCat.right
  InvertibleBimoduleCat.bimodule InvertibleBimoduleCat.isSemisimple

/-- Two invertible bimodule categories are equivalent (a 2-morphism of `BrPic` exists): some
additive `k`-linear bimodule functor between them is an equivalence.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.4, unnumbered.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §1, unnumbered (p. 3).
Catalogue: qt-def-brauer-picard-groupoid. -/
def InvertibleBimoduleCat.Equivalent {C D : FusionCat.{w, v₁, u₁} k}
    (M N : InvertibleBimoduleCat.{w, v₁, u₁, v₂, u₂} C D) : Prop :=
  ∃ (F : M.carrier ⥤ N.carrier) (_ : F.Additive) (_ : F.Linear k) (_ : F.LeftLinear C.carrier)
    (_ : F.RightLinear D.carrier), F.IsEquivalence ∧ ∀ (c : C.carrier) (m : M.carrier)
      (d : D.carrier), μₗ F c m ⊵ᵣ d ≫ μᵣ F (c ⊙ₗ m) d ≫ F.map (middleAssoc c m d).hom =
        (middleAssoc c (F.obj m) d).hom ≫ c ⊴ₗ μᵣ F m d ≫ μₗ F c (m ⊙ᵣ d)

set_option linter.checkUnivs false in
/-- The hom-set `C → D` of the truncated groupoid `BrPic̄̄`: equivalence classes of invertible
`(C, D)`-bimodule categories.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.4, unnumbered.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §1, unnumbered (p. 3).
Catalogue: qt-def-brauer-picard-groupoid. -/
def BrauerPicardHom (C D : FusionCat.{w, v₁, u₁} k) :=
  Quot (@InvertibleBimoduleCat.Equivalent.{w, v₁, u₁, v₂, u₂} k _ C D)

set_option linter.checkUnivs false in
/-- The Brauer–Picard groupoid truncated to an ordinary groupoid `BrPic̄̄`: a groupoid on fusion
categories with `(C ⟶ D)` identified with the classes of invertible `(C, D)`-bimodule categories
so that `[M] ≫ [N] = [P]` whenever a balanced functor exhibits `P` as `M ⊠_D N`; the identities
are then the classes of the regular bimodules.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.4, unnumbered.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §1, unnumbered (p. 3).
Catalogue: qt-def-brauer-picard-groupoid. -/
structure BrauerPicardGroupoid (k : Type w) [Field k] where
  /-- The groupoid structure on fusion categories. -/
  [groupoid : Groupoid.{v₃} (FusionCat.{w, v₁, u₁} k)]
  /-- `(C ⟶ D)` is the set of classes of invertible `(C, D)`-bimodule categories. -/
  homEquiv (C D : FusionCat.{w, v₁, u₁} k) : (C ⟶ D) ≃ BrauerPicardHom.{w, v₁, u₁, v₂, u₂} C D
  homEquiv_comp {C D E : FusionCat.{w, v₁, u₁} k}
    (M : InvertibleBimoduleCat.{w, v₁, u₁, v₂, u₂} C D)
    (N : InvertibleBimoduleCat.{w, v₁, u₁, v₂, u₂} D E)
    (P : InvertibleBimoduleCat.{w, v₁, u₁, v₂, u₂} C E)
    (ι : BalancedFunctor k D.carrier M.carrier N.carrier P.carrier) :
    Nonempty (ι.BimoduleRelativeTensor C.carrier E.carrier P.carrier) →
      homEquiv C E ((homEquiv C D).symm (Quot.mk _ M) ≫ (homEquiv D E).symm (Quot.mk _ N)) =
        Quot.mk _ P

/-- `BrPic(C)`: the automorphism group of `C` in the truncated Brauer–Picard groupoid.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.4, unnumbered.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §1, unnumbered (p. 3).
Catalogue: qt-def-brauer-picard-groupoid. -/
def BrauerPicardGroupoid.BrPic (G : BrauerPicardGroupoid.{w, v₁, u₁, v₂, u₂, v₃} k)
    (C : FusionCat.{w, v₁, u₁} k) : Type v₃ :=
  letI := G.groupoid; C ⟶ C

/-- The group structure of `BrPic(C)`: composition in the groupoid, `[M] * [N] = [M ⊠_C N]`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.4, unnumbered.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §1, unnumbered (p. 3).
Catalogue: qt-def-brauer-picard-groupoid. -/
instance BrauerPicardGroupoid.instGroupBrPic (G : BrauerPicardGroupoid.{w, v₁, u₁, v₂, u₂, v₃} k)
    (C : FusionCat.{w, v₁, u₁} k) : Group (G.BrPic C) :=
  letI := G.groupoid; Groupoid.vertexGroup C

end CategoryTheory
