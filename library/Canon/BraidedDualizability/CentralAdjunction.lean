/-
Adjunctions between central algebras inside a sub-4-category of the Morita theory of braided
tensor categories.
-/
import Canon.BraidedDualizability.SubEquivalence

/-!
# Adjunctions of central algebras

In the Morita 4-category of braided tensor categories, and in each of its sub-4-categories,
an adjunction between 1-morphisms is one in the homotopy 2-category: its 2-cells are classes
of centered bimodule categories up to equivalence, composed by relative Deligne–Kelly
products, and the two zigzag identities hold for these classes. Since composites are given
by presentations, the associativity and unit constraints of composition of 1-morphisms are
relations between presentations.

* `BraidedDualizability.IsAssociatedComposite c₁₂ cL c₂₃ cR`: `cL` and `cR` present one
  central algebra as `(F ⊠ G) ⊠ H` and as `F ⊠ (G ⊠ H)`, matched by the associativity
  constraint.
* `BraidedDualizability.IsLeftUnitComposite l`, `BraidedDualizability.IsRightUnitComposite r`:
  `l` and `r` present a central algebra as its composite with a regular one through the unit
  constraints.
* `BraidedDualizability.CentralAdjunction S F G`: an adjunction `F ⊣ G` between 1-morphisms
  of the sub-4-category `S`, all cells of which are cells of `S`.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

section Associator

variable {A₁ A₂ A₃ A₄ : BrTensCat k}

/-- In a presentation `c` of `GH` as the composite of `G` and `H`, the comparison of the left
action of `a` on the factor in `G` with its left action on the composite: the morphism
`(a ⊙ g) ⊠ h ⟶ a ⊙ (g ⊠ h)` made of the monoidal structure of `c` and its isomorphism of
central functors at `(a, 𝟙)`. -/
noncomputable def compositeLeftShift {G : CentralAlg A₂ A₃} {H : CentralAlg A₃ A₄}
    {GH : CentralAlg A₂ A₄} (c : CentralAlg.Composite G H GH) (a : A₂.carrier) (g : G.carrier)
    (h : H.carrier) :
    (c.balanced.functor.obj (a ⊙ₗ g)).obj h ⟶ a ⊙ₗ (c.balanced.functor.obj g).obj h :=
  (c.balanced.functor.obj (a ⊙ₗ g)).map
      ((λ_ h).inv ≫ ((ε H.functor).f ▷ h)) ≫
    δ (Functor.uncurry.obj c.balanced.functor) ((G.left.obj a).1, (H.right.obj (𝟙_ A₄.carrier)).1)
        (g, h) ≫
      (c.centralIso.hom.app (a, 𝟙_ A₄.carrier) ▷ (c.balanced.functor.obj g).obj h)

/-- In a presentation `c` of `FG` as the composite of `F` and `G`, the comparison of the
right action of `a` on the factor in `G` with its right action on the composite: the morphism
`f ⊠ (g ⊙ a) ⟶ (f ⊠ g) ⊙ a` made of the monoidal structure of `c` and its isomorphism of
central functors at `(𝟙, a)`. -/
noncomputable def compositeRightShift {F : CentralAlg A₁ A₂} {G : CentralAlg A₂ A₃}
    {FG : CentralAlg A₁ A₃} (c : CentralAlg.Composite F G FG) (f : F.carrier) (g : G.carrier)
    (a : A₃.carrier) :
    (c.balanced.functor.obj f).obj (g ⊙ᵣ a) ⟶ (c.balanced.functor.obj f).obj g ⊙ᵣ a :=
  (c.balanced.functor.map ((ρ_ f).inv ≫ (f ◁ (ε F.functor).f))).app (g ⊙ᵣ a) ≫
    δ (Functor.uncurry.obj c.balanced.functor) (f, g)
        ((F.left.obj (𝟙_ A₁.carrier)).1, (G.right.obj a).1) ≫
      ((c.balanced.functor.obj f).obj g ◁ c.centralIso.hom.app (𝟙_ A₁.carrier, a))

variable {F : CentralAlg A₁ A₂} {G : CentralAlg A₂ A₃} {H : CentralAlg A₃ A₄}
  {FG : CentralAlg A₁ A₃} {GH : CentralAlg A₂ A₄} {T : CentralAlg A₁ A₄}

/-- The presentations `cL` of `T` as the composite of `FG` and `H` and `cR` of `T` as the
composite of `F` and `GH`, where `c₁₂` and `c₂₃` present `FG` and `GH` as composites, bracket
one triple composite in the two ways: there are isomorphisms
`(f ⊠ g) ⊠ h ≅ f ⊠ (g ⊠ h)` in `T` that
* are natural in the three variables and respect tensor products and unit objects;
* carry the balancing over the braided tensor category between `F` and `G`, and that over
  the one between `G` and `H`, to each other, through the comparisons of the outer actions on
  `FG` and `GH` with those on their factors;
* carry one identification of the central functor of `T` with those of `F` and `H` to the
  other.

This is the associativity constraint of the composition of 1-morphisms, as a relation. -/
def IsAssociatedComposite (c₁₂ : CentralAlg.Composite F G FG)
    (cL : CentralAlg.Composite FG H T) (c₂₃ : CentralAlg.Composite G H GH)
    (cR : CentralAlg.Composite F GH T) : Prop :=
  ∃ φ : ∀ (f : F.carrier) (g : G.carrier) (h : H.carrier),
      (cL.balanced.functor.obj ((c₁₂.balanced.functor.obj f).obj g)).obj h ≅
        (cR.balanced.functor.obj f).obj ((c₂₃.balanced.functor.obj g).obj h),
    (∀ {f f' : F.carrier} {g g' : G.carrier} {h h' : H.carrier} (u : f ⟶ f') (v : g ⟶ g')
        (w : h ⟶ h'),
      (cL.balanced.functor.map ((c₁₂.balanced.functor.map u).app g ≫
            (c₁₂.balanced.functor.obj f').map v)).app h ≫
          (cL.balanced.functor.obj ((c₁₂.balanced.functor.obj f').obj g')).map w ≫
            (φ f' g' h').hom =
        (φ f g h).hom ≫
          (cR.balanced.functor.map u).app ((c₂₃.balanced.functor.obj g).obj h) ≫
            (cR.balanced.functor.obj f').map ((c₂₃.balanced.functor.map v).app h ≫
              (c₂₃.balanced.functor.obj g').map w)) ∧
    (∀ (f f' : F.carrier) (g g' : G.carrier) (h h' : H.carrier),
      μ (Functor.uncurry.obj cL.balanced.functor) ((c₁₂.balanced.functor.obj f).obj g, h)
            ((c₁₂.balanced.functor.obj f').obj g', h') ≫
          (Functor.uncurry.obj cL.balanced.functor).map
              (Prod.mkHom (μ (Functor.uncurry.obj c₁₂.balanced.functor) (f, g) (f', g'))
                (𝟙 (h ⊗ h'))) ≫
            (φ (f ⊗ f') (g ⊗ g') (h ⊗ h')).hom =
        ((φ f g h).hom ⊗ₘ (φ f' g' h').hom) ≫
          μ (Functor.uncurry.obj cR.balanced.functor) (f, (c₂₃.balanced.functor.obj g).obj h)
              (f', (c₂₃.balanced.functor.obj g').obj h') ≫
            (Functor.uncurry.obj cR.balanced.functor).map
              (Prod.mkHom (𝟙 (f ⊗ f'))
                (μ (Functor.uncurry.obj c₂₃.balanced.functor) (g, h) (g', h')))) ∧
    (ε (Functor.uncurry.obj cL.balanced.functor) ≫
          (cL.balanced.functor.map (ε (Functor.uncurry.obj c₁₂.balanced.functor))).app
              (𝟙_ H.carrier) ≫
            (φ (𝟙_ F.carrier) (𝟙_ G.carrier) (𝟙_ H.carrier)).hom =
      ε (Functor.uncurry.obj cR.balanced.functor) ≫
        (cR.balanced.functor.obj (𝟙_ F.carrier)).map
          (ε (Functor.uncurry.obj c₂₃.balanced.functor))) ∧
    (∀ (f : F.carrier) (a : A₂.carrier) (g : G.carrier) (h : H.carrier),
      (cL.balanced.functor.map (c₁₂.balanced.balancing f a g).hom).app h ≫
          (φ f (a ⊙ₗ g) h).hom ≫
            (cR.balanced.functor.obj f).map (compositeLeftShift c₂₃ a g h) =
        (φ (f ⊙ᵣ a) g h).hom ≫
          (cR.balanced.balancing f a ((c₂₃.balanced.functor.obj g).obj h)).hom) ∧
    (∀ (f : F.carrier) (g : G.carrier) (a : A₃.carrier) (h : H.carrier),
      (cL.balanced.functor.map (compositeRightShift c₁₂ f g a)).app h ≫
          (cL.balanced.balancing ((c₁₂.balanced.functor.obj f).obj g) a h).hom ≫
            (φ f g (a ⊙ₗ h)).hom =
        (φ f (g ⊙ᵣ a) h).hom ≫
          (cR.balanced.functor.obj f).map (c₂₃.balanced.balancing g a h).hom) ∧
    ∀ p : A₁.carrier × A₄.bop.carrier,
      (cL.balanced.functor.map ((c₁₂.balanced.functor.obj (F.left.obj p.1).1).map
              (ε G.functor).f ≫ c₁₂.centralIso.hom.app (p.1, 𝟙_ A₃.carrier))).app
            (H.right.obj p.2).1 ≫
          cL.centralIso.hom.app p =
        (φ (F.left.obj p.1).1 (𝟙_ G.carrier) (H.right.obj p.2).1).hom ≫
          (cR.balanced.functor.obj (F.left.obj p.1).1).map
              ((c₂₃.balanced.functor.map (ε G.functor).f).app (H.right.obj p.2).1 ≫
                c₂₃.centralIso.hom.app (𝟙_ A₂.carrier, p.2)) ≫
            cR.centralIso.hom.app p

end Associator

section Units

variable {A B : BrTensCat k} {F : CentralAlg A B}

/-- The presentation `l` of `F` as the composite of the regular central algebra of `A` and
`F` is the left unit constraint: there is a monoidal natural isomorphism `𝟙 ⊠ f ≅ f` under
which the identification of central functors of `l` at `(a, b)` is the passage of `a` across
the balancing, `a ⊠ F (𝟙, b) ≅ 𝟙 ⊠ (F (a, 𝟙) ⊗ F (𝟙, b)) ≅ F (a, b)`. By the balancing
the isomorphism determines `(a, f) ↦ a ⊠ f` as the action `(a, f) ↦ F (a, 𝟙) ⊗ f`. -/
def IsLeftUnitComposite (l : CentralAlg.Composite (CentralAlg.regular A) F F) : Prop :=
  ∃ ψ : ∀ f : F.carrier,
      (l.balanced.functor.obj (𝟙_ A.carrier)).obj f ≅ f,
    (∀ {f f' : F.carrier} (u : f ⟶ f'),
      (l.balanced.functor.obj (𝟙_ A.carrier)).map u ≫ (ψ f').hom = (ψ f).hom ≫ u) ∧
    (∀ f f' : F.carrier,
      μ (Functor.uncurry.obj l.balanced.functor) (𝟙_ A.carrier, f) (𝟙_ A.carrier, f') ≫
          (Functor.uncurry.obj l.balanced.functor).map
              (Prod.mkHom (λ_ (𝟙_ A.carrier)).hom (𝟙 (f ⊗ f'))) ≫
            (ψ (f ⊗ f')).hom =
        (ψ f).hom ⊗ₘ (ψ f').hom) ∧
    (ε (Functor.uncurry.obj l.balanced.functor) ≫ (ψ (𝟙_ F.carrier)).hom = 𝟙 (𝟙_ F.carrier)) ∧
    ∀ (a : A.carrier) (b : B.carrier),
      l.centralIso.hom.app (a, b) =
        (l.balanced.functor.map ((ρ_ a).hom ≫ (λ_ a).inv ≫
              (𝟙_ A.carrier ◁ (λ_ a).inv))).app (F.right.obj b).1 ≫
          (l.balanced.balancing (𝟙_ A.carrier) a (F.right.obj b).1).hom ≫
            (ψ (a ⊙ₗ (F.right.obj b).1)).hom ≫
              (μ F.functor (a, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, b)).f ≫
                (F.functor.map (Prod.mkHom (ρ_ a).hom (λ_ (b : B.bop.carrier)).hom)).f

/-- The presentation `r` of `F` as the composite of `F` and the regular central algebra of
`B` is the right unit constraint: there is a monoidal natural isomorphism `f ⊠ 𝟙 ≅ f` under
which the identification of central functors of `r` at `(a, b)` is the passage of `b` across
the balancing, `F (a, 𝟙) ⊠ b ≅ (F (a, 𝟙) ⊗ F (𝟙, b)) ⊠ 𝟙 ≅ F (a, b)`. By the balancing
the isomorphism determines `(f, b) ↦ f ⊠ b` as the action `(f, b) ↦ f ⊗ F (𝟙, b)`. -/
def IsRightUnitComposite (r : CentralAlg.Composite F (CentralAlg.regular B) F) : Prop :=
  ∃ ψ : ∀ f : F.carrier,
      (r.balanced.functor.obj f).obj (𝟙_ B.carrier) ≅ f,
    (∀ {f f' : F.carrier} (u : f ⟶ f'),
      (r.balanced.functor.map u).app (𝟙_ B.carrier) ≫ (ψ f').hom = (ψ f).hom ≫ u) ∧
    (∀ f f' : F.carrier,
      μ (Functor.uncurry.obj r.balanced.functor) (f, 𝟙_ B.carrier) (f', 𝟙_ B.carrier) ≫
          (Functor.uncurry.obj r.balanced.functor).map
              (Prod.mkHom (𝟙 (f ⊗ f')) (λ_ (𝟙_ B.carrier)).hom) ≫
            (ψ (f ⊗ f')).hom =
        (ψ f).hom ⊗ₘ (ψ f').hom) ∧
    (ε (Functor.uncurry.obj r.balanced.functor) ≫ (ψ (𝟙_ F.carrier)).hom = 𝟙 (𝟙_ F.carrier)) ∧
    ∀ (a : A.carrier) (b : B.carrier),
      r.centralIso.hom.app (a, b) =
        (r.balanced.functor.obj (F.left.obj a).1).map
            ((λ_ b).hom ≫ (ρ_ b).inv ≫ ((ρ_ b).inv ▷ 𝟙_ B.carrier)) ≫
          (r.balanced.balancing (F.left.obj a).1 b (𝟙_ B.carrier)).inv ≫
            (ψ ((F.left.obj a).1 ⊙ᵣ b)).hom ≫
              (μ F.functor (a, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, b)).f ≫
                (F.functor.map (Prod.mkHom (ρ_ a).hom (λ_ (b : B.bop.carrier)).hom)).f

end Units

/-- An adjunction `F ⊣ G` between the 1-morphisms `F : X → Y` and `G : Y → X` of the
sub-4-category `S` of the Morita 4-category of braided tensor categories, in its homotopy
2-category: the 2-cells there are centered bimodule categories up to equivalence. It consists
of
* composites `GF : X → X` of `F` followed by `G` and `FG : Y → Y` of `G` followed by `F`;
* a unit, a centered bimodule category from the identity 1-morphism of `X` to `GF`, and a
  counit, one from `FG` to the identity 1-morphism of `Y`;

such that the two zigzag composites are equivalent to identities:
* `F ≃ X ⊠ F → GF ⊠ F ≃ F ⊠ FG → F ⊠ Y ≃ F`, the composite along a 1-morphism of the unit
  whiskered by the regular bimodule of `F` and the counit whiskered by it, is equivalent to
  the regular bimodule of `F`;
* `G ≃ G ⊠ X → G ⊠ GF ≃ FG ⊠ G → Y ⊠ G ≃ G` is equivalent to the regular bimodule of `G`.

All these 1- and 2-morphisms and the 3-morphisms of the equivalences are cells of `S`; the
bracketings and units are identified by `IsAssociatedComposite`, `IsLeftUnitComposite` and
`IsRightUnitComposite`, and whiskering is horizontal composition of centered bimodules. No
coherence is asked of the two equivalences. Then `F` is a left adjoint of `G` and `G` is a
right adjoint of `F`.

Convention: composites are written in the order of the arrows, so `GF` is `F ⊠_Y G`; `F ⊣ G` has its unit from `id_X` to `F ⊠_Y G`, as in Definition 2.12 with `L = F`, `R = G`.

See more: brochier-jordan-snyder-dualizability p.23
See more: brochier-jordan-snyder-dualizability p.24
See more: brochier-jordan-snyder-dualizability p.58 -/
structure CentralAdjunction (S : SubBrTens k) {X Y : S.Obj} (F : S.One X Y) (G : S.One Y X)
    where
  /-- The composite of `F` followed by `G`, from `X` to `X`. -/
  GF : S.One X X
  /-- `GF` is presented as the composite of `F` and `G`. -/
  compGF : CentralAlg.Composite F.1 G.1 GF.1
  /-- The composite of `G` followed by `F`, from `Y` to `Y`. -/
  FG : S.One Y Y
  /-- `FG` is presented as the composite of `G` and `F`. -/
  compFG : CentralAlg.Composite G.1 F.1 FG.1
  /-- The unit, from the identity 1-morphism of `X` to `GF`. -/
  unit : S.Two ⟨CentralAlg.regular X.1, S.one_regular X.2⟩ GF
  /-- The counit, from `FG` to the identity 1-morphism of `Y`. -/
  counit : S.Two FG ⟨CentralAlg.regular Y.1, S.one_regular Y.2⟩
  /-- The zigzag composite on `F` is equivalent to the identity. -/
  left_zigzag : ∃ (T : S.One X Y) (cL : CentralAlg.Composite GF.1 F.1 T.1)
      (cR : CentralAlg.Composite F.1 FG.1 T.1)
      (l : CentralAlg.Composite (CentralAlg.regular X.1) F.1 F.1)
      (r : CentralAlg.Composite F.1 (CentralAlg.regular Y.1) F.1)
      (P : S.Two F T) (Q : S.Two T F) (Z : S.Two F F),
    IsAssociatedComposite compGF cL compFG cR ∧ IsLeftUnitComposite l ∧
      IsRightUnitComposite r ∧
        Nonempty (CenteredBimod.HComposite unit.1 (CenteredBimod.regular F.1) l cL P.1) ∧
          Nonempty (CenteredBimod.HComposite (CenteredBimod.regular F.1) counit.1 cR r Q.1) ∧
            Nonempty (CenteredBimod.Composite P.1 Q.1 Z.1) ∧
              IsEquivalentTwo S Z ⟨CenteredBimod.regular F.1, S.two_regular F.2⟩
  /-- The zigzag composite on `G` is equivalent to the identity. -/
  right_zigzag : ∃ (T : S.One Y X) (cR : CentralAlg.Composite G.1 GF.1 T.1)
      (cL : CentralAlg.Composite FG.1 G.1 T.1)
      (r : CentralAlg.Composite G.1 (CentralAlg.regular X.1) G.1)
      (l : CentralAlg.Composite (CentralAlg.regular Y.1) G.1 G.1)
      (P : S.Two G T) (Q : S.Two T G) (Z : S.Two G G),
    IsAssociatedComposite compFG cL compGF cR ∧ IsRightUnitComposite r ∧
      IsLeftUnitComposite l ∧
        Nonempty (CenteredBimod.HComposite (CenteredBimod.regular G.1) unit.1 r cR P.1) ∧
          Nonempty (CenteredBimod.HComposite counit.1 (CenteredBimod.regular G.1) cL l Q.1) ∧
            Nonempty (CenteredBimod.Composite P.1 Q.1 Z.1) ∧
              IsEquivalentTwo S Z ⟨CenteredBimod.regular G.1, S.two_regular G.2⟩

end BraidedDualizability
