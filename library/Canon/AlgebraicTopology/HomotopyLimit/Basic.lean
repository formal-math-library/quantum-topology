import Canon.AlgebraicTopology.SimplicialObject.TwoSidedBar
import Canon.Topology.Category.TopCat.DiagramHom
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.Topology.CompactOpen

universe w u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

open CategoryTheory Limits Opposite Simplicial

namespace TopCat

/-- The cotensor `(K, Z) ↦ Top(|K|, Z)` of `Top` over simplicial sets, continuous maps with the
compact-open topology: the mapping-space bifunctor `(TopCat.diagramHom (𝟭 TopCat)).flip`
precomposed with geometric realisation.
See more: Dugger, A primer on homotopy colimits, §5.3, unnumbered.
Catalogue: ht-def-totalization-of-a-cosimplicial-space. -/
noncomputable abbrev sSetCotensor : SSet.{u}ᵒᵖ ⥤ TopCat.{u} ⥤ TopCat.{u} :=
  SSet.toTop.op ⋙ (diagramHom (𝟭 TopCat.{u})).flip

/-- The totalization `Tot X = ∫_{[n]} Top(|Δ[n]|, Xⁿ)` of a cosimplicial space: the totalization of a cosimplicial object for the cotensor `TopCat.sSetCotensor`.
See more: Dugger, A primer on homotopy colimits, §5.3, unnumbered.
Catalogue: ht-def-totalization-of-a-cosimplicial-space. -/
noncomputable def totalization (X : CosimplicialObject TopCat.{u}) : TopCat.{u} :=
  CosimplicialObject.totalization sSetCotensor X

/-- The map `eq(X⁰ ⇒ X¹) → Tot X`: a point `x ∈ X⁰` equalised by the two cofaces goes, in degree
`n`, to the constant `n`-simplex at the image of `x` under any vertex `[0] → [n]` (all vertices
give the same point, since `x` is equalised).
See more: Dugger, A primer on homotopy colimits, §5.3, unnumbered.
Catalogue: ht-con-natural-map-eq-x-0-x-1-tot-x. -/
noncomputable def equalizerToTotalization (X : CosimplicialObject TopCat.{u}) :
    equalizer (X.δ (n := 0) 0) (X.δ (n := 0) 1) ⟶ totalization X :=
  end_.lift (fun n ↦ equalizer.ι (X.δ (n := 0) 0) (X.δ (n := 0) 1) ≫
      X.map (SimplexCategory.const ⦋0⦌ n 0) ≫
      ofHom ⟨ContinuousMap.const (SSet.toTop.obj (SSet.stdSimplex.obj n)),
        ContinuousMap.continuous_const'⟩) (by
    intro i j g
    have key : ∀ k : Fin (j.len + 1), equalizer.ι (X.δ (n := 0) 0) (X.δ (n := 0) 1) ≫
        X.map (SimplexCategory.const ⦋0⦌ j k) =
          equalizer.ι (X.δ (n := 0) 0) (X.δ (n := 0) 1) ≫
            X.map (SimplexCategory.const ⦋0⦌ j 0) := by
      intro k
      have h₀ : SimplexCategory.const ⦋0⦌ j k =
          SimplexCategory.δ 0 ≫ SimplexCategory.mkOfLe 0 k (Fin.zero_le k) :=
        SimplexCategory.Hom.ext_zero_left _ _
      have h₁ : SimplexCategory.const ⦋0⦌ j 0 =
          SimplexCategory.δ 1 ≫ SimplexCategory.mkOfLe 0 k (Fin.zero_le k) :=
        SimplexCategory.Hom.ext_zero_left _ _
      rw [h₀, h₁, X.map_comp, X.map_comp, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ _) (equalizer.condition (X.δ (n := 0) 0) (X.δ (n := 0) 1))
    have e := eq_whisker (key (g.toOrderHom 0))
      (ofHom (Y := C(SSet.toTop.obj (SSet.stdSimplex.obj i), X.obj j))
        ⟨ContinuousMap.const _, ContinuousMap.continuous_const'⟩)
    rw [← SimplexCategory.const_comp, X.map_comp] at e
    exact e)

end TopCat

namespace CategoryTheory.Functor

variable {M : Type u₂} [Category.{v₂} M] [HasProducts.{w} M] {I J : Type w} [SmallCategory I]
  [SmallCategory J]

/-- The cosimplicial replacement `crep(D)` of `D : I ⥤ M`, with
`crep(D)ⁿ = ∏_{i₀ → ⋯ → iₙ} D(iₙ)`: the cobar construction `C^•(∗, I, D)` for the trivial weight
`∗ : I ⥤ Discrete PUnit` and the trivial cotensor `P(∗, Y) = Y`; `θ : [m] → [n]` projects to the
chain `θ ⋙ i⃗` and applies `D(i_{θ m} → iₙ)`.
See more: Dugger, A primer on homotopy colimits, §5.7, unnumbered.
Catalogue: ht-con-cosimplicial-replacement. -/
noncomputable def cosimplicialReplacementCobar (D : I ⥤ M) : CosimplicialObject M :=
  CosimplicialObject.cobar (V := Discrete PUnit.{1}) ((Functor.const _).obj (𝟭 M))
    ((Functor.const I).obj ⟨⟨⟩⟩) D

/-- The map of cosimplicial replacements `crep(X) ⟶ crep(α ⋙ X)` induced by `α : I ⥤ J`: the
factor of a chain `i⃗` in `I` is the projection to the factor of the chain `α(i⃗)` in `J`.
See more: Dugger, A primer on homotopy colimits, §6.10, unnumbered.
Catalogue: ht-con-natural-map-holim-j-x-holim-i-x. -/
noncomputable def cosimplicialReplacementPrecomp (α : I ⥤ J) (X : J ⥤ M) :
    X.cosimplicialReplacementCobar ⟶ (α ⋙ X).cosimplicialReplacementCobar where
  app n := Pi.lift fun d ↦ Pi.π _ (d ⋙ α)
  naturality m n θ := Pi.hom_ext _ _ fun d ↦ by
    simp only [cosimplicialReplacementCobar, CosimplicialObject.cobar, Category.assoc, Pi.lift_π,
      Pi.lift_π_assoc]
    rfl

end CategoryTheory.Functor

namespace TopCat

variable {I J : Type u} [SmallCategory I] [SmallCategory J]

/-- The homotopy limit `holim D = Tot crep(D)` of a diagram of spaces.
See more: Dugger, A primer on homotopy colimits, §5.7, unnumbered.
Catalogue: ht-def-homotopy-limit-2. -/
noncomputable def holim (D : I ⥤ TopCat.{u}) : TopCat.{u} :=
  totalization D.cosimplicialReplacementCobar

/-- The natural map `lim D → holim D`: `lim D → crep(D)⁰ = ∏_i D(i)` equalises the two cofaces,
followed by the inclusion `eq(crep(D)⁰ ⇒ crep(D)¹) → Tot crep(D)`.
See more: Dugger, A primer on homotopy colimits, §5.7, unnumbered.
Catalogue: ht-con-natural-map-lim-d-holim-d. -/
noncomputable def limitToHolim (D : I ⥤ TopCat.{u}) : limit D ⟶ holim D :=
  equalizer.lift (f := D.cosimplicialReplacementCobar.δ (n := 0) 0)
    (g := D.cosimplicialReplacementCobar.δ (n := 0) 1)
    (Pi.lift fun d : ComposableArrows I 0 ↦ limit.π D (d.obj 0)) (by
      refine Pi.hom_ext _ _ fun d ↦ ?_
      simp only [CosimplicialObject.δ, Functor.cosimplicialReplacementCobar,
        CosimplicialObject.cobar, Category.assoc, Pi.lift_π, Pi.lift_π_assoc]
      exact (limit.w D _).trans (limit.w D _).symm) ≫
    equalizerToTotalization _

/-- The natural map `α* : holim_J X → holim_I (α ⋙ X)`, `Tot` applied to
`crep(X) ⟶ crep(α ⋙ X)`.
See more: Dugger, A primer on homotopy colimits, §6.10, unnumbered.
Catalogue: ht-con-natural-map-holim-j-x-holim-i-x. -/
noncomputable def holimMap (α : I ⥤ J) (X : J ⥤ TopCat.{u}) : holim X ⟶ holim (α ⋙ X) :=
  end_.map (Functor.whiskerLeft (SSet.stdSimplex.op ⋙ sSetCotensor)
    ((Functor.whiskeringLeft _ _ _).map (Functor.cosimplicialReplacementPrecomp α X)))

end TopCat

namespace CategoryTheory.Limits.Cone

variable {C : Type u₁} [Category.{v₁} C] {I : Type u₂} [Category.{v₂} I] [HasLimitsOfShape I C]
  {Ho : Type u₃} [Category.{v₃} Ho] {HoI : Type u₄} [Category.{v₄} HoI]

/-- A cone `c : X_I ⟶ F` exhibits `X` as a homotopy limit of `F : I ⥤ C`, for weak equivalences
`W`, a localisation `L : C ⥤ ho(C)`, a localisation `Lᴵ` of `C^I` at the objectwise weak
equivalences and a right derived functor `(R lim, α)` of `lim` (`α : lim ⋙ L ⟶ Lᴵ ⋙ R lim`):
the induced map `L X → L (lim F) → R lim F` is an isomorphism in `ho(C)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.3.20.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
3.5.14(ii); Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
§5; Riehl and Verity, The theory and practice of Reedy categories, arXiv:1304.6871.
Catalogue: ht-def-homotopy-limit. -/
def IsHomotopyLimit (W : MorphismProperty C) (L : C ⥤ Ho) [L.IsLocalization W]
    (LI : (I ⥤ C) ⥤ HoI) [LI.IsLocalization (W.functorCategory I)] (RF : HoI ⥤ Ho)
    (α : lim ⋙ L ⟶ LI ⋙ RF) [RF.IsRightDerivedFunctor α (W.functorCategory I)] {F : I ⥤ C}
    (c : Cone F) : Prop :=
  IsIso (L.map (limit.lift F c) ≫ α.app F)

end CategoryTheory.Limits.Cone
