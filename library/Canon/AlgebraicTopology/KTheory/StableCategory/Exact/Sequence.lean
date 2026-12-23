import Canon.AlgebraicTopology.KTheory.StableCategory.Exact
import Canon.SatakeTheory.CardinalFilteredColimits

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

namespace SSet

/-- `A ⟶ B ⟶ C` is an *exact sequence of presentable stable ∞-categories*: colimit-preserving
functors, `g ∘ f` zero, `f` fully faithful, and `C` with `g` the cofiber `B/A` of `f` in
`Pr^L_St`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 5.8.
Catalogue: ht-def-exact-sequence-of-presentable-stable-categories. -/
structure IsPresentableExactSequence {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) : Prop where
  isPresentable : IsPresentable.{w} A ∧ IsPresentable.{w} B ∧ IsPresentable.{w} C
  isStable : IsStableCategory A ∧ IsStableCategory B ∧ IsStableCategory C
  preserves : PreservesSmallColimits.{w} f ∧ PreservesSmallColimits.{w} g
  fullyFaithful : IsFullyFaithfulMap f
  comp_zero (a : A _⦋0⦌) : IsZeroVertex C (g.app _ (f.app _ a))
  universal : IsCofiberUniversal (fun E => IsPresentable.{w} E ∧ IsStableCategory E)
    (fun _ _ F => PreservesSmallColimits.{w} F) f g

/-- The *Verdier quotient* `B/A` of a fully faithful colimit-preserving `f : A ⟶ B` of presentable
stable ∞-categories: the cofiber of `f` in `Pr^L_St`, with its projection `B ⟶ B/A`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 5.4.
Catalogue: ht-def-verdier-quotient. -/
structure PresentableVerdierQuotient {A B : SSet.{u}} (f : A ⟶ B) where
  quotient : SSet.{u}
  proj : B ⟶ quotient
  isExact : IsPresentableExactSequence.{w} f proj

/-- `F : Ind_κ(A) ⟶ Ind_κ(B)` is the functor `Ind_κ(f)` that `f : A ⟶ B` induces on Ind-categories:
`F` preserves small `κ`-filtered colimits, and it extends `f` along the Yoneda embeddings of `A` and
`B`, up to natural equivalence. For small ∞-categories there is such an `F`, and only one up to
natural equivalence. -/
def IsIndExtension {A B : SSet.{u + 1}} (YA : YonedaEmbedding.{u} A) (YB : YonedaEmbedding.{u} B)
    (κ : Cardinal.{u}) (hκ : κ.IsRegular) (f : A ⟶ B)
    (F : (indCategory A κ hκ : SSet) ⟶ indCategory B κ hκ) : Prop :=
  SatakeTheory.IsCardinalContinuous κ F ∧
    ∃ j : A ⟶ indCategory A κ hκ, j ≫ Subcomplex.ι _ = YA.yo ∧ Nonempty
      (hoObj (diagramVertex (j ≫ F ≫ Subcomplex.ι _)) ≅ hoObj (diagramVertex (f ≫ YB.yo)))

/-- `A ⟶ B ⟶ C` in `Cat∞^ex(κ)` is *exact*: `Ind_κ(A) ⟶ Ind_κ(B) ⟶ Ind_κ(C)` is exact.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 5.12.
Catalogue: ht-def-exact-sequence-of-presentable-stable-categories. -/
def IsExactSequence (κ : Cardinal.{u}) {A B C : SSet.{u + 1}} (f : A ⟶ B) (g : B ⟶ C) : Prop :=
  CatEx.Obj κ A ∧ CatEx.Obj κ B ∧ CatEx.Obj κ C ∧ PreservesCardinalSmallColimits κ f ∧
    PreservesCardinalSmallColimits κ g ∧ ∃ (hκ : κ.IsRegular) (YA : YonedaEmbedding.{u} A)
      (YB : YonedaEmbedding.{u} B) (YC : YonedaEmbedding.{u} C) (F : _ ⟶ _) (G : _ ⟶ _),
      IsIndExtension YA YB κ hκ f F ∧ IsIndExtension YB YC κ hκ g G ∧ IsPresentableExactSequence.{u} F G

/-- An exact sequence `A ⟶ B ⟶ C` is *split-exact*: `f ⊣ i` and `g ⊣ j` with `i`, `j` exact, unit
`Id ⟶ i ∘ f` and counit `g ∘ j ⟶ Id` invertible (adjunctions in the homotopy 2-category `QCat`).
Exactness is stated on Ind-completions: `IsExactSequence` (Definition 5.12) asks that
`Ind_κ(A) ⟶ Ind_κ(B) ⟶ Ind_κ(C)` be exact in `Pr^L_St`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 5.18,
p. 37.
Catalogue: ht-def-split-exact-sequence. -/
def IsSplitExact (κ : Cardinal.{u}) {A B C : SSet.{u + 1}} (f : A ⟶ B) (g : B ⟶ C) : Prop :=
  IsExactSequence κ f g ∧ ∃ (hA : A.Quasicategory) (hB : B.Quasicategory)
    (hC : C.Quasicategory) (i : B ⟶ A) (j : C ⟶ B), IsExactFunctor i ∧ IsExactFunctor j ∧
    (∃ adj : Bicategory.Adjunction (ObjectProperty.homMk f : (⟨A, hA⟩ : QCat) ⟶ ⟨B, hB⟩)
      (ObjectProperty.homMk i), IsIso adj.unit) ∧
    ∃ adj : Bicategory.Adjunction (ObjectProperty.homMk g : (⟨B, hB⟩ : QCat) ⟶ ⟨C, hC⟩)
      (ObjectProperty.homMk j), IsIso adj.counit

/-- The objects of `Split(Catex∞) ⊆ Fun(Δ², Cat∞^ex(ℵ₀))`: the split-exact diagrams.
`Fun(Δ², Catex∞)` is modelled strictly by `ComposableArrows (CatEx ℵ₀) 2`. The exactness
condition of the source is rendered as Ind-exactness (`IsExactSequence`, Definition 5.12,
through `IsSplitExact`), not as the cofiber of `f` in `Catex∞`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §5.4, unnumbered.
Catalogue: ht-def-split-catex-the-category-of-split-exact-sequences. -/
def SplitCatEx.Obj : ObjectProperty (ComposableArrows (CatEx.{u, u + 1} Cardinal.aleph0) 2) :=
  fun X => IsSplitExact Cardinal.aleph0 (X.map' 0 1).hom.hom (X.map' 1 2).hom.hom

/-- The morphisms of `Split(Catex∞)`: `(α, β, γ)` with `α ∘ i ≃ i' ∘ β` and `β ∘ j ≃ j' ∘ γ` for
right adjoints `f ⊣ i`, `g ⊣ j`, `f' ⊣ i'`, `g' ⊣ j'`.
This is the strict 1-categorical shadow: `φ` is a morphism in `ComposableArrows (CatEx ℵ₀) 2`, so
`β ∘ f = f' ∘ α` and `γ ∘ g = g' ∘ β` hold as equalities, not up to a homotopy-coherent
transformation. The adjoint squares are asked up to some isomorphism in `QCat`, as printed;
invertibility of their mates is not asked.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §5.4, unnumbered.
Catalogue: ht-def-split-catex-the-category-of-split-exact-sequences. -/
def SplitCatEx.morphisms : MorphismProperty (SplitCatEx.Obj.{u}).FullSubcategory := fun X Y φ =>
  ∃ (i : (X.obj.obj' 1).toQCat ⟶ (X.obj.obj' 0).toQCat)
    (i' : (Y.obj.obj' 1).toQCat ⟶ (Y.obj.obj' 0).toQCat)
    (j : (X.obj.obj' 2).toQCat ⟶ (X.obj.obj' 1).toQCat)
    (j' : (Y.obj.obj' 2).toQCat ⟶ (Y.obj.obj' 1).toQCat),
    Nonempty (Bicategory.Adjunction (CatEx.qmap (X.obj.map' 0 1)) i) ∧
    Nonempty (Bicategory.Adjunction (CatEx.qmap (Y.obj.map' 0 1)) i') ∧
    Nonempty (Bicategory.Adjunction (CatEx.qmap (X.obj.map' 1 2)) j) ∧
    Nonempty (Bicategory.Adjunction (CatEx.qmap (Y.obj.map' 1 2)) j') ∧
    Nonempty (i ≫ CatEx.qmap (ComposableArrows.app' φ.hom 0) ≅
      CatEx.qmap (ComposableArrows.app' φ.hom 1) ≫ i') ∧
    Nonempty (j ≫ CatEx.qmap (ComposableArrows.app' φ.hom 1) ≅
      CatEx.qmap (ComposableArrows.app' φ.hom 2) ≫ j')

section Plumbing

/-- Identities commute with the adjoints, and composites do because right adjoints are unique up
to isomorphism (`Bicategory.conjugateIsoEquiv`), so `SplitCatEx.morphisms` is multiplicative.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §5.4, unnumbered.
Catalogue: ht-def-split-catex-the-category-of-split-exact-sequences. -/
instance SplitCatEx.instIsMultiplicative : (SplitCatEx.morphisms.{u}).IsMultiplicative where
  id_mem X := by
    obtain ⟨-, _, _, _, i, j, _, _, ⟨adj, _⟩, ⟨adj', _⟩⟩ := X.property
    exact ⟨ObjectProperty.homMk i, ObjectProperty.homMk i, ObjectProperty.homMk j,
      ObjectProperty.homMk j, ⟨adj⟩, ⟨adj⟩, ⟨adj'⟩, ⟨adj'⟩,
      ⟨Bicategory.rightUnitor _ ≪≫ (Bicategory.leftUnitor _).symm⟩,
      ⟨Bicategory.rightUnitor _ ≪≫ (Bicategory.leftUnitor _).symm⟩⟩
  comp_mem φ ψ hφ hψ := by
    obtain ⟨i₁, i₂, j₁, j₂, ⟨a₁⟩, ⟨a₂⟩, ⟨b₁⟩, ⟨b₂⟩, ⟨e₁⟩, ⟨e₂⟩⟩ := hφ
    obtain ⟨i₂', i₃, j₂', j₃, ⟨a₂'⟩, ⟨a₃⟩, ⟨b₂'⟩, ⟨b₃⟩, ⟨e₁'⟩, ⟨e₂'⟩⟩ := hψ
    have u := Bicategory.conjugateIsoEquiv a₂ a₂' (Iso.refl _)
    have v := Bicategory.conjugateIsoEquiv b₂ b₂' (Iso.refl _)
    have h : ∀ k (hk : k ≤ 2), CatEx.qmap (ComposableArrows.app' (φ ≫ ψ).hom k hk) =
        CatEx.qmap (ComposableArrows.app' φ.hom k hk) ≫
          CatEx.qmap (ComposableArrows.app' ψ.hom k hk) := fun _ _ => rfl
    refine ⟨i₁, i₃, j₁, j₃, ⟨a₁⟩, ⟨a₃⟩, ⟨b₁⟩, ⟨b₃⟩, ⟨?_⟩, ⟨?_⟩⟩
    · rw [h, h]
      exact (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso e₁ _ ≪≫
        Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso u _ ≪≫ e₁') ≪≫
        (Bicategory.associator _ _ _).symm
    · rw [h, h]
      exact (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso e₂ _ ≪≫
        Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso v _ ≪≫ e₂') ≪≫
        (Bicategory.associator _ _ _).symm

end Plumbing

/-- `Split(Catex∞)`: split-exact diagrams `A ⟶ B ⟶ C` in `Catex∞` and the morphisms of diagrams
`(α, β, γ)` that commute with the right adjoints.
This is the strict 1-categorical shadow of the printed ∞-category `Split(Catex∞)`: its diagram
squares commute strictly, and no localization at levelwise equivalences is taken. It cannot carry
Propositions 5.26 and 5.27 of the source, which are statements about the ∞-category.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §5.4, unnumbered.
Catalogue: ht-def-split-catex-the-category-of-split-exact-sequences. -/
abbrev SplitCatEx : Type (u + 2) := WideSubcategory SplitCatEx.morphisms.{u}

/-- `A ⟶ B ⟶ C` is *strict-exact*: exact, `A ⟶ B` the inclusion of a full subcategory `S`, every
object of `B` that is a summand (retract) of an object of `S` lies in `S`, and `C` with `g` is the
cofiber `B/A` of the inclusion in `Cat∞^ex(κ)`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 5.28.
Catalogue: ht-def-strict-exact-sequence. -/
def IsStrictExact (κ : Cardinal.{u}) {B C : SSet.{u + 1}} (S : B _⦋0⦌ → Prop) (g : B ⟶ C) :
    Prop :=
  IsExactSequence κ (fullSubcomplex B S).ι g ∧ (∀ a b : B _⦋0⦌, S a →
    (∃ (s : hoObj b ⟶ hoObj a) (r : hoObj a ⟶ hoObj b), s ≫ r = 𝟙 _) → S b) ∧
    IsCofiberUniversal (CatEx.Obj.{u, u + 1} κ) (fun _ _ F => PreservesCardinalSmallColimits κ F)
      (fullSubcomplex B S).ι g

/-- `A ⟶ B ⟶ C` of small stable ∞-categories and exact functors is a *Verdier sequence*: a fiber
sequence in `Cat^st_∞` (`f` fully faithful onto the kernel of `g`) and a cofiber sequence.
See more: Hesselholt–Nikolaus, Topological cyclic homology, p. 9, footnote 6.
Catalogue: ht-def-verdier-sequence. -/
structure IsVerdierSequence {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) : Prop where
  isStable : IsStableCategory A ∧ IsStableCategory B ∧ IsStableCategory C
  small : (∀ n, Small.{w} (A.obj n)) ∧ (∀ n, Small.{w} (B.obj n)) ∧ ∀ n, Small.{w} (C.obj n)
  isExact : IsExactFunctor f ∧ IsExactFunctor g
  fullyFaithful : IsFullyFaithfulMap f
  mem_kernel_iff (b : B _⦋0⦌) :
    IsZeroVertex C (g.app _ b) ↔ ∃ a, Nonempty (hoObj (f.app _ a) ≅ hoObj b)
  universal : IsCofiberUniversal (fun E => IsStableCategory E ∧ ∀ n, Small.{w} (E.obj n))
    (fun _ _ F => IsExactFunctor F) f g

end SSet
