import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Extension
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Core

universe w u u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃

open CategoryTheory Bicategory

namespace SSet

/-- An object of `1-Cat̲^Prs`: a presentable quasi-category.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2, unnumbered, p. 361.
Catalogue: rt-def-category-presentable-categories. -/
structure PrLBicat where
  /-- The underlying simplicial set. -/
  carrier : SSet.{u}
  isPresentable : IsPresentable.{w} carrier

namespace PrLBicat

/-- The underlying object of `1-Cat̲ = QCat`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2, unnumbered, p. 361.
Catalogue: rt-def-category-presentable-categories. -/
def toQCat (C : PrLBicat.{w, u}) : QCat.{u} := ⟨C.carrier, C.isPresentable.1⟩

/-- The 1-morphisms `C → D` of `1-Cat̲^Prs`: the continuous (colimit-preserving) maps.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2, unnumbered, p. 361.
Catalogue: rt-def-category-presentable-categories. -/
def Hom (C D : PrLBicat.{w, u}) : Type u :=
  {f : @Quiver.Hom QCat.{u} (Bicategory.toCategoryStruct (B := QCat.{u})).toQuiver C.toQCat
      D.toQCat // PreservesSmallColimits.{w} (show C.toQCat ⟶ D.toQCat from f).hom}

/-- The mapping category of `1-Cat̲^Prs`: all 2-morphisms of `1-Cat̲` between continuous maps.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2, unnumbered, p. 361.
Catalogue: rt-def-category-presentable-categories. -/
instance homCategory (C D : PrLBicat.{w, u}) : Category (Hom C D) where
  Hom f g := f.1 ⟶ g.1
  id f := 𝟙 f.1
  comp η θ := η ≫ θ

/-- The inclusion `Maps_{1-Cat̲^Prs}(C, D) → Maps_{1-Cat̲}(C, D)` of mapping categories; composition
and coherence of `1-Cat̲^Prs` are those of `QCat` (continuous maps compose: `PrL.morphisms`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2, unnumbered, p. 361.
Catalogue: rt-def-category-presentable-categories. -/
def homIncl (C D : PrLBicat.{w, u}) :
    Hom C D ⥤ @Quiver.Hom QCat.{u} (Bicategory.toCategoryStruct (B := QCat.{u})).toQuiver
      C.toQCat D.toQCat where
  obj f := f.1
  map η := η

/-- The mapping categories of `1-Cat̲^Prs` are full subcategories of those of `1-Cat̲`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2, unnumbered, p. 361.
Catalogue: rt-def-category-presentable-categories. -/
def homInclFullyFaithful (C D : PrLBicat.{w, u}) : (homIncl C D).FullyFaithful where
  preimage η := η

/-- `1-Cat̲^Prs` as a bicategory: identities and composites of continuous maps are continuous
(`SSet.PrL.instIsMultiplicative`), and whiskering, associator and unitors are those of
`QCat.bicategory`, pulled back along the full and faithful `homIncl`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2, unnumbered, p. 361.
Catalogue: rt-def-category-presentable-categories. -/
instance bicategory : Bicategory PrLBicat.{w, u} where
  Hom := Hom
  id C := ⟨𝟙 C.toQCat,
    by (try exact PrL.morphisms.id_mem ⟨C.carrier, C.isPresentable⟩); try trivial⟩
  comp {C D E} f g := ⟨f.1 ≫ g.1, by
    try exact PrL.morphisms.comp_mem
          (ObjectProperty.homMk (X := ⟨C.carrier, C.isPresentable⟩)
            (Y := ⟨D.carrier, D.isPresentable⟩)
            (ObjectProperty.ι _ |>.map (X := C.toQCat) (Y := D.toQCat) f.1))
          (ObjectProperty.homMk (X := ⟨D.carrier, D.isPresentable⟩)
            (Y := ⟨E.carrier, E.isPresentable⟩)
            (ObjectProperty.ι _ |>.map (X := D.toQCat) (Y := E.toQCat) g.1)) f.2 g.2
    try trivial⟩
  homCategory := homCategory
  whiskerLeft {C _ E} f g h η :=
    (homInclFullyFaithful C E).preimage (Bicategory.whiskerLeft f.1 (g := g.1) (h := h.1) η)
  whiskerRight {C _ E} f g η h :=
    (homInclFullyFaithful C E).preimage (Bicategory.whiskerRight (f := f.1) (g := g.1) η h.1)
  associator {C _ _ F} f g h := (homInclFullyFaithful C F).preimageIso (α_ f.1 g.1 h.1)
  leftUnitor {C D} f := (homInclFullyFaithful C D).preimageIso (λ_ f.1)
  rightUnitor {C D} f := (homInclFullyFaithful C D).preimageIso (ρ_ f.1)
  whiskerLeft_id f g := whiskerLeft_id f.1 g.1
  whiskerLeft_comp {_ _ _} f g h i η θ :=
    Bicategory.whiskerLeft_comp f.1 (g := g.1) (h := h.1) (i := i.1) η θ
  id_whiskerLeft {_ _} f g η := Bicategory.id_whiskerLeft (f := f.1) (g := g.1) η
  comp_whiskerLeft {_ _ _ _} f g h h' η :=
    Bicategory.comp_whiskerLeft f.1 g.1 (h := h.1) (h' := h'.1) η
  id_whiskerRight f g := Bicategory.id_whiskerRight f.1 g.1
  comp_whiskerRight {_ _ _} f g h η θ i :=
    Bicategory.comp_whiskerRight (f := f.1) (g := g.1) (h := h.1) η θ i.1
  whiskerRight_id {_ _} f g η := Bicategory.whiskerRight_id (f := f.1) (g := g.1) η
  whiskerRight_comp {_ _ _ _} f f' η g h :=
    Bicategory.whiskerRight_comp (f := f.1) (f' := f'.1) η g.1 h.1
  whisker_assoc {_ _ _ _} f g g' η h :=
    Bicategory.whisker_assoc f.1 (g := g.1) (g' := g'.1) η h.1
  whisker_exchange {_ _ _} f g h i η θ :=
    Bicategory.whisker_exchange (f := f.1) (g := g.1) (h := h.1) (i := i.1) η θ
  pentagon f g h i := pentagon f.1 g.1 h.1 i.1
  triangle f g := triangle f.1 g.1

end PrLBicat

end SSet

namespace CategoryTheory

namespace Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {S : Type u₃} [Bicategory.{w₃, v₃} S]

/-- A pseudofunctor `F : B ⥤ᵖ B'` is 1-fully faithful if it is fully faithful on the categories
of 1-morphisms: every `Maps(a, b) → Maps(F a, F b)` is full and faithful.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.4, footnote 3, p. 250.
Catalogue: rt-def-1-fully-faithful-functor-categories. -/
def IsOneFullyFaithful (F : B ⥤ᵖ B') : Prop :=
  ∀ a b : B, (F.mapFunctor a b).Full ∧ (F.mapFunctor a b).Faithful

open StrongTrans

/-- The restriction `α|_F : Ψ' ∘ F → Ψ ∘ F` of a natural transformation along `F`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.1.2, unnumbered, p. 382.
Catalogue: rt-def-right-kan-extension-2. -/
@[simps]
def StrongTrans.precomp (F : B ⥤ᵖ B') {Ψ' Ψ : B' ⥤ᵖ S} (α : Ψ' ⟶ Ψ) :
    F.comp Ψ' ⟶ F.comp Ψ where
  app a := α.app (F.obj a)
  naturality f := α.naturality (F.map f)
  naturality_naturality η := α.naturality_naturality (F.map₂ η)
  naturality_id a := by
    have e₁ : ((F.comp Ψ).mapId a).hom = Ψ.map₂ (F.mapId a).hom ≫ (Ψ.mapId (F.obj a)).hom := rfl
    have e₂ : ((F.comp Ψ').mapId a).hom = Ψ'.map₂ (F.mapId a).hom ≫ (Ψ'.mapId (F.obj a)).hom :=
      rfl
    erw [e₁, e₂, whiskerLeft_comp, comp_whiskerRight,
      ← α.naturality_naturality_assoc, α.naturality_id]
    exact (Category.assoc _ _ _).symm
  naturality_comp f g := by
    have e₁ : ((F.comp Ψ).mapComp f g).hom =
      Ψ.map₂ (F.mapComp f g).hom ≫ (Ψ.mapComp (F.map f) (F.map g)).hom := rfl
    have e₂ : ((F.comp Ψ').mapComp f g).hom =
      Ψ'.map₂ (F.mapComp f g).hom ≫ (Ψ'.mapComp (F.map f) (F.map g)).hom := rfl
    erw [e₁, e₂, whiskerLeft_comp, comp_whiskerRight,
      ← α.naturality_naturality_assoc, α.naturality_comp]
    exact (Category.assoc _ _ _).symm

/-- The restriction along `F` of a modification.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.1.2, unnumbered, p. 382.
Catalogue: rt-def-right-kan-extension-2. -/
@[simps]
def StrongTrans.Modification.precomp (F : B ⥤ᵖ B') {Ψ' Ψ : B' ⥤ᵖ S} {α β : Ψ' ⟶ Ψ}
    (Γ : Modification α β) : Modification (α.precomp F) (β.precomp F) where
  app a := Γ.app (F.obj a)
  naturality f := Γ.naturality (F.map f)

/-- `α ↦ ε ∘ α|_F : Nat(Ψ', Ψ) → Nat(Ψ' ∘ F, Φ)`, for `ε : Ψ ∘ F → Φ`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.1.2, unnumbered, p. 382.
Catalogue: rt-def-right-kan-extension-2. -/
@[simps]
def precompFunctor {F : B ⥤ᵖ B'} {Φ : B ⥤ᵖ S} {Ψ : B' ⥤ᵖ S} (ε : F.comp Ψ ⟶ Φ)
    (Ψ' : B' ⥤ᵖ S) : (Ψ' ⟶ Ψ) ⥤ (F.comp Ψ' ⟶ Φ) where
  obj α := α.precomp F ≫ ε
  map Γ := StrongTrans.whiskerRight ⟨Γ.as.precomp F⟩ ε
  map_id _ := by ext; exact id_whiskerRight _ _
  map_comp _ _ := by ext; exact comp_whiskerRight _ _ _

/-- `(Ψ, ε : Ψ ∘ F → Φ)` is a *right Kan extension* of `Φ` along `F`: it is universal among
functors with a natural transformation to `Φ` after restriction, i.e. for every `Ψ'` the map of
spaces `Maps(Ψ', Ψ) → Maps(Ψ' ∘ F, Φ)`, `α ↦ ε ∘ α|_F`, is an equivalence (on cores).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.1.2, unnumbered, p. 382.
Catalogue: rt-def-right-kan-extension-2. -/
def IsRightKanExtension {F : B ⥤ᵖ B'} {Φ : B ⥤ᵖ S} {Ψ : B' ⥤ᵖ S} (ε : F.comp Ψ ⟶ Φ) : Prop :=
  ∀ Ψ' : B' ⥤ᵖ S, (precompFunctor ε Ψ').core.IsEquivalence

end Pseudofunctor

namespace Bicategory

variable {S : Type u₃} [Bicategory.{w₃, v₃} S]

/-- `f ↦ (u ▷ f : i₀ ≫ f → i₁ ≫ f)`, the functor `Maps(t, s') → Maps([1], Maps(s, s'))` of a
2-morphism `u : i₀ → i₁` between 1-morphisms `s → t`; it is `Bicategory.precompArrow` of
`Correspondence.Extension`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.1.3, unnumbered, p. 382.
Catalogue: rt-not-tensoring-1-s-object-category-interval. -/
abbrev intervalPrecomp {s t : S} {i₀ i₁ : s ⟶ t} (u : i₀ ⟶ i₁) (s' : S) :
    (t ⟶ s') ⥤ Arrow (s ⟶ s') :=
  precompArrow u s'

/-- The tensoring `[1] ⊗ s` of `s` by the interval: an object `t` with a 2-morphism
`u : i₀ → i₁` of 1-morphisms `s → t` such that, for every `s'`, `f ↦ u ▷ f` identifies
`Maps(t, s')` with `Maps([1], Maps_S(s, s'))` (an equivalence of cores, functorial in `s'`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.1.3, unnumbered, p. 382.
Catalogue: rt-not-tensoring-1-s-object-category-interval. -/
structure IntervalTensor (s : S) where
  /-- The object `[1] ⊗ s`. -/
  obj : S
  /-- The 1-morphism `s → [1] ⊗ s` at the vertex `0`. -/
  ι₀ : s ⟶ obj
  /-- The 1-morphism `s → [1] ⊗ s` at the vertex `1`. -/
  ι₁ : s ⟶ obj
  /-- The universal 2-morphism. -/
  unit : ι₀ ⟶ ι₁
  isEquivalence (s' : S) : (intervalPrecomp unit s').core.IsEquivalence

end Bicategory

end CategoryTheory
