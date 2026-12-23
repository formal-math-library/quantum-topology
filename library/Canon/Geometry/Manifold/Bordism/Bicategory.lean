import Canon.Geometry.Manifold.Bordism.TwoBordism
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.UnitInterval

open Set Topology CategoryTheory Manifold ContDiff

universe u

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m

namespace Bordism

/-- An object of `Bord₂`: a compact (Hausdorff) smooth 0-manifold, possibly empty.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), p. xiv, prose.
Catalogue: qt-def-2-dimensional-bordism-bicategory. -/
structure ZeroManifold where
  /-- The underlying set of points. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier] [t2Space : T2Space carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 0)) carrier]
  [isManifold : IsManifold (𝓡 0) ∞ carrier] [compactSpace : CompactSpace carrier]

attribute [instance] ZeroManifold.topologicalSpace ZeroManifold.chartedSpace
  ZeroManifold.isManifold ZeroManifold.compactSpace ZeroManifold.t2Space

/-- An object is its set of points.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), p. xiv, prose.
Catalogue: qt-def-2-dimensional-bordism-bicategory. -/
instance : CoeSort ZeroManifold.{u} (Type u) := ⟨ZeroManifold.carrier⟩

variable {E H E' H' A B C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [TopologicalSpace A]
  [TopologicalSpace B] [TopologicalSpace C]

/-- `f` is a smooth closed embedding: smooth, a closed embedding, injective derivative everywhere.
It is stated directly, not through Mathlib's `IsSmoothEmbedding`. Here it serves for the maps of
`IsGluingPair`, which may send a corner point of a piece to a non-corner point of the glued space.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), p. xiv, prose.
Catalogue: qt-def-2-dimensional-bordism-bicategory. -/
def IsSmoothClosedEmbedding (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    [ChartedSpace H A] [ChartedSpace H' B] (f : A → B) : Prop :=
  ContMDiff I J ∞ f ∧ IsClosedEmbedding f ∧ ∀ a, Function.Injective (mfderiv I J f a)

/-- `C` is glued from `j`, `j'`: smooth closed embeddings covering `C`, meeting exactly in `seam`.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), p. xiv, prose.
Catalogue: qt-def-2-dimensional-bordism-bicategory. -/
def IsGluingPair (I : ModelWithCorners ℝ E H) [ChartedSpace H A] [ChartedSpace H B]
    [ChartedSpace H C] (j : A → C) (j' : B → C) (seam : Set C) : Prop :=
  IsSmoothClosedEmbedding I I j ∧ IsSmoothClosedEmbedding I I j' ∧ range j ∪ range j' = univ ∧
    range j ∩ range j' = seam

/-- A 1-cell `X₀ → X₁`: a compact 1-manifold `W`, ends injected (`inclIn`, `inclOut`) onto `∂W`.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), p. xiv, prose.
Catalogue: qt-def-2-dimensional-bordism-bicategory. -/
structure OneBordism (X₀ X₁ : ZeroManifold.{u}) where
  /-- The total space, a compact 1-manifold with boundary. -/
  W : Type u
  [topologicalSpace : TopologicalSpace W] [t2Space : T2Space W]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 1) W]
  [isManifold : IsManifold (𝓡∂ 1) ∞ W] [compactSpace : CompactSpace W]
  /-- The incoming end `X₀ → ∂W`. -/
  inclIn : X₀ → W
  /-- The outgoing end `X₁ → ∂W`. -/
  inclOut : X₁ → W
  /-- Both ends are injective. -/
  injective : Function.Injective inclIn ∧ Function.Injective inclOut
  /-- The two ends are disjoint. -/
  disjoint_range : Disjoint (range inclIn) (range inclOut)
  /-- The two ends together are exactly `∂W`. -/
  range_union : range inclIn ∪ range inclOut = (𝓡∂ 1).boundary W

attribute [instance] OneBordism.topologicalSpace OneBordism.chartedSpace OneBordism.isManifold
  OneBordism.compactSpace OneBordism.t2Space

variable {X₀ X₁ X₂ : ZeroManifold.{u}} {W₀ W₁ W₂ : OneBordism X₀ X₁}

/-- `W` is glued from `W₁ : X₀ → X₁` and `W₂ : X₁ → X₂` along `X₁` by `j₁`, `j₂`.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), p. xiv, prose.
Catalogue: qt-def-2-dimensional-bordism-bicategory. -/
def OneBordism.IsGluing (W₁ : OneBordism X₀ X₁) (W₂ : OneBordism X₁ X₂) (W : OneBordism X₀ X₂)
    (j₁ : W₁.W → W.W) (j₂ : W₂.W → W.W) : Prop :=
  IsGluingPair (𝓡∂ 1) j₁ j₂ (range (j₁ ∘ W₁.inclOut)) ∧ j₁ ∘ W₁.inclOut = j₂ ∘ W₂.inclIn ∧
    j₁ ∘ W₁.inclIn = W.inclIn ∧ j₂ ∘ W₂.inclOut = W.inclOut

/-- `W : X → X` is the cylinder `X × [0, 1]`, ends at `t = 0` and `t = 1`.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), p. xiv, prose.
Catalogue: qt-def-2-dimensional-bordism-bicategory. -/
def OneBordism.IsCylinder {X : ZeroManifold.{u}} (W : OneBordism X X) : Prop :=
  ∃ Φ : Diffeomorph ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1) (X × unitInterval) W.W ∞,
    ∀ x, Φ (x, 0) = W.inclIn x ∧ Φ (x, 1) = W.inclOut x

/-- A 2-bordism `S : W₀ ⇒ W₁`: a compact `⟨2⟩`-manifold, `∂₀S = g₀W₀ ⊔ g₁W₁`, `∂₁S = f₀(X₀ × I) ⊔
f₁(X₁ × I)`, the corners (`∂₀S ∩ ∂₁S`) matching end by end: `W₀` at `t = 0`, `W₁` at `t = 1`.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), p. xiv, prose.
Catalogue: qt-def-2-dimensional-bordism-bicategory. -/
structure TwoBordism (W₀ W₁ : OneBordism X₀ X₁) where
  /-- The total space, a compact 2-manifold with corners. -/
  S : Type u
  [topologicalSpace : TopologicalSpace S] [t2Space : T2Space S]
  [chartedSpace : ChartedSpace (EuclideanQuadrant 2) S]
  [isManifold : IsManifold (𝓠 2) ∞ S] [compactSpace : CompactSpace S]
  /-- The `⟨2⟩`-structure `(∂₀S, ∂₁S)`. -/
  faces : ChartedSpace.JanichStructure (m := 2) S 2
  /-- The source 1-bordism `W₀`, the incoming part of `∂₀S`. -/
  g₀ : W₀.W → S
  /-- The target 1-bordism `W₁`, the outgoing part of `∂₀S`. -/
  g₁ : W₁.W → S
  /-- The cylinder `X₀ × I`, the incoming part of `∂₁S`. -/
  f₀ : X₀ × unitInterval → S
  /-- The cylinder `X₁ × I`, the outgoing part of `∂₁S`. -/
  f₁ : X₁ × unitInterval → S
  /-- `g₀`, `g₁` are smooth closed embeddings. -/
  embedding_g : IsSmoothClosedEmbedding (𝓡∂ 1) (𝓠 2) g₀ ∧ IsSmoothClosedEmbedding (𝓡∂ 1) (𝓠 2) g₁
  /-- `f₀`, `f₁` are smooth closed embeddings. -/
  embedding_f : IsSmoothClosedEmbedding ((𝓡 0).prod (𝓡∂ 1)) (𝓠 2) f₀ ∧
    IsSmoothClosedEmbedding ((𝓡 0).prod (𝓡∂ 1)) (𝓠 2) f₁
  /-- `W₀`, `W₁` are disjoint in `S`, and so are `X₀ × I`, `X₁ × I`. -/
  disjoint : Disjoint (range g₀) (range g₁) ∧ Disjoint (range f₀) (range f₁)
  /-- The four pieces cover `∂S`. -/
  boundary_eq : range g₀ ∪ range g₁ ∪ range f₀ ∪ range f₁ = (𝓠 2).boundary S
  /-- `∂₀S = g₀W₀ ∪ g₁W₁` and `∂₁S = f₀(X₀ × I) ∪ f₁(X₁ × I)`. -/
  face_eq : faces.face 0 = range g₀ ∪ range g₁ ∧ faces.face 1 = range f₀ ∪ range f₁
  /-- The ends of `W₀` (`t = 0`) and `W₁` (`t = 1`) are those of the cylinders, each end of
  `X₀` and each end of `X₁` on its own (so neither is vacuous when the other object is empty). -/
  corner : (∀ x, g₀ (W₀.inclIn x) = f₀ (x, 0) ∧ g₁ (W₁.inclIn x) = f₀ (x, 1)) ∧
    ∀ y, g₀ (W₀.inclOut y) = f₁ (y, 0) ∧ g₁ (W₁.inclOut y) = f₁ (y, 1)

attribute [instance] TwoBordism.topologicalSpace TwoBordism.chartedSpace TwoBordism.isManifold
  TwoBordism.compactSpace TwoBordism.t2Space

/-- `S ≅ S'`: a diffeomorphism commuting with the four boundary parametrisations (rel boundary).
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), p. xiv, prose.
Catalogue: qt-def-2-dimensional-bordism-bicategory. -/
def TwoBordism.Isomorphic (S S' : TwoBordism W₀ W₁) : Prop :=
  ∃ h : Diffeomorph (𝓠 2) (𝓠 2) S.S S'.S ∞,
    h ∘ S.g₀ = S'.g₀ ∧ h ∘ S.g₁ = S'.g₁ ∧ h ∘ S.f₀ = S'.f₀ ∧ h ∘ S.f₁ = S'.f₁

/-- A 2-morphism `W₀ ⇒ W₁` of `Bord₂`: a 2-bordism up to diffeomorphism rel boundary.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), p. xiv, prose.
Catalogue: qt-def-2-dimensional-bordism-bicategory. -/
def TwoBordismClass (W₀ W₁ : OneBordism X₀ X₁) : Type (u + 1) :=
  Quot (TwoBordism.Isomorphic (W₀ := W₀) (W₁ := W₁))

/-- The class `[S]` of a 2-bordism.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), p. xiv, prose.
Catalogue: qt-def-2-dimensional-bordism-bicategory. -/
def TwoBordism.toClass (S : TwoBordism W₀ W₁) : TwoBordismClass W₀ W₁ := Quot.mk _ S

/-- `S` is the mapping cylinder of `φ`: `W₀ × I ≅ S`, `g₀` at `0`, `g₁ ∘ φ` at `1`, `fᵢ` on ends
(the `W`-ends, the `X₀`-end and the `X₁`-end each quantified on its own).
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), p. xiv, prose.
Catalogue: qt-def-2-dimensional-bordism-bicategory. -/
def TwoBordism.IsMappingCylinder (S : TwoBordism W₀ W₁) (φ : W₀.W → W₁.W) : Prop :=
  ∃ Φ : W₀.W × unitInterval ≃ₜ S.S, (∀ w, Φ (w, 0) = S.g₀ w ∧ Φ (w, 1) = S.g₁ (φ w)) ∧
    (∀ x t, Φ (W₀.inclIn x, t) = S.f₀ (x, t)) ∧ ∀ y t, Φ (W₀.inclOut y, t) = S.f₁ (y, t)

/-- `T : W₀ ⇒ W₂` is obtained by gluing `S : W₀ ⇒ W₁` and `S' : W₁ ⇒ W₂` along `W₁`.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), p. xiv, prose.
Catalogue: qt-def-2-dimensional-bordism-bicategory. -/
def TwoBordism.IsVerticalGluing (S : TwoBordism W₀ W₁) (S' : TwoBordism W₁ W₂)
    (T : TwoBordism W₀ W₂) : Prop :=
  ∃ (j : S.S → T.S) (j' : S'.S → T.S), IsGluingPair (𝓠 2) j j' (range (j ∘ S.g₁)) ∧
    j ∘ S.g₁ = j' ∘ S'.g₀ ∧ j ∘ S.g₀ = T.g₀ ∧ j' ∘ S'.g₁ = T.g₁ ∧
    range (j ∘ S.f₀) ∪ range (j' ∘ S'.f₀) = range T.f₀ ∧
    range (j ∘ S.f₁) ∪ range (j' ∘ S'.f₁) = range T.f₁

/-- `T` is glued from `S`, `S'` along `X₁ × I`, `U` along `a`, `b` and `U'` along `a'`, `b'`.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), p. xiv, prose.
Catalogue: qt-def-2-dimensional-bordism-bicategory. -/
def TwoBordism.IsHorizontalGluing {W W' : OneBordism X₀ X₁} {V V' : OneBordism X₁ X₂}
    {U U' : OneBordism X₀ X₂} (S : TwoBordism W W') (S' : TwoBordism V V') (T : TwoBordism U U')
    (a : W.W → U.W) (b : V.W → U.W) (a' : W'.W → U'.W) (b' : V'.W → U'.W) : Prop :=
  ∃ (j : S.S → T.S) (j' : S'.S → T.S), IsGluingPair (𝓠 2) j j' (range (j ∘ S.f₁)) ∧
    j ∘ S.f₁ = j' ∘ S'.f₀ ∧ j ∘ S.f₀ = T.f₀ ∧ j' ∘ S'.f₁ = T.f₁ ∧ T.g₀ ∘ a = j ∘ S.g₀ ∧
    T.g₀ ∘ b = j' ∘ S'.g₀ ∧ T.g₁ ∘ a' = j ∘ S.g₁ ∧ T.g₁ ∘ b' = j' ∘ S'.g₁

open Bicategory in
/-- `Bord₂` on a bicategory on compact 0-manifolds: 1-cells are 1-bordisms (`hom`), 2-cells classes
of 2-bordisms (`hom₂`); `f ≫ g` is glued along `inl`, `inr`; `𝟙 X` is `X × I`; `𝟙 f`, whiskerings,
vertical composites are cylinders and gluings; `α` is the mapping cylinder of the homeomorphism
matching the three pieces, `λ`, `ρ` those of homeomorphisms homotopic to `id` on `f`.
p. xiv prints only the cells. The composition, identity, associator and unitor fields follow the
gluing convention of p. xiii (composition of bordisms by gluing), stated there for the bordism
1-category, and the bicategory of Chapter 3
(§3.1.2, Proposition 3.13, printed p. 184: gluing, identities `Y₀ × I`, canonical associators and
unitors); mapping cylinders here are by homeomorphism, not diffeomorphism; no collars are chosen.
Not claimed: that a bicategory carrying this structure exists, nor that two such are biequivalent.
Unoriented; no symmetric monoidal structure (disjoint union) is carried here.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), p. xiv, prose.
Catalogue: qt-def-2-dimensional-bordism-bicategory. -/
structure BordTwoStructure [Bicategory.{u + 1, u + 1} ZeroManifold.{u}] where
  /-- 1-cells `X ⟶ Y` are the 1-bordisms `X → Y`. -/
  hom : ∀ {X Y : ZeroManifold.{u}}, (X ⟶ Y) ≃ OneBordism X Y
  /-- 2-cells `f ⟶ g` are the classes of 2-bordisms `hom f ⇒ hom g`. -/
  hom₂ : ∀ {X Y : ZeroManifold.{u}} {f g : X ⟶ Y}, (f ⟶ g) ≃ TwoBordismClass (hom f) (hom g)
  /-- The gluing map of `f` into `f ≫ g`. -/
  inl : ∀ {X Y Z : ZeroManifold.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), (hom f).W → (hom (f ≫ g)).W
  /-- The gluing map of `g` into `f ≫ g`. -/
  inr : ∀ {X Y Z : ZeroManifold.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), (hom g).W → (hom (f ≫ g)).W
  /-- `f ≫ g` is glued from `f` and `g` along `Y` by `inl`, `inr`. -/
  isGluing_comp : ∀ {X Y Z : ZeroManifold.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
    (hom f).IsGluing (hom g) (hom (f ≫ g)) (inl f g) (inr f g)
  /-- `𝟙 X` is the cylinder `X × I`. -/
  isCylinder_id : ∀ X : ZeroManifold.{u}, (hom (𝟙 X)).IsCylinder
  /-- `𝟙 f` is the class of the mapping cylinder of `id`. -/
  id₂ : ∀ {X Y : ZeroManifold.{u}} (f : X ⟶ Y),
    ∃ S : TwoBordism (hom f) (hom f), S.IsMappingCylinder id ∧ hom₂ (𝟙 f) = S.toClass
  /-- `η ≫ θ` is the class of a vertical gluing of representatives. -/
  comp₂ : ∀ {X Y : ZeroManifold.{u}} {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h),
    ∃ S S' T, hom₂ η = TwoBordism.toClass S ∧ hom₂ θ = TwoBordism.toClass S' ∧
      S.IsVerticalGluing S' T ∧ hom₂ (η ≫ θ) = T.toClass
  /-- `f ◁ η` is the class of a horizontal gluing of `f × I` and `η`. -/
  whiskerLeft : ∀ {X Y Z : ZeroManifold.{u}} (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h),
    ∃ (S : TwoBordism (hom f) (hom f)) (S' : TwoBordism _ _) (T : TwoBordism _ _),
      S.IsMappingCylinder id ∧ hom₂ η = S'.toClass ∧
      S.IsHorizontalGluing S' T (inl f g) (inr f g) (inl f h) (inr f h) ∧ hom₂ (f ◁ η) = T.toClass
  /-- `η ▷ h` is the class of a horizontal gluing of `η` and `h × I`. -/
  whiskerRight : ∀ {X Y Z : ZeroManifold.{u}} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z),
    ∃ (S : TwoBordism _ _) (S' : TwoBordism (hom h) (hom h)) (T : TwoBordism _ _),
      hom₂ η = S.toClass ∧ S'.IsMappingCylinder id ∧
      S.IsHorizontalGluing S' T (inl f h) (inr f h) (inl g h) (inr g h) ∧ hom₂ (η ▷ h) = T.toClass
  /-- `α` is the mapping cylinder of the map matching the three pieces. -/
  associator : ∀ {W X Y Z : ZeroManifold.{u}} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z),
    ∃ (φ : (hom ((f ≫ g) ≫ h)).W → (hom (f ≫ g ≫ h)).W) (S : TwoBordism _ _),
      φ ∘ inl (f ≫ g) h ∘ inl f g = inl f (g ≫ h) ∧ φ ∘ inr (f ≫ g) h = inr f (g ≫ h) ∘ inr g h ∧
      φ ∘ inl (f ≫ g) h ∘ inr f g = inr f (g ≫ h) ∘ inl g h ∧
      S.IsMappingCylinder φ ∧ hom₂ (α_ f g h).hom = S.toClass
  /-- `λ` is the mapping cylinder of a map homotopic to `id` on `f`. -/
  leftUnitor : ∀ {X Y : ZeroManifold.{u}} (f : X ⟶ Y),
    ∃ (φ : (hom (𝟙 X ≫ f)).W → (hom f).W) (S : TwoBordism _ _) (H : C((hom f).W × unitInterval,
      (hom f).W)), (∀ w, H (w, 0) = φ (inr (𝟙 X) f w) ∧ H (w, 1) = w) ∧ S.IsMappingCylinder φ ∧
      hom₂ (λ_ f).hom = S.toClass
  /-- `ρ` is the mapping cylinder of a map homotopic to `id` on `f`. -/
  rightUnitor : ∀ {X Y : ZeroManifold.{u}} (f : X ⟶ Y),
    ∃ (φ : (hom (f ≫ 𝟙 Y)).W → (hom f).W) (S : TwoBordism _ _) (H : C((hom f).W × unitInterval,
      (hom f).W)), (∀ w, H (w, 0) = φ (inl f (𝟙 Y) w) ∧ H (w, 1) = w) ∧ S.IsMappingCylinder φ ∧
      hom₂ (ρ_ f).hom = S.toClass

end Bordism
