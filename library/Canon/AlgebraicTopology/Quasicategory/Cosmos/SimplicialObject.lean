import Canon.AlgebraicTopology.Quasicategory.Cosmos.Basic
import Canon.AlgebraicTopology.Quasicategory.Cosmos.KanExtension

universe w v u u₁ u₂ v₁ v₂

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace AugmentedSimplexCategory

/-- Adjoining a new bottom element: `[n] ↦ [0] ⊕ [n]`, pointed by the inclusion of `[0]`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-split-simplex-categories-and. -/
def adjoinBot :
    AugmentedSimplexCategory ⥤ Under (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) where
  obj x := Under.mk (inl (WithInitial.of ⦋0⦌) x)
  map {x y} f := Under.homMk (WithInitial.of ⦋0⦌ ◁ f)
    (by simpa only [Under.mk_right, Under.mk_hom, MonoidalCategory.id_tensorHom,
      Category.id_comp] using inl_comp_tensorHom (𝟙 (WithInitial.of ⦋0⦌)) f)
  map_id _ := by ext; simp only [Under.mk_right, whiskerLeft_id, Under.homMk_right, Under.id_right]
  map_comp _ _ := by
    ext; simp only [Under.mk_right, whiskerLeft_comp, Under.homMk_right, Under.comp_right]

/-- Adjoining a new top element: `[n] ↦ [n] ⊕ [0]`, pointed by the inclusion of `[0]`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-split-simplex-categories-and. -/
def adjoinTop :
    AugmentedSimplexCategory ⥤ Under (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) where
  obj x := Under.mk (inr x (WithInitial.of ⦋0⦌))
  map {x y} f := Under.homMk (f ▷ WithInitial.of ⦋0⦌)
    (by simpa only [Under.mk_right, Under.mk_hom, MonoidalCategory.tensorHom_id,
      Category.id_comp] using inr_comp_tensorHom f (𝟙 (WithInitial.of ⦋0⦌)))
  map_id _ := by ext; simp only [Under.mk_right, id_whiskerRight, Under.homMk_right, Under.id_right]
  map_comp _ _ := by
    ext; simp only [Under.mk_right, comp_whiskerRight, Under.homMk_right, Under.comp_right]

/-- `Δ⊥`: objects of `Δ₊`, maps the bottom-preserving maps after adjoining a bottom.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-split-simplex-categories-and. -/
abbrev SplitBot : Type := InducedCategory (Under (WithInitial.of ⦋0⦌)) adjoinBot.obj

/-- `Δ⊤`: objects of `Δ₊`, maps the top-preserving maps after adjoining a top.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-split-simplex-categories-and. -/
abbrev SplitTop : Type := InducedCategory (Under (WithInitial.of ⦋0⦌)) adjoinTop.obj

/-- The wide inclusion `Δ₊ ↪ Δ⊥`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-split-simplex-categories-and. -/
def toSplitBot : AugmentedSimplexCategory ⥤ SplitBot where
  obj x := x
  map f := InducedCategory.homMk (adjoinBot.map f)
  map_id x := by ext1; exact adjoinBot.map_id x
  map_comp f g := by ext1; exact adjoinBot.map_comp f g

/-- The wide inclusion `Δ₊ ↪ Δ⊤`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-split-simplex-categories-and. -/
def toSplitTop : AugmentedSimplexCategory ⥤ SplitTop where
  obj x := x
  map f := InducedCategory.homMk (adjoinTop.map f)
  map_id x := by ext1; exact adjoinTop.map_id x
  map_comp f g := by ext1; exact adjoinTop.map_comp f g

end AugmentedSimplexCategory

namespace SSet

open AugmentedSimplexCategory

/-- A `J`-shaped diagram in a quasi-category `A`: a map `N J ⟶ A`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-simplicial-object-cosimplicial-object. -/
abbrev Diagram (J : Type) [SmallCategory J] (A : SSet.{u}) : Type u := nerve (AsSmall.{u} J) ⟶ A

/-- Restriction `A^K → A^J` along `F : J ⥤ K`: precomposition with `N F`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-simplicial-object-cosimplicial-object. -/
def Diagram.restrict {J K : Type} [SmallCategory J] [SmallCategory K] (F : J ⥤ K) {A : SSet.{u}}
    (d : Diagram K A) : Diagram J A :=
  nerveMap (AsSmall.down ⋙ F ⋙ AsSmall.up) ≫ d

/-- Cosimplicial objects in `A` (diagrams on `Δ`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-simplicial-object-cosimplicial-object. -/
abbrev CosimplicialDiagram (A : SSet.{u}) := Diagram SimplexCategory A

/-- Coaugmented cosimplicial objects in `A` (diagrams on `Δ₊`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-simplicial-object-cosimplicial-object. -/
abbrev CoaugmentedDiagram (A : SSet.{u}) := Diagram AugmentedSimplexCategory A

/-- Split coaugmented cosimplicial objects in `A` (diagrams on `Δ⊥`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-simplicial-object-cosimplicial-object. -/
abbrev SplitCoaugmentedDiagram (A : SSet.{u}) := Diagram SplitBot A

/-- Top-split coaugmented cosimplicial objects in `A` (diagrams on `Δ⊤`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-simplicial-object-cosimplicial-object. -/
abbrev TopSplitCoaugmentedDiagram (A : SSet.{u}) := Diagram SplitTop A

/-- Simplicial objects in `A` (diagrams on `Δᵒᵖ`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-simplicial-object-cosimplicial-object. -/
abbrev SimplicialObjectDiagram (A : SSet.{u}) := Diagram SimplexCategoryᵒᵖ A

/-- Augmented simplicial objects in `A` (diagrams on `Δ₊ᵒᵖ`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-simplicial-object-cosimplicial-object. -/
abbrev AugmentedDiagram (A : SSet.{u}) := Diagram AugmentedSimplexCategoryᵒᵖ A

/-- Split augmented simplicial objects in `A` (diagrams on `Δ⊥ᵒᵖ`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-simplicial-object-cosimplicial-object. -/
abbrev SplitAugmentedDiagram (A : SSet.{u}) := Diagram SplitBotᵒᵖ A

/-- Top-split augmented simplicial objects in `A` (diagrams on `Δ⊤ᵒᵖ`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-simplicial-object-cosimplicial-object. -/
abbrev TopSplitAugmentedDiagram (A : SSet.{u}) := Diagram SplitTopᵒᵖ A

/-- `d` lifts along the restriction `A^K → A^J` induced by `F : J ⥤ K`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-admitting-a-coaugmentation-and-a-splitting. -/
def Diagram.LiftsAlong {J K : Type} [SmallCategory J] [SmallCategory K] (F : J ⥤ K)
    {A : SSet.{u}} (d : Diagram J A) : Prop :=
  ∃ e : Diagram K A, Diagram.restrict F e = d

variable {A : SSet.{u}}

/-- `X` admits a coaugmentation: it lifts along `A^{Δ₊} → A^Δ`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-admitting-a-coaugmentation-and-a-splitting. -/
def CosimplicialDiagram.AdmitsCoaugmentation (X : CosimplicialDiagram A) : Prop :=
  Diagram.LiftsAlong inclusion X

/-- `X` admits a splitting: it lifts along `A^{Δ⊥} → A^{Δ₊} → A^Δ`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-admitting-a-coaugmentation-and-a-splitting. -/
def CosimplicialDiagram.AdmitsSplitting (X : CosimplicialDiagram A) : Prop :=
  Diagram.LiftsAlong (inclusion ⋙ toSplitBot) X

/-- `X` admits a top splitting: it lifts along `A^{Δ⊤} → A^{Δ₊} → A^Δ`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-admitting-a-coaugmentation-and-a-splitting. -/
def CosimplicialDiagram.AdmitsTopSplitting (X : CosimplicialDiagram A) : Prop :=
  Diagram.LiftsAlong (inclusion ⋙ toSplitTop) X

/-- `X` admits an augmentation: it lifts along `A^{Δ₊ᵒᵖ} → A^{Δᵒᵖ}`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-admitting-a-coaugmentation-and-a-splitting. -/
def SimplicialObjectDiagram.AdmitsAugmentation (X : SimplicialObjectDiagram A) : Prop :=
  Diagram.LiftsAlong inclusion.op X

/-- `X` admits a splitting: it lifts along `A^{Δ⊥ᵒᵖ} → A^{Δ₊ᵒᵖ} → A^{Δᵒᵖ}`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-admitting-a-coaugmentation-and-a-splitting. -/
def SimplicialObjectDiagram.AdmitsSplitting (X : SimplicialObjectDiagram A) : Prop :=
  Diagram.LiftsAlong (inclusion ⋙ toSplitBot).op X

/-- `X` admits a top splitting: it lifts along `A^{Δ⊤ᵒᵖ} → A^{Δ₊ᵒᵖ} → A^{Δᵒᵖ}`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §2.3.13.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3, before
Theorem 5.3.1; Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474.
Catalogue: ht-def-admitting-a-coaugmentation-and-a-splitting. -/
def SimplicialObjectDiagram.AdmitsTopSplitting (X : SimplicialObjectDiagram A) : Prop :=
  Diagram.LiftsAlong (inclusion ⋙ toSplitTop).op X

/-- `c` is a cone over `d`: its restriction along `J ⥤ WithInitial J` is `d`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Notation 1.2.8.4, Remark 1.2.13.5.
Catalogue: ht-con-canonical-cone-over-an-augmented-cosimplicial-object. -/
def Diagram.IsConeOver {J : Type} [SmallCategory J] (c : Diagram (WithInitial J) A)
    (d : Diagram J A) : Prop :=
  Diagram.restrict WithInitial.incl c = d

/-- Cones over `d`: diagrams on `J` with an initial object adjoined that restrict to `d`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Notation 1.2.8.4, Remark 1.2.13.5.
Catalogue: ht-con-canonical-cone-over-an-augmented-cosimplicial-object. -/
abbrev Diagram.Cone {J : Type} [SmallCategory J] (d : Diagram J A) : Type u :=
  { c : Diagram (WithInitial J) A // Diagram.IsConeOver c d }

/-- The summit of a cone: its vertex at the adjoined initial object.
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Notation 1.2.8.4, Remark 1.2.13.5.
Catalogue: ht-con-canonical-cone-over-an-augmented-cosimplicial-object. -/
def Diagram.Cone.summit {J : Type} [SmallCategory J] {d : Diagram J A} (c : Diagram.Cone d) :
    A.obj (op ⦋0⦌) :=
  c.1.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star))

/-- The leg of a cone at `j`: its value on the arrow `star ⟶ j` from the summit.
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Notation 1.2.8.4, Remark 1.2.13.5.
Catalogue: ht-con-canonical-cone-over-an-augmented-cosimplicial-object. -/
def Diagram.Cone.leg {J : Type} [SmallCategory J] {d : Diagram J A} (c : Diagram.Cone d)
    (j : J) : A.obj (op ⦋1⦌) :=
  c.1.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map (WithInitial.homTo j)))

/-- The canonical cone over the underlying cosimplicial object, with summit the value at `[-1]`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Riehl–Verity, Infinity category theory from scratch, arXiv:1608.05314, Theorem 2.2.11;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, §5.3.
Catalogue: ht-con-canonical-cone-over-an-augmented-cosimplicial-object. -/
def CoaugmentedDiagram.canonicalCone (X : CoaugmentedDiagram A) :
    Diagram.Cone (Diagram.restrict inclusion X) :=
  ⟨X, by exact rfl⟩

end SSet

namespace CategoryTheory

/-- `F` is smothering: surjective on objects, full and conservative.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.1.2.
See more: Riehl–Verity, Infinity category theory from scratch, Proposition 2.4.3 (inline definition);
Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, 3.3.1.
Catalogue: ht-def-smothering-functor. -/
structure Functor.IsSmothering {C : Type u₁} {D : Type u₂} [Category.{v₁} C]
    [Category.{v₂} D] (F : C ⥤ D) : Prop where
  /-- `F` is surjective on objects (strictly, not essentially). -/
  surjective_obj : Function.Surjective F.obj
  /-- `F` is full. -/
  full : F.Full
  /-- `F` is conservative: it reflects isomorphisms. -/
  reflectsIsomorphisms : F.ReflectsIsomorphisms

/-- A smothering 2-functor: surjective on objects, surjective on 1-cells (each hom-functor is
surjective on objects), and conservative on 2-cells.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.6.1.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 3.4.6;
Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, 3.6.1.
Catalogue: ht-def-smothering-2-functor. -/
structure TwoFunctor.IsSmothering {C : Type u₁} [EnrichedCategory Cat.{v, w} C] {D : Type u₂}
    [EnrichedCategory Cat.{v, w} D] (F : TwoFunctor C D) : Prop where
  /-- `F` is surjective on objects. -/
  surjective_obj : Function.Surjective F.obj
  /-- Each hom-functor `F_{x,y}` is surjective on objects (full on 1-cells). -/
  surjective_map : ∀ x y, Function.Surjective (F.map x y).toFunctor.obj
  /-- Each hom-functor `F_{x,y}` is full (full on 2-cells). -/
  full_map : ∀ x y, (F.map x y).toFunctor.Full
  /-- Each hom-functor `F_{x,y}` reflects isomorphisms (conservative on 2-cells). -/
  conservative_map : ∀ x y, (F.map x y).toFunctor.ReflectsIsomorphisms

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The image `F ∘ t` of a right extension (a cone when `k = !`) under `F : c ⟶ x`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §2.4.
See more: Riehl–Verity, Infinity category theory from scratch, arXiv:1608.05314, Definition 2.2.9,
Theorem 2.2.12.
Catalogue: ht-def-limit-reflecting-functor. -/
def RightExtension.whisker {a b c : B} {k : a ⟶ b} {f : a ⟶ c} (t : RightExtension k f) {x : B}
    (F : c ⟶ x) : RightExtension k (f ≫ F) :=
  .mk (t.extension ≫ F) ((α_ k t.extension F).inv ≫ t.counit ▷ F)

/-- `F` reflects limits: a cone whose image under `F` is a limit cone is a limit cone.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §2.4.
See more: Riehl–Verity, Infinity category theory from scratch, arXiv:1608.05314, Definition 2.2.9,
Theorem 2.2.12.
Catalogue: ht-def-limit-reflecting-functor. -/
def ReflectsDiagramLimits {c x : B} (F : c ⟶ x) : Prop :=
  ∀ ⦃a one : B⦄ (bang : a ⟶ one) (f : a ⟶ c) (t : RightExtension bang f),
    (t.whisker F).IsDiagramLimit → t.IsDiagramLimit

/-- `F` creates limits: `F` reflects limits and, if `F ∘ d` has a limit cone `s`, then `d` has a
limit cone with image `≅ s`. A weaker definition states only the second condition. The first is
part of the usual notion, and the standard proof of Lemma 6.3.17 relies on it; without it the functor
from the order `{0 < 1}` to the point would create limits.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §2.4.
See more: Riehl–Verity, Infinity category theory from scratch, arXiv:1608.05314, Definition 2.2.9,
Theorem 2.2.12.
Catalogue: ht-def-limit-creating-functor. -/
structure CreatesDiagramLimits {c x : B} (F : c ⟶ x) : Prop where
  /-- `F` reflects limits. -/
  reflects : ReflectsDiagramLimits F
  /-- A limit cone `s` over `F ∘ d` is the image of a limit cone over `d`, up to isomorphism. -/
  lift ⦃a one : B⦄ (bang : a ⟶ one) (d : a ⟶ c) (s : RightExtension bang (d ≫ F)) :
    s.IsDiagramLimit → ∃ t : RightExtension bang d, t.IsDiagramLimit ∧ Nonempty (t.whisker F ≅ s)

end Bicategory

end CategoryTheory
