import Canon.CategoryTheory.Enriched.Limits.Weighted
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Retract

universe w v u

namespace CategoryTheory

open Limits MonoidalCategory

namespace Limits

/-- A weight `W : Jᵒᵖ ⥤ Type w` is *absolute* when every `W`-weighted colimit, i.e. every
colimit of `(CategoryOfElements.π W).leftOp ⋙ F` for `F : J ⥤ C`, is preserved by every functor
`G : C ⥤ D`. The test categories `C` and `D` have objects in `Type u₁` and morphisms in `Type v₁`.
It is expected, but not proved, to agree with `Enriched.IsAbsoluteWeight` at `V = Type w₁`.

See more: Cooke, Excision of skein categories and factorisation homology, Definition 3.20.
Catalogue: qt-def-cauchy-complete-category. -/
def IsAbsoluteWeight.{v₁, u₁, w₁} {J : Type w₁} [SmallCategory J] (W : Jᵒᵖ ⥤ Type w₁) :
    Prop :=
  ∀ (C : Type u₁) [Category.{v₁} C] (D : Type u₁) [Category.{v₁} D] (F : J ⥤ C)
    (G : C ⥤ D), PreservesColimit ((CategoryOfElements.π W).leftOp ⋙ F) G

/-- A category is *Cauchy complete* when it has all absolute colimits: for every small `J`, every
absolute weight `W : Jᵒᵖ ⥤ Type w` (absolute against all categories with objects in
`Type (w+1)` and morphisms in `Type w`) and every `F : J ⥤ C`, the `W`-weighted colimit of `F`
exists. For `C` with morphisms in `Type w` it is expected, but not proved, to agree with
`Enriched.HasAbsoluteColimits (Type w) C` under `enrichedCategoryTypeOfCategory`.

See more: Cooke, Excision of skein categories and factorisation homology, Definition 3.20.
Catalogue: qt-def-cauchy-complete-category. -/
class HasAbsoluteColimits (C : Type u) [Category.{v} C] : Prop where
  /-- Every colimit weighted by an absolute weight exists. -/
  hasColimit : ∀ {J : Type w} [SmallCategory J] (W : Jᵒᵖ ⥤ Type w),
    IsAbsoluteWeight.{w, w + 1, w} W → ∀ F : J ⥤ C,
      HasColimit ((CategoryOfElements.π W).leftOp ⋙ F)

end Limits

namespace Enriched

open Opposite

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- The image `G c` of a `W`-weighted cocone `c` under `F` by a `V`-functor `G : M ⇒ N`: a
`W`-weighted cocone under `F ⋙ G` with vertex `G c.pt` and legs
`W(op d) → M(Fd, c.pt) → N(GFd, G c.pt)`.

See more: Cooke, Excision of skein categories and factorisation homology, Definition 3.20.
Catalogue: qt-def-cauchy-complete-category. -/
def WeightedCocone.map.{v₁, u₁, u₂, u₃, u₄} {V : Type u₁} [Category.{v₁} V]
    [MonoidalCategory V] [MonoidalClosed V] [BraidedCategory V] {D : Type u₂}
    [EnrichedCategory V D] {M : Type u₃} [EnrichedCategory V M] {N : Type u₄}
    [EnrichedCategory V N] {W : EnrichedFunctor V Dᵒᵖ V} {F : EnrichedFunctor V D M}
    (c : WeightedCocone W F) (G : EnrichedFunctor V M N) : WeightedCocone W (F.comp V G) where
  pt := G.obj c.pt
  ι d := c.ι d ≫ G.map (F.obj d) c.pt
  naturality d d' := by
    have h := c.naturality d d' =≫ G.map (F.obj d) c.pt
    simp only [Category.assoc, EnrichedFunctor.map_comp, tensorHom_comp_tensorHom_assoc] at h
    exact h

/-- A `V`-weight `W : Dᵒᵖ ⇒ V` is *absolute* when every `V`-functor `G : M ⇒ N` sends every
`W`-weighted colimit cocone (under any `F : D ⇒ M`) to a `W`-weighted colimit cocone. The test
`V`-categories `M` and `N` have objects in `Type t`.

See more: Cooke, Excision of skein categories and factorisation homology, Definition 3.20.
Catalogue: qt-def-cauchy-complete-category. -/
def IsAbsoluteWeight.{t, v₁, u₁, u₂} {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V]
    [MonoidalClosed V] [BraidedCategory V] {D : Type u₂} [EnrichedCategory V D]
    (W : EnrichedFunctor V Dᵒᵖ V) : Prop :=
  ∀ (M : Type t) [EnrichedCategory V M] (N : Type t) [EnrichedCategory V N]
    (F : EnrichedFunctor V D M) (G : EnrichedFunctor V M N) (c : WeightedCocone W F),
    c.IsColimit → (c.map G).IsColimit

/-- A `V`-category `M` is *Cauchy complete* when it has all absolute colimits: for every small
`V`-category `D` (`D : Type w`), every absolute `V`-weight `W : Dᵒᵖ ⇒ V` (absolute against all
`V`-categories with objects in `Type (max u w)`) and every `F : D ⇒ M`, the `W`-weighted colimit
of `F` exists. `V` is monoidal closed and braided.

See more: Cooke, Excision of skein categories and factorisation homology, Definition 3.20.
Catalogue: qt-def-cauchy-complete-category. -/
class HasAbsoluteColimits (V : Type u) [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
    [BraidedCategory V] (M : Type v) [EnrichedCategory V M] : Prop where
  /-- Every colimit weighted by an absolute weight exists. -/
  hasWeightedColimit (D : Type w) [EnrichedCategory V D] (W : EnrichedFunctor V Dᵒᵖ V) :
    IsAbsoluteWeight.{max u w} W → ∀ F : EnrichedFunctor V D M, HasWeightedColimit W F

end Enriched

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A A' : C}

/-- The endomorphism of the auxiliary object `A'` built from `f : 𝟙 ⟶ A' ⊗ A` and
`g : A ⊗ A' ⟶ 𝟙` by the zigzag `A' ≅ 𝟙 ⊗ A' → (A' ⊗ A) ⊗ A' ≅ A' ⊗ (A ⊗ A') → A' ⊗ 𝟙 ≅ A'`.
BDSV split it, when it is idempotent, to produce the dual `A*`.

See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §4.5, unnumbered (77)–(78), within the proof of Proposition 4.8.
Catalogue: qt-con-dual-object-via-idempotent-splitting. -/
def dualIdempotent (f : 𝟙_ C ⟶ A' ⊗ A) (g : A ⊗ A' ⟶ 𝟙_ C) : A' ⟶ A' :=
  (λ_ A').inv ≫ f ▷ A' ≫ (α_ A' A A').hom ≫ A' ◁ g ≫ (ρ_ A').hom

/-- A splitting of `dualIdempotent f g`: an object `A*` (`obj`), a retraction `v : A* ⟶ A'`,
`u : A' ⟶ A*` with `v ≫ u = 𝟙 A*` (`retract`), and `u ≫ v = dualIdempotent f g`. This is BDSV's
dual object `A*`.

See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §4.5, unnumbered (77)–(78), within the proof of Proposition 4.8.
Catalogue: qt-con-dual-object-via-idempotent-splitting. -/
structure DualSplitting (f : 𝟙_ C ⟶ A' ⊗ A) (g : A ⊗ A' ⟶ 𝟙_ C) where
  /-- The split object `A*`. -/
  obj : C
  /-- `retract.i = v : A* ⟶ A'` and `retract.r = u : A' ⟶ A*`, with `v ≫ u = 𝟙 A*`. -/
  retract : Retract obj A'
  /-- `u ≫ v` is the idempotent. -/
  r_i : retract.r ≫ retract.i = dualIdempotent f g

namespace DualSplitting

variable {f : 𝟙_ C ⟶ A' ⊗ A} {g : A ⊗ A' ⟶ 𝟙_ C} (S : DualSplitting f g)

/-- The candidate unit `η : 𝟙 ⟶ A* ⊗ A` of the duality, `η = (u ⊗ id_A) ∘ f`.

See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §4.5, unnumbered (77)–(78), within the proof of Proposition 4.8.
Catalogue: qt-con-dual-object-via-idempotent-splitting. -/
def coevaluation : 𝟙_ C ⟶ S.obj ⊗ A :=
  f ≫ S.retract.r ▷ A

/-- The candidate counit `ε : A ⊗ A* ⟶ 𝟙` of the duality, `ε = g ∘ (id_A ⊗ v)`.

See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §4.5, unnumbered (77)–(78), within the proof of Proposition 4.8.
Catalogue: qt-con-dual-object-via-idempotent-splitting. -/
def evaluation : A ⊗ S.obj ⟶ 𝟙_ C :=
  A ◁ S.retract.i ≫ g

end DualSplitting

end MonoidalCategory

end CategoryTheory
