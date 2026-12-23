import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Functor.Currying

universe u u'

open CategoryTheory MonoidalCategory Opposite Simplicial

namespace SSet

/-- The translation functors: `[n] ↦ t[n]`, where `t[n] : SSet ⥤ SSet` is restriction along the
join `[m] ↦ [n] ⋆ [m] = [n + m + 1]` (`[n]` placed first), so `(t[n]Y)_m = Y_{n+m+1}` and
`Hom(X, t[n]Y) ≃ Hom(Δ^n ⋆ X, Y)`. It is contravariant in `[n]`.
See more: Lurie, Higher Algebra, Notation 1.3.4.11.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
def joinTranslation : SimplexCategoryᵒᵖ ⥤ SSet.{u} ⥤ SSet.{u} :=
  (Functor.curry.obj
      { obj := fun p => AugmentedSimplexCategory.tensorObjOf p.1 p.2
        map := fun f => AugmentedSimplexCategory.tensorHomOf f.1 f.2
        map_id := fun p => by exact AugmentedSimplexCategory.tensor_id (.of p.1) (.of p.2)
        map_comp := fun {p q r} f g => by
          exact (AugmentedSimplexCategory.tensorHom_comp_tensorHom (x₁ := .of p.1)
            (x₂ := .of p.2) (y₁ := .of q.1) (y₂ := .of q.2) (z₁ := .of r.1) (z₂ := .of r.2)
            f.1 f.2 g.1 g.2).symm } :
      SimplexCategory ⥤ SimplexCategory ⥤ SimplexCategory).op ⋙
    Functor.opHom _ _ ⋙ Functor.whiskeringLeft _ _ _

/-- The natural map `t[n]Y → Y`, restriction along the inclusion `[m] → [n] ⋆ [m]` of the second
factor; on mapping spaces it is the simplicial functor `T[n]C → C`.
See more: Lurie, Higher Algebra, Notation 1.3.4.11.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
def translationToSelf (n : SimplexCategory) : joinTranslation.{u}.obj (op n) ⟶ 𝟭 SSet.{u} where
  app Y :=
    { app := fun m => Y.map (AugmentedSimplexCategory.inr' n m.unop).op
      naturality := fun m m' f => by
        have h : AugmentedSimplexCategory.inr' n m'.unop ≫
            AugmentedSimplexCategory.tensorHomOf (𝟙 n) f.unop =
              f.unop ≫ AugmentedSimplexCategory.inr' n m.unop :=
          AugmentedSimplexCategory.inr_comp_tensorHom (x₂ := .of m'.unop) (y₂ := .of m.unop)
            (𝟙 (WithInitial.of n)) f.unop
        change Y.map (AugmentedSimplexCategory.tensorHomOf (𝟙 n) f.unop).op ≫
            Y.map (AugmentedSimplexCategory.inr' n m'.unop).op =
          Y.map (AugmentedSimplexCategory.inr' n m.unop).op ≫ Y.map f.unop.op
        rw [← Y.map_comp, ← Y.map_comp, ← op_comp, ← op_comp, h] }
  naturality Y Y' g := NatTrans.ext (funext fun _ => (g.naturality _).symm)

/-- The natural map `t[n]Y → Y_n` into the constant simplicial set on the `n`-simplices,
restriction along the inclusion `[n] → [n] ⋆ [m]` of the first factor; on mapping spaces it is the
simplicial functor `T[n]C → C_n`.
See more: Lurie, Higher Algebra, Notation 1.3.4.11.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
def translationToConst (n : SimplexCategory) :
    joinTranslation.{u}.obj (op n) ⟶ (evaluation _ _).obj (op n) ⋙ Functor.const _ where
  app Y :=
    { app := fun m => Y.map (AugmentedSimplexCategory.inl' n m.unop).op
      naturality := fun m m' f => by
        have h : AugmentedSimplexCategory.inl' n m'.unop ≫
            AugmentedSimplexCategory.tensorHomOf (𝟙 n) f.unop =
              AugmentedSimplexCategory.inl' n m.unop :=
          (AugmentedSimplexCategory.inl_comp_tensorHom (x₂ := .of m'.unop) (y₂ := .of m.unop)
            (𝟙 (WithInitial.of n)) f.unop).trans (Category.id_comp _)
        change Y.map (AugmentedSimplexCategory.tensorHomOf (𝟙 n) f.unop).op ≫
            Y.map (AugmentedSimplexCategory.inl' n m'.unop).op =
          Y.map (AugmentedSimplexCategory.inl' n m.unop).op ≫ 𝟙 _
        rw [Category.comp_id, ← Y.map_comp, ← op_comp, h] }
  naturality Y Y' g := NatTrans.ext (funext fun _ => (g.naturality _).symm)

/-- `t[n]` preserves products on the nose, hence is lax monoidal for the cartesian structure with
identity structure maps; this is what makes `T[n]` act on simplicial categories.
See more: Lurie, Higher Algebra, Notation 1.3.4.11.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
instance translationLaxMonoidal (n : SimplexCategoryᵒᵖ) :
    (joinTranslation.{u}.obj n).LaxMonoidal where
  ε := 𝟙 _
  μ _ _ := 𝟙 _
  μ_natural_left _ _ := by rfl
  μ_natural_right _ _ := by rfl
  associativity _ _ _ := by rfl
  left_unitality _ := by rfl
  right_unitality _ := by rfl

/-- `Y ↦ ([n] ↦ t[n]Y)` preserves products on the nose, hence is lax monoidal into `Δᵒᵖ ⥤ SSet`
with its pointwise cartesian structure; this is what makes `T•C` a category enriched in simplicial
objects of `SSet`.
See more: Lurie, Higher Algebra, Notation 1.3.4.11.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
instance translationFlipLaxMonoidal : (joinTranslation.{u}.flip).LaxMonoidal where
  ε := 𝟙 _
  μ _ _ := 𝟙 _
  μ_natural_left _ _ := by rfl
  μ_natural_right _ _ := by rfl
  associativity _ _ _ := by rfl
  left_unitality _ := by rfl
  right_unitality _ := by rfl

/-- `Y ↦ const Y_n`, the constant simplicial set on the `n`-simplices, preserves products on the
nose, hence is lax monoidal for the cartesian structure with identity structure maps; this is what
makes the discrete simplicial category `C_n` a simplicial category.
See more: Lurie, Higher Algebra, Notation 1.3.4.11.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
instance constLevelLaxMonoidal (n : SimplexCategoryᵒᵖ) :
    ((evaluation SimplexCategoryᵒᵖ (Type u)).obj n ⋙
      Functor.const SimplexCategoryᵒᵖ).LaxMonoidal where
  ε := 𝟙 _
  μ _ _ := 𝟙 _
  μ_natural_left _ _ := by rfl
  μ_natural_right _ _ := by rfl
  associativity _ _ _ := by rfl
  left_unitality _ := by rfl
  right_unitality _ := by rfl

/-- `Y ↦ ([n] ↦ const Y_n)` preserves products on the nose, hence is lax monoidal into
`Δᵒᵖ ⥤ SSet` with its pointwise cartesian structure; this is what makes `C•` a category enriched
in simplicial objects of `SSet`.
See more: Lurie, Higher Algebra, Notation 1.3.4.11.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
instance constSimplicialLaxMonoidal :
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ (Type u) SSet.{u}).obj
      (Functor.const SimplexCategoryᵒᵖ)).LaxMonoidal where
  ε := 𝟙 _
  μ _ _ := 𝟙 _
  μ_natural_left _ _ := by rfl
  μ_natural_right _ _ := by rfl
  associativity _ _ _ := by rfl
  left_unitality _ := by rfl
  right_unitality _ := by rfl

end SSet

namespace CategoryTheory.SimplicialCategory

/-- `T[n]C` for a simplicial category `C`: the same objects, with mapping spaces
`Map_{T[n]C}(x, y) = t[n] Map_C(x, y)` and composition `t[n]` of that of `C`.
See more: Lurie, Higher Algebra, Notation 1.3.4.11.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
abbrev Translation (n : SimplexCategory) (C : Type u') [EnrichedCategory SSet.{u} C] : Type u' :=
  TransportEnrichment (SSet.joinTranslation.{u}.obj (op n)) C

/-- `T•C` for a simplicial category `C`: the simplicial object `[n] ↦ T[n]C` of `Cat_Δ`, all of
whose levels have the objects of `C` and whose structure maps are the identity on objects, as a
category enriched in `Δᵒᵖ ⥤ SSet` with mapping objects `[n] ↦ t[n] Map_C(x, y)`.
See more: Lurie, Higher Algebra, Notation 1.3.4.11.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
abbrev SimplicialTranslation (C : Type u') [EnrichedCategory SSet.{u} C] : Type u' :=
  TransportEnrichment SSet.joinTranslation.{u}.flip C

/-- `C_n` for a simplicial category `C`: the discrete simplicial category with the objects of `C`
and `Map_{C_n}(x, y)` the constant simplicial set on `Map_C(x, y)_n = Hom(Δ^n, Map_C(x, y))`,
composition being that of `C` in degree `n`.
See more: Lurie, Higher Algebra, Notation 1.3.4.11.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
abbrev DiscreteLevel (n : SimplexCategory) (C : Type u') [EnrichedCategory SSet.{u} C] : Type u' :=
  TransportEnrichment ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op n) ⋙
    Functor.const SimplexCategoryᵒᵖ) C

/-- `C•` for a simplicial category `C`: the simplicial object `[n] ↦ C_n` of `Cat_Δ`, all of whose
levels have the objects of `C` and whose structure maps are the identity on objects, as a category
enriched in `Δᵒᵖ ⥤ SSet` with mapping objects `[n] ↦ const Map_C(x, y)_n`.
See more: Lurie, Higher Algebra, Notation 1.3.4.11.
Catalogue: ht-not-translation-functor-t-n-t-n-and-the-simplicial-object-t-c-of. -/
abbrev SimplicialLevel (C : Type u') [EnrichedCategory SSet.{u} C] : Type u' :=
  TransportEnrichment ((Functor.whiskeringRight SimplexCategoryᵒᵖ (Type u) SSet.{u}).obj
    (Functor.const SimplexCategoryᵒᵖ)) C

end CategoryTheory.SimplicialCategory
