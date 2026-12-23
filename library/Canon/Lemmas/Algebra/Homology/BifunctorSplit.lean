import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Degreewise split sequences in a variable of a bifunctor of complexes

An additive bifunctor takes a degreewise split sequence of complexes in either variable to a
degreewise split sequence of total complexes.

## Main results

* `HomologicalComplex.mapBifunctorSplitting₁`, `HomologicalComplex.mapBifunctorSplitting₂`.
-/

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] {I₁ I₂ J : Type*} {c₁ : ComplexShape I₁}
  {c₂ : ComplexShape I₂} (c : ComplexShape J) [TotalComplexShape c₁ c₂ c] [DecidableEq J]
  (F : C₁ ⥤ C₂ ⥤ D)

section

variable [F.Additive] [∀ X, (F.obj X).PreservesZeroMorphisms]
  (S : ShortComplex (HomologicalComplex C₁ c₁)) (K : HomologicalComplex C₂ c₂)
  [HasMapBifunctor S.X₁ K F c] [HasMapBifunctor S.X₂ K F c] [HasMapBifunctor S.X₃ K F c]

/-- The sequence of total complexes of a sequence in the first variable. -/
abbrev mapBifunctorShortComplex₁ : ShortComplex (HomologicalComplex D c) :=
  ShortComplex.mk (mapBifunctorMap S.f (𝟙 K) F c) (mapBifunctorMap S.g (𝟙 K) F c)
    (hom_ext _ _ fun j => mapBifunctor.hom_ext fun p q h => by
      rw [comp_f, ι_mapBifunctorMap_assoc, id_f, CategoryTheory.Functor.map_id, Category.id_comp,
        ι_mapBifunctorMap, id_f, CategoryTheory.Functor.map_id, Category.id_comp,
        ← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, ← comp_f, S.zero, zero_f,
        Functor.map_zero, zero_app, zero_comp, zero_f, comp_zero])

/-- A degreewise splitting in the first variable splits the total complexes degreewise. -/
def mapBifunctorSplitting₁ (σ : ∀ p, (ShortComplex.mk (S.f.f p) (S.g.f p)
      (by rw [← comp_f, S.zero, zero_f])).Splitting) (j : J) :
    (ShortComplex.mk ((mapBifunctorShortComplex₁ c F S K).f.f j) ((mapBifunctorShortComplex₁ c F S K).g.f j)
      (by rw [← comp_f, ShortComplex.zero, zero_f])).Splitting where
  r := mapBifunctorDesc fun p q h =>
    (F.map (σ p).r).app (K.X q) ≫ ιMapBifunctor S.X₁ K F c p q j h
  s := mapBifunctorDesc fun p q h =>
    (F.map (σ p).s).app (K.X q) ≫ ιMapBifunctor S.X₂ K F c p q j h
  f_r := mapBifunctor.hom_ext fun p q h => by
    dsimp only
    rw [ι_mapBifunctorMap_assoc, id_f, CategoryTheory.Functor.map_id, Category.id_comp,
      ι_mapBifunctorDesc, ← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp]
    rw [(σ p).f_r]
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id]
  s_g := mapBifunctor.hom_ext fun p q h => by
    dsimp only
    rw [ι_mapBifunctorDesc_assoc, Category.assoc, ι_mapBifunctorMap, id_f,
      CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc, ← NatTrans.comp_app,
      ← Functor.map_comp]
    rw [(σ p).s_g]
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id]
  id := mapBifunctor.hom_ext fun p q h => by
    dsimp only
    rw [Preadditive.comp_add, ι_mapBifunctorDesc_assoc, Category.assoc, ι_mapBifunctorMap,
      ι_mapBifunctorMap_assoc, ι_mapBifunctorDesc, id_f, CategoryTheory.Functor.map_id,
      Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp]
    simp only [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, ← Preadditive.add_comp,
      ← NatTrans.app_add, ← Functor.map_add]
    rw [(σ p).id]
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id]

end

section

variable [F.PreservesZeroMorphisms] [∀ X, (F.obj X).Additive] (K : HomologicalComplex C₁ c₁)
  (S : ShortComplex (HomologicalComplex C₂ c₂))
  [HasMapBifunctor K S.X₁ F c] [HasMapBifunctor K S.X₂ F c] [HasMapBifunctor K S.X₃ F c]

/-- The sequence of total complexes of a sequence in the second variable. -/
abbrev mapBifunctorShortComplex₂ : ShortComplex (HomologicalComplex D c) :=
  ShortComplex.mk (mapBifunctorMap (𝟙 K) S.f F c) (mapBifunctorMap (𝟙 K) S.g F c)
    (hom_ext _ _ fun j => mapBifunctor.hom_ext fun p q h => by
      rw [comp_f, ι_mapBifunctorMap_assoc, id_f, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp, ι_mapBifunctorMap, id_f, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp, ← Category.assoc, ← Functor.map_comp, ← comp_f, S.zero, zero_f,
        Functor.map_zero, zero_comp, zero_f, comp_zero])

/-- A degreewise splitting in the second variable splits the total complexes degreewise. -/
def mapBifunctorSplitting₂ (σ : ∀ q, (ShortComplex.mk (S.f.f q) (S.g.f q)
      (by rw [← comp_f, S.zero, zero_f])).Splitting) (j : J) :
    (ShortComplex.mk ((mapBifunctorShortComplex₂ c F K S).f.f j) ((mapBifunctorShortComplex₂ c F K S).g.f j)
      (by rw [← comp_f, ShortComplex.zero, zero_f])).Splitting where
  r := mapBifunctorDesc fun p q h =>
    (F.obj (K.X p)).map (σ q).r ≫ ιMapBifunctor K S.X₁ F c p q j h
  s := mapBifunctorDesc fun p q h =>
    (F.obj (K.X p)).map (σ q).s ≫ ιMapBifunctor K S.X₂ F c p q j h
  f_r := mapBifunctor.hom_ext fun p q h => by
    dsimp only
    rw [ι_mapBifunctorMap_assoc, id_f, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, ι_mapBifunctorDesc, ← Category.assoc, ← Functor.map_comp]
    rw [(σ q).f_r]
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  s_g := mapBifunctor.hom_ext fun p q h => by
    dsimp only
    rw [ι_mapBifunctorDesc_assoc, Category.assoc, ι_mapBifunctorMap, id_f,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, ← Category.assoc,
      ← Functor.map_comp]
    rw [(σ q).s_g]
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  id := mapBifunctor.hom_ext fun p q h => by
    dsimp only
    rw [Preadditive.comp_add, ι_mapBifunctorDesc_assoc, Category.assoc, ι_mapBifunctorMap,
      ι_mapBifunctorMap_assoc, ι_mapBifunctorDesc, id_f, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp, NatTrans.id_app, Category.id_comp]
    simp only [← Category.assoc, ← Functor.map_comp, ← Preadditive.add_comp, ← Functor.map_add]
    rw [(σ q).id]
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

end

end HomologicalComplex
