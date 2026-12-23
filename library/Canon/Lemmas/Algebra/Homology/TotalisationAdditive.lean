import Canon.Lemmas.Algebra.Homology.Totalisation

/-!
# Totalisations are additive

The total complex functor and totalisations of additive complex-valued functors are additive.  The
instances are stated for arbitrary categories, for the zero morphisms of complexes, so that in a
concrete category nothing has to unfold the two structures of zero morphisms on complexes.

## Main results

* the instances `(totalFunctor B _ _ _).Additive` and `(totalisation Φ).Additive`.
-/

noncomputable section

open CategoryTheory Limits ComplexShape

universe v u

namespace HomologicalComplex₂

variable {B : Type u} [Category.{v} B] [Preadditive B]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

instance : (totalFunctor B (up ℤ) (up ℤ) (up ℤ)).Additive where
  map_add {K L f g} := HomologicalComplex.hom_ext _ _ fun n ↦ total.hom_ext _ fun a b h ↦ by
    change K.ιTotal (up ℤ) a b n h ≫ (total.map (f + g) (up ℤ)).f n =
      K.ιTotal (up ℤ) a b n h ≫ ((total.map f (up ℤ)).f n + (total.map g (up ℤ)).f n)
    rw [Preadditive.comp_add, ιTotal_map, ιTotal_map, ιTotal_map, ← Preadditive.add_comp]
    rfl

/-- Stated for the zero morphisms of complexes, so that no category has to compare the two
structures of zero morphisms. -/
instance {A : Type*} [Category A] [Preadditive A] {ι : Type*} {c : ComplexShape ι}
    (Φ : A ⥤ HomologicalComplex B c) [Φ.Additive] : Φ.PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive _

/-- The same for the total complex functor. -/
instance : (totalFunctor B (up ℤ) (up ℤ) (up ℤ)).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive _

/-- Totalisations are additive. -/
instance {A : Type*} [Category A] [Preadditive A] (Φ : A ⥤ CochainComplex B ℤ) [Φ.Additive] :
    (totalisation Φ).Additive :=
  inferInstanceAs (Φ.mapHomologicalComplex (up ℤ) ⋙
    totalFunctor B (up ℤ) (up ℤ) (up ℤ)).Additive

/-- The same for totalisations. -/
instance {A : Type*} [Category A] [Preadditive A] (Φ : A ⥤ CochainComplex B ℤ) [Φ.Additive] :
    (totalisation Φ).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive _

end HomologicalComplex₂
