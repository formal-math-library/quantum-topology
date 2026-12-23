/-
Linear braided categories over a commutative ring, modulo generators.
-/
import Canon.CategoryTheory.Monoidal.Quotient
import Canon.Lemmas.FurtherTheory.HomflySkein.PlacedRelations
import Mathlib.CategoryTheory.Quotient.Linear

/-!
# Linear braided categories modulo generators

Let `S` be a family of morphisms of a linear braided category over a commutative ring.  Two parallel
morphisms are identified when their difference is a combination of members of `S`, each placed
beside an object and composed with morphisms below and above.  The quotient is a linear braided
category again.

## Main definitions

* `ComparisonTheorems.TangleSkein.placedRel`: the relation.
* `ComparisonTheorems.TangleSkein.PlacedQuotient`: the quotient, with its structures.
* `ComparisonTheorems.TangleSkein.singleFunctor`: a category in its free linear category.

## Main results

* `ComparisonTheorems.TangleSkein.functor_map_eq_zero_iff`: the morphisms that vanish in the quotient.
-/

open CategoryTheory MonoidalCategory FurtherTheory.HomflySkein

universe w v u

noncomputable section

namespace ComparisonTheorems.TangleSkein

section Quotient

variable (R : Type w) [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] (S : ∀ X Y : C, Set (X ⟶ Y))

/-- Parallel morphisms are related when their difference is a combination of placed generators. -/
def placedRel : HomRel C := fun X Y f g => f - g ∈ Submodule.span R {h : X ⟶ Y | Placed S h}

variable {R S}

/-- A linear map of morphisms that keeps placed generators keeps their combinations. -/
theorem map_mem_span_placed {X Y X' Y' : C} (L : (X ⟶ Y) →ₗ[R] (X' ⟶ Y'))
    (hL : ∀ h, Placed S h → Placed S (L h)) {f : X ⟶ Y}
    (hf : f ∈ Submodule.span R {h : X ⟶ Y | Placed S h}) :
    L f ∈ Submodule.span R {h : X' ⟶ Y' | Placed S h} := by
  refine (Submodule.span_le (p := (Submodule.span R _).comap L)).2 (fun h H => ?_) hf
  exact Submodule.subset_span (hL h H)

/-- Sums of related morphisms are related. -/
theorem placedRel_add ⦃X Y : C⦄ (f f' g g' : X ⟶ Y) (h : placedRel R S f f')
    (h' : placedRel R S g g') : placedRel R S (f + g) (f' + g') := by
  rw [placedRel, add_sub_add_comm]
  exact add_mem h h'

/-- Equal multiples of related morphisms are related. -/
theorem placedRel_smul (r : R) ⦃X Y : C⦄ (f f' : X ⟶ Y) (h : placedRel R S f f') :
    placedRel R S (r • f) (r • f') := by
  rw [placedRel, ← smul_sub]
  exact Submodule.smul_mem _ r h

instance : Congruence (placedRel R S) where
  equivalence :=
    { refl f := by
        rw [placedRel, sub_self]
        exact zero_mem _
      symm h := by
        rw [placedRel, ← neg_sub]
        exact neg_mem h
      trans h h' := by
        rw [placedRel, ← sub_add_sub_cancel]
        exact add_mem h h' }
  comp_left f _ _ h := by
    rw [placedRel, ← Preadditive.comp_sub]
    exact map_mem_span_placed (Linear.leftComp R _ f)
      (fun h H => by simpa using H.comp f (𝟙 _)) h
  comp_right g h := by
    rw [placedRel, ← Preadditive.sub_comp]
    exact map_mem_span_placed (Linear.rightComp R _ g)
      (fun h H => by simpa using H.comp (𝟙 _) g) h

variable (R S) in
/-- A linear braided category modulo placed generators. -/
abbrev PlacedQuotient : Type u := CategoryTheory.Quotient (placedRel R S)

instance : Preadditive (PlacedQuotient R S) := Quotient.preadditive _ placedRel_add

instance : (Quotient.functor (placedRel R S)).Additive := Quotient.functor_additive _ placedRel_add

instance : Linear R (PlacedQuotient R S) := Quotient.linear R _ placedRel_smul

instance : (Quotient.functor (placedRel R S)).Linear R :=
  Quotient.linear_functor R _ placedRel_smul

/-- The morphisms that vanish in the quotient are the combinations of placed generators. -/
theorem functor_map_eq_zero_iff {X Y : C} (f : X ⟶ Y) :
    (Quotient.functor (placedRel R S)).map f = 0 ↔
      f ∈ Submodule.span R {h : X ⟶ Y | Placed S h} := by
  rw [← Functor.map_zero, Quotient.functor_map_eq_iff, placedRel, sub_zero]

variable [MonoidalPreadditive C] [MonoidalLinear R C] [BraidedCategory C]

instance : HomRel.IsStableUnderWhisker (placedRel R S) where
  whiskerLeft Z _ _ f g h := by
    have := map_mem_span_placed ((tensorLeft Z).mapLinearMap R) (fun h H => H.whiskerLeft Z) h
    rwa [map_sub] at this
  whiskerRight Z h := by
    have := map_mem_span_placed ((tensorRight Z).mapLinearMap R) (fun h H => H.whiskerRight Z) h
    rwa [map_sub] at this

instance : MonoidalCategory (PlacedQuotient R S) := Quotient.monoidalCategory _

instance : BraidedCategory (PlacedQuotient R S) := Quotient.braidedCategory _

instance : (Quotient.functor (placedRel R S)).Braided := Quotient.functorBraided _

instance : MonoidalPreadditive (PlacedQuotient R S) where
  whiskerLeft_zero {X Y Z} := congrArg (Quotient.functor (placedRel R S)).map
    (MonoidalPreadditive.whiskerLeft_zero (X := X.as) (Y := Y.as) (Z := Z.as))
  zero_whiskerRight {X Y Z} := congrArg (Quotient.functor (placedRel R S)).map
    (MonoidalPreadditive.zero_whiskerRight (X := X.as) (Y := Y.as) (Z := Z.as))
  whiskerLeft_add := by
    rintro X Y Z ⟨f⟩ ⟨g⟩
    exact congrArg (Quotient.functor (placedRel R S)).map (MonoidalPreadditive.whiskerLeft_add f g)
  add_whiskerRight := by
    rintro X Y Z ⟨f⟩ ⟨g⟩
    exact congrArg (Quotient.functor (placedRel R S)).map (MonoidalPreadditive.add_whiskerRight f g)

instance : MonoidalLinear R (PlacedQuotient R S) where
  whiskerLeft_smul := by
    rintro X Y Z r ⟨f⟩
    exact congrArg (Quotient.functor (placedRel R S)).map
      (MonoidalLinear.whiskerLeft_smul X.as r f)
  smul_whiskerRight := by
    rintro r Y Z ⟨f⟩ X
    exact congrArg (Quotient.functor (placedRel R S)).map
      (MonoidalLinear.smul_whiskerRight r f X.as)

end Quotient

section Single

variable (R : Type w) [CommRing R] (C : Type u) [Category.{v} C]

/-- A category in its free linear category. -/
def singleFunctor : C ⥤ FreeLinear R C where
  obj X := ⟨X⟩
  map f := FreeLinear.single f
  map_id X := FreeLinear.single_id ⟨X⟩
  map_comp f g := (FreeLinear.single_comp_single f g).symm

variable [MonoidalCategory C]

instance : (singleFunctor R C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f Z => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact FreeLinear.single_whiskerRight (X := ⟨X⟩) (Y := ⟨Y⟩) f ⟨Z⟩
      μIso_hom_natural_right := fun {X Y} Z f => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact FreeLinear.whiskerLeft_single ⟨Z⟩ (Y := ⟨X⟩) (Z := ⟨Y⟩) f
      associativity := fun X Y Z => by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, Category.id_comp, Category.id_comp, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, Category.comp_id]
        rfl
      left_unitality := fun X => by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
        rfl
      right_unitality := fun X => by
        simp only [Iso.refl_hom]
        erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
        rfl }

instance [BraidedCategory C] : (singleFunctor R C).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

end Single

end ComparisonTheorems.TangleSkein

end
