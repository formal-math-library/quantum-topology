import Canon.CategoryTheory.Enriched.DifferentialGraded

/-!
# The homotopy category of a differential graded category

The relation on `Z⁰C` that identifies two closed morphisms of degree `0` differing by a boundary
is a congruence. Hence the morphisms of the quotient `H⁰C` are the classes of closed morphisms
modulo boundaries, and a class is invertible exactly when it has an inverse up to boundaries.
-/

universe v u w

namespace CategoryTheory

/-- In the quotient of a category by a congruence `r`, the class of a morphism `f` is invertible
exactly when `f` has an inverse up to `r`. -/
theorem Quotient.isIso_functor_map_iff {C : Type u} [Category.{v} C] (r : HomRel C) [Congruence r]
    {X Y : C} (f : X ⟶ Y) :
    IsIso ((Quotient.functor r).map f) ↔ ∃ g : Y ⟶ X, r (f ≫ g) (𝟙 X) ∧ r (g ≫ f) (𝟙 Y) := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (Quotient.functor r).map_surjective (inv ((Quotient.functor r).map f))
    refine ⟨g, (Quotient.functor_map_eq_iff _ _ _).1 ?_, (Quotient.functor_map_eq_iff _ _ _).1 ?_⟩
    · rw [Functor.map_comp, hg, IsIso.hom_inv_id, Functor.map_id]
    · rw [Functor.map_comp, hg, IsIso.inv_hom_id, Functor.map_id]
  · rintro ⟨g, h₁, h₂⟩
    refine ⟨(Quotient.functor r).map g, ?_, ?_⟩
    · rw [← Functor.map_comp, ← Functor.map_id]
      exact Quotient.sound _ h₁
    · rw [← Functor.map_comp, ← Functor.map_id]
      exact Quotient.sound _ h₂

namespace EnrichedDGCategory

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- The identity of a differential graded category is closed. -/
theorem d_id (X : C) : ((hom (k := k) X X).d 0 (-1)).hom (id (k := k) X) = 0 :=
  LinearMap.mem_ker.1 (Subtype.property (𝟙 ((EnrichedDGCategory.ZeroCycles.mk X) : ZeroCycles k C)))

/-- A morphism of `Z⁰C` is closed. -/
theorem ZeroCycles.d_val {X Y : ZeroCycles k C} (f : X ⟶ Y) :
    ((hom (k := k) X.as Y.as).d 0 (-1)).hom (Subtype.val f) = 0 :=
  LinearMap.mem_ker.1 (Subtype.property f)

/-- Differing by a boundary is a congruence on `Z⁰C`: boundaries are closed under sums and under
composition with closed morphisms, by the Leibniz rule. -/
instance homotopyRel_congruence : Congruence (homotopyRel k C) where
  equivalence :=
    { refl _ := ⟨0, by rw [map_zero, sub_self]⟩
      symm := fun ⟨z, hz⟩ ↦ ⟨-z, by rw [map_neg, hz, neg_sub]⟩
      trans := fun ⟨z, hz⟩ ⟨w, hw⟩ ↦ ⟨z + w, by rw [map_add, hz, hw, sub_add_sub_cancel]⟩ }
  comp_left f := fun ⟨z, hz⟩ ↦ ⟨comp (k := k) 1 0 1 (by norm_num) z (Subtype.val f), by
    rw [leibniz (k := k) 1 0 1 0 (-1) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hz, ZeroCycles.d_val f, map_zero, smul_zero, add_zero, LinearMap.map_sub₂]
    rfl⟩
  comp_right g := fun ⟨z, hz⟩ ↦ ⟨comp (k := k) 0 1 1 (by norm_num) (Subtype.val g) z, by
    rw [leibniz (k := k) 0 1 1 (-1) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      ZeroCycles.d_val g, LinearMap.map_zero₂, Int.negOnePow_zero, one_smul, zero_add, hz, map_sub]
    rfl⟩

/-- Two morphisms of `Z⁰C` have the same class in `H⁰C` exactly when they differ by a boundary. -/
theorem homotopyCategory_map_eq_iff {X Y : ZeroCycles k C} (f g : X ⟶ Y) :
    (Quotient.functor (homotopyRel k C)).map f = (Quotient.functor (homotopyRel k C)).map g ↔
      ∃ z : (hom (k := k) X.as Y.as).X 1, ((hom (k := k) X.as Y.as).d 1 0).hom z =
        Subtype.val f - Subtype.val g :=
  Quotient.functor_map_eq_iff _ f g

/-- The class in `H⁰C` of a morphism `f` of `Z⁰C` is invertible exactly when `f` has an inverse
up to boundaries. -/
theorem isIso_homotopyCategory_map_iff {X Y : ZeroCycles k C} (f : X ⟶ Y) :
    IsIso ((Quotient.functor (homotopyRel k C)).map f) ↔
      ∃ g : Y ⟶ X, homotopyRel k C (f ≫ g) (𝟙 X) ∧ homotopyRel k C (g ≫ f) (𝟙 Y) :=
  Quotient.isIso_functor_map_iff _ f

end EnrichedDGCategory

end CategoryTheory
