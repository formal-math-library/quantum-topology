/-
Triples whose identification is the identity.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Gauge.ClosedValue

/-!
# Constant triples

The triples `(X, X, id)` form a copy of a category in the category of triples, with products, the
unit and duals of the same kind.  Both projections carry it back identically.

## Main definitions

* `FieldTheoryResults.Orbifold.Gauge.constantTriples`: the functor `X ↦ (X, X, id)`.

## Main results

* `FieldTheoryResults.Orbifold.Gauge.isStrictOnObjects_constantTriples`: strictness.
-/

open CategoryTheory MonoidalCategory
open DefectTQFT
open LatticeConjectures.Skein (IsStrictOnObjects)

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold.Gauge

variable {C : Type u} [Category.{v} C]

/-- The functor to the triples with identical objects. -/
def constantTriples : C ⥤ IsoGraph (𝟭 C) where
  obj := IsoGraph.of (𝟭 C)
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A triple is determined by its identification. -/
theorem triple_ext {X Y : C} {e e' : (𝟭 C).obj X ≅ Y} (h : e.hom = e'.hom) :
    (⟨X, Y, e⟩ : IsoGraph (𝟭 C)) = ⟨X, Y, e'⟩ :=
  congrArg _ (Iso.ext h)

variable [MonoidalCategory C] [RightRigidCategory C]

/-- Constant triples are closed under products, the unit and duals. -/
theorem isStrictOnObjects_constantTriples :
    IsStrictOnObjects (constantTriples : C ⥤ IsoGraph (𝟭 C)) where
  obj_unit := triple_ext (by simp)
  obj_tensor X Y := triple_ext (by simp [IsoGraph.of, constantTriples])
  obj_dual X := triple_ext (by
    change 𝟙 (Xᘁ : C) = (IsoGraph.dualIso (IsoGraph.of (𝟭 C) X)).hom
    have h := IsoGraph.coevaluation_dualIso (IsoGraph.of (𝟭 C) X)
    simp [IsoGraph.of, MonoidalCategory.tensorHom_def] at h
    have key : ∀ g : (Xᘁ : C) ⟶ Xᘁ,
        tensorLeftHomEquiv (𝟙_ C) X (Xᘁ : C) (Xᘁ : C) ((ρ_ _).hom ≫ g) = η_ X Xᘁ ≫ X ◁ g :=
      fun g => by simp [tensorLeftHomEquiv, ← unitors_equal]
    refine (cancel_epi (ρ_ (Xᘁ : C)).hom).1
      ((tensorLeftHomEquiv (𝟙_ C) X (Xᘁ : C) (Xᘁ : C)).injective ?_)
    refine (key _).trans (Eq.trans ?_ (key _).symm)
    exact ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans
      (Category.comp_id _)).trans h.symm)

end FieldTheoryResults.Orbifold.Gauge
