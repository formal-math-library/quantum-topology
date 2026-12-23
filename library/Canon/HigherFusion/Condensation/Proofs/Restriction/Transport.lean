import Canon.Bridge.Proofs.HigherCat.Completion.UnderlyingMonoid
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Enrichment in underlying fold Segal spaces

The underlying n-fold Segal space preserves finite products, so applied to the objects of
morphisms of a category enriched in n-uple simplicial spaces it gives another one, naturally in
enriched functors, with an enriched functor to the given category.

## Main definitions

* `HigherFusion.Condensation.Underlying C`: the category with the underlying objects of morphisms.
* `HigherFusion.Condensation.underlyingFunctor F`, `HigherFusion.Condensation.underlyingCounit C`.
-/

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal HigherCat

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The underlying n-fold Segal space is a monoidal functor for products. -/
noncomputable instance monoidalUnderlyingSegal (n : ℕ) : (underlyingSegal.{u} n).Monoidal :=
  have := Bridge.preservesFiniteProducts_underlyingSegal.{u} n
  Functor.Monoidal.ofChosenFiniteProducts _

/-- The category whose objects of morphisms are the underlying n-fold Segal spaces of those of
`C`. -/
abbrev Underlying (C : Type u) [EnrichedCategory (NUpleSimplicialSpace.{u} n) C] : Type u :=
  TransportEnrichment (underlyingSegal.{u} n) C

variable {C D : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]
  [EnrichedCategory (NUpleSimplicialSpace.{u} n) D]

/-- The functor between underlying categories of an enriched functor. -/
noncomputable def underlyingFunctor (F : EnrichedFunctor (NUpleSimplicialSpace.{u} n) C D) :
    EnrichedFunctor (NUpleSimplicialSpace.{u} n) (Underlying (n := n) C)
      (Underlying (n := n) D) where
  obj x := F.obj x
  map x y := (underlyingSegal n).map (F.map (x : C) (y : C))
  map_id (x : C) := by
    change (ε (underlyingSegal n) ≫ (underlyingSegal n).map (eId (C := C) _ x)) ≫ _ =
      ε (underlyingSegal n) ≫ (underlyingSegal n).map (eId (C := D) _ (F.obj x))
    rw [Category.assoc, ← Functor.map_comp, F.map_id]
  map_comp (x : C) (y : C) (z : C) := by
    change (μ (underlyingSegal n) _ _ ≫ (underlyingSegal n).map (eComp (C := C) _ x y z)) ≫ _ =
      _ ≫ μ (underlyingSegal n) _ _ ≫
        (underlyingSegal n).map (eComp (C := D) _ (F.obj x) (F.obj y) (F.obj z))
    rw [μ_natural_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, F.map_comp]

/-- The functor from the underlying category given by the counit. -/
noncomputable def underlyingCounit (C : Type u)
    [EnrichedCategory (NUpleSimplicialSpace.{u} n) C] :
    EnrichedFunctor (NUpleSimplicialSpace.{u} n) (Underlying (n := n) C) C where
  obj x := x
  map x y := (underlyingSegalCounit n).app (EnrichedCategory.Hom (C := C) x y)
  map_id (x : C) := by
    change (ε (underlyingSegal n) ≫ (underlyingSegal n).map (eId (C := C) _ x)) ≫ _ = _
    rw [Category.assoc, (underlyingSegalCounit n).naturality, ← Category.assoc,
      NatTrans.IsMonoidal.unit]
    exact Category.id_comp _
  map_comp (x : C) (y : C) (z : C) := by
    change (μ (underlyingSegal n) _ _ ≫ (underlyingSegal n).map (eComp (C := C) _ x y z)) ≫ _ = _
    rw [Category.assoc, (underlyingSegalCounit n).naturality, ← Category.assoc,
      NatTrans.IsMonoidal.tensor, Category.assoc]
    simp only [Functor.id_obj, Functor.LaxMonoidal.id_μ, Functor.id_map]
    exact congrArg (_ ≫ ·) (Category.id_comp _)

end HigherFusion.Condensation
