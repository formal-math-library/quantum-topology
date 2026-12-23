import Canon.AlgebraicTopology.Quasicategory.LeftFibration.Basic
import Mathlib.AlgebraicTopology.SimplicialNerve

/-!
# The simplicial category of left fibrations over a simplicial set

The simplicial sets over `C` form a simplicial category whose mapping spaces are `SSet.overSHom`;
`SSet.LFib C` is its full subcategory of left fibrations and `SSet.LFib.nerve C` the homotopy
coherent nerve of that subcategory.
-/

namespace SSet

universe u

open CategoryTheory Simplicial MonoidalCategory

/-- The model-level category of left fibrations over `C`: the full subcategory of `SSet/C` on the
left fibrations, with strict maps over `C` (the fibrant objects of the covariant model structure).
This is a 1-category, not the ∞-category `LFib(C)`; that is `LFib.nerve C`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
Catalogue: ht-def-left-fibration. -/
abbrev LFib (C : SSet.{u}) := ObjectProperty.FullSubcategory fun p : Over C => leftFibrations p.hom

variable {C : SSet.{u}}

/-- The identity vertex of `Map_C(X, X)`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
Catalogue: ht-def-left-fibration. -/
def overSHomId (X : Over C) : 𝟙_ SSet.{u} ⟶ overSHom X X :=
  Subfunctor.lift (eId SSet X.left) (by
    rintro n _ ⟨x, rfl⟩ m f
    rfl)

/-- Composition of mapping spaces of `SSet/C`, restricted from that of `SSet`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
Catalogue: ht-def-left-fibration. -/
def overSHomComp (X Y Z : Over C) : overSHom X Y ⊗ overSHom Y Z ⟶ overSHom X Z :=
  Subfunctor.lift (((overSHomFibre X Y).ι ⊗ₘ (overSHomFibre Y Z).ι) ≫
      eComp SSet X.left Y.left Z.left)
    (by
      rintro n _ ⟨⟨a, b⟩, rfl⟩ m f
      change (a.1.app m f ≫ b.1.app m f) ≫ Z.hom.app m = X.hom.app m
      rw [Category.assoc, b.2 m f, a.2 m f])

/-- `SSet/C` is enriched in simplicial sets, with mapping spaces `overSHom X Y`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
Catalogue: ht-def-left-fibration. -/
instance instEnrichedCategoryOver : EnrichedCategory SSet.{u} (Over C) where
  Hom := overSHom
  id := overSHomId
  comp := overSHomComp
  id_comp X Y := by
    ext n x
    apply Subtype.ext
    apply Functor.HomObj.ext
    funext m f
    exact Category.id_comp (x.1.app m f)
  comp_id X Y := by
    ext n x
    apply Subtype.ext
    apply Functor.HomObj.ext
    funext m f
    exact Category.comp_id (x.1.app m f)
  assoc W X Y Z := by
    ext n x
    apply Subtype.ext
    apply Functor.HomObj.ext
    funext m f
    exact Category.assoc (x.1.1.app m f) (x.2.1.1.app m f) (x.2.2.1.app m f)

/-- Maps over `C` are the vertices of `Map_C(X, Y)`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
Catalogue: ht-def-left-fibration. -/
def overSHomEquiv (X Y : Over C) : (X ⟶ Y) ≃ (𝟙_ SSet.{u} ⟶ overSHom X Y) where
  toFun g := Subfunctor.lift (eHomEquiv SSet g.left) (by
    rintro n _ ⟨x, rfl⟩ m f
    exact congr_app (Over.w g) m)
  invFun g := Over.homMk ((eHomEquiv SSet).symm (g ≫ (overSHomFibre X Y).ι)) (by
    ext k : 1
    exact (g.app k _).2 k (𝟙 k))
  left_inv g := by
    ext1
    exact (eHomEquiv SSet).symm_apply_apply _
  right_inv g := by
    rw [← cancel_mono (overSHomFibre X Y).ι]
    exact (eHomEquiv SSet).apply_symm_apply _

/-- `SSet/C` is a simplicial category; so is its full subcategory `LFib C`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
Catalogue: ht-def-left-fibration. -/
instance instSimplicialCategoryOver : SimplicialCategory (Over C) where
  homEquiv := overSHomEquiv _ _
  homEquiv_id X := by
    ext n x
    apply Subtype.ext
    apply Functor.HomObj.ext
    funext m f
    rfl
  homEquiv_comp f g := by
    ext n x
    apply Subtype.ext
    apply Functor.HomObj.ext
    funext m f
    rfl

/-- The ∞-category `LFib(C)` of left fibrations over `C`: the homotopy coherent nerve of the
simplicially enriched full subcategory `LFib C` of `SSet/C` on the left fibrations.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §1.2, unnumbered.
Catalogue: ht-def-left-fibration. -/
abbrev LFib.nerve (C : SSet.{u}) : SSet.{u + 1} := SimplicialNerve (LFib C)

end SSet
