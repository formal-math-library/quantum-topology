import Mathlib.CategoryTheory.Linear.Basic

open CategoryTheory

universe w v u

namespace ExtendedBasicFurtherChecks

/-- Agreement with Mathlib's `CategoryTheory.Linear`: on a preadditive category `C`, a
`Linear k C` structure exists exactly when every hom group `X ⟶ Y` carries a `k`-module
structure for which composition `(X ⟶ Y) × (Y ⟶ Z) → (X ⟶ Z)` is a `k`-bilinear map.
Regime: the source has a field `k` and hom sets that are `k`-vector spaces; here `k` is any
commutative ring, the printed case being the instance at a field. The additive group of each
hom set is Mathlib's `Preadditive C`, fixed in front; the `k`-module structure is over it.
See more: Lurie, Sketch 1.2.2(d), p. 8, which defines a `k`-linear category as a category whose
hom sets are `k`-vector spaces with bilinear composition.
Catalogue: qt-def-k-linear-category. -/
theorem linear_iff_bilinear (k : Type w) [CommRing k] (C : Type u) [Category.{v} C]
    [Preadditive C] :
    Nonempty (Linear k C) ↔
      ∃ M : ∀ X Y : C, Module k (X ⟶ Y), letI := M; ∀ X Y Z : C,
        ∃ B : (X ⟶ Y) →ₗ[k] (Y ⟶ Z) →ₗ[k] (X ⟶ Z), ∀ f g, B f g = f ≫ g := by
  constructor
  · rintro ⟨L⟩
    exact ⟨L.homModule, fun X Y Z => ⟨Linear.comp X Y Z, fun _ _ => rfl⟩⟩
  · rintro ⟨M, h⟩
    choose B hB using h
    exact ⟨{ homModule := M
             smul_comp := fun X Y Z r f g => by
               rw [← hB, ← hB, map_smul, LinearMap.smul_apply]
             comp_smul := fun X Y Z f r g => by
               rw [← hB, ← hB, map_smul] }⟩

/-- Agreement with Mathlib's `CategoryTheory.Preadditive`: a `Preadditive C` structure exists
exactly when every hom set `X ⟶ Y` carries an abelian-group structure for which composition
`(X ⟶ Y) × (Y ⟶ Z) → (X ⟶ Z)` is biadditive (enrichment in abelian groups). This is the
additive half of the printed `k`-linear category: the `k`-vector space structure of a hom set
has this abelian group beneath it, and a bilinear composition is biadditive.
See more: Lurie, Sketch 1.2.2(d), p. 8, where a `k`-linear category is defined (the additive part:
auxiliary; the printed notion is the `k`-linear category of `linear_iff_bilinear`).
Catalogue: qt-def-k-linear-category. -/
theorem preadditive_iff_biadditive (C : Type u) [Category.{v} C] :
    Nonempty (Preadditive C) ↔
      ∃ G : ∀ X Y : C, AddCommGroup (X ⟶ Y), letI := G; ∀ X Y Z : C,
        ∃ B : (X ⟶ Y) →+ (Y ⟶ Z) →+ (X ⟶ Z), ∀ f g, B f g = f ≫ g := by
  constructor
  · rintro ⟨P⟩
    exact ⟨P.homGroup, fun X Y Z => ⟨Preadditive.compHom, fun _ _ => rfl⟩⟩
  · rintro ⟨G, h⟩
    choose B hB using h
    exact ⟨{ homGroup := G
             add_comp := fun X Y Z f f' g => by
               rw [← hB, ← hB, ← hB, map_add, AddMonoidHom.add_apply]
             comp_add := fun X Y Z f g g' => by
               rw [← hB, ← hB, ← hB, map_add] }⟩

end ExtendedBasicFurtherChecks
