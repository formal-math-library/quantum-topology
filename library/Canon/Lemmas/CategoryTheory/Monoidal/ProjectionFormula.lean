import Canon.Lemmas.CategoryTheory.CounitOfGenerators
import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The projection formula

For an adjunction `F ⊣ G` with a monoidal left adjoint the projection map
`X ⊗ G Y ⟶ G (F X ⊗ Y)` is natural, and it is invertible at objects with a dual. So in a
triangulated setting it is invertible everywhere as soon as the source of `F` has compact
generators with duals and both sides are exact and preserve coproducts in `X`. This is the
proof of the projection formula for pushforward along a map of perfect stacks.

## Main results

* `CategoryTheory.Adjunction.projectionNatTrans`: naturality in `X`.
* `CategoryTheory.Adjunction.isIso_projectionMap_of_compact_generators`: the projection formula.
* `CategoryTheory.Adjunction.projectionMapRight_eq`: the version with the factors exchanged.
-/

universe w

namespace CategoryTheory.Adjunction

open Category Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  Triangulated

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Monoidal] (adj : F ⊣ G)

/-- The projection map is natural in its first variable. -/
theorem projectionMap_naturality_left {X X' : C} (f : X ⟶ X') (Y : D) :
    f ▷ G.obj Y ≫ adj.projectionMap X' Y = adj.projectionMap X Y ≫ G.map (F.map f ▷ Y) := by
  rw [projectionMap, projectionMap, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_right, Category.assoc, ← δ_natural_left_assoc,
    ← whisker_exchange]

/-- The projection map is natural in its second variable. -/
theorem projectionMap_naturality_right (X : C) {Y Y' : D} (g : Y ⟶ Y') :
    X ◁ G.map g ≫ adj.projectionMap X Y' = adj.projectionMap X Y ≫ G.map (F.obj X ◁ g) := by
  rw [projectionMap, projectionMap, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_right, Category.assoc, ← δ_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    adj.counit_naturality]

/-- The projection map as a natural transformation in its first variable. -/
def projectionNatTrans (Y : D) : tensorRight (G.obj Y) ⟶ F ⋙ tensorRight Y ⋙ G where
  app X := adj.projectionMap X Y
  naturality _ _ f := adj.projectionMap_naturality_left f Y

section Triangulated

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [CategoryTheory.IsTriangulated C]
  [HasCoproducts.{w} C] [LocallySmall.{w} C]

/-- The projection formula: if compact objects with duals detect zero objects of `C`, and both
sides of the projection map are exact and preserve coproducts in the first variable, then the
projection map is invertible. -/
theorem isIso_projectionMap_of_compact_generators (Y : D)
    [(tensorRight (G.obj Y)).CommShift ℤ] [(tensorRight (G.obj Y)).IsTriangulated]
    [(F ⋙ tensorRight Y ⋙ G).CommShift ℤ] [(F ⋙ tensorRight Y ⋙ G).IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorRight (G.obj Y))]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (F ⋙ tensorRight Y ⋙ G)]
    {ι : Type w} (S : ι → C)
    (hdual : ∀ (i : ι) (n : ℤ), ∃ S' : C, Nonempty (ExactPairing ((S i)⟦n⟧) S'))
    (hc : ∀ (i : ι) (n : ℤ), CompactLocalizing.finitelySupported.{w} C ((S i)⟦n⟧))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (S i)⟦n⟧ ⟶ X), f = 0) → IsZero X) (X : C) :
    IsIso (adj.projectionMap X Y) :=
  NatTrans.isIso_app_of_compact_generators (adj.projectionNatTrans Y) S hc hgen
    (fun i n => by
      obtain ⟨S', ⟨_⟩⟩ := hdual i n
      exact adj.isIso_projectionMap _ S' Y) X

end Triangulated

section Braided

/-- The projection map with the factors exchanged. -/
def projectionMapRight (Y : D) (X : C) : G.obj Y ⊗ X ⟶ G.obj (Y ⊗ F.obj X) :=
  adj.homEquiv _ _ (δ F (G.obj Y) X ≫ adj.counit.app Y ▷ F.obj X)

variable [SymmetricCategory C] [SymmetricCategory D]

/-- For a symmetric monoidal left adjoint the two projection maps differ by braidings. -/
theorem projectionMapRight_eq {F : C ⥤ D} [F.Braided] (adj : F ⊣ G) (Y : D) (X : C) :
    adj.projectionMapRight Y X =
      (β_ (G.obj Y) X).hom ≫ adj.projectionMap X Y ≫ G.map (β_ (F.obj X) Y).hom := by
  rw [projectionMap, projectionMapRight, ← Adjunction.homEquiv_naturality_right,
    ← Adjunction.homEquiv_naturality_left]
  congr 1
  have h : F.map (β_ (G.obj Y) X).hom ≫ δ F X (G.obj Y) =
      δ F (G.obj Y) X ≫ (β_ (F.obj (G.obj Y)) (F.obj X)).hom := by
    rw [Functor.map_braiding F (G.obj Y) X, assoc, assoc, Functor.Monoidal.μ_δ, comp_id]
  rw [assoc, reassoc_of% h, ← BraidedCategory.braiding_naturality_left_assoc,
    SymmetricCategory.symmetry, comp_id]

end Braided

end CategoryTheory.Adjunction
