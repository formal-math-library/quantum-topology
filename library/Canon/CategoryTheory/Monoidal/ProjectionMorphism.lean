import Mathlib.CategoryTheory.Monoidal.Functor

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Adjunction
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : D ⥤ C} {G : C ⥤ D} [F.OplaxMonoidal] (adj : F ⊣ G)

/-- The projection morphism `G A ⊗ B ⟶ G (A ⊗ F B)` of an adjunction `F ⊣ G` with `F` oplax
monoidal (for `φ⁻¹ ⊣ Rφ_•`: `Rφ_• A ⊗ B ⟶ Rφ_• (A ⊗ φ⁻¹ B)`): the unit at `G A ⊗ B`, then `G` of
the cotensorator `F (G A ⊗ B) ⟶ F G A ⊗ F B`, then `G` of the counit at `A` tensored with `F B`.
The definition needs monoidal categories, so the case `φ⁻¹ ⊣ Rφ_•` is an instance only when the
sheaf of rings is commutative and modules carry their usual tensor product. A right module over
`φ⁻¹ R` tensored with a left `R`-module, for a noncommutative `R`, is not an instance of it.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §4, unnumbered (construction
preceding Proposition 4.1).
Catalogue: rt-con-projection-formula. -/
def projectionMorphism (A : C) (B : D) : G.obj A ⊗ B ⟶ G.obj (A ⊗ F.obj B) :=
  adj.unit.app (G.obj A ⊗ B) ≫
    G.map (Functor.OplaxMonoidal.δ F (G.obj A) B ≫ adj.counit.app A ▷ F.obj B)
end CategoryTheory.Adjunction
