import Canon.CategoryTheory.Monoidal.Functor

/-!
# Split symmetric monoidal functors

A symmetric monoidal functor in the lax sense comes with comparison maps
`𝟙 ⟶ F 𝟙` and `F X ⊗ F Y ⟶ F (X ⊗ Y)`; it is called split when all of them are invertible.
This is `Functor.LaxBraided.IsSplit`, the strongness `Functor.LaxMonoidal.IsStrong` of the
underlying lax monoidal structure, stated for functors between symmetric monoidal categories.
-/

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]

/-- A symmetric monoidal functor `F` between symmetric monoidal categories, given with its unit
comparison `ε F : 𝟙_ D ⟶ F.obj (𝟙_ C)` and its binary comparisons
`μ F X Y : F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y)` (a `Functor.LaxBraided` structure), is **split**
when `ε F` and every `μ F X Y` are isomorphisms: its lax monoidal structure is strong in
Mac Lane's sense (`Functor.LaxMonoidal.IsStrong`).

Convention: the predicate is stated for lax symmetric monoidal functors between arbitrary symmetric monoidal categories, the grading and differential over the ground field carried by the source's categories not being part of the data; the unit comparison is required to be invertible as well as the binary ones.

See more: costello-tcft-calabi-yau p.27
See more: costello-tcft-calabi-yau p.4
See more: costello-tcft-calabi-yau p.27 -/
def Functor.LaxBraided.IsSplit (F : C ⥤ D) [F.LaxBraided] : Prop :=
  Functor.LaxMonoidal.IsStrong F

end CategoryTheory
