/-
The R-matrix of the central Hopf monad.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad

/-!
# The R-matrix of the central Hopf monad

* `CategoryTheory.Centralizer.Structure.rMatrix`: the canonical R-matrix.
-/

universe v u

namespace CategoryTheory.Centralizer

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable (Z : Centralizer C)

namespace Structure

variable {Z} (s : Z.Structure)

/-- The canonical R-matrix `R_{X,Y} = (η_Y ⊗ i^X_Y)(coev_Y ⊗ X ⊗ Y) : X ⊗ Y ⟶ Z(Y) ⊗ Z(X)` of
the central Hopf monad.

See more: bruguieres-virelizier-quantum-double-hopf p.35
See more: bruguieres-virelizier-quantum-double-hopf p.32 -/
noncomputable def rMatrix (X Y : C) : X ⊗ Y ⟶ (Z.cowedge Y).pt ⊗ (Z.cowedge X).pt :=
  𝟙 _ ⊗≫ η_ Y Yᘁ ▷ (X ⊗ Y) ⊗≫ MonoidalCategoryStruct.tensorHom (X₁ := Y) (s.η.app Y) (Z.ι X Y)

end Structure

end CategoryTheory.Centralizer
