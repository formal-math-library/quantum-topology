/-
Cells of a symmetric monoidal 3-category.
-/
import Canon.Lemmas.CircleCore.Insertion.Places

/-!
# Cells

The cells of a symmetric monoidal 3-category in its first two directions, and their faces.

## Main definitions

* `AdditionalLemmas.CircleCore.Cell`, `AdditionalLemmas.CircleCore.Cell.face`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- The cells over `⟨m⟩` with `a` columns and `b` rows. -/
abbrev Cell (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (m a b : ℕ) : Type :=
  ((grids A).obj (gridObj m a b)).Obj

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

namespace Cell

variable {m a b m₁ a₁ b₁ m₂ a₂ b₂ : ℕ}

/-- A face of a cell. -/
abbrev face (p : Cell A m a b) (s : gridObj m a b ⟶ gridObj m₁ a₁ b₁) : Cell A m₁ a₁ b₁ :=
  objMap ((grids A).map s) p

theorem face_face (p : Cell A m a b) (s : gridObj m a b ⟶ gridObj m₁ a₁ b₁)
    (t : gridObj m₁ a₁ b₁ ⟶ gridObj m₂ a₂ b₂) : (p.face s).face t = p.face (s ≫ t) :=
  (congrArg (objMap · p) ((grids A).map_comp s t)).symm

/-- Cells with a common face have common faces. -/
theorem face_congr {m' a' b' : ℕ} {p : Cell A m a b} {q : Cell A m' a' b'}
    {u : gridObj m a b ⟶ gridObj m₁ a₁ b₁} {u' : gridObj m' a' b' ⟶ gridObj m₁ a₁ b₁}
    (h : p.face u = q.face u') (v : gridObj m₁ a₁ b₁ ⟶ gridObj m₂ a₂ b₂)
    {s : gridObj m a b ⟶ gridObj m₂ a₂ b₂} {s' : gridObj m' a' b' ⟶ gridObj m₂ a₂ b₂}
    (e : s = u ≫ v := by exact gridObj_hom_ext) (e' : s' = u' ≫ v := by exact gridObj_hom_ext) :
    p.face s = q.face s' := by
  rw [e, e', ← face_face, h, face_face]

end Cell

end AdditionalLemmas.CircleCore

end
