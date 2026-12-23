import Canon.DouglasReutter.SimplexLabel

/-!
# Bracket notation on a standard simplex

For a state of the standard ordered simplex the label at an edge or a triangle needs only the
numbers of its vertices.

## Main definitions

* `DouglasReutter.State.bracket`: the symbols `[ij]` and `[ijk]`.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {n : ℕ}

/-- The *brackets* of a state `Γ` of the standard ordered `n`-simplex, the complex of all faces
of the vertices `0 < 1 < ⋯ < n`: `[ij]` is the object of `Γ` on the edge `(i, j)` for `i < j`,
and `[ijk]` is the 1-morphism of `Γ` on the triangle `(i, j, k)` for `i < j < k`, from
`[ij] □ [jk]` to `[ik]`.  They are the state labels of `Γ` at the simplex itself, with `Γ` and
the simplex left out of the symbols.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.86
Convention: the dimension `n` is arbitrary; the source has `n = 5`. -/
def State.bracket (Γ : State M (⊤ : PreAbstractSimplicialComplex (Fin (n + 1)))) :
    SimplexLabel M n :=
  Γ.simplexLabel (OrderIso.refl (Fin (n + 1))).toOrderEmbedding ⟨0, by simp⟩

end DouglasReutter
