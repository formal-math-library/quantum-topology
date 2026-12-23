/-
The equations of the representations of a presented group, and of a surface group, in `SL₂`.
-/
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Equations of representation schemes

A representation of a group with generators `α` in `SL₂` is given by one matrix of determinant
`1` for each generator, that is, by a point of the affine space with coordinates
`α × Fin 2 × Fin 2`, subject to the equations of the determinants and of the relators.

## Main definitions

* `CharacterVariety.generatorMatrix k a`: the matrix of the coordinates of the generator `a`.
* `CharacterVariety.relatorMatrix k w`: the matrix of a word, inverse letters being read as
  adjugates.
* `CharacterVariety.presentedRelations k rels`: the equations of the presentation.
* `CharacterVariety.surfaceEquations k g`: the `2 g + 3` equations of the closed orientable
  surface of genus `g`: the determinants and three entries of the relator.
* `CharacterVariety.pointMatrix x a`: the matrix of the generator `a` at the point `x`.
-/

namespace CharacterVariety

open Surface (surfaceRelator)

section Presented

variable (k : Type*) [CommRing k] {α : Type*}

/-- The generic matrix of the generator `a`: its entries are the coordinates `(a, i, j)`. -/
noncomputable def generatorMatrix (a : α) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (α × Fin 2 × Fin 2) k) :=
  Matrix.of fun i j => MvPolynomial.X (a, i, j)

/-- The matrix of a word in the generic matrices, inverse letters being read as adjugates. -/
noncomputable def relatorMatrix [DecidableEq α] (w : FreeGroup α) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (α × Fin 2 × Fin 2) k) :=
  (w.toWord.map fun p => if p.2 then generatorMatrix k p.1 else (generatorMatrix k p.1).adjugate).prod

/-- The equations of the representations of a presented group in `SL₂`: the determinant of every
generator is `1` and the matrix of every relator is the identity. -/
def presentedRelations [DecidableEq α] (rels : Set (FreeGroup α)) :
    Set (MvPolynomial (α × Fin 2 × Fin 2) k) :=
  (Set.range fun a : α => (generatorMatrix k a).det - 1) ∪
    {p | ∃ r ∈ rels, ∃ i j, p = (relatorMatrix k r - 1) i j}

end Presented

/-- The `2 g + 3` equations of the representations of the surface group of genus `g`: the
determinants of the generators and three entries of the matrix of the relator. -/
noncomputable def surfaceEquations (k : Type*) [CommRing k] (g : ℕ) :
    (Fin g ⊕ Fin g) ⊕ Fin 3 → MvPolynomial ((Fin g ⊕ Fin g) × Fin 2 × Fin 2) k :=
  Sum.elim (fun a => (generatorMatrix k a).det - 1)
    ![(relatorMatrix k (surfaceRelator g) - 1) 0 0,
      (relatorMatrix k (surfaceRelator g) - 1) 0 1,
      (relatorMatrix k (surfaceRelator g) - 1) 1 0]

/-- The matrix of the generator `a` at the point `x`. -/
def pointMatrix {k : Type*} {α : Type*} (x : α × Fin 2 × Fin 2 → k) (a : α) :
    Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun i j => x (a, i, j)

end CharacterVariety
