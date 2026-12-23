import Canon.FiniteTypeFoundations.JacobiCategory.Series
import Canon.RingTheory.GradedCompletionExp
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.Jacobi.BasedSpace
import Canon.Lemmas.Jacobi.SmallDiagrams
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Spaces and series of Jacobi diagrams with coloured legs

A change of colours acts on the series of coloured diagrams term by term, and a matrix indexed by
the colours has an exponential of struts.

## Main definitions

* `JacobiSeries.recolour u`: the change of colours along `u`.
* `JacobiSeries.expStruts A`: the exponential of a matrix of struts.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

namespace JacobiSeries

variable (k : Type u) [CommRing k] {C C' : Type}

/-- The change of colours along `u` on series: in every term of a series the colour `c` of a leg is
replaced by `u c`.

See more: chm-functorial-lmo-invariant p.21
Convention: `u` need not be injective; it is applied degree by degree, which extends the change of colours of diagrams continuously. Substitutions of sums of colours (i⁺ ↦ i⁺ + i*) are not maps of colours and lie outside it. -/
def recolour (u : C → C') : JacobiSeries k C →ₐ[k] JacobiSeries k C' :=
  GradedCompletion.map (DiagramSpace.recolour k u) (DiagramSpace.recolour_mem_degreePart u)

/-- The series `[A] = exp (∑ i j, A i j • (i — j))`, the exponential for the disjoint union of
the combination of struts of a matrix `A` indexed by the colours.

See more: chm-functorial-lmo-invariant p.15
Convention: all ordered pairs are summed, so the source's `[L/2]` for a symmetric matrix `L` is the series of the matrix `L/2`; the coefficients contain the rational numbers. -/
def expStruts [Algebra ℚ k] [Fintype C] (A : Matrix C C k) : JacobiSeries k C :=
  GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1
    ⟨DiagramSpace.strutsOfMatrix k A, DiagramSpace.strutsOfMatrix_mem_degreePart A⟩)

end JacobiSeries

end FiniteTypeFoundations

end
