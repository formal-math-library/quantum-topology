/-
The Arf invariant of an oriented link.
-/
import Canon.Knot.SeifertMatrix
import Canon.QuadraticForm.Arf

/-!
# The Arf invariant of a link

A Seifert surface of an oriented link carries a quadratic form on its first homology with
coefficients in `ZMod 2`: the class of a closed curve of the surface is sent to the linking
number modulo `2` of the curve with its push-off.  In a basis of the first homology with Seifert
matrix `S` this form is `x ↦ ∑ i j, x i * S i j * x j`, with `S` reduced modulo `2`.  The Arf
invariant of the link is the Arf invariant of this form: an element of `ZMod 2` when the form is
proper, and the extra value `⊤` when it is not.

## Main definitions

* `Knot.IsArfInvariant L a`: the element `a` of `WithTop (ZMod 2)` is an Arf invariant of the
  link `L`, read off some Seifert matrix of `L`.

The auxiliary `Knot.IsArfInvariant.seifertMatrixArf S` is the Arf invariant of the form of an
integer matrix `S`.
-/

open scoped Manifold

namespace Knot

/-- The Arf invariant of the quadratic form over `ZMod 2` of a square integer matrix `S`: the
form sends a vector `x` with entries in `ZMod 2` to `∑ i j, x i * S i j * x j`, the entries of
`S` being reduced modulo `2`. -/
def IsArfInvariant.seifertMatrixArf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℤ) : WithTop (ZMod 2) :=
  QuadraticForm.arfInvariant (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)))

/-- The element `a` of `WithTop (ZMod 2)` is an **Arf invariant** of the oriented link `L` in
`ℝ³`: some Seifert matrix `S` of `L` has a quadratic form modulo `2` whose Arf invariant is `a`.
This form is the one carried by the first homology with coefficients in `ZMod 2` of the Seifert
surface from which `S` comes, where the class of a closed curve of the surface is sent to the
linking number modulo `2` of the curve with its push-off; it is written in the basis to which
`S` belongs.  The value `⊤` says that this form is not proper: then the link has no Arf invariant
in `ZMod 2`.

See more: klug-arf-proper-link p.11
See more: livingston-survey-knot-concordance p.7
Convention: the link lies in `ℝ³` rather than in a homology sphere; the form on the first homology of a Seifert surface is given by a Seifert matrix reduced modulo `2`; `⊤` is the value written as infinity in the source, that of a form which is not proper; no Seifert surface is chosen. -/
def IsArfInvariant {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (a : WithTop (ZMod 2)) : Prop :=
  ∃ (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ),
    IsSeifertMatrix L S ∧ IsArfInvariant.seifertMatrixArf S = a

end Knot
