/-
The representation ring of `SL_n` over the complex numbers, with its basis of irreducible classes.
-/
import Canon.Comodule.Monoidal
import Canon.QuantumGroup.OqSL
import Canon.TensorCat.Grothendieck
import Mathlib.Analysis.Complex.Basic

/-!
# The representation ring of `SL_n`

The coordinate ring of the algebraic group `SL_n` over `ℂ` is the Hopf algebra `O_1(SL_n)`, so
the finite-dimensional algebraic representations of `SL_n` are its finite-dimensional comodules.

* `AlgebraicGroup.SLn.RepresentationRing n`: the representation ring of `SL_n`.
* `AlgebraicGroup.SLn.irreducibleClasses n`: the classes of the irreducible representations, its
  distinguished basis over `ℤ`.
-/

namespace AlgebraicGroup.SLn

open CategoryTheory QuantumGroup

/-- The category of the finite-dimensional algebraic representations of `SL_n` over `ℂ`: the
finite-dimensional comodules over the coordinate ring `O_1(SL_n)`. -/
abbrev Rep (n : ℕ) : Type 1 :=
  FDComod ℂ (OqSL ℂ 1 n).1

/-- The **representation ring** of `SL_n` over `ℂ`: the Grothendieck ring of the category of
finite-dimensional algebraic representations of `SL_n`. The sum comes from the direct sum, the
product from the tensor product, and the identity is the class of the trivial representation.

See more: egno-tensor-categories p.283
Convention: an algebraic representation of `SL_n` is a comodule over its coordinate ring, which is `O_q(SL_n)` at `q = 1`; this is the representation ring `AlgebraicGroup.RepresentationRing` of that coordinate ring. -/
def RepresentationRing (n : ℕ) : Type 1 :=
  TensorCat.GrothendieckRing (Rep n)

noncomputable instance RepresentationRing.instRing (n : ℕ) : Ring (RepresentationRing n) :=
  inferInstanceAs (Ring (TensorCat.GrothendieckRing (Rep n)))

/-- The **irreducible classes** in the representation ring of `SL_n` over `ℂ`: the set of the
classes of the irreducible representations. The representations being completely reducible,
this set is a basis of the ring over `ℤ`, the distinguished one that makes it a based ring.

See more: egno-tensor-categories p.283 -/
def irreducibleClasses (n : ℕ) : Set (RepresentationRing n) :=
  TensorCat.GrothendieckRing.simpleClasses (Rep n)

end AlgebraicGroup.SLn
