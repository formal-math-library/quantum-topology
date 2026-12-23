/-
Symmetric monoidal homomorphism data on the chaotic bicategory of a monoid, with arbitrary
1-cells.
-/
import Canon.Lemmas.Bicategory.ChaoticHomData

/-!
# Symmetric monoidal homomorphism data on the chaotic bicategory of a monoid

In the bicategory `MonoidalSingleObj (ChaoticMonoid M)` of a monoid `M` every equation between
2-cells holds, so symmetric monoidal homomorphism data between two of the structures
`ChaoticSymmetric.sm` are given by their 1-cells alone: a function `h : M → M`, the homomorphism
on 1-cells, and elements `c`, `i`, the components of `χ` and `ι`. The 1-cells of a composite of
two such data are products in `M` of these, which shows the order in which the composite takes
its two factors.

* `ChaoticSymmetric.symDataOf h c i`: the symmetric monoidal homomorphism data on `mapOf h` with
  `χ` of component `c` and `ι` of component `i`.
-/

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.ChaoticSymmetric

variable {M : Type} [Monoid M]

/-- Symmetric monoidal homomorphism data on `mapOf h` between two symmetric monoidal structures
of the chaotic bicategory, with `χ` of component `c` and `ι` of component `i`: the 2-cells `ω`,
`γ`, `δ`, `u` are the only ones there are. -/
def symDataOf (h : M → M) (c i : M) (t : M → M → M) (a b : M) (t' : M → M → M) (a' b' : M) :
    SymmetricMonoidalHomomorphismData (sm t a b) (sm t' a' b') where
  toMonoidalHomomorphismData := homDataOf h c i t a 1 1 t' a' 1 1
  u _ _ := twoCellIso _ _
  u_naturality _ _ := twoCell_eq _ _
  sha1 _ _ := twoCell_eq _ _

end CategoryTheory.Bicategory.ChaoticSymmetric
