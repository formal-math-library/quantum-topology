/-
The clasp form of a factorizable ribbon Hopf algebra.
-/
import Canon.Hopf.Clasp

/-!
# The clasp form of a factorizable ribbon Hopf algebra

Let `(A, R, v)` be a ribbon Hopf algebra over a field `k`, with clasp element
`c = (S ⊗ id)(R₂₁ R)`.  It is factorizable when `c` is non-degenerate, a sum
`∑ i, c' i ⊗ c'' i` over two bases of `A`; the clasp form is then the bilinear form `L` on `A`
with `(L ⊗ id)(x ⊗ c) = x` and `(id ⊗ L)(c ⊗ x) = x` for all `x`.

## Main definitions

* `Hopf.IsFactorizableClaspForm k R v L`: `(A, R, v)` is a factorizable ribbon Hopf algebra and
  `L` is its clasp form.
-/

open TensorProduct

namespace Hopf

variable (k : Type*) {A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- The bilinear form `L` is the **clasp form** of the factorizable ribbon Hopf algebra
`(A, R, v)` over the field `k`.  Three things are asked.  The element `v` is a ribbon element for
the universal R-matrix `R`, so that `(A, R, v)` is a ribbon Hopf algebra.  Its clasp element
`c = (S ⊗ id)(R₂₁ R)` is non-degenerate: there are two bases `c'`, `c''` of `A`, indexed by the
same finite type, with `c = ∑ i, c' i ⊗ c'' i`; in particular `A` is finite-dimensional.  And `L`
is a clasp form for `R`: `(L ⊗ id)(x ⊗ c) = ∑ i, L (x, c' i) c'' i = x` and
`(id ⊗ L)(c ⊗ x) = ∑ i, c' i L (c'' i, x) = x` for every `x` in `A`.

See more: habiro-le-unified-simple-lie p.25 -/
structure IsFactorizableClaspForm (R : A ⊗[k] A) (v : A) (L : A →ₗ[k] A →ₗ[k] k) : Prop where
  /-- `v` is a ribbon element for the universal R-matrix `R`. -/
  isRibbonElement : IsRibbonElement k R v
  /-- The clasp element is a sum over two bases with the same finite index type. -/
  nondegenerate : ∃ (ι : Type) (_ : Fintype ι) (c' c'' : Module.Basis ι k A),
    claspElement k R = ∑ i, c' i ⊗ₜ[k] c'' i
  /-- `L` is a clasp form for `R`. -/
  isClaspForm : IsClaspForm k R L

end Hopf
