/-
The clasp element of a quasitriangular Hopf algebra, full twist forms and the clasp form.
-/
import Canon.Hopf.Adjoint
import Canon.Hopf.Ribbon

/-!
# The clasp element, full twist forms and the clasp form

Let `A` be a Hopf algebra over a commutative ring `k` with antipode `S`, and let `R` be a
two-tensor, in the sources the universal R-matrix of a ribbon Hopf algebra with ribbon element `v`.

## Main definitions

* `Hopf.claspElement k R`: the clasp element `c = (S ⊗ id)(R₂₁ R)` of `A ⊗ A`.
* `Hopf.IsFullTwistForms k R v T₊ T₋`: `v` is a ribbon element for the universal R-matrix `R`,
  the linear forms `T₊`, `T₋` on `A` are ad-invariant and `(T₊ ⊗ id)(c) = v`,
  `(T₋ ⊗ id)(c) = v⁻¹`.
* `Hopf.IsAdInvariant₂ k L`: the bilinear form `L` on `A` is invariant under the adjoint action
  of `A` on `A ⊗ A`.
* `Hopf.IsClaspForm k R L`: the bilinear form `L` on `A` satisfies `(L ⊗ id)(x ⊗ c) = x` and
  `(id ⊗ L)(c ⊗ x) = x` for all `x`.

The tensor products are the algebraic ones.
-/

open TensorProduct

namespace Hopf

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The clasp element `c = (S ⊗ id)(R₂₁ R)` attached to a two-tensor `R` of a Hopf algebra with
antipode `S`, where `R₂₁` is the flip of `R`: for `R = ∑ α ⊗ β = ∑ α' ⊗ β'` it is
`∑ S(α) S(β') ⊗ α' β`.  When `R` is the universal R-matrix of a ribbon Hopf algebra, it is the
universal invariant of the clasp bottom tangle.

See more: habiro-le-unified-simple-lie p.21 -/
noncomputable def claspElement (R : A ⊗[k] A) : A ⊗[k] A :=
  (HopfAlgebra.antipode k).rTensor A (TensorProduct.comm k A A R * R)

/-- The linear forms `T₊` and `T₋` on a ribbon Hopf algebra `A`, with universal R-matrix `R`
and ribbon element `v`, are full twist forms: both are ad-invariant, `T (x ▷ y) = ε x * T y` for
the left adjoint action `▷`, and `(T₊ ⊗ id)(c) = v`, `(T₋ ⊗ id)(c) = v⁻¹` for the clasp element `c`.

Convention: the ribbon structure is given by `R` and `v`, and that `v` is a ribbon element for the universal R-matrix `R` is part of the notion; `v⁻¹` is `Ring.inverse v`, the inverse of the ribbon element.

See more: habiro-le-unified-simple-lie p.23 -/
structure IsFullTwistForms (R : A ⊗[k] A) (v : A) (Tp Tm : A →ₗ[k] k) : Prop where
  /-- `v` is a ribbon element for the universal R-matrix `R`. -/
  isRibbonElement : IsRibbonElement k R v
  /-- `T₊` is ad-invariant: `T₊ (x ▷ y) = ε x * T₊ y`. -/
  isAdInvariant_pos : ∀ x y : A, Tp (adjoint k x y) = Coalgebra.counit (R := k) x * Tp y
  /-- `T₋` is ad-invariant: `T₋ (x ▷ y) = ε x * T₋ y`. -/
  isAdInvariant_neg : ∀ x y : A, Tm (adjoint k x y) = Coalgebra.counit (R := k) x * Tm y
  /-- `(T₊ ⊗ id)(c) = v`. -/
  apply_pos : TensorProduct.lid k A (Tp.rTensor A (claspElement k R)) = v
  /-- `(T₋ ⊗ id)(c) = v⁻¹`. -/
  apply_neg : TensorProduct.lid k A (Tm.rTensor A (claspElement k R)) = Ring.inverse v

/-- A bilinear form `L` on a Hopf algebra `A` is ad-invariant when
`∑ L (x₁ ▷ a, x₂ ▷ b) = ε x * L (a, b)` for all `x`, `a`, `b`, where `Δ x = ∑ x₁ ⊗ x₂` and `▷` is
the left adjoint action: as a linear form on `A ⊗ A`, it is a homomorphism from the tensor square
of the adjoint module to the trivial module.

See more: habiro-le-unified-simple-lie p.18 -/
def IsAdInvariant₂ (L : A →ₗ[k] A →ₗ[k] k) : Prop :=
  ∀ x a b : A,
    TensorProduct.lift L
        (TensorProduct.map ((adjoint k).flip a) ((adjoint k).flip b) (Coalgebra.comul (R := k) x)) =
      Coalgebra.counit (R := k) x * L a b

/-- The bilinear form `L` on a Hopf algebra `A` is a clasp form for the two-tensor `R`: with the
clasp element `c = ∑ c' ⊗ c''` of `R`, one has `(L ⊗ id)(x ⊗ c) = ∑ L (x, c') c'' = x` and
`(id ⊗ L)(c ⊗ x) = ∑ c' L (c'', x) = x` for every `x`.

See more: habiro-le-unified-simple-lie p.25 -/
def IsClaspForm (R : A ⊗[k] A) (L : A →ₗ[k] A →ₗ[k] k) : Prop :=
  ∀ x : A,
    TensorProduct.lid k A ((L x).rTensor A (claspElement k R)) = x ∧
      TensorProduct.rid k A ((L.flip x).lTensor A (claspElement k R)) = x

end Hopf
