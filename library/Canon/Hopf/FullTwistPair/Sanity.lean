import Canon.Hopf.FullTwistPair
import Canon.Hopf.Clasp.Sanity

/-!
# Tests for pairs of full twist forms

The tests of `Canon.Hopf.Clasp.Sanity` are carried through the definition: the counit of a
triangular Hopf algebra, Sweedler's algebra, where the ribbon structure and the ad-invariance
are seen to be needed, the integrals of a finite-dimensional factorizable ribbon Hopf algebra,
and the group algebra of `ℤ/3`, where the ribbon element is not its own inverse and the two
forms may not be exchanged.
-/

namespace Hopf.FullTwistPairSanity

open Coalgebra HopfAlgebra TensorProduct ClaspSanity

section General

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The notion is that of `Hopf.IsFullTwistForms`. -/
theorem isFullTwistPair_iff (R : A ⊗[k] A) (v : A) (Tp Tm : A →ₗ[k] k) :
    IsFullTwistPair k R v Tp Tm ↔ IsFullTwistForms k R v Tp Tm :=
  Iff.rfl

/-- The conditions, one by one: `v` is a ribbon element for `R`, the two forms are
ad-invariant, and they send the clasp element to `v` and to its inverse. -/
theorem isFullTwistPair_iff_and (R : A ⊗[k] A) (v : A) (Tp Tm : A →ₗ[k] k) :
    IsFullTwistPair k R v Tp Tm ↔ IsRibbonElement k R v ∧ IsAdInvariant k Tp ∧
      IsAdInvariant k Tm ∧ TensorProduct.lid k A (Tp.rTensor A (claspElement k R)) = v ∧
      TensorProduct.lid k A (Tm.rTensor A (claspElement k R)) = Ring.inverse v :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- For a triangular structure `R`, where the clasp element is `1 ⊗ 1` and `1` is a ribbon
element, the counit, taken twice, is a pair of full twist forms for `v = 1`. -/
theorem isFullTwistPair_counit_of_isTriangular {R : A ⊗[k] A} (hR : IsTriangular k R) :
    IsFullTwistPair k R (1 : A) (counit (R := k) (A := A)) (counit (R := k) (A := A)) :=
  isFullTwistForms_counit_of_isTriangular hR

/-- Sweedler's algebra, which is neither commutative nor cocommutative, with its triangular
structure `R_a` and the ribbon element `1`: the counit, taken twice, is a pair of full twist
forms. -/
theorem isFullTwistPair_sweedler (a : ℚ) :
    IsFullTwistPair ℚ (Sweedler.rMatrix (1 / 2 : ℚ) a) (1 : Sweedler ℚ) (counit (R := ℚ))
      (counit (R := ℚ)) :=
  isFullTwistForms_sweedler a

/-- The ribbon structure is part of the notion. On Sweedler's algebra `1 ⊗ 1` is not a
universal R-matrix: the counit, taken twice, is ad-invariant and sends the clasp element
`1 ⊗ 1` of `1 ⊗ 1` to `1`, and yet it is not a pair of full twist forms for `R = 1 ⊗ 1` and
`v = 1`. -/
theorem not_isFullTwistPair_sweedler_one :
    (IsAdInvariant ℚ (counit (R := ℚ) (A := Sweedler ℚ)) ∧
        TensorProduct.lid ℚ (Sweedler ℚ) ((counit (R := ℚ) (A := Sweedler ℚ)).rTensor (Sweedler ℚ)
          (claspElement ℚ (1 : Sweedler ℚ ⊗[ℚ] Sweedler ℚ))) = 1) ∧
      ¬ IsFullTwistPair ℚ (1 : Sweedler ℚ ⊗[ℚ] Sweedler ℚ) 1 (counit (R := ℚ))
        (counit (R := ℚ)) :=
  not_isFullTwistForms_sweedler_one

/-- The ad-invariance is part of the notion. In Sweedler's algebra with its triangular
structure `R_a` and the ribbon element `v = 1`, the form `ε + coeffX` sends the clasp element
to `1`, as the counit does, but it is not ad-invariant, since `x ▷ g = 2 x`: with the counit it
is not a pair of full twist forms. -/
theorem not_isFullTwistPair_sweedler (a : ℚ) :
    IsRibbonElement ℚ (Sweedler.rMatrix (1 / 2 : ℚ) a) (1 : Sweedler ℚ) ∧
      TensorProduct.lid ℚ (Sweedler ℚ)
        ((counit (R := ℚ) (A := Sweedler ℚ) + Sweedler.coeffXLin).rTensor (Sweedler ℚ)
          (claspElement ℚ (Sweedler.rMatrix (1 / 2 : ℚ) a))) = 1 ∧
      TensorProduct.lid ℚ (Sweedler ℚ) ((counit (R := ℚ) (A := Sweedler ℚ)).rTensor (Sweedler ℚ)
          (claspElement ℚ (Sweedler.rMatrix (1 / 2 : ℚ) a))) = Ring.inverse 1 ∧
      ¬ IsFullTwistPair ℚ (Sweedler.rMatrix (1 / 2 : ℚ) a) 1
        (counit (R := ℚ) (A := Sweedler ℚ) + Sweedler.coeffXLin) (counit (R := ℚ)) :=
  ⟨(isFullTwistForms_sweedler a).isRibbonElement, (not_isFullTwistForms_sweedler a).1,
    (isFullTwistForms_sweedler a).apply_neg, (not_isFullTwistForms_sweedler a).2.1⟩

/-- Full twist forms take the value `1` at `1`, and the zero form is not one over a non-zero
ring. -/
theorem apply_one_of_isFullTwistPair {R : A ⊗[k] A} {v : A} {Tp Tm : A →ₗ[k] k}
    (h : IsFullTwistPair k R v Tp Tm) : Tp 1 = 1 ∧ Tm 1 = 1 :=
  apply_one_of_isFullTwistForms h

end General

section Field

variable {k : Type*} {A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- On a finite-dimensional factorizable ribbon Hopf algebra with a non-zero left integral `λ`,
the normalised translates `λ(v⁻¹)⁻¹ λ(v⁻¹ ·)` and `λ(v)⁻¹ λ(v ·)` form a pair of full twist
forms, and it is the only one. -/
theorem isFullTwistPair_integral_and_unique {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v)
    (hF : IsFactorizable k R) {lam : A →ₗ[k] k} (hlam : IsLeftIntegralOn k lam)
    (hlam0 : lam ≠ 0) :
    IsFullTwistPair k R v
        ((lam (Ring.inverse v))⁻¹ • (lam ∘ₗ LinearMap.mulLeft k (Ring.inverse v)))
        ((lam v)⁻¹ • (lam ∘ₗ LinearMap.mulLeft k v)) ∧
      ∀ Tp Tm : A →ₗ[k] k, IsFullTwistPair k R v Tp Tm →
        Tp = (lam (Ring.inverse v))⁻¹ • (lam ∘ₗ LinearMap.mulLeft k (Ring.inverse v)) ∧
          Tm = (lam v)⁻¹ • (lam ∘ₗ LinearMap.mulLeft k v) :=
  ⟨isFullTwistForms_integral hv hF hlam hlam0, fun _ _ h =>
    isFullTwistForms_unique hv hF hlam hlam0 h (isFullTwistForms_integral hv hF hlam hlam0)⟩

end Field

section CyclicThree

variable {k : Type*} [Field k] [Invertible (3 : k)]

/-- A pair of full twist forms where the ribbon element is not its own inverse. In the group
algebra of `ℤ/3` with the R-matrix of a primitive cube root of unity `ζ` and the ribbon element
`v = u`, two linear forms are a pair of full twist forms exactly when `T₊` takes the values
`1`, `ζ²`, `ζ²` and `T₋` the values `1`, `ζ`, `ζ` at `1`, `g`, `g²`. -/
theorem isFullTwistPair_cyclicThree_iff {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (Tp Tm : MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k] k) :
    IsFullTwistPair k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
        (drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))) Tp Tm ↔
      (Tp 1 = 1 ∧ Tp (CyclicThree.gen k) = ζ ^ 2 ∧ Tp (CyclicThree.gen k ^ 2) = ζ ^ 2) ∧
        Tm 1 = 1 ∧ Tm (CyclicThree.gen k) = ζ ∧ Tm (CyclicThree.gen k ^ 2) = ζ :=
  isFullTwistForms_cyclicThree_iff hζ Tp Tm

end CyclicThree

end Hopf.FullTwistPairSanity
