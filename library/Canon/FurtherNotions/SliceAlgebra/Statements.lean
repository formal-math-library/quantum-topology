/-
The algebra of a slice is the quotient that defines it.
-/
import Canon.BorderedKnot.SliceAlgebra.PureBasis
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The two forms of the algebra of a slice

The quotient `B(m, k, S)` is isomorphic to the algebra `BorderedKnot.SliceAlgebra` on the basis of
pure elements.
-/

namespace ComparisonTheorems.SliceAlgebra

open BorderedKnot

/-- For `S ⊆ {1, …, m}` there is an isomorphism of differential graded algebras from the quotient
`B(m, k, S)` onto the algebra on the basis of pure elements, both with the Maslov grading.  It sends
`φ^{x,y}(U^e) ∏_{j ∈ T} C_j` to the basis element `(x, y, U^e, T)`, or to zero if these are not the
data of a pure element.

In other words, the elements `φ^{x,y}(U^e) ∏_{j ∈ T} C_j` with the data of pure elements form a
basis of `B(m, k, S)`, and the others are zero.  The product multiplies the monomials with
`g^{x,y,z}` and unites the sets of exterior generators, and the differential replaces one `C_j`
after the other by `U_j`.

Catalogue: qt-thm-w-std-bridge-2-23-slice-algebra
First proved or stated (we believe): Ozsváth and Szabó (2018), Kauffman states, bordered algebras, and a bigraded knot invariant. -/
theorem exists_ringEquiv_sliceAlgebra (m k : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 m) :
    (∃ Φ : (ExtendedAlgebra m k S).carrier ≃+* BorderedKnot.SliceAlgebra m k S,
      (∀ (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ), ∀ T ⊆ S,
        Φ (monomialElement x y e T) = pureElement S x y e T) ∧
      (∀ a, Φ ((ExtendedAlgebra m k S).d a) = DFunLike.coe
        (F := BorderedKnot.SliceAlgebra m k S →ₗ[ZMod 2] BorderedKnot.SliceAlgebra m k S)
        BorderedKnot.SliceAlgebra.differential (Φ a)) ∧
      ∀ (n : ℤ) (a : (ExtendedAlgebra m k S).carrier), a ∈ (ExtendedAlgebra m k S).deg n ↔
        ∀ p : PureElement m k S,
          DFunLike.coe (F := PureElement m k S →₀ ZMod 2) (Φ a) p ≠ 0 → p.maslov = n) ∧
    (∃ b : Module.Basis {q : IdemState m k × IdemState m k × (Finset.Icc 1 m →₀ ℕ) × Finset ℕ //
        IsPure S q.1 q.2.1 q.2.2.1 q.2.2.2} (ZMod 2) (ExtendedAlgebra m k S).carrier,
      ∀ q, b q = monomialElement q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2) ∧
    (∀ (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ), ∀ T ⊆ S, ¬ IsPure S x y e T →
      (monomialElement x y e T : (ExtendedAlgebra m k S).carrier) = 0) ∧
    (∀ (x y y' z : IdemState m k) (e f : Finset.Icc 1 m →₀ ℕ), ∀ T ⊆ S, ∀ T' ⊆ S,
      (monomialElement x y e T * monomialElement y' z f T' : (ExtendedAlgebra m k S).carrier) =
        if y = y' ∧ Disjoint T T' then
          monomialElement x z (e + f + productExponent x y z) (T ∪ T')
        else 0) ∧
    ∀ (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ), ∀ T ⊆ S,
      (ExtendedAlgebra m k S).d (monomialElement x y e T) =
        ∑ j : Finset.Icc 1 m, if (j : ℕ) ∈ T then
          monomialElement x y (e + Finsupp.single j 1) (T.erase j)
        else 0 :=
  sorry

end ComparisonTheorems.SliceAlgebra
