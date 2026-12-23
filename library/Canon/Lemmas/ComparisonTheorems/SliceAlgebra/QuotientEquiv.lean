import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.ExtendedHomomorphism

/-!
# The algebra of a slice is the quotient of Ozsváth and Szabó

Ozsváth and Szabó divide the algebra `B_0(m, k)` by the ideal `J` of its relations, and adjoin to
the quotient `B(m, k)` one central generator `C_j` with `C_j ^ 2 = 0` and `dC_j = U_j` for each `j`
in `S`.  The algebra on the basis of pure elements is isomorphic to the result.

## Main results

* `ComparisonTheorems.SliceAlgebra.exists_ringEquiv_quotient`: the isomorphism, with its values on the
  elements of `B_0(m, k)` and on the `C_j`.
-/

namespace ComparisonTheorems.SliceAlgebra

open BorderedKnot

/-- **The algebra of a slice is the quotient of Ozsváth and Szabó.**  The differential graded
algebra that arises from `B_0(m, k) / J` by adjoining central elements `C_j` with `C_j ^ 2 = 0` and
`dC_j = U_j` is isomorphic to `BorderedKnot.SliceAlgebra`.  The isomorphism respects the
differentials and takes the class of `φ^{x,y}(U^e) ∏_{j ∈ T} C_j` to the pure element with these
idempotents, exponents and generators, or to zero when there is none. -/
theorem exists_ringEquiv_quotient (m k : ℕ) (S : Finset ℕ) :
    ∃ Φ : (ExtendedAlgebra m k S).carrier ≃+* BorderedKnot.SliceAlgebra m k S,
      (∀ a, Φ ((ExtendedAlgebra m k S).d a) = BorderedKnot.SliceAlgebra.differential (Φ a)) ∧
      ∀ x y e, ∀ T ⊆ S ∩ Finset.Icc 1 m, Φ (monomialElement x y e T) = pureElement S x y e T :=
  ⟨.ofBijective (extendedHom m k S) (extendedHom_bijective m k S), extendedHom_differential,
    fun x y e _ hT => extendedHom_monomialElement x y e hT⟩

end ComparisonTheorems.SliceAlgebra
