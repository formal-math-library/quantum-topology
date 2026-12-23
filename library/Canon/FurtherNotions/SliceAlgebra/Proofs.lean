/-
The algebra of a slice is the quotient that defines it: the proof.
-/
import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.ExtendedHomomorphism
import Canon.FurtherNotions.SliceAlgebra.Statements

/-!
# The two forms of the algebra of a slice: the proof
-/

namespace ComparisonTheorems.SliceAlgebra

open BorderedKnot

/-- The quotient `B(m, k, S)` is isomorphic to the algebra on the basis of pure elements, and the
elements `φ^{x,y}(U^e) ∏_{j ∈ T} C_j` with the data of pure elements are a basis of it, with the
product and the differential of these data.

Route: the source determines the ideal `J` on p.31 to p.33.  That `J` contains the monomials of far
states and of generating intervals is `phi_monomial_mem`, by the factorisations
`exists_double_shift` and `exists_state_missing`.  For the converse the source shows on generators
of `B_0(m, k)` that these monomials span an ideal; instead `reducedHom` is a homomorphism to the
algebra on the pure elements, because the generators of `J` go to zero by `pairHom_relation`.  The
basis of `B(m, k, S)`, which the source states without proof, is `extendedHom_bijective`. -/
theorem exists_ringEquiv_sliceAlgebra_proved (m k : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 m) :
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
        else 0 := by
  have hT : ∀ T ⊆ S, T ⊆ S ∩ Finset.Icc 1 m := fun T h => Finset.subset_inter h (h.trans hS)
  refine ⟨⟨RingEquiv.ofBijective (extendedHom m k S) (extendedHom_bijective m k S),
    fun x y e T h => extendedHom_monomialElement x y e (hT T h), extendedHom_differential,
    fun n a => (mem_maslovPart_iff n a).trans
      (forall_congr' fun _ => imp_congr_left Finsupp.mem_support_iff)⟩,
    exists_basis_monomialElement m k S, fun _ _ _ T h hp => monomialElement_eq_zero (hT T h) hp,
    fun x y y' z e f T h T' h' => ?_, fun x y e T h => ?_⟩
  · by_cases hy : y = y'
    · subst hy
      rw [monomialElement_mul x y z e f (hT T h) (hT T' h')]
      exact if_congr (and_iff_right rfl).symm rfl rfl
    · rw [if_neg fun hc => hy hc.1, monomialElement_mul_of_ne hy e f (hT T h) (hT T' h')]
  · exact (differential_monomialElement x y e (hT T h)).trans (Finset.sum_filter _ _)

end ComparisonTheorems.SliceAlgebra
