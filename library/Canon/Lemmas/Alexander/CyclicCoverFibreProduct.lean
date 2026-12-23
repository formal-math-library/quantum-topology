/-
Every Alexander polynomial of a knot as a characteristic polynomial on the fibre product over
the circle.
-/
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Covering.CircleFibreProductDeck
import Canon.Lemmas.Knot.ComplementFibreProduct

/-!
# The Alexander polynomials of a knot on the fibre product over the circle

Let `K` be a knot in the 3-sphere, read as a map from the unit circle, and let `φ` be a map from
its complement to the circle `ℝ / ℤ` that is onto on fundamental groups. The fibre product of
`φ` with the quotient map of the line is an infinite cyclic covering of the complement.
`Knot.Link.exists_isAlexanderPolynomial_associated_charpoly_pullbackShift` finds one Alexander
polynomial of the knot that agrees, up to a unit, with the characteristic polynomial of the up
shift on the first rational homology. Here the same is shown for every Alexander polynomial of
the knot and for each of the two generators of the group of deck transformations.

## Main results

* `Knot.Link.forall_isAlexanderPolynomial_associated_charpoly_of_zpowers_eq`: for a generator
  `t` of the group of deck transformations of the fibre product, every Alexander polynomial of
  the knot is, up to a unit of `ℚ[T;T⁻¹]`, the characteristic polynomial of the map induced by
  `t` on the first rational homology.
-/

open scoped Manifold LaurentPolynomial

namespace Knot.Link

open Metric

variable (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- **Every Alexander polynomial on the fibre product.** Let `φ` be a map from the complement of
a knot in the 3-sphere, read as a map from the circle, to the circle `ℝ / ℤ` that is onto on
fundamental groups, and let `t` generate the group of deck transformations of its fibre product
with the line. The first rational homology of the fibre product is finite dimensional, the knot
has an Alexander polynomial, and every Alexander polynomial of the knot agrees, up to a unit of
`ℚ[T;T⁻¹]`, with the characteristic polynomial of the map induced by `t`. Some Alexander
polynomial does by `Alexander.exists_isAlexanderPolynomial_associated_charpoly_homeomorph`; two
Alexander polynomials of a space agree up to a unit and the substitution `T ↦ T⁻¹`, and those of
a knot are symmetric up to a unit. -/
theorem forall_isAlexanderPolynomial_associated_charpoly_of_zpowers_eq
    (φ : C(↥(Set.range (K.toCircle 0))ᶜ, AddCircle (1 : ℝ)))
    {x : ↥(Set.range (K.toCircle 0))ᶜ}
    (hφ : Function.Surjective (FundamentalGroup.map φ x))
    (t : Function.Pullback φ ((↑) : ℝ → AddCircle (1 : ℝ)) ≃ₜ
      Function.Pullback φ ((↑) : ℝ → AddCircle (1 : ℝ)))
    (ht : Subgroup.zpowers t = deckTransformations
      (Function.Pullback.fst :
        Function.Pullback φ ((↑) : ℝ → AddCircle (1 : ℝ)) → ↥(Set.range (K.toCircle 0))ᶜ)) :
    ∃ _ : Module.Finite ℚ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) 1).obj
          (ModuleCat.of ℚ ℚ)).obj
            (TopCat.of (Function.Pullback φ ((↑) : ℝ → AddCircle (1 : ℝ))))),
      (∃ Δ : ℤ[T;T⁻¹], Alexander.IsAlexanderPolynomial ↥(Set.range (K.toCircle 0))ᶜ Δ) ∧
        ∀ Δ : ℤ[T;T⁻¹], Alexander.IsAlexanderPolynomial ↥(Set.range (K.toCircle 0))ᶜ Δ →
          Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)
            (Polynomial.toLaurent (LinearMap.charpoly
              (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) 1).obj
                (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom
                  (t : C(Function.Pullback φ ((↑) : ℝ → AddCircle (1 : ℝ)),
                    Function.Pullback φ ((↑) : ℝ → AddCircle (1 : ℝ)))))).hom)) := by
  have := K.pathConnectedSpace_compl_range_toCircle
  have hpc := AddCircle.pathConnectedSpace_pullback φ hφ
  obtain ⟨hfin, Δ₀, hΔ₀, hassoc⟩ :=
    Alexander.exists_isAlexanderPolynomial_associated_charpoly_homeomorph K
      (p := K.complRangeToCircleHomeomorph ∘ Function.Pullback.fst) (t := t)
      ((AddCircle.isCoveringMap_pullback_fst φ).homeomorph_comp K.complRangeToCircleHomeomorph)
      (K.complRangeToCircleHomeomorph.surjective.comp (AddCircle.pullback_fst_surjective φ))
      (fun e e' => by
        rw [Function.comp_apply, Function.comp_apply,
          K.complRangeToCircleHomeomorph.injective.eq_iff]
        exact AddCircle.fst_eq_iff_exists_zpow_of_zpowers_eq one_ne_zero φ ht e e')
      fun _ hn => AddCircle.eq_zero_of_zpow_eq_one_of_zpowers_eq one_ne_zero φ ht hn
  refine ⟨hfin, ⟨Δ₀, hΔ₀.of_homeomorph K.complRangeToCircleHomeomorph.symm⟩, fun Δ hΔ => ?_⟩
  have hΔ' : Alexander.IsAlexanderPolynomial ↥K.complement Δ :=
    hΔ.of_homeomorph K.complRangeToCircleHomeomorph
  have h1 : Associated Δ Δ₀ :=
    (hΔ'.associated_or hΔ₀).elim id fun h => h.trans hΔ₀.associated_invert_of_knot
  exact (h1.map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ))).trans hassoc

end Knot.Link
