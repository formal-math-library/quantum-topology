import Canon.FoamCategories.Webster.Proofs.CrossingClasses.WeightSplit
import Canon.Lemmas.FloerLinks.Webster.DerivedTensorExact
import Canon.Lemmas.FloerLinks.Webster.TopFunctional

/-!
# Positive crossings map classes

The functor of a positive crossing maps classes by the map of the crossing, given what is known of
each block (upper resolutions, the Grothendieck group, the separation of vectors), the corners of
the bimodule of the crossing and the spanning of the completed modules by the vectors of triples.

## Main results

* `FloerLinks.Webster.mapsClasses_positive_of_corners`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] [NeZero D]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w}

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The tensor product with a bimodule commutes with the shifts of the grading. -/
theorem commutesWithShifts_tensorWith {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ}
    {ν ν' : Multiset I}
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)] :
    CommutesWithShifts (tensorWith P) :=
  fun a => ⟨finiteBimoduleShiftIso _ _ _ _ P a⟩

/-- **The functor of a positive crossing maps classes by the map of the crossing.** -/
theorem mapsClasses_positive_of_corners (hD : (D : ℤ) = C.index) {n : ℕ}
    (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))
    (hres : ∀ ν, HasUpperResolutions C Q D (labels C w r) ν)
    (hspan : ∀ ν, HasProjectiveSpan (Q := Q) C D (labels C w r) ν)
    (hsep : VectorsSeparated Q D col r)
    (hgram : GramCompatible Q D col (r ∘ ⇑(crossingPerm i)⁻¹))
    (hvectors : Submodule.span QSeries (Set.range
      fun p : Σ ν, StendhalTriple (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) ν =>
        ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col (r ∘ ⇑(crossingPerm i)⁻¹) p.2 :
          Completion col (r ∘ ⇑(crossingPerm i)⁻¹))) = ⊤)
    (hcor : ∀ ν, HasCrossingCorners C Q D (labels C w r) i ν)
    (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)))
    (hΦ : IsPositiveCrossing C D Q (labels C w r) i Φ) :
    MapsClasses Q D col (.positive r i (.nil _)) Φ := by
  obtain ⟨ε, hε, hE⟩ := exists_isTopFunctional col fun _ _ => 0
  exact mapsClasses_positive hD i hres hspan hsep hgram
    (fun ν _ => commutesWithShifts_tensorWith _) hcor ⟨ε, _, hε, hE⟩
    (exists_sum_rtHom_positive hε.mem r i hvectors) Φ hΦ

end FloerLinks.Webster
