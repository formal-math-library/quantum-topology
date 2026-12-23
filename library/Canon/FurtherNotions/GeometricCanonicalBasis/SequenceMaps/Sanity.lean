import Canon.Lemmas.GeometricCanonicalBasis.AffineSpaceDimension
import Canon.Lemmas.GeometricCanonicalBasis.FlagDimension
import Canon.FurtherNotions.GeometricCanonicalBasis.SequenceMaps

/-!
# The maps of Lusztig's induction: tests

* `topologicalKrullDim_flagScheme`: the variety of representations on `V` with a stable subspace has
  the dimension of the representations on `T` and `W` plus `inductionShift`.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis.SequenceMapsSanity

universe u

open CategoryTheory AlgebraicGeometry

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {t w : I → ℕ}

/-- The dimension of the variety of representations on `V` with a stable subspace is the sum of the
dimensions of the spaces of representations on `T` and on `W` and of `inductionShift`. -/
theorem topologicalKrullDim_flagScheme [Finite I] [Finite Ω] :
    topologicalKrullDim (flagScheme out inn k (t + w) ![t, w]) =
      topologicalKrullDim (repSpace out inn k t) + topologicalKrullDim (repSpace out inn k w) +
        (inductionShift out inn t w : ℕ) := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite Ω
  rw [GeometricCanonicalBasis.topologicalKrullDim_flagScheme out inn k
    fun i => by simp [Fin.sum_univ_two], topologicalKrullDim_affineSpace,
    topologicalKrullDim_affineSpace, Nat.card_sigma, Nat.card_sigma, card_chartIndex,
    inductionShift_eq, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  norm_cast
  have h : ∑ h, t (out h) * w (inn h) = ∑ h, w (inn h) * t (out h) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp [Fin.sum_univ_two, Finset.sum_add_distrib, h]
  ring

end ComparisonTheorems.GeometricCanonicalBasis.SequenceMapsSanity
