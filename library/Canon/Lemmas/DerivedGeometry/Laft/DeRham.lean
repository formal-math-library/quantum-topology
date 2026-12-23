import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.DerivedGeometry.Laft.ComponentsPoints
import Canon.Lemmas.DerivedGeometry.Laft.DiscreteTruncated
import Canon.Lemmas.DerivedGeometry.ReducedPoints.LaftPoints
import Canon.Lemmas.InfinityCat.Filtered.DiagramPointsColimit
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# De Rham prestacks are locally almost of finite type

A point of the de Rham prestack `Y_dR` over `A` is a point of `Y` over the reduced ring of `π₀ A`,
and the reduction of `π₀` commutes with filtered colimits. So `Y_dR` is convergent, and it preserves
filtered colimits of truncated algebras as soon as `Y` preserves those of discrete ones.

## Main results

* `DerivedGeometry.Prestack.preservesFilteredColimitsOfTruncated_deRham`: filtered colimits of
  truncated algebras.
* `DerivedGeometry.Prestack.isLocallyAlmostOfFiniteType_deRham`: `Y_dR` is locally almost of finite
  type.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

open animatedAlgebras

variable {k : Type u} [CommRing k]

/-- The de Rham prestack preserves filtered colimits of truncated algebras. -/
theorem preservesFilteredColimitsOfTruncated_deRham {Y : Prestack k}
    (hY : PreservesFilteredColimitsOfTruncated 0 Y) (n : ℕ) :
    PreservesFilteredColimitsOfTruncated n (deRham Y) := by
  intro J _ _ h x hh
  obtain ⟨F, hF, hFe⟩ := exists_isEquivalence_toTruncated k
  have hc := isColimitCocone_comp_reducedPiZero hh
  have hw := (Ulift.isWeakEquivalence_iff_higherCat _).1
    (hY J _ _ ((hFe.isColimitCocone_comp_iff hc.1).2 hc))
  have e : (((h ≫ (truncated n).ι) ≫ reducedPiZero k) ≫ F) ≫ (truncated 0).ι =
      (h ≫ (truncated n).ι) ≫ reducedPoints k := by
    rw [Category.assoc, Category.assoc, hF]
    rfl
  rw [e] at hw
  refine (Ulift.isWeakEquivalence_iff_higherCat _).2
    ((isWeakEquivalence_fst_iff_pointsAtStart _ _ rfl).1 ?_)
  exact (Eventual.isWeakEquivalence_start_comp_iff
    (isPullback_fibreProduct Y.proj (reducedPoints k)) _).2
      ((isWeakEquivalence_fst_iff_pointsAtStart Y _ rfl).2 hw)

/-- **De Rham prestacks are locally almost of finite type.** -/
theorem isLocallyAlmostOfFiniteType_deRham {Y : Prestack k}
    (hY : PreservesFilteredColimitsOfTruncated 0 Y) : IsLocallyAlmostOfFiniteType (deRham Y) := by
  refine ⟨?_, preservesFilteredColimitsOfTruncated_deRham hY⟩
  have := animatedAlgebras.quasicategory k
  have e : piZero k ≫ nerveMap (CommAlgCat.nilradicalReduction k) ≫ ofAlgebraFunctor k =
      reducedPoints k := (Category.assoc _ _ _).symm
  exact isConvergent_of_isPullback_piZero Y.property _
    ((congrArg (IsPullback _ (deRham Y).proj Y.proj) e).mpr
      (isPullback_fibreProduct Y.proj (reducedPoints k)))

end DerivedGeometry.Prestack
