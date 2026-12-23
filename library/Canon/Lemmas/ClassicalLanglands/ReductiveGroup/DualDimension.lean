import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Normalizer

/-!
# The dimension of the dual group

Dual reductive groups have the same dimension: both have the roots of one root datum, and the
lattices of their tori are dual.

## Main results

* `HopfAlgebra.Pinning.IsDual.finrank_eq`
-/

universe u

namespace HopfAlgebra

open Module

/-- The dimension of a reductive group is the number of its roots and the dimension of its torus. -/
theorem BorelTorus.HasBasedRootDatum.finrank_eq {k H X Y ι : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    [AddCommGroup Y] [Finite ι] {R : RootDatum ι X Y} {b : R.Base} {P : Pinning k H X}
    (h : P.HasBasedRootDatum R b) (hG : IsReductive k H) :
    finrank k (PointDerivation k H) = finrank ℤ X + Nat.card ι := by
  obtain ⟨_, ι₀, _, R₀, _, ⟨F₀⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hG h
  obtain ⟨F⟩ := RootDecomposition.exists_ofHasBasedRootDatum F₀ h
  exact F.finrank_pointDerivation

/-- **Dual groups have the same dimension.** -/
theorem Pinning.IsDual.finrank_eq {k H Hd X : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    {P : Pinning k H X} {Pd : Pinning k Hd (Module.Dual ℤ X)} (h : P.IsDual Pd)
    (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd) :
    finrank k (PointDerivation k H) = finrank k (PointDerivation k Hd) := by
  classical
  obtain ⟨ι, _, R, b, -, hR, hRd⟩ := h
  rw [hR.finrank_eq hG, hRd.finrank_eq hGd, (Free.chooseBasis ℤ X).toDualEquiv.finrank_eq]

end HopfAlgebra
