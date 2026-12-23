import Canon.Lemmas.Algebra.Homology.MapTotal
import Canon.Lemmas.Algebra.Homology.TensorBaseChange
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Extension of scalars and the cohomology of total complexes

Extension of scalars along a flat map of rings is exact and commutes with coproducts, so the
cohomology of the total complex of an extended bicomplex is the extension of the cohomology of
the total complex. Over fields the dimension of the cohomology does not change.

## Main results

* `HomologicalComplex₂.nonempty_homology_total_iso_extendScalars`.
* `HomologicalComplex₂.finite_homology_total_extendScalars_iff`,
  `HomologicalComplex₂.finrank_homology_total_extendScalars`.
-/

noncomputable section

open CategoryTheory Limits ModuleCat

universe u

namespace HomologicalComplex₂

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S}
  {B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
  {B₁ : HomologicalComplex₂ (ModuleCat.{u} S) (ComplexShape.up ℤ) (ComplexShape.up ℤ)}

/-- The cohomology of the total complex of a bicomplex extended along a flat map of rings is the
extension of the cohomology of the total complex. -/
theorem nonempty_homology_total_iso_extendScalars (hφ : φ.Flat)
    (e : mapEntries (extendScalars.{u, u, u} φ) B ≅ B₁) (n : ℤ) :
    Nonempty ((B₁.total (ComplexShape.up ℤ)).homology n ≅
      (extendScalars.{u, u, u} φ).obj ((B.total (ComplexShape.up ℤ)).homology n)) := by
  have := preservesFiniteLimits_extendScalars_of_flat hφ
  have := (extendRestrictScalarsAdj.{u, u, u} φ).leftAdjoint_preservesColimits
  exact ⟨(HomologicalComplex.homologyFunctor _ _ n).mapIso
      ((total.mapIso e (ComplexShape.up ℤ)).symm ≪≫ mapTotalIso _ B) ≪≫
    ((B.total (ComplexShape.up ℤ)).sc n).mapHomologyIso (extendScalars.{u, u, u} φ)⟩

variable {k K : Type u} [Field k] [Field K] {ψ : k →+* K}
  {C : HomologicalComplex₂ (ModuleCat.{u} k) (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
  {C₁ : HomologicalComplex₂ (ModuleCat.{u} K) (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
  (e : mapEntries (extendScalars.{u, u, u} ψ) C ≅ C₁) (n : ℤ)

include e in
/-- Extension of the ground field keeps the rank of the cohomology of total complexes. -/
theorem rank_homology_total_extendScalars :
    Module.rank K ((C₁.total (ComplexShape.up ℤ)).homology n) =
      Module.rank k ((C.total (ComplexShape.up ℤ)).homology n) := by
  let := ψ.toAlgebra
  have hψ : ψ.Flat := inferInstanceAs (Module.Flat k K)
  obtain ⟨i⟩ := nonempty_homology_total_iso_extendScalars hψ e n
  exact i.toLinearEquiv.rank_eq.trans (Module.rank_baseChange.trans (Cardinal.lift_id _))

include e in
/-- Extension of the ground field keeps the finiteness of the cohomology of total complexes. -/
theorem finite_homology_total_extendScalars_iff :
    Module.Finite K ((C₁.total (ComplexShape.up ℤ)).homology n) ↔
      Module.Finite k ((C.total (ComplexShape.up ℤ)).homology n) := by
  rw [← Module.rank_lt_aleph0_iff, ← Module.rank_lt_aleph0_iff,
    rank_homology_total_extendScalars e n]

include e in
/-- Extension of the ground field keeps the dimension of the cohomology of total complexes. -/
theorem finrank_homology_total_extendScalars :
    Module.finrank K ((C₁.total (ComplexShape.up ℤ)).homology n) =
      Module.finrank k ((C.total (ComplexShape.up ℤ)).homology n) :=
  congrArg Cardinal.toNat (rank_homology_total_extendScalars e n)

end HomologicalComplex₂
