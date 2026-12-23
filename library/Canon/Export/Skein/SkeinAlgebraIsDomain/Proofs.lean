/-
The skein algebra of a surface of finite type is a domain: proof.
-/
import Canon.Export.Skein.SkeinAlgebraIsDomain.Statements
import Canon.Bridge.Proofs.Export.Skein.SurfaceAlgebra
import Canon.Bridge.Proofs.Skein.InverseInterior
import Canon.Lemmas.Export.Skein.InteriorModule

/-!
# Skein algebras without zero divisors: proof

The interior of the surface is a closed surface with finitely many points removed, and it has the
same skein algebra.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

attribute [local instance 2000] ContMDiffAdd.toIsManifold

/-- Route: the theorem `Canon.IsFiniteTypeSurface.isDomain_skeinAlgebra` (leading terms in
the basis of multicurves), carried over to the interior by `Export.isDomain_skeinModule` along
`Skein.OtherBridge.skeinAlgebraEquiv` and `Surface.IsOfType.isFiniteTypeSurface`.  Departure: the
surface itself, which may have a boundary, has the skein algebra of its interior by
`Export.bijective_inclOpens_of_interior_subset`. -/
theorem IsFiniteTypeSurface.isDomain_skeinAlgebra_proved {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold I ∞ F] [T2Space F] (o : Manifold.Orientation I F)
    (_hE : Module.finrank ℝ E = 2) {g p : ℕ} (hF : Surface.IsOfType (I.interior F) g 0 p)
    (R : Type*) [CommRing R] [IsDomain R] (A : Rˣ) :
    IsDomain (Skein.SkeinModule (Skein.thickenedOrientation o) R A) := by
  let U := Skein.OtherBridge.interiorPart I F
  have h := bijective_inclOpens_of_interior_subset o R A (U := U) subset_rfl
  have := isDomain_skeinModule (o.restrictOpens U) hF R A
  exact (AlgEquiv.ofBijective _ h).symm.toMulEquiv.isDomain _

end Export
