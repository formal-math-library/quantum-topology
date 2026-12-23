/-
The scalars embed in the skein algebra of a surface: proof.
-/
import Canon.Export.Skein.InjectiveAlgebraMap.Statements
import Canon.Bridge.Proofs.Export.Skein.SurfaceAlgebra
import Canon.Bridge.Proofs.Skein.InverseInterior
import Canon.Lemmas.Export.Skein.InteriorModule

/-!
# The ground ring of a skein algebra: proof

The free rank one submodule spanned by the empty link of an oriented surface, which may have a
boundary.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

attribute [local instance 2000] ContMDiffAdd.toIsManifold

/-- Route: for a surface without boundary the result is the older theorem
`Canon.SkeinAlgebra.injective_algebraMap`, deduced there from the basis of multicurves, carried
over by `Export.injective_algebraMap_skeinModule` along the isomorphism
`Skein.OtherBridge.skeinAlgebraEquiv`.  Departure: a surface with boundary is reduced to its
interior by `Export.bijective_inclOpens_of_interior_subset`, as framed links of bands, their
isotopies and the balls of the relations stay in the interior. -/
theorem injective_algebraMap_skeinAlgebra_proved {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [T2Space F]
    [SecondCountableTopology F] [ChartedSpace H F] [IsManifold I ∞ F]
    (hF : Module.finrank ℝ E = 2) (o : Manifold.Orientation I F)
    (R : Type*) [CommRing R] (A : Rˣ) :
    Function.Injective (algebraMap R (Skein.SkeinModule (Skein.thickenedOrientation o) R A)) ∧
      (∀ r : R, algebraMap R (Skein.SkeinModule (Skein.thickenedOrientation o) R A) r =
        r • Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A ∅) ∧
      ∀ r : R, r • Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A ∅ = 0 → r = 0 := by
  have halg : ∀ r : R, algebraMap R (Skein.SkeinModule (Skein.thickenedOrientation o) R A) r =
      r • Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A ∅ := fun r =>
    Algebra.algebraMap_eq_smul_one r
  have hzero : ∀ r : R,
      r • Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A ∅ = 0 → r = 0 := by
    intro r hr
    let U := Skein.OtherBridge.interiorPart I F
    refine injective_algebraMap_skeinModule (o.restrictOpens U) hF R A
      ((bijective_inclOpens_of_interior_subset o R A (U := U) subset_rfl).1 ?_)
    rw [AlgHom.commutes, map_zero, map_zero]
    exact (halg r).trans hr
  exact ⟨(injective_iff_map_eq_zero _).2 fun r hr => hzero r ((halg r).symm.trans hr), halg, hzero⟩

end Export
