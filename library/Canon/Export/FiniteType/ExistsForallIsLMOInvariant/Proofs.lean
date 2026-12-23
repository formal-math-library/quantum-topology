/-
Proof of the well-definedness of the LMO invariant of integral homology spheres.
-/
import Canon.Export.FiniteType.ExistsForallIsLMOInvariant.Statements
import Canon.LMO.Universal.Proofs

/-!
# The LMO invariant descends to integral homology spheres: proof

The values form one rational series for each class, and homeomorphic spheres have one class,
both granted by the translation to the older part of the library.
-/

open scoped Manifold

namespace Export

open Jacobi

/-- The LMO invariant is a rational function of the classes of integral homology spheres.

Route: Le, Murakami and Ohtsuki's descent, through `LMO.omegaSeries_universal_proved`, whose map
comes from `Canon.FiniteType.LMO.exists_forall_isLMOInvariant` with surgery presentations from the
Lickorish–Wallace theorem and with Kirby's theorem. The surgery presentations and the slide
invariance are theorems of the library. Homeomorphic spheres have one class by
`Manifold3.HomologySphereClass.otherEquiv`, smoothing of homeomorphisms in dimension three. -/
theorem exists_forall_isLMOValue_iff_proved :
    ∃ Z : Manifold3.HomologySphereClass → Space.Completed ℚ,
      (∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
        LMO.IsValue M z ↔
          z = Space.Completed.baseChange (algebraMap ℚ ℂ) (Z (Quot.mk _ ⟨M, hM⟩))) ∧
      ∀ (M M' : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
        (hM' : Manifold3.IsIntegralHomologySphere (𝓡 3) M'.carrier),
        (∃ f : M.carrier ≃ₜ M'.carrier, M.orientation.HomeomorphPreserves M'.orientation f) →
          Z (Quot.mk _ ⟨M, hM⟩) = Z (Quot.mk _ ⟨M', hM'⟩) := by
  obtain ⟨hv, ⟨Z, hZ⟩, -⟩ := LMO.omegaSeries_universal_proved
  refine ⟨fun c => Z (Finsupp.single c 1), fun M hM z => ⟨fun hz => (hZ M hM z hz).symm, ?_⟩,
    fun M M' hM hM' => ?_⟩
  · rintro rfl
    obtain ⟨z, hz⟩ := hv M hM
    rwa [← hZ M hM z hz] at hz
  · rintro ⟨f, hf⟩
    refine congrArg (fun c => Z (Finsupp.single c 1))
      (Manifold3.HomologySphereClass.otherEquiv.injective (Quot.sound ⟨f, ?_⟩))
    exact (M.orientation.homeomorphPreserves_toOther_iff M'.orientation f).2 hf

end Export
