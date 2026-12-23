import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups
import Canon.Lemmas.FurtherTheory.StolzTeichner.SphereOrthogonalRing

/-!
# The sphere spectrum and the identity of the circle

The sphere spectrum is an orthogonal ring spectrum with continuous products, and the identity of the
circle is a based map to its level one.

## Main definitions

* `ComplementaryLemmas.sphereRing`: the sphere spectrum as an orthogonal ring spectrum.
* `ComplementaryLemmas.circleLoop`: the identity of the circle.
-/

noncomputable section

namespace ComplementaryLemmas

/-- The sphere spectrum as an orthogonal ring spectrum. -/
def sphereRing : OrthogonalRingSpectrum.{0} where
  toMatrixGroupSpectrum := MatrixGroupSpectrum.sphere ℝ
  μ := FurtherTheory.sphereOrthogonalRing.μ
  ι := FurtherTheory.sphereOrthogonalRing.ι
  continuous_μ := (MatrixGroupSpectrum.sphere ℝ).continuous_σ
  μ_base := FurtherTheory.sphereOrthogonalRing.μ_base
  μ_equivariant := FurtherTheory.sphereOrthogonalRing.μ_equivariant
  μ_assoc := FurtherTheory.sphereOrthogonalRing.μ_assoc
  μ_unit := FurtherTheory.sphereOrthogonalRing.μ_unit
  σ_eq_μ := FurtherTheory.sphereOrthogonalRing.σ_eq_μ
  central := FurtherTheory.sphereOrthogonalRing.central

/-- The identity of the circle, as a based map to level one of the sphere spectrum. -/
def circleLoop : GenLoop (Fin 1) (sphereRing.X 1) (sphereRing.base 1) :=
  ⟨⟨fun s => SymmetricSpectrum.circleCoord.1 (s 0),
    SymmetricSpectrum.circleCoord.1.continuous.comp (continuous_apply 0)⟩, by
    rintro s ⟨i, hi⟩
    obtain rfl := Subsingleton.elim 0 i
    obtain h | h := hi
    · exact (congrArg SymmetricSpectrum.circleCoord.1 h).trans SymmetricSpectrum.circleCoord.2.1
    · exact (congrArg SymmetricSpectrum.circleCoord.1 h).trans SymmetricSpectrum.circleCoord.2.2⟩

/-- The identity of the circle takes all values. -/
theorem surjective_circleLoop : Function.Surjective circleLoop := by
  intro w
  obtain ⟨z, rfl⟩ := OnePoint.circleHomeomorph.surjective w
  obtain ⟨z, rfl⟩ := Quotient.exists_rep z
  refine ⟨fun _ => unitInterval.symm (stdSimplexHomeomorphUnitInterval z), ?_⟩
  change OnePoint.circleHomeomorph (Quotient.mk _ (stdSimplexHomeomorphUnitInterval.symm
    (unitInterval.symm (unitInterval.symm _)))) = _
  rw [unitInterval.symm_symm, Homeomorph.symm_apply_apply]

end ComplementaryLemmas
