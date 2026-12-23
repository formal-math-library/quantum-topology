/-
A smooth projective curve whose surface is a given quotient of the half-plane.
-/
import Canon.Lemmas.Checks.AlgebraicCurves.Places
import Canon.Lemmas.Checks.SmoothProjectiveModel
import Canon.Lemmas.FurtherProofs.LaszloLoops.FuchsianQuotient
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.Points

/-!
# Compact Riemann surfaces are algebraic

A compact connected Riemann surface is the surface of the points of a smooth projective curve, that
of its field of meromorphic functions.  So the quotient of the half-plane by the conjugate of a
marking is the surface of such a curve.

## Main results

* `Checks.AlgebraicCurves.exists_bijective_surface`: the curve of a compact Riemann surface.
* `Checks.AlgebraicCurves.exists_isUniformisation`: the curve of a point of Teichmüller space.
-/

open CategoryTheory AlgebraicGeometry CurveField.Complex ClassicalLanglands FlatConnection
open LaszloLoops QuantumRep.SUn StackVerlinde.Bridge StableMappingClass.Moduli
open scoped Manifold MatrixGroups

namespace Checks.AlgebraicCurves

/-- **Every compact connected Riemann surface is algebraic.** -/
theorem exists_bijective_surface (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] :
    ∃ (X : Over (Spec (CommRingCat.of ℂ))) (_ : IsSmoothProjectiveCurve X.hom)
      (F : S → Surface (RationalFunctions X)), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ F.Bijective := by
  obtain ⟨X, _, f, hf, ⟨e⟩⟩ := SmoothModel.exists_isSmoothProjectiveCurve ℂ (FunctionField S)
  have : IsSmoothProjectiveCurve (Over.mk f).hom := hf
  exact ⟨Over.mk f, hf, toSurface (K := RationalFunctions (Over.mk f)) e,
    mdifferentiable_toSurface _, toSurface_injective _, toSurface_surjective _⟩

/-- **The curve of a point of Teichmüller space**, covered by the half-plane. -/
theorem exists_isUniformisation {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) :
    ∃ (X : Over (Spec (CommRingCat.of ℂ))) (_ : IsSmoothProjectiveCurve X.hom)
      (P : ℂ → Surface (RationalFunctions X)), IsUniformisation (mirrorMarking h) P := by
  obtain ⟨S, _, _, P, _, _, _, hP⟩ := exists_isUniformisation_mirrorMarking hg hh
  obtain ⟨X, hX, F, h1, h2, h3⟩ := exists_bijective_surface S
  refine ⟨X, hX, F ∘ P, fun z => (h1 _).comp _ (hP.mdifferentiableAt z), fun z => ?_, fun y => ?_,
    fun z z' => h2.eq_iff.trans (hP.eq_iff z z')⟩
  · obtain ⟨U, hU, h⟩ := hP.injOn z
    exact ⟨U, hU, h2.comp_injOn h⟩
  · obtain ⟨s, rfl⟩ := h3 y
    obtain ⟨z, rfl⟩ := hP.surjective s
    exact ⟨z, rfl⟩

end Checks.AlgebraicCurves
