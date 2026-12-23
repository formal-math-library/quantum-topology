import Canon.Lemmas.RingTheory.SmoothReduced
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smooth morphisms to the spectrum of a field

A scheme smooth over a field is reduced, so a smooth morphism is geometrically reduced.

## Main results

* `AlgebraicGeometry.isReduced_of_smooth`, `AlgebraicGeometry.GeometricallyReduced.of_smooth`.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- A scheme smooth over a field is reduced. -/
theorem isReduced_of_smooth {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [Smooth f] : IsReduced X := by
  refine @isReduced_of_isReduced_stalk _ fun x ↦ ?_
  obtain ⟨V, hV, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  let ψ : K →+* Γ(X, V) :=
    (f.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  have hψ : ψ.Smooth := RingHom.Smooth.respectsIso.right _
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm
    (f.smooth_appLE (isAffineOpen_top _) hV le_top)
  let := ψ.toAlgebra
  have : Algebra.Smooth K Γ(X, V) := hψ
  have := Algebra.Smooth.isReduced_of_field K (S := Γ(X, V))
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : V)
  have := hV.isLocalization_stalk ⟨x, hx⟩
  exact isReduced_localizationPreserves (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _
    inferInstance

/-- A smooth morphism is geometrically reduced. -/
theorem GeometricallyReduced.of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [hf : Smooth f] :
    GeometricallyReduced f :=
  ⟨fun _ _ _ _ _ snd h ↦
    have : Smooth snd := MorphismProperty.of_isPullback h hf
    isReduced_of_smooth snd⟩

end AlgebraicGeometry
