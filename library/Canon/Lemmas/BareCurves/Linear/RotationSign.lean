/-
The sign of a curve along a rotation of its normal planes exists.
-/
import Canon.Lemmas.BareCurves.Linear.BorderSign

/-!
# Existence of the sign along a rotation

Where the normal operator of a curve is bijective, the curve has a sign along every rotation of its
normal planes that keeps the boundary condition.

## Main result

* `BareCurves.exists_hasRotationSign`: **the sign exists**.
-/

open Manifold Set SkeinCount SingularInstanton
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  [CompactSpace S] {I : S → E →L[ℝ] E}

/-- **The sign exists.**  A curve whose normal operator is bijective has a sign along each rotation
that keeps the boundary condition. -/
theorem exists_hasRotationSign (hu : IsBorderedCurve J i u) (hI : IsBoundaryRotation J i u I)
    (hb : Border.IsFraming (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ :
        Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E))
      (normalOperator J u I 0) (normalSections u i I) (normalForms J u I) (pointForms S E)) :
    ∃ σ : ℤˣ, HasRotationSign J i u I σ := by
  obtain ⟨σ, h⟩ := exists_hasBorderSign hu hI (b := noBorder) (((transportSign_normalForms_iff hu
    hI.1 (b' := noBorder) (fun j => j.elim0) fun j => j.elim0).1 0 (left_mem_Icc.2 zero_le_one)).1
      hb)
  exact ⟨σ, (hasRotationSign_iff hu hI).2 h⟩

end BareCurves

end
