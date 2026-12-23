/-
The area of holomorphic maps is positive on open sets.
-/
import Canon.Lemmas.BareCurves.ImmersedArea
import Canon.Lemmas.BareCurves.ImmersedPoints

/-!
# The area of holomorphic maps

The almost complex structures may depend on the point of the surface.

## Main result

* `BareCurves.measure_pos_of_isHolomorphic`: the area of a holomorphic bare map is positive on open
  sets.
-/

open Manifold MeasureTheory Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **The area of a holomorphic bare map** is positive on open sets. -/
theorem measure_pos_of_isHolomorphic {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {u : BareMap L}
    {J' : u.carrier → EndoField E X}
    (hJ' : ∀ p (v : TangentSpace 𝓘(ℝ, E) (u.toFun p)), J' p _ (J' p _ v) = -v)
    (hJ'' : ContMDiff (𝓡∂ 2) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun p : u.carrier => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E)
        (u.toFun p) (J' p (u.toFun p)))
    (hu : u.IsHolomorphic J')
    (hσ : ∀ p (v : TangentSpace 𝓘(ℝ, E) (u.toFun p)), v ≠ 0 →
      0 < σ.toFun (u.toFun p) ![v, J' p (u.toFun p) v])
    {μ : Measure u.carrier} (hμ : IsAreaMeasure u σ μ) {O : Set u.carrier} (hO : IsOpen O)
    (hO' : O.Nonempty) : 0 < μ O := by
  let a (p : u.carrier) : TangentSpace 𝓘(ℝ, E) (u.toFun p) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))
  have h1 (p : u.carrier) : areaDensity σ u p = σ.toFun (u.toFun p) ![a p, J' p _ (a p)] :=
    congrArg (σ.toFun (u.toFun p)) <| funext fun i => by fin_cases i; exacts [rfl, hu.2 p]
  obtain ⟨q, hq, -, hq'⟩ := exists_mem_interior_injective hJ' hJ'' hu hO hO'
  refine hμ.measure_pos hu.1 (fun p => ?_) hO hq ?_
  · rcases eq_or_ne (a p) 0 with h | h
    · exact h1 p ▸ ((σ.toFun (u.toFun p)).map_coord_zero 0 h).ge
    · exact h1 p ▸ (hσ p _ h).le
  · exact h1 q ▸ hσ q _ ((map_ne_zero_iff (curveDeriv (E := E) u.toFun q) hq').2 (by simp))

end BareCurves
