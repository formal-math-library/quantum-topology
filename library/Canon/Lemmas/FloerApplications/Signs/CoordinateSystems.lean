/-
Systems of orientations given by the coordinate fields of the circles.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateFrames
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockSignSystem
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio

/-!
# Coordinate systems of orientations

The torus of a family of circles is a product of circles, so that its tangent bundle is trivialised
by the velocities.  Frames of the two tori that are homotopic to constant combinations of these
fields orient the discs; the systems of orientations that arise so, up to signs at the generators,
are called coordinate systems.  Neither the signs of the operators nor the frames are fixed, nor the
parametrisations of the circles.

## Main definitions

* `FarFloer.Signs.IsCoordinateSystem`: the systems of orientations of such frames.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- A system of orientations of the discs between two tori is a *coordinate system*: up to signs at
the generators it is that of coordinate frames of the two tori. -/
def IsCoordinateSystem {T T' : Set (SymmetricProductSpace S d)}
    (o : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
      IsTamedPath T T' J} T T') : Prop :=
  ∃ (sgn : (Fin d → ℝ) → (Fin d → ℝ) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
      StripBorder d → ℤ) (hsys : IsSignSystem sgn) (hins : IsNormalised sgn)
    (F : FramedTori (d := d) T T') (hF : F.ExtendsLocally) (μ : ↥(T ∩ T') → ℤˣ),
    IsCoordinateFrame T F.frameα ∧ IsCoordinateFrame T' F.frameβ ∧
      ∀ (x y : ↥(T ∩ T')) (φ : WhitneyClass T T' (x : SymmetricProductSpace S d) y),
        HasSignRatio (orientationOfSigns hsys hins hF fun _ h => h) o φ (μ x * μ y)

/-- A system that differs from a coordinate system by signs at the generators is one. -/
theorem IsCoordinateSystem.of_hasSignRatio {T T' : Set (SymmetricProductSpace S d)}
    {o o' : CoherentOrientation
      {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) | IsTamedPath T T' J} T T'}
    (h : IsCoordinateSystem o) (ε : ↥(T ∩ T') → ℤˣ)
    (hε : ∀ (x y : ↥(T ∩ T')) (φ : WhitneyClass T T' (x : SymmetricProductSpace S d) y),
      HasSignRatio o o' φ (ε x * ε y)) : IsCoordinateSystem o' := by
  obtain ⟨sgn, hsys, hins, F, hF, μ, hα, hβ, hμ⟩ := h
  refine ⟨sgn, hsys, hins, F, hF, μ * ε, hα, hβ, fun x y φ J r hJ hr b hb => ?_⟩
  rw [hε x y φ J r hJ hr b hb, hμ x y φ J r hJ hr b hb, ← mul_assoc, ← Units.val_mul,
    mul_mul_mul_comm, mul_comm (ε x), mul_comm (ε y), Pi.mul_apply, Pi.mul_apply]

/-- The system of coordinate frames is a coordinate system. -/
theorem isCoordinateSystem_orientationOfSigns {T T' : Set (SymmetricProductSpace S d)}
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
      StripBorder d → ℤ} (hsys : IsSignSystem sgn) (hins : IsNormalised sgn)
    {F : FramedTori (d := d) T T'} (hF : F.ExtendsLocally) (hα : IsCoordinateFrame T F.frameα)
    (hβ : IsCoordinateFrame T' F.frameβ) :
    IsCoordinateSystem (orientationOfSigns hsys hins hF fun _ h => h) :=
  ⟨sgn, hsys, hins, F, hF, 1, hα, hβ, fun _ _ _ _ _ _ _ _ _ => (one_mul _).symm⟩

end FarFloer.Signs

end
