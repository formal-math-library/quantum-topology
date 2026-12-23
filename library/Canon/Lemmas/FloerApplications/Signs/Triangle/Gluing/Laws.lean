/-
The laws of splicing for transported signs of triangles, from their inputs.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Systems
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerLaw
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerLiftStrip
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerLiftTriangle
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerPatchedLaw
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Sides
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Families

/-!
# The laws of splicing

For a system of signs on the triangle the transported signs multiply at the two outer ends, and
at the middle corner, where the scaled maps are patched and both borders stay under the
patching.

## Main results

* `FarFloer.Signs.hasTriangleGlueLaws`: the three laws.
-/

open scoped Manifold ContDiff
open Set Filter HeegaardFloer SingularInstanton
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Orientation (IsTamedPath IsSignSystem lead isSupContinuous_lead
  isContinuousFamily_const continuousOn_coefficients_scaled)
open FarFloer.ContactIndependence
open FarFloer.ContactIndependence.TriangleOrientation (glueCorner)

noncomputable section

namespace FarFloer.Signs

section Manifold

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [T2Space X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {F : FramedTriple (d := d) Tα Tβ Tγ}

/-- **The three laws** for a system of signs. -/
theorem hasTriangleGlueLaws (hF : F.ExtendsLocally) (hs : IsSignSystem s)
    (hsgn : IsTriangleSignSystem s sgn) : HasTriangleGlueLaws s sgn F where
  incoming Jab Jbc Jac x' x y v φ ψ K r' r b' b R hJ hK hr' hr hst' hst hseam hb' hb :=
    exists_triangleOrientationSign_glueIncoming hK hF hs hsgn
      hJ hr' hr hst' hst hseam hb' hb
  outgoing Jab Jbc Jac x y v v' ψ φ K r r' b b' R hJ hK hr hr' hst hst' hseam hb hb' :=
    exists_triangleOrientationSign_glueOutgoing hK hF hs hsgn
      hJ hr hr' hst hst' hseam hb hb'
  corner Jab Jbc Jac x y' y v ψ φ K r r' b b' R hJ hK hr hr' hst hst' hseam hb hb' := by
    obtain ⟨c₀, hP⟩ := exists_isPatched_cornerPatching (x := (x : X)) (y' := (y' : X))
      (v := (v : X)) hJ hF hK hr hr' hst hst' hseam
    obtain ⟨a, T₀, -, -, hfield⟩ := exists_cornerFields hJ hF hK hr hr' hst hst' hseam
    refine exists_triangleOrientationSign_glueCorner hJ hF hs hsgn hK hr hr' hst hst' hseam hP
      (isLifting_cornerPatching_strip (a := a) ((eventually_ge_atTop T₀).mono
        fun T hT τ hτ => ⟨(hfield T hT τ hτ).1, (hfield T hT τ hτ).2.1,
          (hfield T hT τ hτ).2.2.2.2.1, fun p hp h => ((hfield T hT τ hτ).2.2.2.2.2.2 p hp h).1⟩)
        (isSupContinuous_lead (r := fun _ => r') (g := fun _ : ℝ => (0 : ℝ)) continuousOn_const
          (fun _ _ => left_mem_Icc.2 zero_le_one) (fun _ _ => hr') (isContinuousFamily_const hr')
          (fun w => continuousOn_coefficients_scaled (J := fun _ : ℝ => Jbc) (c := fun t => t)
            continuousOn_const (fun _ _ => hJ) continuousOn_id (mapsTo_id _) w) isCompact_Icc)
        fun τ hτ v hv T => cornerVector_lead_mem (hJ.scaled hτ).1 hr' hv T)
      (isLifting_cornerPatching_triangle (a := a) ((eventually_ge_atTop T₀).mono
        fun T hT τ hτ => ⟨(hfield T hT τ hτ).1, (hfield T hT τ hτ).2.1⟩))
      hb hb'

end Manifold

end FarFloer.Signs

end
