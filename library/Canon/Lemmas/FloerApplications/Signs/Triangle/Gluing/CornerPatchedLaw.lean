/-
The corner patching of the scaled operators of a glued representative.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerAgreement
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerPatching

/-!
# The patching of the law at the middle corner

For long necks the corner patching of the lead field of the glued scaled pair commutes with the
maps of the glued pair, of the scaled strip and of the scaled triangle up to any given error.

## Main results

* `FarFloer.Signs.exists_isPatched_cornerPatching`: the patching is fine.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Orientation (IsTamedPath lead two_lt_four four_ne_top)
open FarFloer.ContactIndependence (cornerRep IsOverTriangle IsTriangleStatic)
open FarFloer.ContactIndependence.TriangleOrientation (glueCorner)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y' y v : X} {r r' : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {φ : WhitneyClass Tβ Tγ y' y}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {R : ℝ}
  {F : FramedTriple (d := d) Tα Tβ Tγ}

/-- **The corner patching is fine** for the scaled operators: one bound for all long necks, and
an error as small as wanted, uniformly in the scaling. -/
theorem exists_isPatched_cornerPatching [T2Space X] (hJ : IsTamedPath Tβ Tγ Jbc)
    (hF : F.ExtendsLocally) (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ)
    (hr' : r'.IsOver φ) (hst : IsTriangleStatic r K Jab Jbc Jac R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r'.frame (s, R) = (cornerRep r K).frame (s, -R)) :
    ∃ c₀ : ℝ, ∀ ε > 0, ∀ᶠ T in atTop, ∀ χ : TriangleClass Tα Tβ Tγ x y' v,
      IsOverTriangle (glueCorner r r' Jbc T) K χ → ∀ τ ∈ Icc (0 : ℝ) 1,
        (cornerPatching (ContactIndependence.frameStructure
            (scaledTriangleRep (glueCorner r r' Jbc T) K τ) (scaledFamily τ K)) T).IsPatched
          (triangleScalingMap (glueCorner r r' Jbc T) K τ)
          (spacedFieldMap (lead r' (FloerAnalysis.Scaling.scaledPath (fun _ _ => τ) Jbc))
            r'.potential)
          (triangleScalingMap r K τ) c₀ ε := by
  obtain ⟨a, T₀, ha, hT₀, hfield⟩ := exists_cornerFields hJ hF hK hr hr' hst hst' hseam
  obtain ⟨c, k, -, -, hpatch⟩ := exists_isPatched_cornerPatchingOn d 4 ha
  refine ⟨c, fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (k / ε)] with T hT hTk χ hχ τ hτ
  have hT10 : 10 ≤ T := hT₀.trans hT
  obtain ⟨hA, hsq, hA₁, hsq₁, hA₂, h₁, h₂⟩ := hfield T hT τ hτ
  rw [cornerPatching_eq hA hsq hT10]
  refine (hpatch T hT10 _ _ _ _ _ _ hA hsq _ _ _
    (fun η => ((hK.scaled hτ).isTriangleField hF
      (hK.isOverTriangle_scaled hχ hτ)).coeFn_triangleFieldMap η)
    (fun η => ((hK.scaled hτ).isTriangleField hF
      (hK.isOverTriangle_scaled hr hτ)).coeFn_triangleFieldMap η)
    (realises_spacedFieldMap ((hJ.scaled hτ).isFredholmField hF.2.1 hr')).2.2
    hA₁ hsq₁ hA₂ h₁ h₂).mono ?_
  rw [div_le_iff₀ (by linarith)]
  rw [div_le_iff₀ hε] at hTk
  linarith

end FarFloer.Signs
