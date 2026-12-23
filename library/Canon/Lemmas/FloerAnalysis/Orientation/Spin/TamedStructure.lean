/-
Coherent orientations for tamed paths from one for the complex structure.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.TamedGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.TamedReframe
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.TamedSphereSum

/-!
# Coherent orientations for tamed paths

Between two straight subsets a coherent orientation for the complex structure is carried along the
scaled paths to one for every set of tamed paths.

## Main results

* `FloerAnalysis.Orientation.exists_orientation_of_complexPath`: the coherent orientation for the
  tamed paths.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton SeidelSmith

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {P : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- **A coherent orientation for the complex structure** is carried along the scaled paths to one
for every set of tamed paths. -/
theorem exists_orientation_of_complexPath (hT : IsStraightPair (d := d) Tα Tβ)
    (hP : ∀ J ∈ P, IsTamedPath Tα Tβ J) (o : CoherentOrientation {complexPath d X} Tα Tβ) :
    ∃ o' : CoherentOrientation P Tα Tβ,
      ∀ {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} {J} {r : StripRep d X}
        {f b : StripBorder d} {σ : ℤ}, J ∈ P → r.IsOver φ →
        f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
          (stripForms d) →
        TransportSign (scalingOperator r J) (stripSections d) (stripTargets d) (stripForms d) f b
          σ → o'.sign φ J r b = σ * o.sign φ (complexPath d X) r f :=
  ⟨{  sign := fun _ _ φ J r b => tamedSign o φ J r b
      sign_eq_one_or := fun _ _ _ J _ _ hJ hr hb => tamedSign_eq_one_or hT (hP J hJ) hr hb
      sign_mul_relSign := fun _ _ _ J _ _ _ hJ hr hb hb' =>
        tamedSign_mul_relSign hT (hP J hJ) hr hb hb'
      sign_transport := fun _ _ _ _ _ _ _ _ hJr hJc hc hb hb' hσ =>
        tamedSign_transport hT (fun τ hτ => ⟨hP _ (hJr τ hτ).1, (hJr τ hτ).2⟩) hJc hc hb hb' hσ
      sign_reframe := fun _ _ _ J _ _ _ hJ hr hq hm hop hb =>
        tamedSign_reframe hT (hP J hJ) hr hq hm hop hb
      sign_glue := fun _ _ _ _ _ J _ _ _ _ _ hJ hr hr' hst hst' hseam hb hb' =>
        exists_tamedSign_glue hT (hP J hJ) hr hr' hst hst' hseam hb hb'
      sign_sphereSum := fun _ _ _ _ J _ _ _ _ _ _ _ _ hJ hr hr' hS hQ hb hb' =>
        tamedSign_sphereSum hT (hP J hJ) hr hr' hS hQ hb hb' },
    fun hJ hr hf hσ => tamedSign_eq hT (hP _ hJ) hr hf hσ⟩

end FloerAnalysis.Orientation
