/-
A coherent orientation for a tamed path comes from one for the complex structure.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ComplexGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ComplexReframe
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ComplexSphereSum

/-!
# Coherent orientations at the complex structure

Between two straight subsets every coherent orientation for a tamed path is carried from one for
the complex structure along the scaled paths.

## Main results

* `FloerAnalysis.Orientation.exists_orientation_complexPath`: the coherent orientation at the
  complex structure.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton SeidelSmith

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **A coherent orientation for a tamed path** is carried from one for the complex structure along
the scaled paths. -/
theorem exists_orientation_complexPath (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (o : CoherentOrientation {J} Tα Tβ) :
    ∃ o' : CoherentOrientation {complexPath d X} Tα Tβ,
      ∀ {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} {r : StripRep d X}
        {f b : StripBorder d} {σ : ℤ}, r.IsOver φ →
        f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
          (stripForms d) →
        b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
        TransportSign (scalingOperator r J) (stripSections d) (stripTargets d) (stripForms d) f b
          σ → o.sign φ J r b = σ * o'.sign φ (complexPath d X) r f := by
  refine ⟨{
    sign := fun _ _ φ _ r f => unscaledSign o φ r f
    sign_eq_one_or := ?_
    sign_mul_relSign := ?_
    sign_transport := ?_
    sign_reframe := ?_
    sign_glue := ?_
    sign_sphereSum := ?_ }, ?_⟩
  · rintro x y φ _ r b rfl hr hb
    exact unscaledSign_eq_one_or hT hJ hr hb
  · rintro x y φ _ r b b' rfl hr hb hb'
    exact unscaledSign_mul_relSign hT hJ hr hb hb'
  · intro x y φ K r b b' σ hr _ hc hb hb' hσ
    have hK : ∀ τ ∈ Icc (0 : ℝ) 1, K τ = complexPath d X := fun τ hτ => (hr τ hτ).1
    rw [hK 0 (left_mem_Icc.2 zero_le_one)] at hb
    rw [hK 1 (right_mem_Icc.2 zero_le_one)] at hb'
    exact unscaledSign_transport hT hJ (fun τ hτ => (hr τ hτ).2) hc hb hb'
      (transportSign_congr (fun τ hτ u _ => by rw [hK τ hτ]) hσ)
  · rintro x y φ _ r q b rfl hr hq hm hop hb
    exact unscaledSign_reframe hT hJ hr hq hm hop hb
  · rintro x y z φ φ' _ r r' b b' R rfl hr hr' hs hs' hseam hb hb'
    exact exists_unscaledSign_glue hT hJ hr hr' hs hs' hseam hb hb'
  · rintro x y φ φ' _ r r' b n M p v Q rfl hr hr' hS hQ hb hb'
    exact unscaledSign_sphereSum hT hJ hr hr' hQ hS hb hb'
  · intro x y φ r f b σ hr hf hb hσ
    have hu := Int.isUnit_iff.1 (TransportSign.isUnit (U0 := sectionSubmodule d)
      (T0 := targetSubmodule d) (fun t ht => isLinearMap_scalingOperator hT hJ hr ht) hσ
      (by rwa [scalingOperator_zero]) (by rwa [hJ.scalingOperator_one]))
    show _ = σ * unscaledSign o φ r f
    rw [unscaledSign_eq hT hJ hr hb hσ]
    rcases hu with e | e <;> simp [e]

end FloerAnalysis.Orientation
