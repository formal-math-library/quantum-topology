/-
Families of framed strips with one operator keep the sign of a framing.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerApplications.Taubes.ConstantTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FieldOperator
import Canon.Lemmas.InstantonFloer.JoinedBorders

/-!
# Families with a constant operator

In a frame that is complex linear for the almost complex structures the operator of a strip is
`∂/∂s + i ∂/∂t + S`, whatever the strip and the frame are.  So a homotopy of framed strips does not
change the operator, nor does a sphere along which the frame extends, and a coherent system of
orientations gives every framing the same sign before and after.

## Main results

* `FloerAnalysis.Orientation.operator_eq_modelOperator_of_lead`: the operator in a complex frame.
* `FloerAnalysis.Orientation.sign_eq_of_family`: homotopies.
* `FloerAnalysis.Orientation.sign_eq_of_isSphereSum`: spheres.
-/

open Set HeegaardFloer SingularInstanton
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- In a frame that is complex linear for the almost complex structures the operator of a strip is
`∂/∂s + i ∂/∂t + S`. -/
theorem operator_eq_modelOperator_of_lead {r : StripRep d X}
    (hr : ∀ q ∈ HeegaardFloer.strip, lead r J q = Gauge.mulI d) :
    r.operator J = modelOperator r.potential := by
  rw [operator_eq_fieldOperator]
  funext ξ q
  by_cases hq : q ∈ HeegaardFloer.strip
  · rw [modelOperator, fieldOperator_apply _ _ ξ hq, fieldOperator_apply _ _ ξ hq, hr q hq]
  · rw [modelOperator, fieldOperator_of_notMem _ _ ξ hq, fieldOperator_of_notMem _ _ ξ hq]

variable (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
  {φ φ' : WhitneyClass Tα Tβ (x : X) y}

/-- **Homotopies of framed strips with one operator** keep the sign of a framing. -/
theorem sign_eq_of_family (hJ : J ∈ 𝒥) {r : ℝ → StripRep d X}
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ) (hc : StripRep.IsContinuousFamily r (x : X) y)
    (hop : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).operator J = (r 0).operator J) {b : StripBorder d}
    (hb : b.IsFraming ((r 0).operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    o.sign φ J (r 1) b = o.sign φ J (r 0) b := by
  have h1 := hop 1 (right_mem_Icc.2 zero_le_one)
  have hl := isLinearMap_operator (r 0) J
  have hσ : TransportSign (fun τ => (r τ).operator J) (stripSections d) (stripTargets d)
      (stripForms d) b b 1 := by
    refine transportSign_congr (fun τ hτ u _ => congrFun (hop τ hτ).symm u) ?_
    have h := FarFloer.Taubes.transportSign_const (T0 := targetSubmodule d) hl (b := b) hb
    have e : relSign ((r 0).operator J) (sectionSubmodule d : Set _) (targetSubmodule d : Set _)
        (stripForms d) b b = 1 :=
      relSign_self hb (sectionSubmodule d).zero_mem (targetSubmodule d).zero_mem hl.map_zero
    exact e ▸ h
  simpa using o.sign_transport φ (fun _ => J) r b b 1 (fun τ hτ => ⟨hJ, hr τ hτ⟩)
    continuousOn_const hc hb (h1 ▸ hb) hσ

/-- A border with an empty sum of spheres. -/
theorem sphereSumBorder_one (b : StripBorder d) (p : Fin 0 → ℝ × ℝ)
    (v : Fin 0 → (Fin d → ℂ) →L[ℝ] ℂ) :
    StripRep.sphereSumBorder b (fun _ => 1) b.Q p v = b :=
  Border.append_of_level_zero b ⟨rfl, rfl⟩

/-- **Spheres along which a frame extends** keep the sign of a framing. -/
theorem sign_eq_of_isSphereSum (hJ : J ∈ 𝒥) {r r' : StripRep d X} (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') {p : Fin 0 → ℝ × ℝ} {v : Fin 0 → (Fin d → ℂ) →L[ℝ] ℂ}
    (h : r.IsSphereSum J r' (fun _ => 1) p v) (hop : r'.operator J = r.operator J)
    {b : StripBorder d}
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    o.sign φ' J r' b = o.sign φ J r b := by
  have h1 := sphereSumBorder_one b p v
  have h2 := o.sign_sphereSum φ φ' J r r' b 0 (fun _ => 1) p v b.Q hJ hr hr' h (fun _ _ => rfl) hb
    (by rwa [h1, hop])
  rwa [h1] at h2

end FloerAnalysis.Orientation
