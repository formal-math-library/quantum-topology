/-
The signs of near rigid triangles of near structures.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.NearSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.RigidTriangle

/-!
# Near rigid triangles have the same sign

In a family of structures over the triangle whose coefficients in a chart family are smooth in the
parameters, also where the paths of the structures at the vertices move, the rigid triangles near a
rigid triangle have its sign.

## Main results

* `FarFloer.Signs.triangleSign_eq_sign`: the sign as that of the border without vectors and forms.
* `FarFloer.Signs.eventually_triangleSign_eq`: near triangles.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation (bordered)
open FarFloer.ContactIndependence (triangleSections TriangleOrientation)

noncomputable section

namespace FarFloer.Signs

/-- A bordered extension by no vector and no form is bijective exactly when the operator is. -/
theorem bijective_bordered_zero_iff {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : W →L[ℝ] E} (e : Fin 0 → E)
    (ℓ : Fin 0 → W →L[ℝ] ℝ) (M : Matrix (Fin 0) (Fin 0) ℝ) :
    Function.Bijective (bordered L e ℓ M) ↔ Function.Bijective L := by
  have h : ⇑(bordered L e ℓ M) = (Equiv.prodUnique E (Fin 0 → ℝ)).symm ∘ L ∘
      Equiv.prodUnique W (Fin 0 → ℝ) := funext fun x => by
    rw [FloerAnalysis.Orientation.bordered_apply]
    exact Prod.ext (by simp) (Subsingleton.elim _ _)
  rw [h, Equiv.comp_bijective, Equiv.bijective_comp]

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v}
  {u : C(closedBall (0 : ℂ) 1, X)} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : Punctured.PuncturedSections d isSpaced_zero p}
  (hp : 2 < p) (hp' : p ≠ ⊤) (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R)
  (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
include hp hp' hc hξ

/-- **The sign of a rigid triangle** is that of the border with no vector and no form, for the
representative of its section in any chart family. -/
theorem triangleSign_eq_sign {Jab' Jbc' Jac' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab' Jbc' Jac' K) (hK : K ∈ 𝒦)
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)
    (hgood : Punctured.rep ξ ∈ triangleSections d ∧ triangleEquation (p := p) Φ K ξ = 0)
    (hb : Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ K) ξ)) :
    o.triangleSign K ψ u = o.sign ψ K (triangleRep Φ K (Punctured.rep ξ))
      ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ := by
  obtain ⟨hW, hψ, -⟩ := id hu
  have hsm := exists_norm_rep_le_of_isTriangleSection hc hξ
  obtain ⟨r, hr, hle⟩ := id hsm
  refine o.triangleSign_eq ⟨hK, hu, triangleRep Φ K (Punctured.rep ξ), _,
    hψ ▸ isOverTriangle_of_section hS hp hp' hc hW hξ hgood.1 hr fun q _ => hle q, fun q hq => ?_,
    isTriangleLinearization_of_zero hc hS hp hp' hgood.1 hsm hgood.2, rfl, rfl,
    isFraming_of_bijOn (bijOn_triangleRep_of_bijective hS hp hp' hc hgood.1 hsm hb), rfl⟩
  have h := hξ.2 q hq
  rw [Orientation.stripPoint_eq_stripMap]
  exact h.symm

/-- **Near rigid triangles have the same sign.** -/
theorem eventually_triangleSign_eq {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {U : Set P} {H : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {R' : ℝ}
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} U ρ R' (triangleLead Φ H) (triangleZero Φ H))
    (hH : ContinuousOn H U) (hK : ∀ c ∈ U, H c ∈ 𝒦 ∧ ∃ Jab Jbc Jac,
      IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac (H c)) {c₀ : P} (hc₀ : c₀ ∈ U)
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (H c₀) ψ)
    (hgood : Punctured.rep ξ ∈ triangleSections d ∧ triangleEquation (p := p) Φ (H c₀) ξ = 0)
    (hb : Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ (H c₀)) ξ)) :
    ∀ᶠ z in 𝓝 (c₀, ξ), Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ (H z.1)) z.2) ∧
      ∀ w ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (H z.1) ψ,
        IsTriangleSection Φ ρ (Punctured.rep z.2) w → Punctured.rep z.2 ∈ triangleSections d →
          triangleEquation (p := p) Φ (H z.1) z.2 = 0 →
            o.triangleSign (H z.1) ψ w = o.triangleSign (H c₀) ψ u := by
  obtain ⟨hW, hψ, -⟩ := id hu
  have hsm := exists_norm_rep_le_of_isTriangleSection hc hξ
  have h := eventually_sign_eq o.toTriangleDeterminantOrientation hp hp' x.2 y.2 v.2 hc hab hH hK hW
    hξ (z₀ := (c₀, ξ)) hc₀ hgood.1 hsm (e := fun _ => Fin.elim0) (ε := fun _ => Fin.elim0)
    (Q := fun _ => Fin.elim0) (M := (0 : Matrix (Fin 0) (Fin 0) ℝ)) (ℓ := Fin.elim0)
    (Eventually.of_forall fun _ _ j => j.elim0) (Eventually.of_forall fun _ => continuousAt_const)
    (fun i => i.elim0) (fun i => i.elim0) ((bijective_bordered_zero_iff _ _ _).2 hb)
  filter_upwards [h, (hab.isOpen.preimage continuous_fst).mem_nhds hc₀] with z ⟨hzb, hzs⟩ hzU
  have hzb' := (bijective_bordered_zero_iff _ _ _).1 hzb
  refine ⟨hzb', fun w hw hζ hf h0 => ?_⟩
  obtain ⟨hz𝒦, _, _, _, hS⟩ := hK z.1 hzU
  obtain ⟨h𝒦, _, _, _, hS₀⟩ := hK c₀ hc₀
  rw [triangleSign_eq_sign o hp hp' hc hζ hS hz𝒦 hw ⟨hf, h0⟩ hzb',
    triangleSign_eq_sign o hp hp' hc hξ hS₀ h𝒦 hu hgood hb]
  have h' := hzs hf
  rw [hψ] at h'
  exact h'

end FarFloer.Signs
