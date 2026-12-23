/-
The representatives of a continuous family moved to the family `i`.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ScaledContinuity
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Settle

/-!
# Continuous families at the family `i`

A continuous family of representatives of tamed families, moved with the scaling of the families to
the family `i`, is again continuous: far out at the outer ends nothing moves, deep in the middle
corner the potential in its coordinates stays, and the structures settle there.

## Main results

* `FarFloer.Signs.isContinuousTriangleFamily_scaled_zero`: the family at `i`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerRep IsOverTriangle
  IsContinuousTriangleFamily HasUniformStructure)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}
  {r : ℝ → StripRep d X} {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- **The family at `i`.**  The representatives of a continuous family moved with the scalings to
the family `i` form a continuous family. -/
theorem isContinuousTriangleFamily_scaled_zero
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsTamedTriangleFamily Tα Tβ Tγ (K τ) ∧ IsOverTriangle (r τ) (K τ) ψ)
    (hKc : ∀ x₀ : X, ContinuousOn
      (fun a : ℝ × ((ℝ × ℝ) × (Fin d → ℂ)) =>
        coefficients (fun _ => K a.1 (stripPoint a.2.1)) x₀ (0, a.2.2))
      (Icc 0 1 ×ˢ (triangleStrip ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (hc : IsContinuousTriangleFamily r K x y v) :
    IsContinuousTriangleFamily (fun τ => scaledTriangleRep (r τ) (K τ) 0)
      (fun _ => scaledFamily 0 (K 0)) x y v := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hJ := continuousOn_frameStructure_scaledFamily hr hKc hc
  obtain ⟨hs, hsc⟩ := exists_settling_frameStructure_scaledFamily hr hKc hc
  obtain ⟨hf, hB, hx, hv, hy, -, -, -⟩ := hc
  -- the potential
  have hline : ∀ c ∈ Icc (0 : ℝ) 1, ContinuousOn (fun a : ℝ × (ℝ × ℝ) =>
      ContactIndependence.frameStructure (r a.1) (scaledFamily c (K a.1)) a.2)
      (Icc 0 1 ×ˢ triangleStrip) := fun c hc =>
    hJ.comp (f := fun a : ℝ × (ℝ × ℝ) => ((a.1, c), a.2)) (by fun_prop)
      fun a ha => ⟨⟨ha.1, hc⟩, ha.2⟩
  have hpot : ContinuousOn (fun a : ℝ × (ℝ × ℝ) =>
      (scaledTriangleRep (r a.1) (K a.1) 0).potential a.2) (Icc 0 1 ×ˢ triangleStrip) :=
    continuousOn_scaledTriangleRep_potential (t := fun _ => (0 : ℝ)) hB
      ((hline 1 (right_mem_Icc.2 zero_le_one)).congr fun a ha =>
        ((hr a.1 ha.1).1.frameStructure_scaled_one _ ha.2).symm) (hline 0 m0)
  -- an outer end
  have hout : ∀ {z : X} {σ : ℤˣ}, StripRep.HasUniformEnd r z σ →
      StripRep.HasUniformEnd (fun τ => scaledTriangleRep (r τ) (K τ) 0) z σ :=
      fun {z σ} h ε hε => by
    obtain ⟨R, hR⟩ := h ε hε
    refine ⟨max R 1, fun τ hτ s hs t t' ht ht' => ?_⟩
    have e : ∀ {u : ℝ}, max R 1 ≤ ((σ : ℤ) : ℝ) * u →
        (scaledTriangleRep (r τ) (K τ) 0).potential (s, u) = (r τ).potential (s, u) :=
        fun {u} hu => by
      refine scaledTriangleRep_potential_of_le (neg_one_le_snd_cornerCoordinate ?_)
      have h1 := (le_max_right R 1).trans hu
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h1 <;>
        first | exact h1.trans (le_abs_self _) | exact le_abs.2 (Or.inr (by linarith))
    obtain ⟨h₁, h₂, h₃, h₄⟩ :=
      hR τ hτ s hs t t' ((le_max_left _ _).trans ht) ((le_max_left _ _).trans ht')
    exact ⟨h₁, h₂, h₃, by rw [e ht, e ht']; exact h₄⟩
  have hI : ∀ τ, scaledFamily 0 (K τ) = scaledFamily 0 (K 0) := fun τ => scaledFamily_zero_eq _ _
  have hstr : ∀ {e : ℝ × ℝ → ℝ × ℝ} {σ : ℤˣ}, (∀ ε > 0, ∃ R : ℝ,
      ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' →
        ‖ContactIndependence.frameStructure (r w.1) (scaledFamily w.2 (K w.1)) (e (s, t)) -
          ContactIndependence.frameStructure (r w.1) (scaledFamily w.2 (K w.1)) (e (s, t'))‖ < ε) →
      HasUniformStructure (fun τ => scaledTriangleRep (r τ) (K τ) 0)
        (fun _ => scaledFamily 0 (K 0)) e σ := fun {e σ} h ε hε => by
    obtain ⟨R, hR⟩ := h ε hε
    refine ⟨R, fun τ hτ s hs t t' ht ht' => ?_⟩
    have h' := hR (τ, 0) ⟨hτ, m0⟩ s hs t t' ht ht'
    rw [hI τ] at h'
    exact h'
  refine ⟨hf, hpot, hout hx, hout hv, fun ε hε => ?_, hstr (hs (-1)), hstr (hs 1), hstr hsc⟩
  -- the middle corner
  obtain ⟨R, hR⟩ := hy ε hε
  refine ⟨max R 2, fun τ hτ s hs' t t' ht ht' => ?_⟩
  have e : ∀ {u : ℝ}, max R 2 ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * u →
      (cornerRep (scaledTriangleRep (r τ) (K τ) 0) (scaledFamily 0 (K 0))).potential (s, u) =
        (cornerRep (r τ) (K τ)).potential (s, u) := fun {u} hu => by
    have h2 : u ≤ -2 := by simp at hu; linarith [hu.2]
    have hq : ((s, u) : ℝ × ℝ) ∈ strip := ⟨hs', mem_univ _⟩
    rw [← hI τ]
    exact cornerRep_scaledTriangleRep_potential hq h2
      (((hr τ hτ).1.scaled m0).frameStructure_mul_self (hr τ hτ).2
        (cornerPoint_mem hq (show u < 0 by linarith)).1)
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    hR τ hτ s hs' t t' ((le_max_left _ _).trans ht) ((le_max_left _ _).trans ht')
  obtain ⟨em, ef⟩ := cornerRep_map_frameInChart_congr (K τ) (scaledFamily 0 (K 0))
    (q := scaledTriangleRep (r τ) (K τ) 0) (r := r τ)
    (by unfold scaledTriangleRep StripRep.map; rfl)
    (by unfold scaledTriangleRep StripRep.frame; rfl) y
  simp only [em, ef]
  exact ⟨h₁, h₂, h₃, by rw [e ht, e ht']; exact h₄⟩

end FarFloer.Signs

end
