/-
Regular pairs of a time and a triangle of a path of families.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedChangeParameters
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularTransport
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSections

/-!
# Regular pairs of a time and a triangle

For a path of families over the triangle the equation of a triangle in a chart family has the time
as a parameter.  A pair of a time and a triangle is regular when, in some chart family, it is a
zero at which the derivative in the time and the section together is onto.  This does not depend
on the chart family, and holds at a time whose family has the triangle as a regular one.

## Main definitions and results

* `FloerAnalysis.IsRegularPathTriangle`: the regular pairs.
* `FloerAnalysis.IsRegularPathTriangle.surjective`: regular in every chart family.
* `FloerAnalysis.IsRegularTriangle.isRegularPathTriangle`: regular triangles give regular pairs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections puncturedMap puncturedDomain IsPuncturedCoeff)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A triangle of the family at the time `τ` of a path is regular with the time when in a chart
family it is a zero of the equation at which the derivative in the time and the section is onto. -/
def IsRegularPathTriangle (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (Tα Tβ Tγ : Set X) (x y v : X) (τ : ℝ)
    (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
    IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R ∧
      ∃ ξ : PuncturedSections d isSpaced_zero p, IsTriangleSection Φ ρ (Punctured.rep ξ) u ∧
        puncturedMap (triangleLead Φ F) (triangleZero Φ F) (τ, ξ) = 0 ∧
        Function.Surjective
          (fderiv ℝ (puncturedMap (triangleLead Φ F) (triangleZero Φ F)) (τ, ξ))

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Tα Tβ Tγ : Set X} {x y v : X} {τ : ℝ} {u : C(closedBall (0 : ℂ) 1, X)}
  {Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W' : Set ((ℝ × ℝ) × X)} {ρ' R' : ℝ}
  {ξ' : PuncturedSections d isSpaced_zero p}

/-- **A regular pair is regular in every chart family** in which the triangle is a section, for a
path that gives coefficients in every chart family. -/
theorem IsRegularPathTriangle.surjective (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoeff : ∀ Φ Ψ V W ρ R, IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
      ∃ R₁, IsPuncturedCoeff ({0} : Finset ℝ) (univ : Set ℝ) ρ R₁ (triangleLead Φ F)
        (triangleZero Φ F))
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hreg : IsRegularPathTriangle p F Tα Tβ Tγ x y v τ u)
    (h' : IsTriangleChart Tα Tβ Tγ x y v Φ' Ψ' V' W' ρ' R')
    (hξ' : IsTriangleSection Φ' ρ' (Punctured.rep ξ') u) :
    puncturedMap (triangleLead Φ' F) (triangleZero Φ' F) (τ, ξ') = 0 ∧
      Function.Surjective
        (fderiv ℝ (puncturedMap (triangleLead Φ' F) (triangleZero Φ' F)) (τ, ξ')) := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ, hzero, hsurj⟩ := hreg
  obtain ⟨_, hab⟩ := hcoeff _ _ _ _ _ _ h
  obtain ⟨_, hab'⟩ := hcoeff _ _ _ _ _ _ h'
  exact Punctured.surjective_fderiv_change hp hp' h.isChartFamily h'.isChartFamily
    (isBoundedChange_triangle hp hp' h h' hξ hξ') (isBoundedChange_triangle hp hp' h' h hξ' hξ)
    hab hab' (mem_univ τ) (exists_norm_rep_le_of_isTriangleSection h hξ)
    (exists_norm_rep_le_of_isTriangleSection h' hξ')
    (contDiffOn_rep_of_isTriangleSection h hu hξ) (contDiffOn_rep_of_isTriangleSection h' hu hξ')
    (K := fun c q _ => F c (trianglePoint q)) (fun _ _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ _ => ⟨rfl, rfl⟩) hzero hsurj

/-- **A regular triangle of the family at one time gives a regular pair.** -/
theorem IsRegularTriangle.isRegularPathTriangle (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoeff : ∀ Φ Ψ V W ρ R, IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
      ∃ R₁, IsPuncturedCoeff ({0} : Finset ℝ) (univ : Set ℝ) ρ R₁ (triangleLead Φ F)
        (triangleZero Φ F))
    (hcoeff₀ : ∀ Φ Ψ V W ρ R, IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
      ∃ R₁, IsPuncturedCoeff ({0} : Finset ℝ) (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F τ)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F τ))
    (hreg : IsRegularTriangle p (F τ) Tα Tβ Tγ x y v u) :
    IsRegularPathTriangle p F Tα Tβ Tγ x y v τ u := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ, hzero, hsurj⟩ := hreg
  obtain ⟨_, hab⟩ := hcoeff _ _ _ _ _ _ h
  obtain ⟨_, hab₀⟩ := hcoeff₀ _ _ _ _ _ _ h
  refine ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ, by rwa [← puncturedMap_const Φ F τ 0 ξ], fun η => ?_⟩
  have hd : DifferentiableAt ℝ (puncturedMap (triangleLead Φ F) (triangleZero Φ F)) (τ, ξ) :=
    ((Punctured.contDiffOn_puncturedMap hp hp' hab).contDiffAt
      ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
        (mem_puncturedDomain_of_isTriangleSection h.radius_pos (mem_univ τ)
          hξ))).differentiableAt (by simp)
  have hd₀ : DifferentiableAt ℝ
      (puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F τ)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F τ)) (0, ξ) :=
    ((Punctured.contDiffOn_puncturedMap hp hp' hab₀).contDiffAt
      ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
        (mem_puncturedDomain_of_isTriangleSection h.radius_pos
          (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hξ))).differentiableAt (by simp)
  rw [fderiv_puncturedMap_const Φ F τ 0 ξ hd hd₀] at hsurj
  obtain ⟨w, hw⟩ := hsurj η
  exact ⟨(0, w), hw⟩

end FloerAnalysis
