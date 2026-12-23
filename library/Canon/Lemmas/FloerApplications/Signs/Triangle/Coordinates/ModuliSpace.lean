/-
Moduli spaces of triangles as spaces with positive coordinates.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.CornerPoint
import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedRepresentatives
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.PositiveCoordinates
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEndCoordinates
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePieceSection

/-!
# Moduli spaces of regular triangles of index one

A family that is the three paths on the three ends of the disc is late these paths in the
coordinates of the strip and of the middle corner.  A set of smooth solutions of one class whose
sections are good and near for nearby ones is a space of triangles, and a regular solution at
which the linearisation has index one has a kernel of dimension one.

## Main results

* `FarFloer.Signs.isTriangleSetting_of_ends`: the family.
* `FarFloer.Signs.isTriangleSpace_subtype`: the solutions.
* `FarFloer.Signs.exists_regular_chart`: the kernel.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (cornerPoint triangleSections)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A family that is the three paths on the three ends** gives a setting. -/
theorem isTriangleSetting_of_ends (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tβ ∩ Tγ) (hv : v ∈ Tα ∩ Tγ)
    (hJab : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jab)
    (hJbc : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jbc)
    (hJac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jac) (hsm : IsSmoothTriangleFamily K)
    (hsq : ∀ z ∈ puncturedTriangle, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      K z q (K z q w) = -w) {T : ℝ}
    (h₁ : ∀ z ∈ puncturedTriangle, z ∈ incomingEnd T → K z = Jab (stripCoordinate z))
    (h₂ : ∀ z ∈ puncturedTriangle, Complex.I * z ∈ incomingEnd T →
      K z = Jbc (stripCoordinate (Complex.I * z)))
    (h₃ : ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T → K z = Jac (stripCoordinate z))
    (hcoef : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
      (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
      IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
        ∃ R', Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
          (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)) :
    IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K := by
  have hne : ∀ {q : ℝ × ℝ}, q ∈ HeegaardFloer.strip → q.2 ≠ 0 →
      q ∈ FloerAnalysis.triangleStrip := fun hq h =>
    ⟨hq, fun e => h (by rw [mem_singleton_iff.1 e]; rfl)⟩
  have hsp : ∀ q : ℝ × ℝ, HeegaardFloer.stripPoint q = trianglePoint q := fun q => by
    rw [Orientation.stripPoint_eq_stripMap]
    rfl
  have hre : ∀ {q : ℝ × ℝ}, q ∈ HeegaardFloer.strip →
      ((q.1 : ℂ) + q.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := fun hq => by simpa using hq.1
  refine ⟨hx, hy, hv, hJab, hJbc, hJac, hsm, hsq,
    ⟨|T| + 1, fun q hq h => ?_, fun q hq h => ?_, fun q hq h => ?_⟩, hcoef⟩
  · have ht : q.2 < -T := by linarith [le_abs_self T]
    rw [hsp, h₁ _ (trianglePoint_mem (hne hq (by linarith [abs_nonneg T])))
      (stripMap_mem_incomingEnd (hre hq) (by simpa using ht)),
        IsTriangleEnd.stripCoordinate_trianglePoint hq]
  · have ht : T < q.2 := by linarith [le_abs_self T]
    rw [hsp, h₃ _ (trianglePoint_mem (hne hq (by linarith [abs_nonneg T])))
      (stripMap_mem_outgoingEnd (hre hq) (by simpa using ht)),
        IsTriangleEnd.stripCoordinate_trianglePoint hq]
  · have hq0 : q.2 < 0 := by linarith [abs_nonneg T]
    have hmem : HeegaardFloer.stripPoint (cornerPoint q) ∈ puncturedTriangle :=
      hsp (cornerPoint q) ▸ trianglePoint_mem (cornerPoint_mem_triangleStrip hq0 hq.1)
    have he : Complex.I * HeegaardFloer.stripPoint (cornerPoint q) = trianglePoint q := by
      rw [stripPoint_eq_of_halfPlanePoint (ContactIndependence.add_one_ne_zero hq0)
        (ContactIndependence.halfPlanePoint_cornerPoint hq0), ← hsp]
      linear_combination -HeegaardFloer.stripPoint q * Complex.I_mul_I
    rw [h₂ _ hmem (he ▸ stripMap_mem_incomingEnd (hre hq)
      (by simp; linarith [le_abs_self T])), he, IsTriangleEnd.stripCoordinate_trianglePoint hq]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A section of a smooth solution solves the equation. -/
theorem triangleEquation_eq_zero_of_solution {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    {ρ R : ℝ}
    (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hsq : ∀ z ∈ puncturedTriangle, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      K z q (K z q w) = -w)
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsSmoothTriangle Tα Tβ Tγ K x y v u)
    {ξ : Punctured.PuncturedSections d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) : triangleEquation (p := p) Φ K ξ = 0 :=
  puncturedMap_eq_zero_of_section (J := fun _ : EuclideanSpace ℝ (Fin 0) => K) hc
    (fun z hz => hsq z ⟨ball_subset_closedBall hz, fun h => by
      rcases h with rfl | rfl | rfl <;> simp at hz⟩) hu.2.1 hu.2.2 hξ

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **A set of smooth solutions of one class** whose sections are good and near for nearby
solutions is a space of triangles. -/
theorem isTriangleSpace_subtype {ψ : TriangleClass Tα Tβ Tγ x y v}
    {M : Set C(closedBall (0 : ℂ) 1, X)}
    (hclass : ∀ u ∈ M, ∃ h : IsWhitneyTriangle Tα Tβ Tγ x y v u, Quot.mk _ ⟨u, h⟩ = ψ)
    (hsol : ∀ u ∈ M, IsSmoothTriangle Tα Tβ Tγ K x y v u)
    (hsq : ∀ z ∈ puncturedTriangle, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      K z q (K z q w) = -w)
    (hgood : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
      (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
      IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
      ∀ u ∈ M, ∀ ξ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) u → Punctured.rep ξ ∈ triangleSections d)
    (hnear : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
      (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
      IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
      ∀ u ∈ M, ∀ ξ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) u → ∀ O ∈ 𝓝 ξ,
          ∀ᶠ w in 𝓝[M] u, ∃ ζ ∈ O, IsTriangleSection Φ ρ (Punctured.rep ζ) w) :
    IsTriangleSpace p K ψ (Subtype.val : M → C(closedBall (0 : ℂ) 1, X)) where
  continuous := continuous_subtype_val
  injective := Subtype.val_injective
  class_eq a := hclass a.1 a.2
  good Φ Ψ V W ρ R hc a ξ hξ :=
    ⟨hgood Φ Ψ V W ρ R hc a.1 a.2 ξ hξ,
      triangleEquation_eq_zero_of_solution hc hsq (hsol a.1 a.2) hξ⟩
  nearby Φ Ψ V W ρ R hc a ξ hξ O hO :=
    (eventually_nhds_subtype_iff M a fun w =>
      ∃ ζ ∈ O, IsTriangleSection Φ ρ (Punctured.rep ζ) w).2 (hnear Φ Ψ V W ρ R hc a.1 a.2 ξ hξ O hO)

/-- **A regular solution at which the linearisation has index one** has a kernel of dimension
one. -/
theorem exists_regular_chart (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K) (hp : 2 < p)
    (hp' : p ≠ ⊤) {u : C(closedBall (0 : ℂ) 1, X)}
    (hreg : IsRegularTriangle p K Tα Tβ Tγ x y v u)
    (hindex : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
      (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
      IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
      ∀ ξ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) u →
        ((fderiv ℝ (Punctured.puncturedMap
            (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
            (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
              ((0 : EuclideanSpace ℝ (Fin 0)), ξ)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
            (Punctured.PuncturedSections d isSpaced_zero p))).toLinearMap.index = 1) :
    ∃ Φ Ψ V W ρ R, IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R ∧
      ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) u ∧
        Function.Surjective (fderiv ℝ (triangleEquation (p := p) Φ K) ξ) ∧
        Module.finrank ℝ (fderiv ℝ (triangleEquation (p := p) Φ K) ξ).ker = 1 := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -, hsurj⟩ := hreg
  have he := (contDiffAt_triangleEquation hS hp hp' hc
    (exists_norm_rep_le_of_isTriangleSection hc hξ)).2
  refine ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, he ▸ hsurj, ?_⟩
  have hi := hindex Φ Ψ V W ρ R hc ξ hξ
  rw [LinearMap.index_of_surjective hsurj, ← he] at hi
  exact_mod_cast hi

end FarFloer.Signs
