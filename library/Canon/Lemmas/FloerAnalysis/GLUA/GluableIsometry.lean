/-
Gluability seen through an isometry of the target.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction

/-!
# Gluable pairs under isometries

Gluing is expressed through distances of strip curves only, so it does not see an isometric
embedding of the target: a pair that can be glued in a metric space can be glued in every space
into which that space embeds isometrically.

## Main results

* `FloerAnalysis.GLUA.isCentre_comp_isometry`: centre functionals under isometries.
* `FloerAnalysis.GLUA.isGluable_comp_isometry`: gluable pairs under isometries.
-/

open Set Metric
open scoped Manifold ContDiff
open HeegaardFloer

namespace FloerAnalysis.GLUA

open GLUB (IsCentre IsSplicedAt IsGluable stripCurve)

variable {σ A X W : Type*} [MetricSpace X] [MetricSpace W] {e : X → W}

/-- Being spliced at given times does not see an isometry. -/
theorem isSplicedAt_comp_isometry (he : Isometry e) {f₁ f₂ u : σ → ℝ → X} {ε a b : ℝ} :
    IsSplicedAt (fun s t => e (f₁ s t)) (fun s t => e (f₂ s t)) ε a b (fun s t => e (u s t)) ↔
      IsSplicedAt f₁ f₂ ε a b u := by
  have h : ∀ s t, GLUB.splice (fun s t => e (f₁ s t)) (fun s t => e (f₂ s t)) a b s t =
      e (GLUB.splice f₁ f₂ a b s t) := fun s t => (apply_ite e _ _ _).symm
  simp only [IsSplicedAt, h, he.dist_eq]

/-- Centre functionals do not see an isometry. -/
theorem isCentre_comp_isometry [TopologicalSpace A] (he : Isometry e) {U : A → σ → ℝ → X}
    {f₁ f₂ : σ → ℝ → X} {pick : ℝ → ℝ → ℝ} {Φ : A → ℝ → ℝ}
    (h : IsCentre U f₁ f₂ pick Φ) :
    IsCentre (fun u s t => e (U u s t)) (fun s t => e (f₁ s t)) (fun s t => e (f₂ s t)) pick Φ where
  continuous := h.continuous
  shift u v c huv := h.shift u v c fun s t => he.injective (huv s t)
  exists_unique := by
    simpa only [isSplicedAt_comp_isometry he] using h.exists_unique

section Gluable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [IsManifold I ∞ X]
  {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
  {Tα Tβ : Set X} {x z : X} {φ : WhitneyClass Tα Tβ x z}

/-- A pair that can be glued in a metric space can be glued seen through an isometry. -/
theorem isGluable_comp_isometry (he : Isometry e) {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}
    (h : IsGluable I J φ id u₁ u₂) : IsGluable I J φ e u₁ u₂ := by
  obtain ⟨Φ₁, Φ₂, hΦ₁, hΦ₂, hex, ε, hε, T₀, huniq⟩ := h
  have hiff : ∀ (ε : ℝ) (T : ℝ) (u : C(closedBall (0 : ℂ) 1, X)),
      IsSplicedAt (stripCurve e u₁) (stripCurve e u₂) ε (-T) T (stripCurve e u) ↔
        IsSplicedAt (stripCurve id u₁) (stripCurve id u₂) ε (-T) T (stripCurve id u) :=
    fun _ _ _ => isSplicedAt_comp_isometry he
  refine ⟨Φ₁, Φ₂, isCentre_comp_isometry he hΦ₁, isCentre_comp_isometry he hΦ₂, ?_,
    ε, hε, T₀, fun T hT u v hu h₁ h₂ hv h₃ h₄ =>
      huniq T hT u v ((hiff _ _ _).1 hu) h₁ h₂ ((hiff _ _ _).1 hv) h₃ h₄⟩
  intro δ hδ
  obtain ⟨T₁, hT₁⟩ := hex δ hδ
  exact ⟨T₁, fun T hT => (hT₁ T hT).imp fun u hu => ⟨(hiff _ _ _).2 hu.1, hu.2⟩⟩

end Gluable

end FloerAnalysis.GLUA
