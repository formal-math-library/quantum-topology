/-
The classes that carry triangles at the tops of a short step.
-/
import Canon.Lemmas.FloerAnalysis.HS.TopTriangleList
import Canon.Lemmas.FloerAnalysis.ISO.BandModelTest

/-!
# Classes of triangles at the tops of a short step

Let a reference class at three generators of the quadruple of a short step have multiplicity zero
outside a set `K` that meets neither the witness nor the strips between the cores and the small
wave.  Then every class at these generators that carries a holomorphic triangle and avoids the
basepoints has multiplicity zero outside `K`, off the circles.

## Main result

* `FloerAnalysis.Isotopy.isTriangleMultiplicity_zero_of_bandTriangle`: the multiplicities.
-/

open Set Manifold3 HeegaardFloer
open scoped Manifold

noncomputable section

namespace FloerAnalysis.Isotopy

variable {D : PointedDiagram} {z : Finset D.Surface} {Q : Set D.Surface}
  {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- **The list of classes.**  A class that carries a triangle at given generators of the quadruple
of a short step vanishes where the reference class does. -/
theorem isTriangleMultiplicity_zero_of_bandTriangle {r η φ : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hφ : Real.sin φ ≠ 0) {h : IsBandModel D (z : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))]}
    (Δ : MultiAnalyticData (bandQuadruple h))
    {x : (bandQuadruple h).Generator 1 2} {y : (bandQuadruple h).Generator 2 3}
    {v : (bandQuadruple h).Generator 1 3}
    {ψ₀ ψ : TriangleClass (torus (range ∘ (bandQuadruple h).curve 1))
      (torus (range ∘ (bandQuadruple h).curve 2)) (torus (range ∘ (bandQuadruple h).curve 3))
      x.1 y.1 v.1}
    (hw₀ : IsWFreeTriangle D.w ψ₀) {K : Set D.Surface}
    (hK : ∀ p ∉ K, p ∉ (⋃ a, ⋃ c, range ((bandQuadruple h).curve a c)) →
      IsTriangleMultiplicity p ψ₀ 0)
    (hQK : Disjoint Q K)
    (hthin : ∀ i t s, (0 < s ∧ s < η * Real.sin (t - φ)) ∨ (η * Real.sin (t - φ) < s ∧ s < 0) →
      G i (t, s) ∉ K)
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {T : ℝ} {L : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ (bandQuadruple h).curve 1)
      (range ∘ (bandQuadruple h).curve 2) (range ∘ (bandQuadruple h).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T L)
    (hw : IsWFreeTriangle D.w ψ)
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ) {p : D.Surface} (hpK : p ∉ K)
    (hp : p ∉ ⋃ a, ⋃ c, range ((bandQuadruple h).curve a c)) :
    IsTriangleMultiplicity p ψ 0 := by
  refine HS.isTriangleMultiplicity_of_mem_moduli Δ (by decide) (by decide) (by decide) hw₀
    (O := Kᶜ) hK (fun N hN hnn q hq => ?_) hfam hw hu hp (hK p hpK hp)
  refine eq_zero_of_nonneg_bandQuadruple hr hη hφ h hN (fun q hq => ?_)
    (fun i t s hs hoff => hnn _ (hthin i t s hs) hoff) hq
  have hoff : q ∉ ⋃ a, ⋃ c, range ((bandQuadruple h).curve a c) := by
    intro hm
    obtain ⟨a, ha⟩ := mem_iUnion.1 hm
    cases a using Fin.cases with
    | zero => exact disjoint_left.1 h.witness.1 (Or.inr hq) (Or.inl ha)
    | succ l =>
      obtain ⟨k, hk⟩ := mem_iUnion.1 ha
      change q ∈ range (bandCurve G _ k) at hk
      rw [h.bands.range_bandCurve] at hk
      obtain ⟨t, rfl⟩ := hk
      exact h.bands.notMem k _ ((abs_wave_le _ t).trans_lt (h.small l)) (Or.inr hq)
  exact hnn q (disjoint_left.1 hQK hq) hoff

end FloerAnalysis.Isotopy
