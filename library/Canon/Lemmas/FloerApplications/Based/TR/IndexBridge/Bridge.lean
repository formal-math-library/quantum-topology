/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Bridge

/-!
# The index bridge, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Bridge`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
  HeegaardFloer.TrivializationFamily
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FarFloer.Based.IndexBridge

open FloerAnalysis
open FloerAnalysis.IndexBridge

open Gauge GLUB

variable {d : ℕ}

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {Tα Tβ : Set X} {x y : X} {ρ R : ℝ}

variable (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)

/-- **The index bridge of a based diagram.** In every chart family along a disc between two
generators there is a frame with the properties of `exists_bridge_model`. -/
theorem exists_bridge (D : BasedDiagram) {x y : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    (hy : y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : TR.IsDiscChart (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y Φ Ψ V W ρ R)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ρ) :
    ∃ (Q : (ℝ × ℝ) × (Fin D.d → ℂ) → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) (T : ℝ)
      (φp φm : Fin D.d → ℝ),
      R < T ∧ ContDiffOn ℝ ∞ Q ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r) ∧
      (∀ z ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : Fin D.d → ℂ) r,
        IsUnit (Q z) ∧ Q z * mulI D.d = chartI Φ z * Q z) ∧
      (∀ s v t, T ≤ t → Q ((s, t), v) = Q ((s, T), v)) ∧
      (∀ s v t, t ≤ -T → Q ((s, t), v) = Q ((s, -T), v)) ∧
      (∀ j : ℝ, j = 0 ∨ j = 1 → ∀ t : ℝ, ∀ v ∈ closedBall (0 : Fin D.d → ℂ) r,
        (∀ k, (v k).im = 0) → ∀ u, (∀ k, (Q ((j, t), v) u k).im = 0) ↔ ∀ k, (u k).im = 0) ∧
      (∀ k, ∀ n : ℤ, φp k ≠ n * π ∧ φm k ≠ n * π) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (t : ℝ) (φ : Fin D.d → ℝ), T ≤ t ∧ φ = φp ∨ t ≤ -T ∧ φ = φm →
        ∀ J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
        ∃ Q' B : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ),
          HasDerivWithinAt (fun s' => Q ((s', t), 0)) Q' (Icc 0 1) s ∧
          HasFDerivAt (fun v => chartB Φ J ((s, t), v)) B 0 ∧
          ∀ v, Q' v + B (Q ((s, t), 0) v) = Q ((s, t), 0) fun k => (φ k * Complex.I) * v k) ∧
      ∀ (u : {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) //
          IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y u})
        (ξ : ℝ × ℝ → Fin D.d → ℂ), IsBallSection ρ ξ →
        (∀ p ∈ strip, stripForm u.1 p = Φ (p, ξ p)) → ∀ ν : ℤ,
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper)
            (Quot.mk _ u : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y)
            ν ↔ ν = ∑ k, ⌊φp k / π⌋ - ∑ k, ⌊φm k / π⌋ := by
  have : IsManifold 𝓘(ℂ, Fin D.d → ℂ) 1 (SymmetricProductSpace D.Surface D.d) :=
    IsManifold.of_le (n := ω) le_top
  exact exists_bridge_model SymmetricProductSpace.contMDiff_mk SymmetricProductSpace.mk_eq_mk_iff
    (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) D.d_pos
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses h hx hy hr0 hr

end FarFloer.Based.IndexBridge
