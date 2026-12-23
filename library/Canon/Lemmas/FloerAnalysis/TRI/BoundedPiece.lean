/-
Bounded sequences of solutions on a piece of a polygon.
-/
import Canon.Lemmas.FloerAnalysis.TRI.EndInput
import Canon.Lemmas.FloerAnalysis.TRI.SolutionLimit

/-!
# Bounded pieces

Read in one chart of a part of a polygon, a bounded sequence of holomorphic polygons is a sequence
of solutions on one open set of converging equations, with no energy in small discs.  It then has
bounded derivatives, and pointwise limits of subsequences solve the limit equation.  Where the
piece contains an end of the strip that carries a path, limits converge at the end and the slices
there satisfy the input of breaking.

## Main definitions

* `FloerAnalysis.IsBoundedPiece`: the hypotheses on a piece.
* `FloerAnalysis.IsBoundedEnd`: the hypotheses on a piece with an end.

## Main results

* `FloerAnalysis.IsBoundedPiece.exists_bounds`: bounds on all derivatives.
* `FloerAnalysis.IsBoundedPiece.isStripSolution_limit`, `FloerAnalysis.IsBoundedEnd.exists_end`:
  the limit and its end.
* `FloerAnalysis.IsBoundedEnd.exists_input`: the input of breaking.
-/

open Filter Set Metric MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The maps `v n` solve on `D` equations that converge to that of `J'`, with structures that
agree with families away from the boundary and with little Dirichlet integral in small discs. -/
structure IsBoundedPiece (T₀ T₁ : Set X) (e : X → W) (D : Set (ℝ × ℝ))
    (J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (J' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (v : ℕ → ℝ × ℝ → X) : Prop where
  target : IsStripTarget (E := E) T₀ T₁ e
  isOpen : IsOpen D
  solution : ∀ n, IsStripSolution T₀ T₁ (J n) D (v n)
  family : IsLocalStructureFamily T₀ T₁ D J
  small : ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ n,
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ, closedBall z δ ⊆ D →
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ v n) w‖ ^ 2) ≤ ENNReal.ofReal η
  tendsto_coeff : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ D →
    ∀ y ∈ (chartAt E x).target, Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (J p.1) (z, p.2))
      (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) J' (z, y)))

/-- A bounded piece with Dirichlet integral at most `A` that contains the end `σ t ≥ T`, on which
it carries paths converging to the path `P`, which has tamed corners. -/
structure IsBoundedEnd (T₀ T₁ : Set X) (e : X → W) (D : Set (ℝ × ℝ)) (σ T A : ℝ)
    (J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (J' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (P : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (v : ℕ → ℝ × ℝ → X) : Prop extends IsBoundedPiece T₀ T₁ e D J J' v where
  sign : σ = 1 ∨ σ = -1
  window : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), T ≤ σ * z.2 → closedBall z 1 ⊆ D
  energy : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A
  path : ∃ Pn : ℕ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
    (∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), T ≤ σ * z.2 → J n z = Pn n z.1) ∧
    ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => Pn p.1 z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => P z.1) (z, y)))
  path_sq : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
    P z.1 x (P z.1 x v) = -v
  path_continuous : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => P z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => P z.1) (z, y)))
  corner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ (fun (_ : Unit) (z : ℝ × ℝ) => P z.1) x

variable {T₀ T₁ : Set X} {e : X → W} {σ T A : ℝ} {D : Set (ℝ × ℝ)}
  {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {J' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {P : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {v : ℕ → ℝ × ℝ → X}

namespace IsBoundedPiece

omit [FiniteDimensional ℝ W] in
/-- The derivatives are bounded at every distance from the boundary of the domain. -/
theorem exists_bounds (h : IsBoundedPiece T₀ T₁ e D J J' v) :
    ∃ C : ℝ → ℕ → ℝ, ∀ ρ > (0 : ℝ), ∀ k, ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      closedBall z ρ ⊆ D →
      ‖iteratedFDerivWithin ℝ k (e ∘ v n) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C ρ k := by
  choose! C hC using fun (ρ : ℝ) (hρ : 0 < ρ) (k : ℕ) =>
    exists_deriv_bound_away h.target h.family h.solution h.small hρ k
  exact ⟨C, hC⟩

/-- A pointwise limit of a subsequence solves the limit equation. -/
theorem isStripSolution_limit (h : IsBoundedPiece T₀ T₁ e D J J' v) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {g : ℝ × ℝ → X}
    (hlim : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, Tendsto (fun n => v (φ n) z) atTop (𝓝 (g z))) :
    IsStripSolution T₀ T₁ J' D g := by
  obtain ⟨C, hC⟩ := h.exists_bounds
  exact (isStripSolution_of_tendsto_bounded h.target (J := fun n => J (φ n))
    (v := fun n => v (φ n))
    (fun x z hz hzD y hy => (h.tendsto_coeff x z hz hzD y hy).comp
      ((hφ.comp tendsto_fst).prodMk tendsto_snd))
    h.isOpen (fun n => h.solution _) (fun ρ hρ k n => hC ρ hρ k (φ n)) hlim).1

end IsBoundedPiece

namespace IsBoundedEnd

/-- A pointwise limit of a subsequence converges at the end to a common point. -/
theorem exists_end (h : IsBoundedEnd T₀ T₁ e D σ T A J J' P v) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {g : ℝ × ℝ → X}
    (hlim : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, Tendsto (fun n => v (φ n) z) atTop (𝓝 (g z))) :
    ∃ q ∈ T₀ ∩ T₁, ∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R,
      dist (e (g z)) (e q) < ε := by
  obtain ⟨C, hC⟩ := h.exists_bounds
  exact exists_end_of_tendsto_bounded h.target (J := fun n => J (φ n)) (J' := J')
    (v := fun n => v (φ n))
    (fun x z hz hzD y hy => (h.tendsto_coeff x z hz hzD y hy).comp
      ((hφ.comp tendsto_fst).prodMk tendsto_snd))
    h.isOpen (fun n => h.solution _) (fun ρ hρ k n => hC ρ hρ k (φ n)) hlim
    (fun n => h.energy _) h.sign h.window

/-- The slices at the end satisfy the input of breaking, after the time `b`. -/
theorem exists_input (h : IsBoundedEnd T₀ T₁ e D σ T A J J' P v) {b : ℝ} (hb : T ≤ b)
    {γ : ℕ → ℝ → C(Icc (0 : ℝ) 1, X)} (hγ : ∀ n t s, γ n t s = v n ((s : ℝ), σ * t))
    (hγc : ∀ n, Continuous (γ n)) :
    ∃ (C : ℕ → ℝ) (ε κ : ℝ), CornerBreaking.Input (IsEndLine T₀ T₁ e P A C σ)
      (ContinuousMap.const _ '' (T₀ ∩ T₁)) ε κ γ (fun _ => b)
      (fun n => endEnergy σ (e ∘ v n)) := by
  obtain ⟨C, hC⟩ := h.exists_bounds
  obtain ⟨Pn, hPn, hlim⟩ := h.path
  exact ⟨C 1, exists_corner_input h.target (J := J) (P := Pn) hlim
    h.path_continuous h.path_sq h.corner h.solution
    (fun k n z hz hzD => hC 1 one_pos k n z hz hzD) h.energy h.sign
    (fun n z hz hzb => ⟨h.window z hz (hb.trans hzb), hPn n z hz (hb.trans hzb)⟩) hγ hγc⟩

omit [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W] in
/-- The energy beyond a time is at most the bound. -/
theorem endEnergy_le (h : IsBoundedEnd T₀ T₁ e D σ T A J J' P v) (n : ℕ) (t : ℝ) :
    endEnergy σ (e ∘ v n) t ≤ max A 0 := by
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans (h.energy n))).trans ?_
  rw [ENNReal.toReal_ofReal']

end IsBoundedEnd

end FloerAnalysis
