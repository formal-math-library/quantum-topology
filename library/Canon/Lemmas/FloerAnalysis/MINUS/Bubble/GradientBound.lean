/-
Discs with one bound on the gradient break, and otherwise the gradient tends to infinity.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramStrips
import Canon.Lemmas.FloerAnalysis.CPT.DiscChain
import Canon.Lemmas.FloerAnalysis.CPT.Estimates

/-!
# Compactness from a bound on the gradient

Holomorphic discs of any classes of a pointed diagram with bounded Dirichlet integrals and one
bound on the gradient of their strip forms have bounded derivatives, so a subsequence converges
to a chain.  Without such a bound a subsequence has points at which the gradient tends to
infinity, the hypothesis of the chains with concentration.

## Main results

* `FloerAnalysis.exists_eventually_le_or_tendsto`: bounded, or tending to infinity at points.
* `FloerAnalysis.HasChainSubseq.of_comp`: a chain subsequence of a subsequence.
* `FloerAnalysis.NearlySymmetricData.hasChainSubseq_of_gradient_bound`: the chain subsequence.
* `FloerAnalysis.NearlySymmetricData.hasChainSubseq_or_exists_gradient_tendsto`: the alternative.
-/

open Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

/-- Either functions on a set are eventually bounded by one number, or a subsequence has points
at which they tend to infinity. -/
theorem exists_eventually_le_or_tendsto {α : Type*} (g : ℕ → α → ℝ) (s : Set α) :
    (∃ G, ∀ᶠ n in atTop, ∀ z ∈ s, g n z ≤ G) ∨
      ∃ (σ : ℕ → ℕ) (P : ℕ → α), StrictMono σ ∧ (∀ n, P n ∈ s) ∧
        Tendsto (fun n => g (σ n) (P n)) atTop atTop := by
  refine or_iff_not_imp_left.2 fun h => ?_
  push Not at h
  obtain ⟨σ, hσ, hσ'⟩ := extraction_forall_of_frequently fun k : ℕ => h k
  choose P hP hgt using hσ'
  exact ⟨σ, P, hσ, hP, tendsto_atTop_mono (fun n => (hgt n).le) tendsto_natCast_atTop_atTop⟩

/-- A chain subsequence of a subsequence is a chain subsequence. -/
theorem HasChainSubseq.of_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [MetricSpace W]
    {T₁ T₀ : Set X} {e : X → W}
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {ρ : ℕ → ℕ} (hρ : StrictMono ρ)
    (h : HasChainSubseq T₁ T₀ e J fun n => u (ρ n)) : HasChainSubseq T₁ T₀ e J u := by
  obtain ⟨σ, m, p, w, c, hσ, hp, hw, hlim⟩ := h
  exact ⟨ρ ∘ σ, m, p, w, c, hρ.comp hσ, hp, hw, hlim⟩

namespace NearlySymmetricData

variable {D : PointedDiagram} (A : NearlySymmetricData D)
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {N : ℕ} {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
  {x y : SymmetricProductSpace D.Surface D.d}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- **Compactness from a gradient bound.**  Discs between two points, smooth up to the boundary,
with bounded Dirichlet integrals and one bound on the gradient, have a chain subsequence. -/
theorem hasChainSubseq_of_gradient_bound (hJ : A.IsPath J)
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (hW : ∀ n, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y (u n))
    (hhol : ∀ n, IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) J (u n))
    (hsm : ∀ n, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) (u n)) {B G : ℝ}
    (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B)
    (hG : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖fderivWithin ℝ (e ∘ stripForm (u n)) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G) :
    HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J u := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hsol := fun n => isStripSolution_stripForm (fun s hs => A.sq_apply_of_isPath hJ s hs)
    (hW n) (hhol n) (hsm n)
  choose C hC using exists_deriv_bound_of_gradient_bound T (A.isStructureFamily_const hJ ℕ) hsol
    isCompact_univ (fun _ _ _ => mem_univ _) hG
  have hv : ∀ n, IsBoundedStrip (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e J (max B 0) C
      (stripForm (u n)) := fun n =>
    ⟨hsol n, (hB n).trans (ENNReal.ofReal_le_ofReal (le_max_left B 0)), fun k => hC k n⟩
  exact hasChainSubseq_of_isBoundedStrip T (fun q z hz z' hz' => A.tendsto_chartCoeff hJ q hz hz')
    (A.sq_apply_of_isPath hJ) (fun q hq => A.isTamedCorner_of_isPath hJ hq) (le_max_right B 0) hW hv

/-- **The alternative.**  Discs between two points, smooth up to the boundary, with bounded
Dirichlet integrals have a chain subsequence, or a subsequence has points at which the gradient
tends to infinity. -/
theorem hasChainSubseq_or_exists_gradient_tendsto (hJ : A.IsPath J)
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (hW : ∀ n, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y (u n))
    (hhol : ∀ n, IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) J (u n))
    (hsm : ∀ n, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) (u n)) {B : ℝ}
    (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B) :
    HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J u ∨
      ∃ (σ : ℕ → ℕ) (P : ℕ → ℝ × ℝ), StrictMono σ ∧
        (∀ n, P n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
        Tendsto (fun n => ‖fderivWithin ℝ (e ∘ stripForm (u (σ n)))
          (Icc (0 : ℝ) 1 ×ˢ univ) (P n)‖) atTop atTop := by
  refine (exists_eventually_le_or_tendsto (fun n z => ‖fderivWithin ℝ (e ∘ stripForm (u n))
    (Icc (0 : ℝ) 1 ×ˢ univ) z‖) (Icc (0 : ℝ) 1 ×ˢ univ)).imp_left ?_
  rintro ⟨G, hG⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hG
  exact HasChainSubseq.of_comp (ρ := fun n => n + n₀) (fun _ _ h => Nat.add_lt_add_right h n₀)
    (A.hasChainSubseq_of_gradient_bound hJ T (fun n => hW _) (fun n => hhol _) (fun n => hsm _)
      (fun n => hB _) fun n => hn₀ _ (Nat.le_add_left n₀ n))

end NearlySymmetricData

end FloerAnalysis
