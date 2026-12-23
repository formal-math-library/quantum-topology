/-
Solutions near clean solutions.
-/
import Canon.Lemmas.BareCurves.CleanSurfaces
import Canon.Lemmas.BareCurves.SteadyValues

/-!
# Solutions near clean solutions

## Main result

* `BareCurves.exists_forall_eventually_isClean`: the solutions of a path of perturbations that are
  near a clean solution are clean, with diffeomorphic domains.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **Solutions near a clean solution are clean**, and their domains are diffeomorphic. -/
theorem exists_forall_eventually_isClean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
    {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X} {K : Set X}
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {a ε₀ : ℝ}
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 n t, IsClean E u → HasModel Γ t u →
        ∀ᶠ q in near (Γ.solutions 𝒜 n) t u, IsClean E q.2 ∧
          Nonempty (u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier) := by
  obtain ⟨ε, hε, h⟩ :=
    exists_forall_eventually_exists_isOrientedDiffeo hJ hσ hσ' hi hc hK hε₀ hA
  refine ⟨ε, hε, fun J₀ Γ hΓ t ht u hu hclean hmodel => ?_⟩
  obtain ⟨N, J', b, hJ', -, -⟩ := id hmodel
  obtain ⟨⟨k, hk⟩, -⟩ := id hu
  obtain ⟨hJk, hσk, huk⟩ := hJ' k hk
  have h1 := hclean.eventually_isClean (hi t) hc hJk.isAlmostComplexStructure hσk huk
  have hsol : ∀ᶠ q in near (Γ.solutions 𝒜 n) t u, q.2 ∈ Γ.solutions 𝒜 n q.1 :=
    mem_inf_of_right (mem_principal_self _)
  filter_upwards [h J₀ Γ hΓ t ht u hu hclean hmodel _ (tendsto_snd.eventually h1), hsol]
    with q ⟨_, ⟨⟨e, rfl⟩, _⟩, he⟩ ⟨⟨j, hj⟩, _⟩
  exact ⟨he q.2 e hj.1 rfl, ⟨e⟩⟩

end BareCurves
