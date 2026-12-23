/-
Products of labels.
-/
import Canon.Lemmas.BareCurves.Labels

/-!
# Products of labels

Two systems of labels are one system with values in the product, with a branch for each pair of
branches.

## Main result

* `BareCurves.Labels.exists_prod`: the product.
-/

open scoped ContDiff Manifold

namespace BareCurves.Labels

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [TopologicalSpace T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J : T → EndoField E X} {L : Set X} {N N' : ℕ} {F F' : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- **The product** of two systems of labels. -/
theorem exists_prod (D : Labels σ J L N F) (D' : Labels σ J L N' F') :
    ∃ D₁ : Labels σ J L (N * N') (F × F'), ∀ t u k k' p,
      D₁.label t u (finProdFinEquiv (k, k')) p = (D.label t u k p, D'.label t u k' p) := by
  refine ⟨⟨fun t u k p ↦ (D.label t u (finProdFinEquiv.symm k).1 p,
    D'.label t u (finProdFinEquiv.symm k).2 p), fun t u k ↦ (D.contMDiff t u _).prodMk_space
      (D'.contMDiff t u _), fun t u P O hO hP ε hε ↦ ?_⟩, fun t u k k' p ↦ by simp⟩
  filter_upwards [D.continuity t u P O hO hP ε hε, D'.continuity t u P O hO hP ε hε]
    with q ⟨π, hπ⟩ ⟨π', hπ'⟩
  refine ⟨finProdFinEquiv.permCongr (π.prodCongr π'), fun k p hp ↦ ?_⟩
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact max_le (hπ _ p hp) (hπ' _ p hp)

end BareCurves.Labels
