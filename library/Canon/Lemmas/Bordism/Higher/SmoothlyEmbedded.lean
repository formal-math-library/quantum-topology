/-
Closed manifolds in the spaces of bordisms are smoothly embedded.
-/
import Canon.Bordism.Higher.Comparison
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Closed manifolds in the spaces of bordisms and smooth embeddings

A closed manifold is embedded as the fibre of a vertex of the space of bordisms over the midpoint of
its interval exactly when it is embedded there in Mathlib's sense: by a smooth embedding in some
`ℝ^r × ℝ^(1+l)` whose image, in `ℝ^∞ × ℝ^(1+l)`, is this fibre.

## Main results

* `HigherBord.PBordGamma.isEmbeddedClosedManifold_iff_exists_isSmoothEmbedding`
-/

open CategoryTheory Simplicial
open scoped Manifold ContDiff

namespace HigherBord.PBordGamma

/-- **Closed manifolds are embedded as fibres by smooth embeddings.**  The closed manifold `M` is,
through `j`, the fibre of the vertex `p` over the midpoint of its first interval in the last
direction exactly when `j` is a smooth embedding of `M` in some `ℝ^r × ℝ^(1+l)`, followed by the
inclusion in `ℝ^∞ × ℝ^(1+l)`, whose image is that fibre. -/
theorem isEmbeddedClosedManifold_iff_exists_isSmoothEmbedding {k l : ℕ}
    {K : (Fin (1 + l) → SimplexCategory)ᵒᵖ}
    {p : (((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).obj K) _⦋0⦌}
    {M : Unoriented.BordismB.ClosedManifold k} {j : M.carrier → TotalInf (1 + l) 0} :
    IsEmbeddedClosedManifold p M j ↔
      (∃ (r : ℕ) (e : M.carrier → (Fin r → ℝ) × (Fin (1 + l) → ℝ)),
        Manifold.IsSmoothEmbedding (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) ∞ e ∧
        j = fun x => Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex 0)) ∧
      Set.range j =
        {y ∈ total p 0 | y.2.1 (Fin.addNat 0 l) = midpoint p (Fin.addNat 0 l) 0} := by
  constructor
  · rintro ⟨r, e, h, hi, hd, hj, hr⟩
    exact ⟨⟨r, e, (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2 ⟨h, hi, hd⟩,
      funext hj⟩, hr⟩
  · rintro ⟨⟨r, e, he, rfl⟩, hr⟩
    obtain ⟨h, hi, hd⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 he
    exact ⟨r, e, h, hi, hd, fun _ => rfl, hr⟩

end HigherBord.PBordGamma
