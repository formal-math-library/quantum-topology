/-
Disjoint unions of manifolds embedded on the two sides of a slice.
-/
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# A disjoint union on the two sides of a slice

A disjoint union of two compact manifolds embeds in `ℝ^r × ℝ^2` with first coordinates zero and
second coordinates `-1/2` on the first and `1/2` on the second summand, so strictly inside the
square of side two and off the middle slice of the second direction.

## Main results

* `FusionFieldTheory.exists_separatedEmbedding`: the embedding.
-/

open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- **The separated embedding.** -/
theorem exists_separatedEmbedding {S S' : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    [TopologicalSpace S'] [T2Space S'] [CompactSpace S'] [SecondCountableTopology S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] :
    ∃ (r : ℕ) (e : S ⊕ S' → (Fin r → ℝ) × (Fin 2 → ℝ)),
      ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e ∧ Function.Injective e ∧
        (∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x)) ∧
        (∀ x, (e (Sum.inl x)).2 = ![0, -1 / 2]) ∧ ∀ x, (e (Sum.inr x)).2 = ![0, 1 / 2] := by
  obtain ⟨r, e₀, he₀, hemb, hde⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := S ⊕ S')
  let h : S ⊕ S' → (Fin 2 → ℝ) := Sum.elim (fun _ => ![0, -1 / 2]) fun _ => ![0, 1 / 2]
  have hh : ContMDiff (𝓡 2) 𝓘(ℝ, Fin 2 → ℝ) ∞ h := contMDiff_const.sumElim contMDiff_const
  let L := (EuclideanSpace.equiv (Fin r) ℝ).toContinuousLinearMap
  refine ⟨r, fun x => (L (e₀ x), h x), (L.contMDiff.comp he₀).prodMk_space hh, fun x y hxy =>
    hemb.injective ((EuclideanSpace.equiv (Fin r) ℝ).injective (congrArg Prod.fst hxy)),
    fun x a b hab => hde x ((EuclideanSpace.equiv (Fin r) ℝ).injective ?_),
    fun _ => rfl, fun _ => rfl⟩
  let π := ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin 2 → ℝ)
  have h₁ := mfderiv_comp x π.differentiableAt.mdifferentiableAt
    (((L.contMDiff.comp he₀).prodMk_space hh).mdifferentiableAt (by simp) (x := x))
  have h₂ := mfderiv_comp x L.differentiableAt.mdifferentiableAt
    (he₀.mdifferentiableAt (by simp) (x := x))
  rw [mfderiv_eq_fderiv, π.fderiv] at h₁
  rw [mfderiv_eq_fderiv, L.fderiv] at h₂
  exact ((DFunLike.congr_fun h₂ a).symm.trans (DFunLike.congr_fun h₁ a)).trans
    ((congrArg Prod.fst hab).trans
      ((DFunLike.congr_fun h₁ b).symm.trans (DFunLike.congr_fun h₂ b)))

end FusionFieldTheory
