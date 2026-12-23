/-
Holomorphic curves along a tame path are tame maps.
-/
import Canon.Lemmas.BareCurves.TamePath

/-!
# Curves along a tame path

## Main result

* `BareCurves.IsTamePath.exists_forall_isTameMap`: for structures near those of a tame path, the
  area of a holomorphic curve bounds its energy, with one constant for all times.
-/

open Manifold Set SkeinCount
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Curves along a tame path** are tame maps, for structures near those of the path. -/
theorem IsTamePath.exists_forall_isTameMap {L : Set X} {w : ℝ → X → V}
    {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (h : IsTamePath L w σ J) {δ : ℝ} (hδ : 0 < δ) : ∃ ε > 0, ε ≤ δ ∧ ∃ C, ∀ t ∈ Icc (0 : ℝ) 1,
    ∀ (u : BareMap L)
      (J' : u.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x),
      (∀ p, IsWithin (σ t) (J t) ε (u.toFun p) (J' p (u.toFun p)) (J t (u.toFun p))) →
      u.IsHolomorphic J' → IsTameMap (σ t) u (w t) C := by
  obtain ⟨M, hM⟩ := h.exists_isEnergyBound
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  refine ⟨min δ (1 / (2 * (max M 0 + 1))), by positivity, min_le_left _ _, 10 * max M 0,
    fun t ht u J' hJ' hu => ?_⟩
  have hq := apply_nonneg_of_isTamed (σ t) (h.isTamed t)
  have h1 : min δ (1 / (2 * (max M 0 + 1))) * (2 * (max M 0 + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h2 : 0 < min δ (1 / (2 * (max M 0 + 1))) := by positivity
  refine isTameMap_of_isHolomorphic (σ t) (h.isAlmostComplexStructure t) (h.isTamed t)
    (h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) hM0 hM0 h2.le ?_ ?_ hJ' hu
    (fun p v v' => ((hM t ht _).1 v v').trans ?_) fun p v => ((hM t ht _).2 v).trans ?_
  · nlinarith [mul_nonneg h2.le hM0]
  · linarith
  · gcongr
    exact le_max_left _ _
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hq _ v)

end BareCurves
