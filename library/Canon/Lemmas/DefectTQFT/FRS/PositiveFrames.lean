/-
Maps of surfaces that send a positive basis to a positive pair.
-/
import Canon.DefectTQFT.FRS.WorldSheet
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# Orientation from one positive pair

A map to an oriented surface with boundary preserves or reverses orientation at a point as soon as
it sends one positive basis to a positive pair, or to one in the opposite order.

## Main results

* `DefectTQFT.FRS.preservesAt_of_pair`: the criterion.
-/

open Module
open scoped Manifold

noncomputable section

namespace DefectTQFT.FRS

/-- If the images of the two vectors of a positive basis form a positive pair, the orientation
is preserved. -/
theorem preservesAt_of_pair {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    {oS : Manifold.Orientation (𝓡 2) S} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) 1 X]
    {o : Manifold.Orientation (𝓡∂ 2) X} {f : S → X} {s : S}
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) s))
    (hb : b.orientation = oS.toFun s) {v w : TangentSpace (𝓡 2) s}
    (hvw : ∀ i, b i = ![v, w] (Fin.cast finrank_euclideanSpace_fin i)) :
    (IsPositivePair o (f s) (mfderiv (𝓡 2) (𝓡∂ 2) f s v) (mfderiv (𝓡 2) (𝓡∂ 2) f s w) →
      oS.PreservesAt o f s) ∧
    (IsPositivePair o (f s) (mfderiv (𝓡 2) (𝓡∂ 2) f s w) (mfderiv (𝓡 2) (𝓡∂ 2) f s v) →
      oS.PreservesAt (-o) f s) := by
  refine ⟨fun ⟨β, hβ, ho⟩ => Manifold.Orientation.preservesAt_of_basis_det_pos rfl rfl b β
    (by simpa using hb.symm) (by simpa using ho.symm) ?_, fun ⟨β, hβ, ho⟩ =>
    Manifold.Orientation.preservesAt_neg_of_basis_det_neg rfl rfl b β
      (by simpa using hb.symm) (by simpa using ho.symm) ?_⟩
  · have e : (fun i => mfderiv (𝓡 2) (𝓡∂ 2) f s (b i)) = β := funext fun i => by
      rw [hvw, hβ]
      generalize Fin.cast finrank_euclideanSpace_fin i = j
      fin_cases j <;> rfl
    rw [e, β.det_self]
    exact one_pos
  · have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    let i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) := Fin.cast hn.symm 0
    let i₁ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) := Fin.cast hn.symm 1
    have e : (fun i => mfderiv (𝓡 2) (𝓡∂ 2) f s (b i)) = β ∘ Equiv.swap i₀ i₁ := funext fun i => by
      rw [Function.comp_apply, hvw]
      obtain ⟨j, rfl⟩ : ∃ j, Fin.cast hn.symm j = i := ⟨Fin.cast hn i, by simp⟩
      fin_cases j <;> simp [i₀, i₁, hβ, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [e, AlternatingMap.map_swap _ _ (by simp [i₀, i₁]), β.det_self]
    norm_num

end DefectTQFT.FRS

end
