/-
Gradient-like fields of a sutured manifold as boundary pairs and as endpoints.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Adapter
import Canon.Bridge.Proofs.Sutured.Moves.Endpoint
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram

/-!
# Gradient-like fields relative to the boundary

A gradient-like field of a sutured manifold without tori, slowed at the ends, makes with its
height a boundary pair.  For every gradient-like height with the same germ at the boundary, by
this or another field, the lower side is a splitting set of a relative Morse height.

## Main results

* `Sutured.IsGradientLike.exists_isBoundaryPair`: the boundary pair.
* `Sutured.IsGradientLike.exists_isRelSplittingSet`: the endpoint.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured

open Moves EndFlow

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {d : ℕ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g f : M → ℝ}
  {a b : Fin d → M} {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v₀ : M → EuclideanSpace ℝ (Fin 3)}

/-- The zeros of a gradient-like field are standard, of index one below the middle level and of
index two above it. -/
theorem IsGradientLike.exists_index (hgl : IsGradientLike γ w f a b) {q : M} (hq : w q = 0) :
    f q ≠ 0 ∧ ∃ k ≤ 3, HasStandardZero w q k ∧ (f q < 0 ↔ k ≤ 1) := by
  obtain ⟨-, -, -, hz, ha, hb, -⟩ := hgl
  rcases (hz q).1 hq with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨(ha i).2.ne, 1, by omega, (ha i).1, iff_of_true (ha i).2 le_rfl⟩
  · exact ⟨(hb j).2.ne', 2, by omega, (hb j).1, iff_of_false (hb j).2.not_gt (by omega)⟩

/-- A gradient-like field has finitely many zeros. -/
theorem IsGradientLike.finite_zero (hgl : IsGradientLike γ w f a b) : {q | w q = 0}.Finite :=
  ((finite_range a).union (finite_range b)).subset fun q hq => (hgl.2.2.2.1 q).1 hq

/-- A gradient-like field, slowed at the ends, makes a boundary pair with its height. -/
theorem IsGradientLike.exists_isBoundaryPair (hgl : IsGradientLike γ w g a b) (hT : γ.tori = ∅)
    (hι : IsInteriorModel (n := 3) ι) : ∃ v₀ : M → EuclideanSpace ℝ (Fin 3), IsBoundaryPair ι v₀ g := by
  obtain ⟨hw, hg, -, -, -, -, ⟨hI, hm, hp, -⟩, hinc, hbv⟩ := id hgl
  obtain ⟨ρ, -, -, -, -, hE, -, -⟩ := γ.exists_isEndPair_slowed hT hι hg hw hm hp hI
    (fun q hq => abs_lt.1 (hgl.abs_lt_one_of_interior (fun _ h => hgl.abs_lt_one_of_zero h) hq))
    hbv hgl.finite_zero
    (fun q hq => (hgl.exists_index hq).2.imp fun k h => ⟨h.1, h.2.1⟩) hinc
  exact ⟨_, hι, hE.contMDiff_field, hE.contMDiff_height, hE.abs_le, hE.tangent, hE.eq_zero_iff,
    fun q _ hq => hE.increases q hq,
    mem_cocompact.2 ⟨_, hE.finite_zero.isCompact, fun y hy => hE.differential_pos hy⟩⟩

/-- The lower side of a gradient-like height with the germ of a boundary pair is a splitting set of
a relative Morse height. -/
theorem IsGradientLike.exists_isRelSplittingSet [T2Space P] (hgl : IsGradientLike γ w f a b)
    (hB : IsBoundaryPair ι v₀ g) (hfg : f =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] g) :
    ∃ f₁, IsRelFunction ι g f₁ ∧ IsRelSplittingSet ι v₀ g f₁ (lowerSide ι f) := by
  have hι := hB.isInteriorModel
  obtain ⟨hw, hf, -⟩ := id hgl
  have hlt : ∀ y, |f (ι y)| < 1 := fun y =>
    hgl.abs_lt_one_of_interior (fun _ h => hgl.abs_lt_one_of_zero h) (hι.mem_interior y)
  refine exists_isRelSplittingSet_endpoint hB hf hfg hlt
    (v := fun q => (show EuclideanSpace ℝ (Fin 3) from w q)) hw ?_ (fun y hy => ?_) fun y hy => ?_
  · exact (hgl.finite_zero.preimage hι.isOpenEmbedding.injective.injOn).subset fun y hy =>
      (hι.pullField_eq_zero_iff _ y).1 hy
  · obtain ⟨hne, k, hk, hs, hiff⟩ := hgl.exists_index ((hι.pullField_eq_zero_iff _ y).1 hy)
    exact ⟨hne, k, hs.isLinearZero_pullField hι hk (.of_forall fun _ => rfl), hiff⟩
  · rw [Canon.differential, mfderiv_comp y (hf.mdifferentiable (by simp) _)
      (hι.contMDiff.mdifferentiable (by simp) _)]
    show 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (ι y) (mfderiv (𝓡 3) (𝓡∂ 3) ι y
      (pullField ι (fun q => (show EuclideanSpace ℝ (Fin 3) from w q)) y)))
    rw [hι.mfderiv_pullField]
    exact hgl.mfderiv_pos (fun h0 => hy ((hι.pullField_eq_zero_iff _ y).2 h0)) (hlt y).ne

end Sutured

end
