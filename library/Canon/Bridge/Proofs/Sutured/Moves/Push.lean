/-
Diagrams pushed along moves of the lower side with compact support.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Isotopy
import Canon.Lemmas.Sutured.DiagramPushforward
import Canon.Lemmas.Sutured.Moves.Joined

/-!
# Diagrams follow compactly supported moves

A chain of flows with compact support on a model of the interior extends to an isotopy of `M` that
is the identity near the boundary.  It carries every balanced diagram to a diffeomorphic one, with
the same height near the boundary and the moved lower side.

## Main results

* `Sutured.Moves.IsCompactlyMovable.exists_isotopy`: the isotopy.
* `Sutured.Moves.exists_isCarriedTo_of_isCompactlyMovable`: the pushed diagram.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open EndFlow Canon

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] {P : Type u} [TopologicalSpace P] [T2Space P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M} {U V : Set P}

variable [CompactSpace M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}

/-- A compactly supported move of the lower side of a balanced diagram is followed by a diagram
carried by an isotopy that fixes the boundary, with the same height near the boundary. -/
theorem exists_isCarriedTo_of_isCompactlyMovable (hι : IsInteriorModel (n := 3) ι)
    (D : BalancedDiagram γ) (h : IsCompactlyMovable (lowerSide ι D.height) V) :
    ∃ D₂ : BalancedDiagram γ, D.IsCarriedTo D₂ ∧ lowerSide ι D₂.height = V ∧
      D₂.height =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] D.height ∧ (D.IsAdmissible → D₂.IsAdmissible) := by
  obtain ⟨H, hH, h0, hb, himg⟩ := h.exists_isotopy hι
  have hbd : ∀ τ, ∀ q ∈ (𝓡∂ 3).boundary M, H τ q = q := fun τ q hq => (hb τ q hq).self_of_nhds
  have ho : o.Preserves o (H 1) := BalancedDiagram.preserves_of_isotopy H hH h0
  set D₂ := D.pushforward (H 1) (hbd 1) ho
  have hf : D₂.height = D.height ∘ (H 1).symm := rfl
  refine ⟨D₂, ⟨H, hH, h0, hbd, Equiv.refl _, Equiv.refl _, range_comp (H 1) D.inclusion,
      fun i => ⟨range_comp (H 1) (D.lowerInM i), range_comp (H 1) (D.upperInM i)⟩⟩,
    Set.ext fun y => ?_, eventually_nhdsSet_iff_forall.2 fun q hq => ?_,
    (BalancedDiagram.isAdmissible_pushforward_iff (H 1) (hbd 1) D ho).2⟩
  · have hy : ι y ∈ (𝓡∂ 3).interior M := hι.mem_interior y
    obtain ⟨y₀, hy₀⟩ : (H 1).symm (ι y) ∈ range ι := by
      rw [hι.range_eq]
      exact apply_mem_interior (H 1).symm (fun q hq => by
        conv_lhs => rw [← (hb 1 q hq).self_of_nhds]
        exact (H 1).symm_apply_apply q) hy
    have hyy : H 1 (ι y₀) = ι y := by rw [hy₀, (H 1).apply_symm_apply]
    show D₂.height (ι y) < 0 ↔ y ∈ V
    rw [hf, comp_apply, ← hy₀, show D.height (ι y₀) < 0 ↔ y₀ ∈ lowerSide ι D.height from Iff.rfl,
      ← hι.isOpenEmbedding.injective.mem_set_image (s := V), ← himg, ← hyy,
      (injective_diffeo_coe (H 1)).mem_set_image, hι.isOpenEmbedding.injective.mem_set_image]
  · filter_upwards [hb 1 q hq] with x hx
    rw [hf, comp_apply]
    conv_lhs => rw [← hx, (H 1).symm_apply_apply]

end Sutured.Moves
