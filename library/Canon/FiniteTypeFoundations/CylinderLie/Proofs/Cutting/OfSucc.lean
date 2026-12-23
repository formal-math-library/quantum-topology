/-
A surgery on a clasper of degree k + 1 is one of degree k.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.Bridge
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.OneNodeFewer
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.OpenSurgery
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.RegluingReplace

/-!
# Degree `k + 1` gives degree `k`

In the interior piece of a surgery of degree `k + 1` an end node is cut off, with the gluing
unchanged outside a compact part of the piece; so the same cobordism is a result of a surgery of
degree `k` in the same piece.

Route: the split of an edge and the tame end of a tree, read over star charts, with the surgery
in the piece pushed into the cobordism.

## Main results

* `FiniteTypeFoundations.Cobordism.IsSurgeryAlong.of_eventuallyEq`
* `FiniteTypeFoundations.Cobordism.IsYkSurgery.of_succ`
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ} {M N : Cobordism g f}

/-- In an interior piece a surgery may be replaced by one whose gluing agrees with its own
outside a compact set. -/
theorem Cobordism.IsSurgeryAlong.of_eventuallyEq {P : M.InteriorPiece} {ι ι' : Type}
    {τ : ι → Circle × ℂ → P.space.carrier} {τ' : ι' → Circle × ℂ → P.space.carrier}
    {W' : Type} [TopologicalSpace W'] [T2Space W']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W'] [IsManifold (𝓡 3) ∞ W']
    {oW : Manifold.Orientation (𝓡 3) W'} {σ : ι → Circle × ℂ → W'} {σ' : ι' → Circle × ℂ → W'}
    {ψ ψ' : P.space.carrier → W'}
    (h : Canon.IsFramedSurgeryGluing P.space.orientation.toOther oW.toOther τ σ ψ)
    (h' : Canon.IsFramedSurgeryGluing P.space.orientation.toOther oW.toOther τ' σ' ψ')
    (hψ : ψ' =ᶠ[cocompact P.space.carrier] ψ)
    {κ : ι → ℝ × ℂ → P.space.carrier}
    (hκ : ∀ i t w, ‖w‖ ≤ 1 → κ i (t, w) = τ i (Circle.exp t, w))
    {κ' : ι' → ℝ × ℂ → P.space.carrier}
    (hκ' : ∀ i t w, ‖w‖ ≤ 1 → κ' i (t, w) = τ' i (Circle.exp t, w))
    (hN : M.IsSurgeryAlong P κ N) : M.IsSurgeryAlong P κ' N := by
  have := M.isTopologicalManifold.2.1
  obtain ⟨hr, hκo, hκc⟩ := Cutting.isTopologicalRegluing_of_gluing h hκ
  obtain ⟨hr', hκo', hκc'⟩ := Cutting.isTopologicalRegluing_of_gluing h' hκ'
  refine IsSurgeryRelBoundary.of_eventuallyEq P.isOrientedPiece.1 hκo hr hκo' hr' hψ hκc hκc'
    (fun u ⟨w, hw⟩ => ?_) hN
  obtain ⟨-, hint, -⟩ := P.isOrientedPiece.2 w
  have hb : M.param u ∈ TopManifold.manifoldBoundary 3 M.carrier :=
    M.range_param ▸ mem_range_self u
  exact hint (hw ▸ hb)

/-- **A surgery of degree `k + 1` is a surgery of degree `k`**, for positive `k`. -/
theorem Cobordism.IsYkSurgery.of_succ {k : ℕ} (hk : 1 ≤ k) (h : M.IsYkSurgery (k + 1) N) :
    M.IsYkSurgery k N := by
  obtain ⟨P, G, hc, ha, hn, U, κ, hκ, hN⟩ := h
  obtain ⟨τ, Q, hl, hagree, hQc, hQa, hQn, hto⟩ := Cutting.exists_otherClasper hc ha hκ
  have : Nonempty (Fin G.numEdges × Bool) := by
    obtain ⟨ends, -⟩ := hκ
    exact ⟨ends (.inr (.inr (⟨0, by omega⟩, 0)))⟩
  obtain ⟨W', _, _, _, _, o', σ, ψ, hg⟩ := Cutting.exists_open_gluing hl
  obtain ⟨ρ, σ₁, ψ₁, hρ, hg₁, hψ₁⟩ :=
    hto (o' := Manifold.Orientation.ofOther o') hg
  obtain ⟨T, ρ₂, σ₂, ψ₂, hTc, hTa, hTn, hρ₂, hg₂, hψ₂⟩ :=
    Cutting.exists_pred_numNodes_gluing hQc hQa (by omega) hρ hg₁
  obtain ⟨G', U', τ', σ₃, ψ₃, hc', ha', hn', -, hU', hg₃, hψ₃⟩ :=
    Cutting.exists_starClasper_gluing hTc hTa hρ₂ hg₂
  exact ⟨P, G', hc', ha', by omega, U', _, hU',
    Cobordism.IsSurgeryAlong.of_eventuallyEq hg hg₃ (hψ₃.trans (hψ₂.trans hψ₁)) hagree
      (fun _ _ _ _ => rfl) hN⟩

end FiniteTypeFoundations

end
