/-
The setting of the sides of a minimal split, closed under exchanging the pieces.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.SplitCase
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.Separates

/-!
# The setting of the two sides

What the proof about one side asks of a split: it bounds the manifold at its torus, is flat and
connected, straight in coordinates of the given torus whose first circle has the slope, its
surface is injective, and what compressing leaves within one piece, with fewer circles of the
slope, is boundary parallel.  The exchanged split is in the same setting, and so is a split with
fewest circles among separating surfaces, if what compressing leaves within its pieces separates.

## Main definitions

* `CyclicSurgery.Split.IsSideSetting`: the setting.

## Main results

* `CyclicSurgery.Split.IsSideSetting.swap`: the exchanged split.
* `CyclicSurgery.Split.isSideSetting_of_minimal`: a split with fewest circles.
-/

open Set Function Topology Real
open scoped Manifold ContDiff

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The setting of a side of a split for surfaces of the slope `±(a, b)` on the torus `τ`. -/
structure IsSideSetting (τ : Circle × Circle → M) (a b : ℤ) (S : Split M) : Prop where
  range_torus : range S.torus = TopManifold.boundary 3 M
  isPathConnected_surface : IsPathConnected S.surface
  isPathConnected_pieceOne : IsPathConnected S.pieceOne
  isPathConnected_pieceTwo : IsPathConnected S.pieceTwo
  flat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0)
  coordinates : ∃ Ψ : Circle × Circle ≃ₜ Circle × Circle, (∀ q, S.torus q = τ (Ψ q)) ∧
    (((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
        ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
      ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
        ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩)
  isPi1Injective : Manifold3.IsPi1Injective S.surface
  parallel_pieceOne : ∀ G : Set M, Canon.IsSmoothTwoSidedSurface G → IsConnected G →
    (G ∩ range τ).Nonempty → HasSlope τ a b G → Manifold3.IsPi1Injective G →
    IsCompressedWithin τ a b G S.pieceOne (2 * S.num) →
    Nat.card (ConnectedComponents (τ ⁻¹' G)) < 2 * S.num →
      Manifold3.IsBoundaryParallel G
  parallel_pieceTwo : ∀ G : Set M, Canon.IsSmoothTwoSidedSurface G → IsConnected G →
    (G ∩ range τ).Nonempty → HasSlope τ a b G → Manifold3.IsPi1Injective G →
    IsCompressedWithin τ a b G S.pieceTwo (2 * S.num) →
    Nat.card (ConnectedComponents (τ ⁻¹' G)) < 2 * S.num →
      Manifold3.IsBoundaryParallel G

/-- The exchanged split is in the same setting. -/
theorem IsSideSetting.swap {τ : Circle × Circle → M} {a b : ℤ} {S : Split M}
    (h : IsSideSetting τ a b S) : IsSideSetting τ a b S.swap where
  range_torus := S.range_swap_torus.trans h.range_torus
  isPathConnected_surface := S.swap_surface.symm ▸ h.isPathConnected_surface
  isPathConnected_pieceOne := h.isPathConnected_pieceTwo
  isPathConnected_pieceTwo := h.isPathConnected_pieceOne
  flat := S.swap_flat h.flat
  coordinates := by
    obtain ⟨Ψ, hP, hΨ⟩ := h.coordinates
    obtain ⟨Ψ', hP', hΨ'⟩ := S.exists_swap_coordinates hP
    exact ⟨Ψ', hP', hΨ.imp hΨ'.trans hΨ'.trans⟩
  isPi1Injective := S.swap_surface.symm ▸ h.isPi1Injective
  parallel_pieceOne := h.parallel_pieceTwo
  parallel_pieceTwo := h.parallel_pieceOne

/-- **The setting of a minimal split.** A split with fewest circles among separating surfaces is
in the setting, as soon as the surfaces of the slope with group in one of its pieces separate. -/
theorem isSideSetting_of_minimal [T2Space M] [CompactSpace M]
    {τ : Circle × Circle → M} {a b : ℤ} (S : Split M)
    {Ψ : Circle × Circle ≃ₜ Circle × Circle} (hP : ∀ q, S.torus q = τ (Ψ q))
    (hΨ : ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
        ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
      ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
        ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩)
    (hbd : range S.torus = TopManifold.boundary 3 M) (hpc : IsPathConnected S.surface)
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hinj : Manifold3.IsPi1Injective S.surface)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hmin : ∀ G : Set M, TopManifold.IsProperSubmanifold 3 2 G → IsConnected G →
      (G ∩ range τ).Nonempty → HasSlope τ a b G → Manifold3.IsPi1Injective G →
      ¬ IsPreconnected Gᶜ → Nat.card (ConnectedComponents (τ ⁻¹' G)) < 2 * S.num →
        Manifold3.IsBoundaryParallel G)
    (hsep : ∀ G : Set M, Canon.IsSmoothTwoSidedSurface G → IsConnected G →
      (G ∩ range τ).Nonempty → HasSlope τ a b G → Manifold3.IsPi1Injective G →
      IsCompressedWithin τ a b G S.pieceOne (2 * S.num) ∨
        IsCompressedWithin τ a b G S.pieceTwo (2 * S.num) → ¬ IsPreconnected Gᶜ) :
    IsSideSetting τ a b S where
  range_torus := hbd
  isPathConnected_surface := hpc
  isPathConnected_pieceOne := h₁
  isPathConnected_pieceTwo := h₂
  flat := hflat
  coordinates := ⟨Ψ, hP, hΨ⟩
  isPi1Injective := hinj
  parallel_pieceOne G hG hGc hne hs hi hin hlt :=
    hmin G hG.isProperlyEmbeddedSurface.isProperSubmanifold hGc hne hs hi
      (hsep G hG hGc hne hs hi (.inl hin)) hlt
  parallel_pieceTwo G hG hGc hne hs hi hin hlt :=
    hmin G hG.isProperlyEmbeddedSurface.isProperSubmanifold hGc hne hs hi
      (hsep G hG hGc hne hs hi (.inr hin)) hlt

end CyclicSurgery.Split

end
