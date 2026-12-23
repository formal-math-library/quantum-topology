/-
The Euler characteristic of the bundle part is the sum over its components.
-/
import Canon.Lemmas.SkeinStructure.Guts.GutsEuler

/-!
# The components of the bundle part

A fibred submanifold of a compact manifold is a compact manifold with finitely many components,
so the Euler characteristic of its bundle part is the sum of theirs.

## Main results

* `SkeinStructure.Guts.exists_finset_eulerCharacteristic_intervalBundlePart`
-/

open Set Topology AlgebraicTopology TopManifold Manifold3
open scoped unitInterval Manifold

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type} [TopologicalSpace X] {P C : Set X}

/-- The bundle components are finitely many and their Euler characteristics add up to that of the
bundle part. -/
theorem exists_finset_eulerCharacteristic_intervalBundlePart [CompactSpace X]
    (hX : IsTopologicalManifold 3 X) (hC : IsFibredSubmanifold P C) :
    ∃ s : Finset (Set X),
      (∀ W, W ∈ s ↔ ∃ x ∈ intervalBundlePart P C, connectedComponentIn C x = W) ∧
      eulerCharacteristic ↥(intervalBundlePart P C) = ∑ W ∈ s, eulerCharacteristic ↥W := by
  classical
  have := hX.t2Space
  obtain ⟨k, c, h, -⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hC
  have hY := h.isTopologicalManifold (n := 2) hX (isTopologicalManifold_fin_prod
    (isTopologicalManifold_circle.prod_one isTopologicalManifold_unitInterval) k)
  have : CompactSpace ↥C := isCompact_iff_compactSpace.1 h.isClosed.isCompact
  choose e he using hY.exists_halfSpace_chart
  let : ChartedSpace (EuclideanHalfSpace 3) ↥C :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) ↥C
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_components (𝓡∂ 3) ↥C
  have : Finite (ConnectedComponents ↥C) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents ↥C)
  let W : ConnectedComponents ↥C → Set ↥C := fun a => ConnectedComponents.mk ⁻¹' {a}
  let t : Finset (ConnectedComponents ↥C) :=
    Finset.univ.filter fun a => IsIntervalBundlePiece P (Subtype.val '' W a)
  have hcomp : ∀ x : ↥C,
      Subtype.val '' W (ConnectedComponents.mk x) = connectedComponentIn C x := fun x => by
    simp only [W, connectedComponents_preimage_singleton, connectedComponentIn_eq_image x.2]
  have hmem : ∀ x : ↥C,
      ConnectedComponents.mk x ∈ t ↔ (x : X) ∈ intervalBundlePart P C := fun x => by
    simp [t, hcomp, intervalBundlePart, x.2]
  have hinj : InjOn (fun a => Subtype.val '' W a) ↑t := fun a _ b _ hab => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, hy, hxy⟩ : (x : X) ∈ Subtype.val '' W b :=
      (show Subtype.val '' W (ConnectedComponents.mk x) = Subtype.val '' W b from hab).subset
        (mem_image_of_mem _ rfl)
    rw [← Subtype.ext hxy]
    exact hy
  obtain ⟨-, -, -, hsum⟩ := exists_isHomologyFinite_of_parts W
    (fun a => ((isClopen_discrete _).preimage ConnectedComponents.continuous_coe).2)
    (fun a b hab => disjoint_left.2 fun x hx hx' => hab (hx.symm.trans hx')) t fun a _ => hN a
  refine ⟨t.image fun a => Subtype.val '' W a, fun V => ?_, ?_⟩
  · simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      exact ⟨x, (hmem x).1 ha, (hcomp x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (hmem ⟨x, hx.1⟩).2 hx, hcomp ⟨x, hx.1⟩⟩
  · have hB : Subtype.val '' (⋃ a ∈ t, W a) = intervalBundlePart P C := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨a, ha, rfl⟩ := mem_iUnion₂.1 hy
        exact (hmem y).1 ha
      · exact fun hx => ⟨⟨x, hx.1⟩, mem_iUnion₂.2 ⟨_, (hmem ⟨x, hx.1⟩).2 hx, rfl⟩, rfl⟩
    rw [Finset.sum_image hinj, ← hB, eulerCharacteristic_eq_of_homeomorph
      (IsEmbedding.subtypeVal.homeomorphImage _).symm, hsum]
    exact Finset.sum_congr rfl fun a _ =>
      eulerCharacteristic_eq_of_homeomorph (IsEmbedding.subtypeVal.homeomorphImage _)

end SkeinStructure.Guts

end
