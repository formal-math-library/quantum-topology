/-
The tubed surface of a locally flat split manifold in a filling far from the slope.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.Collar
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.InFilling

/-!
# The tubed surface of a flat split

When the surface of a split of a compact manifold bounded by the torus has flat charts with the two
pieces on the two half spaces, the tubed surface in each filling is collared, so in a filling far
from the slope it is injective as soon as it is injective on the side of its tubes.

## Main results

* `CyclicSurgery.Split.nice_of_flat`: the surface and the second piece are locally simply
  connected.
* `CyclicSurgery.Split.exists_flat_chart_image`: the flat charts in a filling.
* `CyclicSurgery.Split.exists_injective_of_flat`: the tubed surface in the filling.
-/

open Set Metric Topology Real
open scoped NNReal

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- The flat charts make the surface and the second piece locally simply connected. -/
theorem nice_of_flat {n : M} (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ))
    (hn : n ∈ Φ.source)
    (hΦ : ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0)) :
    (∀ h : n ∈ S.surface, ∀ O ∈ 𝓝 (⟨n, h⟩ : S.surface), ∃ N : Set S.surface,
        IsOpen N ∧ ⟨n, h⟩ ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N) ∧
      ∀ h : n ∈ S.pieceTwo, ∀ O ∈ 𝓝 (⟨n, h⟩ : S.pieceTwo), ∃ N : Set S.pieceTwo,
        IsOpen N ∧ ⟨n, h⟩ ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source hn)
  have key : ∀ (Y : Set M) (Z : Set (EuclideanSpace ℝ (Fin 2) × ℝ)), Convex ℝ Z →
      (∀ y ∈ Φ.source, y ∈ Y ↔ Φ y ∈ Z) → ∀ h : n ∈ Y, ∀ O ∈ 𝓝 (⟨n, h⟩ : Y),
        ∃ N : Set Y, IsOpen N ∧ (⟨n, h⟩ : Y) ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := by
    intro Y Z hZ hYZ h
    have h' : Φ.symm (Φ n) ∈ Y := (Φ.left_inv hn).symm ▸ h
    have hstar : {x | Φ.symm x ∈ Y} ∩ ball (Φ n) ε = Z ∩ ball (Φ n) ε := by
      refine ext fun x => and_congr_left fun hx => ?_
      rw [mem_ofPred_eq, hYZ _ (Φ.map_target (hball hx)), Φ.right_inv (hball hx)]
    have := exists_simplyConnected_nhd_of_starConvex Φ.open_target
      Φ.symm.isOpenEmbedding_restrict (Φ.map_source hn) h'
      ⟨ε, hε, by
        rw [hstar]
        exact (hZ.inter (convex_ball _ _)).starConvex
          ⟨(hYZ n hn).1 h, mem_ball_self hε⟩⟩
    have e : (⟨Φ.symm (Φ n), h'⟩ : Y) = ⟨n, h⟩ := Subtype.ext (Φ.left_inv hn)
    rwa [e] at this
  refine ⟨key _ {x | x.2 = 0} ?_ fun y hy => ?_, key _ {x | x.2 ≤ 0} ?_ fun y hy => (hΦ y hy).2⟩
  · exact (convex_singleton (0 : ℝ)).linear_preimage (LinearMap.snd ℝ _ ℝ)
  · rw [surface, mem_inter_iff, (hΦ y hy).1, (hΦ y hy).2, and_comm, ← le_antisymm_iff]
    rfl
  · exact (convex_Iic (0 : ℝ)).linear_preimage (LinearMap.snd ℝ _ ℝ)

/-- The flat charts of a split give flat charts of the straight surface in a filling, away from
the chart about the torus. -/
theorem exists_flat_chart_image {W : Type*} [TopologicalSpace W] [T2Space M] {j : M → W}
    (hj : IsClosedEmbedding j) {P : TubedPosition W} (h₁ : P.pieceOne = j '' S.pieceOne)
    (h₂ : P.pieceTwo = j '' S.pieceTwo) (hKj : P.solid ∩ range j = j '' range S.torus)
    (hpos : ∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r)))
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0)) :
    ∀ x ∈ P.surface, x ∉ range P.chart →
      ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0) := by
  have hrange : range P.chart ⊇ j '' range S.collar := by
    rintro _ ⟨_, ⟨⟨q, r⟩, rfl⟩, rfl⟩
    exact ⟨(q, r), hpos q r⟩
  have hoff : ∀ {n}, n ∉ range S.torus → j n ∉ P.solid := fun {n} hn h =>
    hn (hj.injective.mem_set_image.1 (hKj ▸ ⟨h, mem_range_self n⟩))
  have hcov : P.solid ∪ range j = univ := by
    refine eq_univ_of_forall fun w => ?_
    rcases (P.union_eq_univ ▸ mem_univ w : w ∈ P.solid ∪ P.pieceOne ∪ P.pieceTwo) with
      (h | h) | h
    exacts [.inl h, .inr (image_subset_range _ _ (h₁ ▸ h)),
      .inr (image_subset_range _ _ (h₂ ▸ h))]
  -- off the torus the gluing map is open
  let U : Set M := (range S.torus)ᶜ
  have hU : IsOpen U := (isCompact_range S.torus.continuous).isClosed.isOpen_compl
  have hjU : IsOpenEmbedding fun n : U => j n := by
    refine ⟨hj.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
    have e : range (fun n : U => j n) = P.solidᶜ := by
      ext w
      constructor
      · rintro ⟨n, rfl⟩
        exact hoff n.2
      · intro hw
        obtain ⟨n, rfl⟩ := ((hcov ▸ mem_univ w : w ∈ P.solid ∪ range j)).resolve_left hw
        exact ⟨⟨n, fun hn => hw (hKj.symm ▸ mem_image_of_mem j hn : j n ∈ P.solid ∩ range j).1⟩,
          rfl⟩
    rw [e]
    exact P.isClosed_solid.isOpen_compl
  rintro x ⟨hx1, hx2⟩ hr
  rw [h₁] at hx1
  obtain ⟨n, hn1, rfl⟩ := hx1
  have hn2 : n ∈ S.pieceTwo := by
    rw [h₂] at hx2
    exact hj.injective.mem_set_image.1 hx2
  have hnc : n ∉ range S.collar := fun h => hr (hrange (mem_image_of_mem j h))
  have hnU : n ∈ U := fun ⟨q, hq⟩ => hnc ⟨(q, 0), hq⟩
  obtain ⟨Φ, hnΦ, hΦ⟩ := hflat n ⟨hn1, hn2⟩ hnc
  have : Nonempty U := ⟨⟨n, hnU⟩⟩
  refine ⟨(hjU.toOpenPartialHomeomorph _).symm.trans
    ((hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans Φ), ?_, ?_⟩
  · have e := hjU.toOpenPartialHomeomorph_left_inv _ (x := (⟨n, hnU⟩ : U))
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    refine ⟨⟨⟨n, hnU⟩, mem_univ _, rfl⟩, ?_⟩
    rw [show j n = (fun n : U => j n) ⟨n, hnU⟩ from rfl, e]
    simpa using hnΦ
  · intro y hy
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hy
    obtain ⟨⟨m, -, rfl⟩, -, hm⟩ := hy
    rw [hjU.toOpenPartialHomeomorph_left_inv] at hm
    have e : (((hjU.toOpenPartialHomeomorph _).symm.trans
        ((hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans Φ)) (j m)) = Φ m := by
      show Φ ((hjU.toOpenPartialHomeomorph _).symm ((fun n : U => j n) m) : U) = _
      rw [hjU.toOpenPartialHomeomorph_left_inv]
    rw [e]
    rw [h₁, TubedPosition.outer, mem_union, h₂, hj.injective.mem_set_image,
      hj.injective.mem_set_image, or_iff_right (hoff m.2)]
    exact hΦ _ hm

/-- **Tubing away from the slope, locally flat form.** In a filling along a curve of class `(a, b)` with `2 ≤ |b|`
of a compact manifold bounded by the torus, the tubed surface of a flat split with
boundary-incompressible surface is injective in its outer side, and in the filling as soon as it
is injective on the side of its tubes. -/
theorem exists_injective_of_flat [CompactSpace M] {W : Type*} [TopologicalSpace W] {a b : ℤ}
    (hab : IsCoprime a b) (hb : 2 ≤ |b|) (hbd : range S.torus = TopManifold.boundary 3 M)
    (δ : C(Circle, Circle × Circle)) (hδ : δ.Homotopic ⟨fun u => (u ^ a, u ^ b), by fun_prop⟩)
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (δ u)) W)
    (hT : ∀ q, Function.Injective (FundamentalGroup.map S.torus q))
    (hF : Manifold3.IsBoundaryIncompressibleRel (range S.torus) S.surface)
    (htub : IsPathConnected (S.surface ∪ S.pieceOne ∩ range S.torus))
    (htwo : IsPathConnected S.pieceTwo)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0)) :
    ∃ (j : M → W) (P : TubedPosition W), IsClosedEmbedding j ∧ P.num = S.num ∧
      P.pieceOne = j '' S.pieceOne ∧ P.pieceTwo = j '' S.pieceTwo ∧
      P.solid ∩ range j = j '' range S.torus ∧
      (∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r))) ∧
      (∀ x : P.tubed, Function.Injective (FundamentalGroup.map
        (⟨Set.inclusion P.tubed_subset_outer, continuous_inclusion _⟩ : C(P.tubed, P.outer)) x)) ∧
      ((∀ x, Function.Injective (FundamentalGroup.map
          (⟨Set.inclusion (union_subset inter_subset_left inter_subset_left),
            continuous_inclusion _⟩ : C(P.tubed, P.pieceOne)) x)) →
        ∀ x : P.tubed, Function.Injective
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(P.tubed, W)) x)) := by
  obtain ⟨j, P, hj, hnum, h₁, h₂, hKj, hpos, hout, hall⟩ := S.exists_position_injective hab hb δ hδ hW hT
    hF htub htwo
    (fun n hn => by
      obtain ⟨Φ, hnΦ, hΦ⟩ := hflat _ n.2 hn
      exact (S.nice_of_flat Φ hnΦ hΦ).1 n.2)
    (fun n h1 hn => by
      obtain ⟨Φ, hnΦ, hΦ⟩ := hflat _ ⟨h1, n.2⟩ hn
      exact (S.nice_of_flat Φ hnΦ hΦ).2 n.2)
  refine ⟨j, P, hj, hnum, h₁, h₂, hKj, hpos, hout, ?_⟩
  have hWm := hW.isTopologicalManifold_filling
  have := hWm.t2Space
  have := hWm.secondCountableTopology
  have := hW.compactSpace_filling
  have hWint : Canon.manifoldInterior 3 W = univ := eq_univ_of_forall
    (hWm.boundary_eq_empty_iff.1 (hW.boundary_eq_empty (by rw [iUnion_const, hbd])))
  have := hW.1.t2Space
  obtain ⟨C, hC, hup, hdown⟩ :=
    P.exists_twoSidedCut hWint (S.exists_flat_chart_image hj h₁ h₂ hKj hpos hflat)
  exact hall C hC hup hdown

end CyclicSurgery.Split
