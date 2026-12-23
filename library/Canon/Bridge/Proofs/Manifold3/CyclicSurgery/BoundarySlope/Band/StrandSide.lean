/-
The side of some filled strands with the group of the first piece.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Far
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.StageSide
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.StrandStage

/-!
# The side of some filled strands

With the strands `L` filled and the bands of some others taken out, the stage is the side of a
punctured closed surface, and its group is that of the first piece with the circles of `L` killed,
compatibly with each set through the base point that lies in the surface and off the discs.

## Main results

* `CyclicSurgery.Split.exists_strands_side`
-/

open Set Function Metric Topology Real FundamentalGroup Canon
open scoped Manifold ContDiff NNReal

noncomputable section

namespace CyclicSurgery.Split

open TubedPosition.SolidParam

variable {M W : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace W] [T2Space W]
  [CompactSpace W] [SecondCountableTopology W] {S : Split M} {P : TubedPosition W}
  (E : P.SolidParam) (hW : Canon.manifoldInterior 3 W = univ)
  (hor : Canon.IsOrientableManifold 3 W)
  (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))
  {j : M → W} (hnum : P.num = S.num) (hj : IsEmbedding j)
  (hone : P.pieceOne = j '' S.pieceOne) (htwo : P.pieceTwo = j '' S.pieceTwo)
  (hpos : ∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r)))
  [PathConnectedSpace S.surface] [PathConnectedSpace S.pieceOne]

omit [T2Space M] [T2Space W] [CompactSpace W] [SecondCountableTopology W]
  [PathConnectedSpace S.surface] [PathConnectedSpace S.pieceOne] in
include hpos in
/-- A point of the first piece far from some circles is at no disc of radius two at their
angles. -/
theorem notMem_discs_of_far {Θ : Set Circle} {y : M} (hj : IsEmbedding j)
    (hy : y ∈ S.pieceOne) (hone : P.pieceOne = j '' S.pieceOne)
    (hfar : ∀ q, S.collar q = y → q.1.2 ∈ Θ → 1 < q.2) :
    j y ∉ E.hat '' (closedBall 0 2 ×ˢ Θ) := by
  rintro ⟨⟨z, θ⟩, ⟨hz, hθ⟩, he⟩
  have h1 : E.hat (z, θ) ∈ P.pieceOne := by
    rw [he, hone]
    exact mem_image_of_mem _ hy
  rw [E.hat_mem_pieceOne] at h1
  obtain ⟨q, hq⟩ := exists_radial_eq (x := (z, θ)) (fun h => by
    rw [show z = 0 from h, norm_zero] at h1; linarith [h1.1])
  have hn : ‖z‖ = radius q.2 := by rw [← norm_radial_fst, hq]
  have h0 : 0 ≤ q.2 := one_le_radius_iff.1 (hn ▸ h1.1)
  have hq' : j (S.collar (q.1, q.2.toNNReal)) = j y := by
    rw [← hpos, Real.coe_toNNReal _ h0, ← he, ← hq, E.hat_radial]
  have hlt := hfar _ (hj.injective hq') (by
    rw [show q.1.2 = θ from congrArg Prod.snd hq]
    exact hθ)
  rw [mem_closedBall_zero_iff, hn, radius_of_nonneg h0] at hz
  have : (1 : ℝ) < q.2.toNNReal := by exact_mod_cast hlt
  rw [Real.coe_toNNReal _ h0] at this
  linarith

include hW hor hflat hnum hj hone htwo hpos in
/-- **The side of some strands.** -/
theorem exists_strands_side (x₀ : S.surface) (hx₀ : ∀ q, S.collar q = (x₀ : M) → 2 ≤ q.2)
    {L K : Finset ℕ} (hL : L ⊆ Finset.range P.num) (hK : K ⊆ Finset.range P.num)
    (hLK : Disjoint L K) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SigmaCompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (T : ClosedOrientedManifold 2)
      (Φ : T.carrier ≃ₜ E.stageSurface (strandArcs P.num L ∪ strandArcs P.num K))
      (Q : Set T.carrier) (Ls : LevelSide T Q N) (z : (Qᶜ : Set T.carrier))
      (ι : C(Ls.side, E.stage (strandArcs P.num L)))
      (ψ : FundamentalGroup Ls.side (Ls.inclusion z) ≃*
        FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸
          S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)),
      (∀ p, p ∈ Q ↔ (Φ p : W) ∈ E.centres (strandArcs P.num K)) ∧ ConnectedSpace T.carrier ∧
      (Φ z : W) = j x₀ ∧
      (∀ y, Bijective (FundamentalGroup.map ι y)) ∧
      (∀ y, (ι (Ls.inclusion y) : W) ∈ E.stageSurface (strandArcs P.num L)) ∧
      ∀ (Y : Set M) (hY1 : Y ⊆ S.pieceOne) (Z : Set Circle), IsClosed Z →
        Disjoint (strandArcs P.num K) Z →
        (∀ q : (Circle × Circle) × ℝ≥0, S.collar q ∈ Y → q.1.2 ∉ Z → ∀ r,
          S.collar (q.1, r) ∈ Y) →
        ∀ (s : C(Y, (Qᶜ : Set T.carrier))), (∀ y, (Φ (s y) : W) = j y) →
        ∀ (y₀ : Y) (hy : Set.inclusion hY1 y₀ = Set.inclusion inter_subset_left x₀)
          (hz : s y₀ = z) (c : FundamentalGroup Y y₀),
          ψ (FundamentalGroup.map Ls.inclusion z (mapOfEq s hz c)) =
            QuotientGroup.mk
              (mapOfEq ⟨Set.inclusion hY1, continuous_inclusion hY1⟩ hy c) := by
  have hP : P.surface = j '' S.surface := by
    rw [TubedPosition.surface, hone, htwo, ← image_inter hj.injective]; rfl
  obtain ⟨N, i₁, i₂, i₃, i₄, i₅, ν, T, Φ, Q, Ls, ι, hQ, hι, hιb, hfix, hbd⟩ :=
    E.exists_stage_side (isArcs_strandArcs P.num_pos L) (isArcs_strandArcs P.num_pos K)
      (disjoint_strandArcs P.num_pos hL hK hLK) hW hor hflat
      (hone ▸ (isPathConnected_iff_pathConnectedSpace.2 inferInstance).image hj.continuous)
      (hP ▸ (isPathConnected_iff_pathConnectedSpace.2 inferInstance).image hj.continuous)
  have hnum' : ∀ θ ∈ caps P (strandArcs P.num K), θ ∈ strandArcs P.num K := fun θ h => h.1
  have hfar₀ := notMem_discs_of_far E hpos hj x₀.2.1 hone
    (Θ := caps P (strandArcs P.num K)) fun q hq _ => lt_of_lt_of_le one_lt_two (hx₀ q hq)
  have hmem₀ : j x₀ ∈ E.stageSurface (strandArcs P.num L ∪ strandArcs P.num K) :=
    E.surface_subset_stageSurface (hP ▸ mem_image_of_mem _ x₀.2)
  let z : (Qᶜ : Set T.carrier) := ⟨Φ.symm ⟨j x₀, hmem₀⟩, fun h => by
    have h' := (hQ _).1 h
    rw [Homeomorph.apply_symm_apply] at h'
    obtain ⟨⟨w, θ⟩, ⟨hw, hθ⟩, e⟩ := h'
    exact hfar₀ ⟨(w, θ), ⟨by simp [show w = 0 from hw], hθ⟩, e⟩⟩
  have hzval : (Φ z : W) = j x₀ := by simp [z]
  let k : C(S.pieceOne, E.stage (strandArcs P.num L)) :=
    ⟨fun y => ⟨j y, E.pieceOne_subset_stage (hone ▸ mem_image_of_mem _ y.2)⟩,
      (hj.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨θ, hθ⟩ := exists_stage_quotient E hnum hj hone hpos x₀ L k fun _ => rfl
  have hbase : ι (Ls.inclusion z) = k (Set.inclusion inter_subset_left x₀) := Subtype.ext (by
    show (ι (Ls.inclusion z) : W) = j x₀
    rw [hι]
    exact (hfix z z.2 (hzval ▸ hfar₀)).trans hzval)
  let lam : FundamentalGroup Ls.side (Ls.inclusion z) ≃*
      FundamentalGroup (E.stage (strandArcs P.num L)) (k (Set.inclusion inter_subset_left x₀)) :=
    MulEquiv.ofBijective (mapOfEq ι hbase) (bijective_mapOfEq hbase (hιb _))
  have hT : ConnectedSpace T.carrier := by
    have := isPathConnected_iff_pathConnectedSpace.1 (E.isPathConnected_stageSurface
      ((isArcs_strandArcs P.num_pos L).union (isArcs_strandArcs P.num_pos K))
      (hP ▸ (isPathConnected_iff_pathConnectedSpace.2 inferInstance).image hj.continuous))
    exact Φ.symm.surjective.connectedSpace Φ.symm.continuous
  refine ⟨N, i₁, i₂, i₃, i₄, i₅, T, Φ, Q, Ls, z, ι, lam.trans θ.symm, hQ, hT, hzval, hιb,
    fun y => hι _ ▸ hbd y y.2, ?_⟩
  intro Y hY1 Z hZ hdis hYray s hs y₀ hy hz c
  refine θ.injective ?_
  rw [hθ, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  show mapOfEq ι hbase (FundamentalGroup.map Ls.inclusion z (mapOfEq s hz c)) = _
  let f : C(Y, E.stage (strandArcs P.num L)) := ι.comp (Ls.inclusion.comp s)
  let g : C(Y, E.stage (strandArcs P.num L)) :=
    k.comp ⟨Set.inclusion hY1, continuous_inclusion hY1⟩
  have hf₀ : f y₀ = k (Set.inclusion inter_subset_left x₀) :=
    (congrArg (fun p => ι (Ls.inclusion p)) hz).trans hbase
  have hg₀ : g y₀ = k (Set.inclusion inter_subset_left x₀) := congrArg k hy
  have h1 : mapOfEq f hf₀ = mapOfEq g hg₀ := S.mapOfEq_eq_of_eqOn_far
    (Θ := caps P (strandArcs P.num K)) (finite_caps (P := P) _).isClosed hZ
    (hdis.mono_left hnum') hYray
    (fun y hfar => Subtype.ext (by
      show (ι (Ls.inclusion (s y)) : W) = j y
      rw [hι]
      exact (hfix (s y) (s y).2 (hs y ▸ notMem_discs_of_far E hpos hj (hY1 y.2) hone hfar)).trans
        (hs y)))
    (fun q hq => .inr (hx₀ q (hq.trans (congrArg Subtype.val hy)))) hf₀ hg₀
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  have h := DFunLike.congr_fun h1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))
  simp only [mapOfEq_apply] at h ⊢
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  · exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

end CyclicSurgery.Split

end
