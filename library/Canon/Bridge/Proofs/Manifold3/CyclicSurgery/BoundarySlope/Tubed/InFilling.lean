/-
The tubed surface of a split manifold in a filling far from the slope of the surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.Filling
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.Surroundings

/-!
# The tubed surface in a filling

A manifold split along a connected boundary-incompressible surface, straight at its torus with
the first coordinate along the slope of the surface, is filled along a slope at distance at least
two from it.  Then the tubed surface is injective in its outer side, and in the whole filling as
soon as it is injective on the side of its tubes.

## Main results

* `CyclicSurgery.Split.exists_position_injective`
-/

open Set Metric Topology Real
open scoped NNReal

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- The surface of a split. -/
def surface : Set M := S.pieceOne ∩ S.pieceTwo

/-- **Tubing away from the slope.** In a filling along a curve of class `(a, b)` with `2 ≤ |b|` the tubed surface of
a split with boundary-incompressible surface is injective on fundamental groups in its outer side,
and in the filling when it is collared there and injective on the side of its tubes. -/
theorem exists_position_injective {W : Type*} [TopologicalSpace W] {a b : ℤ}
    (hab : IsCoprime a b) (hb : 2 ≤ |b|) (δ : C(Circle, Circle × Circle))
    (hδ : δ.Homotopic ⟨fun u => (u ^ a, u ^ b), by fun_prop⟩)
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (δ u)) W)
    (hT : ∀ q, Function.Injective (FundamentalGroup.map S.torus q))
    (hF : Manifold3.IsBoundaryIncompressibleRel (range S.torus) S.surface)
    (htub : IsPathConnected (S.surface ∪ S.pieceOne ∩ range S.torus))
    (htwo : IsPathConnected S.pieceTwo)
    (hnice : ∀ n : S.surface, (n : M) ∉ range S.collar →
      ∀ O ∈ 𝓝 n, ∃ N : Set S.surface, IsOpen N ∧ n ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hnice₂ : ∀ n : S.pieceTwo, (n : M) ∈ S.pieceOne → (n : M) ∉ range S.collar →
      ∀ O ∈ 𝓝 n, ∃ N : Set S.pieceTwo, IsOpen N ∧ n ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N) :
    ∃ (j : M → W) (P : TubedPosition W), IsClosedEmbedding j ∧ P.num = S.num ∧
      P.pieceOne = j '' S.pieceOne ∧ P.pieceTwo = j '' S.pieceTwo ∧
      P.solid ∩ range j = j '' range S.torus ∧
      (∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r))) ∧
      (∀ x : P.tubed, Function.Injective (FundamentalGroup.map
        (⟨Set.inclusion P.tubed_subset_outer, continuous_inclusion _⟩ : C(P.tubed, P.outer)) x)) ∧
      ∀ C : Canon.TwoSidedCut W, C.surface = P.tubed →
        (∀ s t, 0 ≤ t → C.collar (s, t) ∈ P.outer) →
        (∀ s t, t ≤ 0 → C.collar (s, t) ∈ P.pieceOne) →
        (∀ x, Function.Injective (FundamentalGroup.map
          (⟨Set.inclusion (union_subset inter_subset_left inter_subset_left),
            continuous_inclusion _⟩ : C(P.tubed, P.pieceOne)) x)) →
        ∀ x : P.tubed, Function.Injective
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(P.tubed, W)) x) := by
  have hM := hW.1
  have : T2Space M := hM.t2Space
  obtain ⟨j, g, hg⟩ := hW.2.2
  have : T2Space W := hg.t2Space
  have hniceW := nice_of_isTopologicalManifold hW.isTopologicalManifold_filling
  obtain ⟨P, hnum, hK, h₁, h₂, hpos, θ, α, β, hθ, hcop, hvan⟩ :=
    S.exists_tubedPosition hg δ hδ (fun u => rfl)
  have hj := hg.1.isEmbedding
  have hα : 2 ≤ |α| := by
    rw [Int.abs_eq_natAbs, natAbs_exponent_eq hvan hcop hab, ← Int.abs_eq_natAbs]
    exact hb
  have hrange : range P.chart ⊇ j '' range S.collar := by
    rintro _ ⟨_, ⟨⟨q, r⟩, rfl⟩, rfl⟩
    exact ⟨(q, r), hpos q r⟩
  have hsolid : IsPathConnected P.solid := by
    rw [hK, ← image_univ]
    refine IsPathConnected.image ?_ (hg.2.1 ()).continuous
    have h1 : PathConnectedSpace (closedBall (0 : ℂ) 1) :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
    have h2 : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    exact isPathConnected_univ
  have hKj : P.solid ∩ range j = j '' range S.torus := by
    rw [hK, inter_comm]
    exact hg.2.2.2.2.1 ()
  have hX : IsPathConnected P.tubed := by
    have e : P.tubed = j '' (S.surface ∪ S.pieceOne ∩ range S.torus) := by
      rw [image_union, image_inter hj.injective, ← hKj, TubedPosition.tubed, TubedPosition.surface,
        h₁, h₂, ← image_inter hj.injective, ← inter_assoc, inter_right_comm,
        inter_eq_left.2 (image_subset_range _ _), surface]
    rw [e]
    exact htub.image hj.continuous
  have hY : IsPathConnected P.outer :=
    P.isPathConnected_outer hsolid (h₂ ▸ htwo.image hj.continuous)
  have hniceX := P.nice_tubed_of_embedding hj h₁ h₂ (A₁ := S.pieceOne) (A₂ := S.pieceTwo)
    (fun n hn => hnice n fun h => hn (hrange (mem_image_of_mem j h)))
  have hniceY := P.nice_outer_of_embedding hj h₁ h₂ hniceW
    (fun n hn hr => hnice₂ n hn fun h => hr (hrange (mem_image_of_mem j h)))
  have hman : P.manifold = range j := by
    rw [TubedPosition.manifold, h₁, h₂, ← image_union, S.union_eq_univ, image_univ]
  let e : P.manifold ≃ₜ M := (Homeomorph.setCongr hman).trans hj.toHomeomorph.symm
  have he : ∀ z : P.manifold, j (e z) = z := fun z =>
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply (Homeomorph.setCongr hman z))
  have hF' : Manifold3.IsBoundaryIncompressibleRel (Subtype.val ⁻¹' P.solid : Set P.manifold)
      (Subtype.val ⁻¹' P.surface) := by
    have e₁ : (Subtype.val ⁻¹' P.solid : Set P.manifold) = e ⁻¹' range S.torus := by
      ext z
      rw [mem_preimage, mem_preimage, ← hj.injective.mem_set_image, ← hKj, he]
      exact (and_iff_left (hman ▸ z.2)).symm
    have e₂ : (Subtype.val ⁻¹' P.surface : Set P.manifold) = e ⁻¹' S.surface := by
      ext z
      rw [mem_preimage, mem_preimage, ← hj.injective.mem_set_image, he, surface,
        TubedPosition.surface, h₁, h₂, image_inter hj.injective]
    rw [e₁, e₂]
    exact isBoundaryIncompressibleRel_congr e hF
  have hout := P.injective_map_tubed θ hθ hX hY hniceX hniceY hα hcop
    (S.slope_null hj h₁ h₂ hpos hT) hF'
  exact ⟨j, P, hg.1, hnum, h₁, h₂, hKj, hpos, hout, fun C hC hplus hminus hone =>
    P.injective_map_univ hniceW C hC hplus hminus hout hone⟩

end CyclicSurgery.Split
