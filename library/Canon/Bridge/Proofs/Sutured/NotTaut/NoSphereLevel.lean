/-
The closed components of a level both sides of which reach their ends are not spheres.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.Basic
import Canon.Bridge.Proofs.Sutured.NotTaut.ClosedParts
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood

/-!
# Levels without spheres in an irreducible manifold

If every point below the zero level of a sided height is joined below it to `R₋`, and every point
above it to `R₊`, then in an irreducible manifold no closed component of the level is a sphere:
the inside of the ball that it bounds would hold a point of the boundary.  So the closed parts of
the level have Euler characteristic at most zero.

## Main results

* `Sutured.NotTaut.IsSidedHeight.exists_hasEulerChar_nonpos`: the bound.
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The image of the open ball under the map of a ball with open image misses the boundary. -/
theorem disjoint_image_openBall_boundary [IsManifold (𝓡∂ 3) ∞ M]
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M} (hf : IsEmbedding f)
    (ho : IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1})) :
    Disjoint (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ((𝓡∂ 3).boundary M) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ hb
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  let g : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 → M := f ∘ inclusion hsub
  have hg : IsOpenEmbedding g := ⟨hf.comp (IsEmbedding.inclusion hsub), by
    convert ho using 1
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨inclusion hsub z, mem_ball_zero_iff.1 (Subtype.prop z), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, mem_ball_zero_iff.2 hz⟩, rfl⟩⟩
  have : Nonempty (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  rw [← Canon.manifoldBoundary_eq_boundary] at hb
  exact hb ⟨(hg.toOpenPartialHomeomorph g).symm.trans
    (isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val),
    by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨⟨⟨x, mem_ball_zero_iff.2 hx⟩, mem_univ _, rfl⟩, mem_univ _⟩⟩

end Sutured.NotTaut

namespace Sutured.NotTaut.IsSidedHeight

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {G : M → ℝ}

/-- A closed component of the level is not a sphere. -/
theorem not_nonempty_homeomorph_sphere_component (h : IsSidedHeight γ G)
    (hM : Manifold3.IsIrreducible M)
    (hn : ∀ x, G x < 0 → (connectedComponentIn {x | G x < 0} x ∩ γ.rMinus).Nonempty)
    (hp : ∀ x, 0 < G x → (connectedComponentIn {x | 0 < G x} x ∩ γ.rPlus).Nonempty) (y : M) :
    ¬ Nonempty (connectedComponentIn (G ⁻¹' {0}) y ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rintro ⟨φ⟩
  obtain ⟨d, hd, hd0⟩ := (h.isSmoothTwoSidedSurface.component y).isTwoSided
  -- the sphere bounds a ball
  obtain ⟨f, hf, hfo, hfs⟩ := hM _ (hd.comp (φ.symm.prodCongr
    (orderIsoIooNegOneOne ℝ).toHomeomorph).isOpenEmbedding)
  set W := f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}
  have hcl : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hrf : range f ⊆ W ∪ G ⁻¹' {0} := by
    rintro _ ⟨x, rfl⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 x.2) with hx | hx
    · exact .inl ⟨x, hx, rfl⟩
    · obtain ⟨z, hz⟩ := hfs.le ⟨x, hx, rfl⟩
      refine .inr ?_
      rw [← hz]
      show G (d (φ.symm z, orderIsoIooNegOneOne ℝ 0)) = 0
      rw [show orderIsoIooNegOneOne ℝ 0 = ⟨0, by simp⟩ from
        Subtype.ext Canon.orderIsoIooNegOneOne_zero, hd0]
      exact connectedComponentIn_subset (G ⁻¹' {0}) y (φ.symm z).2
  -- off the level a connected set meeting the inside stays inside
  have hstay : ∀ K ⊆ {x | G x ≠ 0}, IsPreconnected K → (K ∩ W).Nonempty → K ⊆ W := by
    intro K hK hKc hKW
    refine hKc.subset_left_of_subset_union hfo hcl.isOpen_compl
      (disjoint_compl_right.mono_left (image_subset_range _ _)) (fun x hx => ?_) hKW
    exact (em (x ∈ range f)).imp (fun hxf => (hrf hxf).resolve_right (hK hx)) id
  have hWb : Disjoint W ((𝓡∂ 3).boundary M) := disjoint_image_openBall_boundary hf hfo
  -- the inside holds a point off the level
  obtain ⟨q, hqW, hq⟩ : ∃ q ∈ W, G q ≠ 0 := by
    by_contra! h0
    have hfW : f ⟨0, mem_closedBall_self zero_le_one⟩ ∈ W := ⟨_, by simp, rfl⟩
    obtain ⟨v, -, hv⟩ := h.regular _ (h0 _ hfW)
    refine hv ?_
    rw [(eventuallyEq_of_mem (hfo.mem_nhds hfW) h0 :
      G =ᶠ[𝓝 _] fun _ => (0 : ℝ)).mfderiv_eq, mfderiv_const]
    rfl
  rcases lt_or_gt_of_ne hq with hq | hq
  · obtain ⟨z, hz, hzR⟩ := hn q hq
    exact disjoint_left.1 hWb (hstay _ (fun x hx => (connectedComponentIn_subset
      {x | G x < 0} q hx : G x < 0).ne) isPreconnected_connectedComponentIn
      ⟨q, mem_connectedComponentIn (F := {x | G x < 0}) hq, hqW⟩ hz)
      (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hzR))))
  · obtain ⟨z, hz, hzR⟩ := hp q hq
    exact disjoint_left.1 hWb (hstay _ (fun x hx => (connectedComponentIn_subset
      {x | 0 < G x} q hx : 0 < G x).ne') isPreconnected_connectedComponentIn
      ⟨q, mem_connectedComponentIn (F := {x | 0 < G x}) hq, hqW⟩ hz)
      (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hzR))))

/-- **Closed parts of a level in an irreducible manifold.**  If both sides reach their ends, a
part of the level away from the boundary has Euler characteristic at most zero. -/
theorem exists_hasEulerChar_nonpos (h : IsSidedHeight γ G) (hM : Manifold3.IsIrreducible M)
    (hn : ∀ x, G x < 0 → (connectedComponentIn {x | G x < 0} x ∩ γ.rMinus).Nonempty)
    (hp : ∀ x, 0 < G x → (connectedComponentIn {x | 0 < G x} x ∩ γ.rPlus).Nonempty)
    {U : Set M} (hU : U ⊆ G ⁻¹' {0}) (hUc : IsClosed U)
    (hUo : ∃ O, IsOpen O ∧ U = G ⁻¹' {0} ∩ O) (hUb : Disjoint U ((𝓡∂ 3).boundary M)) :
    ∃ χ, Canon.HasEulerChar U χ ∧ χ ≤ 0 :=
  h.isSmoothTwoSidedSurface.exists_hasEulerChar_nonpos o hU hUc hUo hUb fun y _ =>
    h.not_nonempty_homeomorph_sphere_component hM hn hp y

end Sutured.NotTaut.IsSidedHeight

end
