/-
Bends and compactly supported moves of lower sides join balanced diagrams.
-/
import Canon.Bridge.Proofs.Sutured.Moves.BendStabilisation
import Canon.Bridge.Proofs.Sutured.Moves.CommonBends
import Canon.Bridge.Proofs.Sutured.Moves.Push
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Sutured.Diffeomorphism.DiagramMap
import Canon.Lemmas.Sutured.Moves.Chain

/-!
# Moves join the diagrams of a sutured manifold

Bends of the lower side of a diagram are realised by stabilisations, moves with compact support
by isotopies of the manifold, and the surface of a diagram is the frontier of its lower side.  So
two diagrams are joined as soon as those with one surface are, and joined admissible diagrams
are connected through admissible diagrams.

## Main results

* `Sutured.Moves.range_inclusion_eq_image_frontier`: the surface and the lower side.
* `Sutured.Moves.isJoinedTo_of_oneSurface`: any two diagrams are joined.
* `Sutured.Moves.exists_admissibleMoves_of_oneSurface`: admissible diagrams are connected by
  admissible moves and a diffeomorphism.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open EndFlow

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

section Model

variable {P : Type} [TopologicalSpace P] [T2Space P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}

omit [T2Space P] [IsManifold (𝓡 3) ∞ P] in
/-- The surface of a diagram is the frontier of its lower side in the interior: the height has no
extremum at an interior point at level zero. -/
theorem range_inclusion_eq_image_frontier (hι : IsInteriorModel (n := 3) ι)
    (D : BalancedDiagram γ) :
    range D.inclusion = ι '' frontier (lowerSide ι D.height) := by
  obtain ⟨-, hf, -, hz, hlo, hup, -, hinc, -⟩ := id D.isGradientLike
  have hc : Continuous (D.height ∘ ι) := hf.continuous.comp hι.contMDiff.continuous
  have ho : IsOpen (lowerSide ι D.height) := isOpen_lt hc continuous_const
  have hfr : frontier (lowerSide ι D.height) = {y | D.height (ι y) = 0} := by
    refine Subset.antisymm (frontier_lt_subset_eq hc continuous_const) fun y hy => ?_
    have hy0 : D.height (ι y) = 0 := hy
    refine ⟨?_, fun h => (show D.height (ι y) < 0 from interior_subset (s := lowerSide ι D.height) h).ne hy0⟩
    by_contra hcl
    have hmin : IsLocalMin D.height (ι y) := by
      show ∀ᶠ q in 𝓝 (ι y), D.height (ι y) ≤ D.height q
      rw [← hι.isOpenEmbedding.map_nhds_eq, eventually_map]
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with x hx
      rw [hy0]
      exact le_of_not_gt fun h => hx (subset_closure h)
    have hne : D.field (ι y) ≠ 0 := fun h => by
      rcases (hz (ι y)).1 h with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact (hlo i).2.ne (hi ▸ hy0)
      · exact (hup j).2.ne' (hj ▸ hy0)
    have hA : ι y ∉ {q | ∃ i z, q = γ.collar i (z, -1) ∨ q = γ.collar i (z, 1)} := by
      rintro ⟨i, z, h | h⟩ <;>
      · refine ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hι.mem_interior y) ?_
        rw [h]
        exact γ.collar_subset i (mem_range_self _)
    have hpos := hinc _ hA hne
    rw [Manifold.HalfSpace.mfderiv_eq_zero_of_isLocalExtr (hι.mem_interior y)
      (hf.mdifferentiableAt (by simp)) (Or.inl hmin)] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  rw [hfr, D.range_inclusion]
  ext q
  constructor
  · rintro ⟨hq, h0⟩
    obtain ⟨y, rfl⟩ := hι.range_eq.symm.subset hq
    exact ⟨y, h0, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hι.mem_interior y, hy⟩

variable (hS : ∀ A B : BalancedDiagram γ, range B.inclusion = range A.inclusion → A.IsJoinedTo B)

omit [T2Space P] in
include hS in
/-- Bends of the lower side lead to a joined diagram with the bent side. -/
theorem exists_isJoinedTo_of_bends (hι : IsInteriorModel (n := 3) ι) (D : BalancedDiagram γ)
    {W : Set P} (h : Relation.ReflTransGen Bridge.Stable.IsBend (lowerSide ι D.height) W) :
    ∃ E : BalancedDiagram γ, D.IsJoinedTo E ∧ lowerSide ι E.height = W := by
  induction h with
  | refl => exact ⟨D, .of_isCarriedTo (.refl D), rfl⟩
  | tail _ hstep ih =>
    obtain ⟨E, hE, rfl⟩ := ih
    obtain ⟨E₁, E₂, -, hr, hst, hlow, -⟩ := exists_isStabilisation_of_isBend hι E hstep
    exact ⟨E₂, (hE.trans (hS E E₁ hr)).trans (.of_move (Or.inr (Or.inr (Or.inl hst)))), hlow⟩

include hS in
/-- Diagrams with one height near the boundary are joined. -/
theorem isJoinedTo_of_eventuallyEq (hι : IsInteriorModel (n := 3) ι) (D D' : BalancedDiagram γ)
    (h : D'.height =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] D.height) : D.IsJoinedTo D' := by
  obtain ⟨W, W', hW, hW', hm⟩ := exists_bends_of_eventuallyEq hι D D' h
  obtain ⟨E, hDE, rfl⟩ := exists_isJoinedTo_of_bends hS hι D hW
  obtain ⟨E', hDE', rfl⟩ := exists_isJoinedTo_of_bends hS hι D' hW'
  obtain ⟨E₂, hpush, hlow, -⟩ := exists_isCarriedTo_of_isCompactlyMovable hι E hm
  have hr : range E'.inclusion = range E₂.inclusion := by
    rw [range_inclusion_eq_image_frontier hι, range_inclusion_eq_image_frontier hι, hlow]
  exact ((hDE.trans (.of_isCarriedTo hpush)).trans (hS E₂ E' hr)).trans hDE'.symm

end Model

variable (hS : ∀ A B : BalancedDiagram γ, range B.inclusion = range A.inclusion → A.IsJoinedTo B)

include hS in
/-- **Any two diagrams of a sutured manifold are joined**, when any two with one surface are. -/
theorem isJoinedTo_of_oneSurface (D D' : BalancedDiagram γ) : D.IsJoinedTo D' := by
  obtain ⟨P, _, _, _, _, ι, hι⟩ := exists_interiorModel M
  obtain ⟨D₁, D₁', g, U, ⟨hd, -⟩, ⟨hd', -⟩, -, -, ⟨hg, -⟩, hg', -⟩ := exists_common_germ D D'
  exact ((BalancedDiagram.IsJoinedTo.of_isCarriedTo hd).trans
    (isJoinedTo_of_eventuallyEq hS hι D₁ D₁' (hg'.trans hg.symm))).trans
      (.of_isCarriedTo hd'.symm)

include hS in
/-- **Moves connect admissible diagrams**, when any two diagrams with one surface are joined: a
chain of moves through admissible diagrams and then a diffeomorphism compatible up to isotopy
lead from one to the other. -/
theorem exists_admissibleMoves_of_oneSurface (D D' : BalancedDiagram γ) (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible) :
    ∃ D'' : BalancedDiagram γ, Relation.ReflTransGen BalancedDiagram.IsAdmissibleMove D D'' ∧
      D''.AreDiffeomorphic D' := by
  obtain ⟨D'', hchain, hcar⟩ := isJoinedTo_of_oneSurface hS D D'
  obtain ⟨-, e, σ, τ, -, hiso⟩ := hcar.areDiffeomorphic.exists_surfaceIso
  exact ⟨D'', BalancedDiagram.reflTransGen_isAdmissibleMove hD (hiso.isAdmissible_iff.1 hD') hchain,
    hcar.areDiffeomorphic⟩

end Sutured.Moves

end
