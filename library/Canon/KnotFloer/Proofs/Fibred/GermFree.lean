/-
The germ along `R₋` of a piece has free fundamental group.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.EdgeSutures
import Canon.KnotFloer.Proofs.Fibred.ChildGerms
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.WallGroup
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Parts
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# The group of a germ along the edge

A small germ along `R₋` is moved in itself down the band of the sutures to where the sign is
negative and from there along the collar, so it maps to `R₋` with a homotopy left inverse.  When
every component of the edge has a suture every component of `R₋` is a surface with boundary, whose
fundamental group is free; so the group of the germ, a subgroup, is free.

## Main results

* `FarFloer.FibredDetection.eventually_isFreeGroup_sideGerm`
-/

noncomputable section

open Set Filter Topology Function
open Canon Canon.Sutured
open scoped Manifold ContDiff unitInterval

namespace FarFloer.FibredDetection

/-- A map with a homotopy left inverse is injective on fundamental groups. -/
theorem injective_map_of_homotopic_id {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {g : C(Y, X)} (h : (g.comp f).Homotopic (ContinuousMap.id X)) (x : X) :
    Injective (FundamentalGroup.map f x) := by
  obtain ⟨H⟩ := h
  intro a b hab
  induction a using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction b using Path.Homotopic.Quotient.ind with | mk q => ?_
  have hfg : Path.Homotopic.Quotient.mk (p.map (map_continuous (g.comp f))) =
      Path.Homotopic.Quotient.mk (q.map (map_continuous (g.comp f))) :=
    Path.Homotopic.Quotient.eq.2 ((Path.Homotopic.Quotient.eq.1 hab).map g)
  have key : ∀ r : Path x x, Path.Homotopic.Quotient.mk r =
      (Path.Homotopic.Quotient.mk (H.evalAt x)).symm.trans
        ((Path.Homotopic.Quotient.mk (r.map (map_continuous (g.comp f)))).trans
          (Path.Homotopic.Quotient.mk (H.evalAt x))) := fun r => by
    rw [← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H r),
      Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  exact (key p).trans ((congrArg (fun w => (Path.Homotopic.Quotient.mk (H.evalAt x)).symm.trans
    (w.trans (Path.Homotopic.Quotient.mk (H.evalAt x)))) hfg).trans (key q).symm)

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- **The group of a germ is free.** In a piece with sutures on every component of the edge the
small germs along `R₋` have free fundamental groups. -/
theorem eventually_isFreeGroup_sideGerm_minus (P : Piece N) (hE : P.HasEdgeSutures) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ o : sideGerm P.height P.sign η, IsFreeGroup
      (FundamentalGroup (sideGerm P.height P.sign η) o) := by
  obtain ⟨hM, hb⟩ := P.isTopologicalManifoldWithBoundary_rMinus
  have hR : ∀ y : P.rMinus, IsFreeGroup (FundamentalGroup P.rMinus y) := by
    intro y
    have : CompactSpace P.rMinus := isCompact_iff_compactSpace.1 P.isCompact_rMinus
    have := hM.locallyPathConnectedSpace
    set C := connectedComponent y
    have hC : IsClopen C := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    have : CompactSpace C := isCompact_iff_compactSpace.1 hC.1.isCompact
    have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have hCM : IsTopologicalManifoldWithBoundary 2 C :=
      hM.of_isOpenEmbedding hC.isOpen.isOpenEmbedding_subtypeVal
    -- the component meets the sutures
    have hCb : (manifoldBoundary 2 C).Nonempty := by
      by_contra hno
      have hCs : ∀ z ∈ C, (z : N) ∉ P.sutures := fun z hz hzs => hno ⟨⟨z, hz⟩,
        (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 2)
          hC.isOpen.isOpenEmbedding_subtypeVal ⟨z, hz⟩).1 (hb.ge hzs)⟩
      set E := Subtype.val '' C
      have hEclosed : IsClosed E := ((hC.1.isCompact).image continuous_subtype_val).isClosed
      have hEe : E ⊆ P.edge := image_subset_iff.2 fun z _ => z.2.1
      obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.1 hC.isOpen
      obtain ⟨x, hxy, hx⟩ := hE y y.2.1
      have hcover : P.edge ⊆ (O ∩ {z | P.sign z < 0}) ∪ Eᶜ := fun z _ => by
        by_cases hz : z ∈ E
        · obtain ⟨w, hw, rfl⟩ := hz
          exact Or.inl ⟨hOC.ge hw, lt_of_le_of_ne w.2.2 fun h => hCs w hw ⟨w.2.1, h⟩⟩
        · exact Or.inr hz
      obtain ⟨z, hze, ⟨hzO, hzs⟩, hzE⟩ := isPreconnected_connectedComponentIn _ _
        (hO.inter (isOpen_lt P.continuous_sign continuous_const)) hEclosed.isOpen_compl
        ((connectedComponentIn_subset _ _).trans hcover)
        ⟨y, mem_connectedComponentIn y.2.1,
          (hcover y.2.1).resolve_right fun h => h ⟨y, mem_connectedComponent, rfl⟩⟩
        ⟨x, hxy, fun ⟨w, hw, hwx⟩ => hCs w hw (hwx ▸ hx)⟩
      exact hzE ⟨⟨z, connectedComponentIn_subset P.edge _ hze, le_of_lt hzs⟩, hOC.le hzO, rfl⟩
    have := hCM.isFreeGroup_of_manifoldBoundary_nonempty hCb ⟨y, mem_connectedComponent⟩
    obtain ⟨E⟩ := exists_fundamentalGroup_mulEquiv_of_isClopen hC ⟨y, mem_connectedComponent⟩
    exact IsFreeGroup.ofMulEquiv E
  filter_upwards [eventually_exists_maps_sideGerm P] with η ⟨f, g, hfg, _⟩
  intro o
  have := hR (f o)
  exact IsFreeGroup.ofMulEquiv
    (MonoidHom.ofInjective (injective_map_of_homotopic_id hfg o)).symm

/-- **The groups of both germs are free.** -/
theorem eventually_isFreeGroup_sideGerm (P : Piece N) (hE : P.HasEdgeSutures) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∀ o : sideGerm P.height P.sign η,
        IsFreeGroup (FundamentalGroup (sideGerm P.height P.sign η) o)) ∧
      ∀ o : sideGerm P.height (-P.sign) η,
        IsFreeGroup (FundamentalGroup (sideGerm P.height (-P.sign) η) o) :=
  (eventually_isFreeGroup_sideGerm_minus P hE).and
    (eventually_isFreeGroup_sideGerm_minus P.neg hE.neg)

end FarFloer.FibredDetection

end
