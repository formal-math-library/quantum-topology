/-
The surgery trade of a band.
-/
import Canon.Bridge.Proofs.Bordism.SurgeryReversal
import Canon.DGGPR.Proofs.ClosedInvariant.TradeData
import Canon.DGGPR.Proofs.Spanning.Compression.CoreGraph
import Canon.DGGPR.Proofs.Spanning.Compression.StartColumn

/-!
# The surgery trade of a band

Surgery on the surgered cylinder along the tube of the new core gives the cylinder back and
carries the carried verticals to the vertical ribbons.  So a graph of the surgered cylinder that
shows a coupon in the column, instead of the two strands, is one side of a trade with the
cylinder on the other.

## Main results

* `DGGPR.Spanning.BandSurgery.exists_surgery_upTube`.
* `DGGPR.Spanning.BandSurgery.exists_isSurgeryTrade`.
* `DGGPR.Spanning.BandSurgery.exists_isCubeFamilyIn_start`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Function BordismB Filter

noncomputable section

universe v u

namespace DGGPR.Spanning.BandSurgery

variable {C : Type u} {S : DecoratedSurface C} (B : BandSurgery S)

/-- **Surgery along the new core gives the cylinder back**, undoing the gluing map. -/
theorem exists_surgery_upTube :
    ∃ (σ : Fin 1 → Circle × ℂ → (cylinder S.surface).carrier)
      (ψ : B.manifold.carrier → (cylinder S.surface).carrier),
      B.manifold.toOther.IsSurgeryAlong (cylinder S.surface).toOther
        (fun _ p => B.manifold.toOtherPoint (B.upTube p))
        (fun i p => (cylinder S.surface).toOtherPoint (σ i p))
        (fun x => (cylinder S.surface).toOtherPoint (ψ (B.manifold.toOtherPoint.symm x))) ∧
      ∀ x ∈ B.exterior, ψ (B.carry x) = x := by
  obtain ⟨φ, hφ, hl⟩ := B.isSurgeryAlong_carry.symm
  have hc : ∀ q : Circle × ℂ, Canon.discConj q = (q.1, ⟨q.2.re, -q.2.im⟩) := fun _ => rfl
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin 1 → Circle × ℂ → (cylinder S.surface).toOther.carrier,
      B.manifold.toOther.IsSurgeryAlong (cylinder S.surface).toOther
        (fun _ p => B.manifold.toOtherPoint (B.upTube p)) σ φ := by
    rcases Int.units_eq_one_or B.sign with hs | hs
    · have e : (fun i => (fun p => roundTrip B.surgered (B.newTube i p)) ∘ Canon.discConj) =
          fun (_ : Fin 1) p => B.manifold.toOtherPoint (B.upTube p) := by
        funext i p
        obtain rfl : i = 0 := Subsingleton.elim i 0
        refine congrArg (fun q => B.manifold.toOtherPoint (ofOtherDiffeomorph B.surgered
          (B.newTube 0 q))) (Prod.ext ?_ (Complex.ext ?_ ?_)) <;>
          simp [sense, hs, hc]
      exact ⟨_, e ▸ hφ⟩
    · have e : (fun i => ((fun p => roundTrip B.surgered (B.newTube i p)) ∘ Canon.discConj) ∘
          Canon.tubeReversal) =
          fun (_ : Fin 1) p => B.manifold.toOtherPoint (B.upTube p) := by
        funext i p
        obtain rfl : i = 0 := Subsingleton.elim i 0
        refine congrArg (fun q => B.manifold.toOtherPoint (ofOtherDiffeomorph B.surgered
          (B.newTube 0 q))) (Prod.ext ?_ (Complex.ext ?_ ?_)) <;>
          simp [sense, hs, hc, Canon.tubeReversal_apply]
      exact ⟨_, e ▸ hφ.comp_tubeReversal⟩
  refine ⟨fun i p => (cylinder S.surface).toOtherPoint.symm (σ i p),
    fun x => (cylinder S.surface).toOtherPoint.symm (φ (B.manifold.toOtherPoint x)),
    by simpa only [Equiv.apply_symm_apply] using hσ, fun x hx => ?_⟩
  have hm : (cylinder S.surface).toOtherPoint x ∈
      (⋃ _ : Fin 1, Canon.coreCircle
        fun p => (cylinder S.surface).toOtherPoint (B.knotTube p))ᶜ := by
    rw [iUnion_const]
    rintro ⟨z, hz⟩
    exact hx ⟨z, (cylinder S.surface).toOtherPoint.injective hz⟩
  have h := hl _ hm
  simp only [Equiv.symm_apply_apply] at h
  simp only [h, Equiv.symm_apply_apply]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A map undoing the gluing map carries the carried verticals to the vertical ribbons. -/
theorem map_verticals {ψ : B.manifold.carrier → (cylinder S.surface).carrier}
    (hψ : ∀ x ∈ B.exterior, ψ (B.carry x) = x) :
    B.verticals.map ψ = verticalFigure S (CGP.cylinderPoint S.surface) := by
  rw [← verticalFigure_swapPoint]
  refine Prod.ext ?_ (image_empty _)
  show _ '' (verticalFigure S fun t x => B.carry (swapPoint S.surface t x)).1 = _
  rw [verticalFigure_fst, verticalFigure_fst, ribbonsOver, ribbonsOver, image_iUnion₂]
  refine iUnion_congr fun q => iUnion_congr fun hq => ?_
  rw [image_iUnion₂]
  refine iUnion_congr fun t => iUnion_congr fun ht => ?_
  have hx : swapPoint S.surface t q.pt ∈ B.exterior := B.mark_mem_exterior hq _
  have hd := B.isLocalDiffeomorphAt_carry hx
  have he : ψ ∘ B.carry =ᶠ[𝓝 (swapPoint S.surface t q.pt)] id := by
    filter_upwards [B.isOpen_exterior.mem_nhds hx] with y hy using hψ y hy
  have hj : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ ψ
      (B.carry (swapPoint S.surface t q.pt)) :=
    hd.of_comp_right
      (((Diffeomorph.refl (𝓡∂ (2 + 1)) (cylinder S.surface).carrier ∞).isLocalDiffeomorph
        _).congr_of_eventuallyEq he)
  have hs := mdifferentiableAt_swapPoint S.surface ht q.pt
  exact image_coreFigure (f := id) (Ψ' := fun p => swapPoint S.surface p.1 p.2)
    (Ψ := fun p : ℝ × S.surface.carrier => B.carry (swapPoint S.surface p.1 p.2))
    (hj.mdifferentiableAt (by simp))
    (MDifferentiableAt.comp (g := B.carry) (t, q.pt) (hd.mdifferentiableAt (by simp)) hs)
    hs (hasDerivAt_id t) one_pos
    ((hs.continuousAt.eventually (B.isOpen_exterior.mem_nhds hx)).mono fun p hp => hψ _ hp)

/-- **The trade of a band.**  A graph of the surgered cylinder that shows a coupon in the column
and the start graph elsewhere is traded for the identity of the cylinder. -/
theorem exists_isSurgeryTrade (G : C)
    (f : RibbonDiagramB.obj (B.startRow G) ⟶ RibbonDiagramB.obj (B.startRow G))
    (T : CobordismGraph (S := S) (S' := S) B.manifold) (n : ℤ)
    (hT : T.figure = B.restFigure G ⊔ Figure.image (𝓡∂ (2 + 1)) B.columnChart
      (columnFigure (RibbonDiagramB.coupon (B.startRow G) (B.startRow G) f))) :
    ∃ (W : DecoratedCobordism S S) (σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier)
      (ψ : B.manifold.carrier → W.toBordismB.carrier),
      W.IsAdmissible ∧ W.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) ∧
      IsSurgeryTrade (B.startRow G) f G ⟨B.manifold, T, n⟩ W (fun _ => B.upTube) σ ψ
        B.columnChart columnRegion B.verticals (B.restFigure G) := by
  obtain ⟨σ, ψ, hsurg, hψ⟩ := B.exists_surgery_upTube
  obtain ⟨m, ⟨D⟩⟩ := exists_markTubes S
  refine ⟨⟨cylinder S.surface, D.graph, 0⟩, σ, ψ,
    fun x hx => absurd hx (CGP.not_disjoint_connectedComponent_inEnd (Diffeomorph.refl _ _ _)
      (fun y => S.surface.orientation.preservesAt_id y) x),
    ⟨BordismB.cylinderDiffeomorph S.surface, CGP.isCylinderMap_cylinder S.surface,
      D.figure_graph, rfl⟩,
    ⟨hsurg, isOpen_columnRegion, column_subset_columnRegion, B.contMDiffOn_columnChart,
      B.injOn_columnChart, fun _ hp => B.preservesAt_columnChart hp, fun _ hz => hz.2,
      fun _ hw => hw.elim, fun _ hz => B.fst_mem_verticals hz, fun _ hw => hw.elim,
      (B.map_verticals hψ).trans D.figure_graph.symm, B.verticals_sup_core_eq G, hT⟩⟩

/-- The surgered cylinder with the start graph shows the two strands in the column. -/
theorem exists_isCubeFamilyIn_start (G : C) (n : ℤ) :
    ∃ T : CobordismGraph (S := S) (S' := S) B.manifold,
      IsCubeFamilyIn (fun _ : Unit => (⟨B.manifold, T, n⟩ : DecoratedCobordism S S))
        (fun _ => RibbonDiagramB.id (B.startRow G)) B.manifold B.columnChart columnRegion
        (B.restFigure G) n := by
  obtain ⟨T, hT⟩ := B.exists_startGraph G
  refine ⟨T, isOpen_columnRegion, column_subset_columnRegion, B.contMDiffOn_columnChart,
    B.injOn_columnChart, fun _ hp => B.preservesAt_columnChart hp, fun _ hz => hz.2,
    fun _ hw => hw.elim, fun _ => ⟨Diffeomorph.refl _ _ _,
      ⟨fun x => B.manifold.orientation.preservesAt_id x, ⟨1, one_pos, fun _ _ => rfl⟩,
        ⟨1, one_pos, fun _ _ => rfl⟩⟩, rfl, ?_⟩⟩
  exact (BordismFigure.map_id_eq _).trans (hT.trans (B.verticals_sup_core_eq G))

end DGGPR.Spanning.BandSurgery

end
